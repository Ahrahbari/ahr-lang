# ahr.py — زبان برنامه‌نویسی AHR
# متن برنامه -> Lexer -> Parser -> درخت دستورهای پایتون -> اجرا
# python ahr.py فایل.ahr            اجرا
# python ahr.py                      محیط تعاملی
# python ahr.py --بررسی فایل.ahr    فقط پیدا کردن خطا (--check)
# python ahr.py --ساخت فایل.ahr     ساخت exe (--build)
# python ahr.py --ویرایشگر [پوشه]   ویرایشگر (--editor)
# python ahr.py --بسته               ساخت ahr.exe، خود زبان بدون نیاز به پایتون (--bundle)
import ast
import asyncio
import copy
import inspect
import os
import re
import sys

import ahr_check
import ahr_runtime as rt
from ahr_runtime import AHRError, FILE_TAG, TOO_BIG, TOO_NESTED, ZWNJ, shown

# نوع کلمهٔ کلیدی -> شکل‌های فارسی و انگلیسی آن
WORDS = {
    "PRINT": "چاپ چاپ_کن print",
    "ASK": "بپرس ask",
    "ASK_NUMBER": "بپرس_عدد ask_number",
    "IF": "اگر if",
    "ELSE": "وگرنه else",
    "WHILE": "تاوقتی while",
    "FOR": "برای for",
    "IN": "در in",
    "BREAK": "بشکن break",
    "CONTINUE": "ادامه continue",
    "END": "پایان end",
    "FUNCTION": "تابع function",
    "RETURN": "برگردان return",
    "YIELD": "تولید yield",
    "STATIC": "ایستا static",
    "AND": "و and",
    "OR": "یا or",
    "NOT": "نه not",
    "TRUE": "درست true",
    "FALSE": "نادرست false",
    "NONE": "هیچ none",
    "CONST": "ثابت const",
    "GLOBAL": "سراسری global",
    "NONLOCAL": "بیرونی nonlocal",
    "CLASS": "کلاس class",
    "STRUCT": "ساختار struct",
    "ENUM": "شمارش enum",
    "TRAIT": "ویژگی trait",
    "HAS": "دارای has",
    "REQUIRE": "الزامی require",
    "SUPER": "والد super",
    "MATCH": "تطبیق match",
    "CASE": "حالت case",
    "TRY": "تلاش try",
    "CATCH": "گرفتن catch",
    "FINALLY": "سرانجام finally",
    "THROW": "پرتاب throw",
    "ASSERT": "مطمئن_شو assert",
    "WITH": "با with",
    "AS": "به_نام as",
    "IMPORT": "وارد import",
    "FROM": "از from",
    "DELETE": "حذف delete",
    "PASS": "رد_شو pass",
}
KEYWORDS = {
    form: kind
    for kind, words in WORDS.items()
    for word in words.split()
    for form in {word, word.replace("_", ZWNJ)}
}
# بعد از این دستورها «کن» اختیاری است: چاپ کن، وارد کن، پرتاب کن و ...
VERBS = {"PRINT", "IMPORT", "YIELD", "THROW", "DELETE", "TRY"}
SELF = "خود"
# این کلمه‌ها فقط پیش از یک کلمهٔ دیگر معنی ویژه دارند و همچنان می‌توانند نام متغیر باشند
SOFT = {
    "ناهمگام": "ASYNC", "async": "ASYNC", "منتظر": "AWAIT", "await": "AWAIT",
    "ماکرو": "MACRO", "macro": "MACRO", "مالک": "OWN", "own": "OWN",
}
MUTABLE = ("تغییر", "mut")
FUNCTIONS = (ast.FunctionDef, ast.AsyncFunctionDef)

TOKEN_SPEC = [
    ("LONG", r'"""(?:[^\\]|\\.)*?"""'),
    ("FORMAT", r'[fف](?:"(?:[^"\\\n]|\\.)*"|«(?:[^»\\\n]|\\.)*»)'),
    ("STRING", r'"(?:[^"\\\n]|\\.)*"|«(?:[^»\\\n]|\\.)*»'),
    ("NUMBER", r"0[xX][0-9a-fA-F]+|0[bB][01]+|\d[\d_٬]*(?:[.٫]\d+)?(?:[eE][+-]?\d+)?"),
    ("WORD", r"[^\W\d][\w\u200c\u064b-\u0655\u0670]*"),  # u200c = نیم‌فاصله، بقیه اعراب
    ("COMMENT", r"#[^\n]*"),
    ("SKIP", r"[ \t\r\ufeff\u200e\u200f]+"),
    ("NEWLINE", r"\n"),
    ("OP", r"\*\*=|//=|\.\.=|<<|>>|=>|->|\.\.|\*\*|//|[-+*/%]=|[=!<>]=|[-+*/%=<>()\[\]{},،:.|&^~@?؟;؛×÷≤≥≠!$]"),
    ("ERROR", r"."),
]
TOKEN_PATTERN = re.compile("|".join(f"(?P<{n}>{r})" for n, r in TOKEN_SPEC), re.S)
SAME = {"،": ",", "؟": "?", "؛": ";", "×": "*", "÷": "/", "≤": "<=", "≥": ">=", "≠": "!="}
PAIRS = {"(": ")", "[": "]", "{": "}"}


# ---------- ۱. Lexer ----------
def normalize_word(word):
    """ی و ک عربی را فارسی و اعراب و نیم‌فاصلهٔ آخر کلمه را حذف می‌کند."""
    word = re.sub("[\u064b-\u0655\u0670]", "", word)
    return word.replace("ي", "ی").replace("ك", "ک").rstrip(ZWNJ)


def unescape(text):
    r"""\n خط جدید و \t تب است؛ بک‌اسلش پیش از هر نویسهٔ دیگر، خود آن نویسه را می‌دهد."""
    return re.sub(r"\\(.)", lambda m: {"n": "\n", "t": "\t"}.get(m[1], m[1]), text, flags=re.S)


def read_number(text, line):
    text = text.replace("٫", ".").replace("٬", "").replace("_", "")
    try:
        if text[:2] in ("0x", "0X", "0b", "0B"):
            return int(text, 0)
        return float(text) if re.search("[.eE]", text) else int(text)
    except ValueError:
        raise AHRError(TOO_BIG, line) from None


def tokenize(code, line=1):
    """متن را به فهرستی از (نوع، مقدار، خط) تبدیل می‌کند."""
    tokens = []
    brackets = []  # پرانتزهای باز؛ داخلشان خط جدید نادیده گرفته می‌شود
    for found in TOKEN_PATTERN.finditer(code):
        kind, value = found.lastgroup, found.group()
        if kind in ("SKIP", "COMMENT"):
            continue
        if kind == "NEWLINE":
            if not brackets:
                tokens.append(("NEWLINE", value, line))
            line += 1
        elif kind == "ERROR":
            if value in '"«':
                raise AHRError("متن بسته نشده است", line)
            raise AHRError(f"نویسهٔ ناشناخته «{value}»", line)
        elif kind == "NUMBER":
            tokens.append(("NUMBER", read_number(value, line), line))
        elif kind == "STRING":
            tokens.append(("STRING", unescape(value[1:-1]), line))
        elif kind == "LONG":
            tokens.append(("STRING", unescape(value[3:-3].removeprefix("\n")), line))
            line += value.count("\n")
        elif kind == "FORMAT":
            tokens.append(("FORMAT", value[2:-1], line))
        elif kind == "WORD":
            word = normalize_word(value)
            tokens.append((KEYWORDS.get(word, "IDENT"), word, line))
        else:
            kind = SAME.get(value, value)
            if kind in PAIRS:
                brackets.append((kind, line))
            elif kind in PAIRS.values():
                if not brackets or PAIRS[brackets[-1][0]] != kind:
                    raise AHRError(f"«{value}» اضافی است", line)
                brackets.pop()
            tokens.append((kind, value, line))
    if brackets:
        opener, opened = brackets[-1]
        raise AHRError(f"«{opener}» با «{PAIRS[opener]}» بسته نشده است", opened, incomplete=True)
    tokens.append(("EOF", None, line))
    return tokens


# ---------- ۲. Parser ----------
STOPS = ("END", "ELSE", "CASE", "CATCH", "FINALLY", "EOF")
COMPARE = {"==": ast.Eq, "!=": ast.NotEq, "<": ast.Lt, "<=": ast.LtE, ">": ast.Gt, ">=": ast.GtE}
BINARY = [  # از ضعیف به قوی
    {"|": ast.BitOr},
    {"^": ast.BitXor},
    {"&": ast.BitAnd},
    {"<<": ast.LShift, ">>": ast.RShift},
    {"+": None, "-": ast.Sub},  # + با کمک rt.add تا متن و عدد هم جمع شوند
    {"*": ast.Mult, "/": ast.Div, "//": ast.FloorDiv, "%": ast.Mod},
]
ADDITIVE = 4
UNARY = {"-": ast.USub, "+": ast.UAdd, "~": ast.Invert}


def node(cls, line, **fields):
    made = cls(**fields)
    made.lineno = made.end_lineno = line
    made.col_offset = made.end_col_offset = 0
    return made


def inner_name(name):
    """نام‌هایی را که برای خود پایتون معنی دارند از آن‌ها جدا می‌کند."""
    return ZWNJ + name if name.startswith("__") or name in ("None", "True", "False") else name


class MacroText(str):
    """متن قالب‌داری که از بدنهٔ ماکرو آمده و ورودی‌های آن را همراه دارد"""


class Scope:
    def __init__(self, kind):
        self.kind = kind  # module, function, lambda, class
        self.constants = set()
        self.types = {}  # نام متغیر -> نوع اعلام‌شده
        self.params = {}  # نام ورودی -> نوع آن
        self.outer = {}  # نام -> Global یا Nonlocal
        self.returns = None
        self.yields = self.propagates = self.method = False
        self.loops = 0
        self.is_async = False
        self.defining = False  # در حال خواندن بدنهٔ ماکرو
        self.macros = {}
        self.expanding = 0


class Parser:
    def __init__(self, tokens, scopes=None):
        self.tokens = tokens
        self.pos = 0
        self.scopes = scopes or [Scope("module")]

    # ----- ابزار -----
    @property
    def scope(self):
        return self.scopes[-1]

    def peek(self, ahead=0):
        return self.tokens[min(self.pos + ahead, len(self.tokens) - 1)][0]

    def line(self):
        return self.tokens[self.pos][2]

    def advance(self):
        token = self.tokens[self.pos]
        if token[0] != "EOF":
            self.pos += 1
        return token

    def take(self, kind):
        """اگر توکن بعدی از این نوع باشد آن را برمی‌دارد."""
        return self.advance() if self.peek() == kind else None

    def describe(self):
        kind, value, _ = self.tokens[self.pos]
        if kind == "NEWLINE":
            return "خط تمام شد"
        if kind == "EOF":
            return "برنامه تمام شد"
        if kind in ("STRING", "FORMAT"):
            return f'متن "{value}" آمد'
        return f"«{value}» آمد"

    def expected(self, what):
        return AHRError(f"انتظار {what} را داشتم ولی {self.describe()}", self.line(), incomplete=self.peek() == "EOF")

    def expect(self, kind):
        if self.peek() != kind:
            raise self.expected(f"«{WORDS[kind].split()[0] if kind in WORDS else kind}»")
        return self.advance()

    def soft(self):
        """نوع کلمه‌ای مثل «ناهمگام»، اگر اینجا نقش ویژه داشته باشد"""
        kind, word, _ = self.tokens[self.pos]
        role = SOFT.get(word) if kind == "IDENT" else None
        after = self.peek(1)
        if role == "AWAIT":
            return role if after in ("IDENT", "SUPER", "(", "$") else None
        if role == "ASYNC":
            return role if after in ("FUNCTION", "STATIC", "FOR", "WITH") else None
        return role if after == "IDENT" else None

    def name(self, what="یک نام"):
        if self.peek() == "$" and self.scope.defining:
            self.advance()
            return self.name(what)
        if self.peek() != "IDENT":
            raise self.expected(what)
        return inner_name(self.advance()[1])

    def expect_end(self, opener):
        if self.peek() == "EOF":
            raise AHRError(f"«{opener[1]}» با «پایان» بسته نشده است", opener[2], incomplete=True)
        if self.peek() != "END":
            raise AHRError(f"«{self.tokens[self.pos][1]}» اینجا معتبر نیست", self.line())
        self.advance()

    def skip_lines(self):
        while self.peek() in ("NEWLINE", ";"):
            self.advance()

    def load(self, name, line):
        return node(ast.Name, line, id=name, ctx=ast.Load())

    def store(self, name, line):
        return node(ast.Name, line, id=name, ctx=ast.Store())

    def constant(self, value, line):
        return node(ast.Constant, line, value=value)

    def helper(self, name, line, *args):
        return node(ast.Call, line, func=self.load(name, line), args=list(args), keywords=[])

    def tuple(self, items, line):
        return node(ast.Tuple, line, elts=list(items), ctx=ast.Load())

    def function_scope(self):
        """نزدیک‌ترین تابعی که در آن هستیم، یا None."""
        for scope in reversed(self.scopes):
            if scope.kind in ("function", "lambda"):
                return scope
            if scope.kind == "class":
                return None
        return None

    # ----- بلوک‌ها -----
    def parse(self):
        body = self.block()
        if self.peek() != "EOF":
            kind, word, line = self.tokens[self.pos]
            owner = {"ELSE": "«اگر»", "CASE": "«تطبیق»", "CATCH": "«تلاش»", "FINALLY": "«تلاش»"}.get(
                kind, "یک بلوک باز مثل «اگر»، «تاوقتی» یا «تابع»")
            raise AHRError(f"«{word}» بدون {owner} معتبر نیست", line)
        return ast.Module(body=self.hoist(body), type_ignores=[])

    def block(self):
        statements = []
        while True:
            self.skip_lines()
            if self.peek() in STOPS:
                return statements
            statements += self.statement()
            if self.peek() not in ("NEWLINE", ";", *STOPS):
                raise self.expected("پایان خط")

    def body(self):
        """بدنهٔ یک دستور بلوکی؛ «:» اول آن اختیاری است."""
        self.take(":")
        return self.block() or [node(ast.Pass, self.line())]

    def hoist(self, statements):
        """تابع‌ها را اول می‌آورد تا بشود قبل از تعریف صدایشان زد."""
        first, rest, seen = [], [], set()
        for item in statements:
            if isinstance(item, FUNCTIONS):
                if item.name in seen:
                    raise AHRError(f"تابع «{shown(item.name)}» دو بار تعریف شده است", item.lineno)
                seen.add(item.name)
                if not (item.decorator_list or item.args.defaults or item.args.kw_defaults):
                    first.append(item)
                    continue
            rest.append(item)
        return first + rest

    # ----- دستورها: هر کدام فهرستی از گره‌های پایتون می‌دهد -----
    def statement(self):
        kind = self.peek()
        if kind == "FUNCTION" and self.peek(1) == "(":
            return self.simple()  # تابع بی‌نام
        method = getattr(self, "do_" + kind.lower(), None) if kind in WORDS or kind == "@" else None
        if kind == "@":
            return self.decorated()
        soft = self.soft()
        if soft in ("ASYNC", "MACRO", "OWN"):
            return getattr(self, "do_" + soft.lower())()
        if kind == "IDENT" and self.peek(1) == "!" and self.macro_is_statement():
            return self.expand(statement=True)
        return method() if method else self.simple()

    def verb(self):
        token = self.advance()
        if token[0] in VERBS and self.tokens[self.pos][:2] == ("IDENT", "کن"):
            self.advance()
        return token

    def do_print(self):
        line = self.verb()[2]
        values = [self.expression()]
        while self.take(","):
            values.append(self.expression())
        return [node(ast.Expr, line, value=self.helper("@show", line, *values))]

    def do_if(self, opener=None):
        token = self.advance()
        opener = opener or token
        test = self.expression()
        body, orelse = self.body(), []
        if self.take("ELSE"):
            if self.peek() == "IF":  # وگرنه اگر ... فقط یک «پایان» می‌خواهد
                return [node(ast.If, token[2], test=test, body=body, orelse=self.do_if(opener))]
            orelse = self.body()
        self.expect_end(opener)
        return [node(ast.If, token[2], test=test, body=body, orelse=orelse)]

    def loop_body(self, opener):
        self.scope.loops += 1
        body = self.body()
        self.scope.loops -= 1
        self.expect_end(opener)
        return body

    def do_while(self):
        opener = self.advance()
        test = self.expression()
        return [node(ast.While, opener[2], test=test, body=self.loop_body(opener), orelse=[])]

    def do_for(self):
        opener = self.advance()
        target = self.loop_target()
        items = self.expression()
        return [node(ast.For, opener[2], target=target, iter=items, body=self.loop_body(opener), orelse=[])]

    def loop_target(self):
        """نام یا نام‌های بین «برای» و «در»"""
        line = self.line()

        def one():
            if self.take("("):
                inside = many()
                self.expect(")")
                return inside
            return self.target(self.load(self.name("نام متغیر"), line))

        def many():
            names = [one()]
            while self.take(","):
                names.append(one())
            return names[0] if len(names) == 1 else node(ast.Tuple, line, elts=names, ctx=ast.Store())

        found = many()
        self.expect("IN")
        return found

    def loop_jump(self, cls):
        _, word, line = self.advance()
        if not self.scope.loops:
            raise AHRError(f"«{word}» فقط داخل «تاوقتی» یا «برای» معتبر است", line)
        return [node(cls, line)]

    def do_break(self):
        return self.loop_jump(ast.Break)

    def do_continue(self):
        made = self.loop_jump(ast.Continue)
        if self.tokens[self.pos][:2] == ("IDENT", "بده"):  # ادامه بده
            self.advance()
        return made

    def do_pass(self):
        return [node(ast.Pass, self.advance()[2])]

    def at_line_end(self):
        return self.peek() in ("NEWLINE", ";", *STOPS)

    def do_return(self):
        _, word, line = self.advance()
        scope = self.function_scope()
        if scope is None:
            raise AHRError(f"«{word}» فقط داخل تابع معتبر است", line)
        value = self.constant(None, line) if self.at_line_end() else self.expressions()
        return [node(ast.Return, line, value=self.checked_return(value, scope, line))]

    def checked_return(self, value, scope, line):
        if scope.returns is None or scope.yields:
            return value
        return self.helper("@check", line, value, copy.deepcopy(scope.returns), self.constant("مقدار برگشتی", line))

    def do_yield(self):
        _, word, line = self.verb()
        scope = self.function_scope()
        if scope is None:
            raise AHRError(f"«{word}» فقط داخل تابع معتبر است", line)
        scope.yields = True
        return [node(ast.Expr, line, value=node(ast.Yield, line, value=self.expressions()))]

    def do_throw(self):
        line = self.verb()[2]
        value = None if self.at_line_end() else self.helper("@throw", line, self.expression())
        return [node(ast.Raise, line, exc=value, cause=None)]

    def do_assert(self):
        line = self.advance()[2]
        test = self.expression()
        message = self.expression() if self.take(",") else self.constant("شرط «مطمئن_شو» برقرار نیست", line)
        problem = node(ast.Raise, line, exc=self.helper("@throw", line, message), cause=None)
        return [node(ast.If, line, test=node(ast.UnaryOp, line, op=ast.Not(), operand=test), body=[problem], orelse=[])]

    def do_delete(self):
        line = self.verb()[2]
        item = self.postfix()
        if not isinstance(item, (ast.Name, ast.Subscript)):
            raise AHRError("فقط متغیر یا عضو فهرست و واژه‌نامه را می‌شود حذف کرد", line)
        item.ctx = ast.Del()
        return [node(ast.Delete, line, targets=[item])]

    def declare_outer(self, cls):
        _, word, line = self.advance()
        scope = self.function_scope()
        if scope is None or scope.kind != "function":
            raise AHRError(f"«{word}» فقط داخل تابع معتبر است", line)
        names = [self.name()]
        while self.take(","):
            names.append(self.name())
        for name in names:
            scope.outer[name] = (cls, line)
        # «سراسری x = ۵» هم پذیرفته می‌شود
        if len(names) == 1 and self.peek() in ("=", "+=", "-=", "*=", "/=", "%=", "**=", "//="):
            self.pos -= 1
            return self.simple()
        return []

    def do_global(self):
        return self.declare_outer(ast.Global)

    def do_nonlocal(self):
        return self.declare_outer(ast.Nonlocal)

    def do_const(self):
        line = self.advance()[2]
        if self.peek() != "IDENT":
            raise self.expected("نام ثابت")
        name = inner_name(self.tokens[self.pos][1])
        made = self.simple()
        if not isinstance(made[0], ast.Assign):
            raise AHRError("ثابت باید همان‌جا مقدار بگیرد", line)
        self.scope.constants.add(name)
        return made

    def do_with(self):
        opener = self.advance()
        value = self.expression()
        target = self.store_name() if self.take("AS") else None
        body = self.body()
        self.expect_end(opener)
        return [node(ast.With, opener[2], items=[ast.withitem(context_expr=value, optional_vars=target)], body=body)]

    def store_name(self):
        line = self.line()
        return self.target(self.load(self.name(), line))

    def do_try(self):
        opener = self.verb()
        line = opener[2]
        body = self.body()
        clauses, final = [], []
        while self.peek() == "CATCH":
            at = self.advance()[2]
            kinds = []
            while self.peek() in ("IDENT", ","):
                if not self.take(","):
                    kinds.append(self.postfix())
            target = self.store_name() if self.take("AS") else None
            caught = self.body()
            if target:
                caught.insert(0, node(ast.Assign, at, targets=[target], value=self.load("@c", at)))
            test = self.constant(True, at)
            if kinds:
                options = self.tuple(kinds, at)
                test = self.helper("@caught", at, self.load("@c", at), options)
            clauses.append((at, test, caught))
        if self.take("FINALLY"):
            final = self.body()
        if not clauses and not final:
            if self.peek() == "END":
                raise AHRError(f"«{opener[1]}» دست‌کم یک «گرفتن» یا «سرانجام» می‌خواهد", line)
        self.expect_end(opener)
        handlers = []
        if clauses:
            chain = [node(ast.Raise, line, exc=None, cause=None)]
            for at, test, caught in reversed(clauses):
                chain = [node(ast.If, at, test=test, body=caught, orelse=chain)]
            keep = node(ast.Assign, line, targets=[self.store("@c", line)],
                        value=self.helper("@convert", line, self.load("@e", line)))
            handlers = [node(ast.ExceptHandler, line, type=self.load("@Exception", line), name="@e", body=[keep, *chain])]
        return [node(ast.Try, line, body=body, handlers=handlers, orelse=[], finalbody=final)]

    def do_import(self):
        self.verb()
        made = []
        while True:
            line = self.line()
            path = self.take("STRING")
            source = path[1] if path else self.name("نام کتابخانه")
            name = inner_name(os.path.splitext(os.path.basename(source))[0])
            if self.take("AS"):
                name = self.name()
            made.append(self.assign([self.load(name, line)], self.helper("@import", line, self.constant(source, line)), line))
            if not self.take(","):
                return made

    def do_from(self):
        line = self.advance()[2]
        path = self.take("STRING")
        source = path[1] if path else self.name("نام کتابخانه")
        self.expect("IMPORT")
        if self.tokens[self.pos][:2] == ("IDENT", "کن"):
            self.advance()
        module = self.helper("@import", line, self.constant(source, line))
        made = [node(ast.Assign, line, targets=[self.store("@o", line)], value=module)]
        while True:
            path = self.take("STRING")  # از پایتون وارد "os.path"
            name = path[1] if path else self.word_after_dot()
            target = self.name() if self.take("AS") else inner_name(name.rsplit(".", 1)[-1])
            value = self.helper("@get", line, self.load("@o", line), self.constant(name, line))
            made.append(self.assign([self.load(target, line)], value, line))
            if not self.take(","):
                return made

    # ----- انتساب -----
    def target(self, item):
        """عبارت خوانده‌شده را به چیزی که می‌شود در آن مقدار گذاشت تبدیل می‌کند."""
        place = getattr(item, "place", None)
        if place:
            return node(ast.Attribute, item.lineno, value=place[0], attr=place[1], ctx=ast.Store())
        if isinstance(item, ast.Name) and not item.id.startswith("@"):
            owner = self.scopes[0] if self.scope.outer.get(item.id, (None,))[0] is ast.Global else self.scope
            if item.id in owner.constants:
                raise AHRError(f"«{shown(item.id)}» ثابت است و نمی‌شود تغییرش داد", item.lineno)
            item.ctx = ast.Store()
        elif isinstance(item, ast.Subscript):
            item.ctx = ast.Store()
        elif isinstance(item, (ast.Tuple, ast.List)) and item.elts:
            item.elts = [self.target(x) for x in item.elts]
            item.ctx = ast.Store()
        elif isinstance(item, ast.Starred):
            item.value = self.target(item.value)
            item.ctx = ast.Store()
        else:
            raise AHRError("به این عبارت نمی‌شود مقدار داد", item.lineno)
        return item

    def assign(self, targets, value, line):
        for item in targets:
            if isinstance(item, ast.Name) and item.id in self.scope.types:
                spec = copy.deepcopy(self.scope.types[item.id])
                value = self.helper("@check", line, value, spec, self.constant(f"«{shown(item.id)}»", line))
        return node(ast.Assign, line, targets=[self.target(item) for item in targets], value=value)

    def simple(self):
        """انتساب یا یک عبارت تنها"""
        line = self.line()
        if self.peek() == "IDENT" and self.peek(1) == ":":
            name = self.name()
            self.advance()
            self.scope.types[name] = self.type_spec()
            self.expect("=")
            return [self.assign([self.load(name, line)], self.expressions(), line)]
        value = self.expressions()
        kind = self.peek()
        if kind == "=":
            targets = []
            while self.take("="):
                targets.append(value)
                value = self.expressions()
            return [self.assign(targets, value, line)]
        if kind.endswith("=") and kind[:-1] in ("+", "-", "*", "/", "%", "**", "//"):
            self.advance()
            return self.augmented(value, kind[:-1], self.expressions(), line)
        return [node(ast.Expr, line, value=value)]

    def augmented(self, item, op, value, line):
        """x += ۱ ؛ برای عضو و بخش، خود شیء فقط یک بار محاسبه می‌شود"""
        place = getattr(item, "place", None)
        made = []

        def keep(name, what):
            made.append(node(ast.Assign, line, targets=[self.store(name, line)], value=what))

        if place:
            keep("@o", place[0])
            def again(): return self.attribute(self.load("@o", line), place[1], line)
        elif isinstance(item, ast.Subscript) and not isinstance(item.slice, ast.Slice):
            keep("@o", item.value)
            keep("@i", item.slice)
            def again(): return node(ast.Subscript, line, value=self.load("@o", line), slice=self.load("@i", line), ctx=ast.Load())
        elif isinstance(item, ast.Name):
            def again(): return self.load(item.id, line)
        else:
            raise AHRError("به این عبارت نمی‌شود مقدار داد", line)
        made.append(self.assign([again()], self.binary(op, again(), value, line), line))
        return made

    # ----- تابع -----
    def decorated(self):
        decorators = []
        while self.take("@"):
            decorators.append(self.postfix())
            self.skip_lines()
        if self.peek() not in ("FUNCTION", "STATIC", "CLASS") and self.soft() != "ASYNC":
            raise self.expected("«تابع» یا «کلاس»")
        made = self.do_static() if self.peek() == "STATIC" else self.statement()
        made[0].decorator_list = decorators + made[0].decorator_list
        return made

    def do_static(self):
        _, word, line = self.advance()
        if self.scope.kind != "class":
            raise AHRError(f"«{word}» فقط داخل کلاس معتبر است", line)
        is_async = self.soft() == "ASYNC"
        if is_async:
            self.advance()
        made = self.do_function(static=True, is_async=is_async)
        made[0].decorator_list.append(self.load("@static", line))
        return made

    def do_async(self):
        """ناهمگام تابع ...، ناهمگام برای ...، ناهمگام با ..."""
        line = self.advance()[2]
        if self.peek() == "FUNCTION":
            return self.do_function(is_async=True)
        if self.peek() == "STATIC":
            raise AHRError("بنویسید: ایستا ناهمگام تابع", line)
        self.check_async(line)
        made = (self.do_for if self.peek() == "FOR" else self.do_with)()
        cls = ast.AsyncFor if isinstance(made[0], ast.For) else ast.AsyncWith
        return [node(cls, line, **dict(ast.iter_fields(made[0])))]

    def check_async(self, line):
        scope = self.function_scope()
        if (scope is None and self.scope.kind == "class") or (scope is not None and not scope.is_async):
            raise AHRError("«منتظر» فقط در برنامهٔ اصلی یا داخل «ناهمگام تابع» معتبر است", line)

    def do_function(self, static=False, is_async=False):
        opener = self.expect("FUNCTION")
        line = opener[2]
        name = self.name("نام تابع")
        method = self.scope.kind == "class" and not static
        scope = Scope("function")
        scope.is_async = is_async
        scope.defining = self.scope.defining
        scope.method = method or any(s.method for s in self.scopes)
        self.expect("(")
        params, checks = self.params(")", scope, method)
        if self.take("->"):
            scope.returns = self.type_spec()
        outer_loop, self.scopes = self.scopes, [*self.scopes, scope]
        if self.take("=>"):
            value = self.expression()
            body = [node(ast.Return, line, value=self.checked_return(value, scope, line))]
        else:
            body = self.hoist(self.body())
            self.expect_end(opener)
            if scope.returns is not None and not scope.yields:
                last = self.checked_return(self.constant(None, line), scope, line)
                last.implicit = True
                body.append(node(ast.Return, line, value=last))
        self.scopes = outer_loop
        body = checks + body
        if scope.propagates:
            value = node(ast.Attribute, line, value=self.load("@p", line), attr="value", ctx=ast.Load())
            handler = node(ast.ExceptHandler, line, type=self.load("@Propagate", line), name="@p",
                           body=[node(ast.Return, line, value=value)])
            body = [node(ast.Try, line, body=body, handlers=[handler], orelse=[], finalbody=[])]
        declared = [node(cls, at, names=[n]) for n, (cls, at) in scope.outer.items()]
        cls = ast.AsyncFunctionDef if is_async else ast.FunctionDef
        made = self.definition(cls, line, name=name, args=params, body=declared + body)
        made.specs, made.result = scope.params, scope.returns  # برای بررسی پیش از اجرا
        made.generator = scope.yields
        return [made]

    def definition(self, cls, line, **fields):
        if "type_params" in cls._fields:
            fields["type_params"] = []
        return node(cls, line, decorator_list=[], **fields)

    def params(self, closer, scope, method=False):
        """ورودی‌های تابع -> (ast.arguments, دستورهای بررسی نوع)"""
        args, defaults, only, only_defaults, checks = [], [], [], [], []
        extra = {"*": None, "**": None}
        seen = set()
        if method:
            args.append(node(ast.arg, self.line(), arg=SELF))
        while self.peek() != closer:
            if seen:
                self.expect("," if self.peek() == "," else closer)
                if self.peek() == closer:
                    break
            line = self.line()
            star = self.advance()[0] if self.peek() in extra else None
            word = self.tokens[self.pos][1]
            name = self.name("نام ورودی")
            if method and not seen and word in (SELF, "self"):  # نوشتن «خود» لازم نیست ولی مجاز است
                method = False
                if not self.take(","):
                    break
                continue
            if name in seen:
                raise AHRError(f"ورودی «{shown(name)}» تکراری است", line)
            seen.add(name)
            made = node(ast.arg, line, arg=name)
            if self.take(":"):
                spec = self.type_spec()
                label = self.constant(f"ورودی «{shown(name)}»", line)
                if star:
                    raise AHRError("برای ورودی ستاره‌دار نمی‌شود نوع نوشت", line)
                scope.types[name] = scope.params[name] = spec
                checks.append(node(ast.Expr, line, value=self.helper("@check", line, self.load(name, line), copy.deepcopy(spec), label)))
            if star:
                if extra[star] or extra["**"]:
                    raise AHRError(f"«{star}» اینجا معتبر نیست", line)
                extra[star] = made
                continue
            default = self.expression() if self.take("=") else None
            if extra["**"]:
                raise AHRError("بعد از «**» ورودی دیگری نمی‌آید", line)
            if extra["*"]:
                only.append(made)
                only_defaults.append(default)
                continue
            if default is None and defaults:
                raise AHRError(f"ورودی «{shown(name)}» باید پیش از ورودی‌های دارای مقدار پیش‌فرض بیاید", line)
            args.append(made)
            if default is not None:
                defaults.append(default)
        self.expect(closer)
        return ast.arguments(posonlyargs=[], args=args, vararg=extra["*"], kwonlyargs=only,
                             kw_defaults=only_defaults, kwarg=extra["**"], defaults=defaults), checks

    def anonymous(self):
        """تابع(x) => x * ۲"""
        line = self.expect("FUNCTION")[2]
        self.expect("(")
        scope = Scope("lambda")
        scope.method = any(s.method for s in self.scopes)
        params, checks = self.params(")", scope)
        if checks:
            raise AHRError("در تابع بی‌نام نمی‌شود نوع نوشت", line)
        self.expect("=>")
        self.scopes = [*self.scopes, scope]
        body = self.expression()
        self.scopes = self.scopes[:-1]
        return node(ast.Lambda, line, args=params, body=body)

    # ----- نوع‌ها -----
    def type_spec(self):
        line = self.line()
        options = [self.one_type()]
        while self.take("|"):
            options.append(self.one_type())
        return options[0] if len(options) == 1 else self.tuple([self.constant("|", line), *options], line)

    def one_type(self):
        kind, word, line = self.tokens[self.pos]
        if kind == "&":  # &فهرست یعنی قرض برای خواندن، &تغییر فهرست یعنی قرض برای تغییر
            mode = self.borrow_mode()
            made = self.one_type()
            made.borrow = mode
            return made
        if kind == "NONE":
            self.advance()
            return self.constant(None, line)
        if kind not in ("IDENT", "FUNCTION"):
            raise self.expected("نام نوع")
        self.advance()
        known = rt.flat(word)
        made = self.load("@type:" + known, line) if known in rt.TYPES else self.load(inner_name(word), line)
        while self.take("."):
            made = self.attribute(made, self.word_after_dot(), line)
        if self.take("["):
            args = [self.type_spec()]
            while self.take(","):
                args.append(self.type_spec())
            self.expect("]")
            if known not in ("فهرست", "list", "مجموعه", "set", "چندتایی", "tuple", "واژه_نامه", "dict"):
                raise AHRError(f"«{word}» نوع داخلی نمی‌گیرد", line)
            made = self.tuple([self.constant("[]", line), made, self.tuple(args, line)], line)
        if self.take("?"):
            made = self.tuple([self.constant("|", line), made, self.constant(None, line)], line)
        return made

    # ----- کلاس، ساختار، شمارش، ویژگی -----
    def class_like(self, base, member):
        opener = self.advance()
        line = opener[2]
        name = self.name("نام")
        parents, traits = [], []
        if self.peek() == "(" and base != "@Enum":
            self.advance()
            while self.peek() != ")":
                if parents:
                    self.expect(",")
                parents.append(self.postfix())
            self.advance()
        if self.take("HAS"):
            traits.append(self.postfix())
            while self.take(","):
                traits.append(self.postfix())
        self.take(":")
        scope = Scope("class")
        self.scopes = [*self.scopes, scope]
        items, body, seen = [], [], set()
        while True:
            self.skip_lines()
            if self.peek() in STOPS:
                break
            if self.peek() in ("FUNCTION", "STATIC", "@", "PASS") or self.soft() == "ASYNC":
                made = self.statement()
                if isinstance(made[0], FUNCTIONS):
                    if made[0].name in seen:
                        raise AHRError(f"تابع «{shown(made[0].name)}» دو بار تعریف شده است", made[0].lineno)
                    seen.add(made[0].name)
                body += made
            else:
                member(items, body)
            if self.peek() not in ("NEWLINE", ";", ",", *STOPS):
                raise self.expected("پایان خط")
            self.take(",")
        self.scopes = self.scopes[:-1]
        self.expect_end(opener)
        if items:
            key = {"@Struct": "@own", "@Enum": "@variants"}.get(base, "@required")
            body.insert(0, node(ast.Assign, line, targets=[self.store(key, line)], value=self.tuple(items, line)))
        elif base == "@Trait":
            body.insert(0, node(ast.Assign, line, targets=[self.store("@required", line)], value=self.tuple([], line)))
        bases = [self.load(base, line)]
        if parents or traits:
            found = self.helper("@bases", line, *bases, *parents, *traits)
            bases = [node(ast.Starred, line, value=found, ctx=ast.Load())]
        made = self.definition(ast.ClassDef, line, name=name, bases=bases, keywords=[],
                               body=body or [node(ast.Pass, line)])
        made.kind, made.parents = base, parents + traits  # برای بررسی پیش از اجرا
        made.fields = items if base == "@Struct" else []
        return [made]

    def do_class(self):
        def member(items, body):
            if self.peek() == "REQUIRE":
                return self.required(items)
            made = self.simple()
            if not isinstance(made[0], ast.Assign):
                raise AHRError("داخل کلاس فقط تابع و متغیر می‌آید", made[0].lineno)
            body.extend(made)
        return self.class_like("@Object", member)

    def do_struct(self):
        def member(items, body):
            line = self.line()
            name = self.name("نام یک بخش از ساختار")
            spec = self.type_spec() if self.take(":") else self.load("@type:هرچیز", line)
            default = self.constant(None, line)
            if self.take("="):
                none = ast.arguments(posonlyargs=[], args=[], vararg=None, kwonlyargs=[], kw_defaults=[], kwarg=None, defaults=[])
                default = node(ast.Lambda, line, args=none, body=self.expression())
            items.append(self.tuple([self.constant(name, line), spec, default], line))
        return self.class_like("@Struct", member)

    def do_enum(self):
        def member(items, body):
            line = self.line()
            name = self.name("نام یک حالت")
            fields = self.constant(None, line)
            if self.take("("):
                parts = []
                while self.peek() != ")":
                    if parts:
                        self.expect(",")
                    part = self.constant(self.name("نام مقدار"), line)
                    spec = self.type_spec() if self.take(":") else self.load("@type:هرچیز", line)
                    parts.append(self.tuple([part, spec], line))
                self.advance()
                fields = self.tuple(parts, line)
            items.append(self.tuple([self.constant(name, line), fields], line))
        return self.class_like("@Enum", member)

    def do_trait(self):
        return self.class_like("@Trait", lambda items, body: self.required(items))

    def required(self, items):
        """الزامی نام(...)؛ کلاس ارث‌برنده باید آن را داشته باشد"""
        line = self.expect("REQUIRE")[2]
        self.take("FUNCTION")
        items.append(self.constant(self.name("نام تابع"), line))
        self.expect("(")
        self.params(")", Scope("function"))
        if self.take("->"):
            self.type_spec()

    # ----- ماکرو: دستوری که پیش از اجرا به دستورهای دیگر تبدیل می‌شود -----
    def do_macro(self):
        """ماکرو نام(الف، *بقیه) ... پایان ؛ در بدنه ورودی‌ها با $ نوشته می‌شوند"""
        opener = self.advance()
        if len(self.scopes) > 1:
            raise AHRError("«ماکرو» باید بیرون از بلوک‌های دیگر نوشته شود", opener[2])
        name = self.name("نام ماکرو")
        self.expect("(")
        params, rest = [], None
        while self.peek() != ")":
            if params:
                self.expect(",")
            if rest:
                raise AHRError("بعد از ورودی ستاره‌دار ورودی دیگری نمی‌آید", opener[2])
            star = self.take("*")
            params.append(self.name("نام ورودی"))
            rest = params[-1] if star else None
        self.advance()
        # بدنه یک بار خوانده می‌شود تا غلط‌هایش همین‌جا معلوم شود و پایانش پیدا شود
        scope = Scope("function")
        scope.defining = scope.is_async = scope.method = True
        scope.loops = 1
        self.scopes = [*self.scopes, scope]
        single = self.take("=>") is not None
        if not single:
            self.take(":")
        start = self.pos
        if single:
            self.expression()
        else:
            self.block()
        body = self.tokens[start:self.pos]
        self.scopes = self.scopes[:-1]
        if not single:
            self.expect_end(opener)
        for i, token in enumerate(body[:-1]):
            if token[0] == "$" and body[i + 1][1] not in params:
                raise AHRError(f"ماکرو ورودی به نام «{body[i + 1][1]}» ندارد", token[2])
        self.scopes[0].macros[name] = (params, rest, body, single)
        return []

    def macro_is_statement(self):
        depth, i = 0, self.pos + 2
        while i < len(self.tokens):
            kind = self.tokens[i][0]
            depth += (kind in PAIRS) - (kind in PAIRS.values())
            i += 1
            if depth <= 0:
                break
        return self.tokens[min(i, len(self.tokens) - 1)][0] in ("NEWLINE", ";", *STOPS)

    def expand(self, statement=False):
        """نام!(...) را با بدنهٔ ماکرو جایگزین می‌کند."""
        name, line = self.name(), self.line()
        self.advance()
        defining = any(scope.defining for scope in self.scopes)
        if self.peek() != "(":
            raise self.expected("«(»")
        args, depth = [[]], 0
        while True:
            token = self.advance()
            depth += (token[0] in PAIRS) - (token[0] in PAIRS.values())
            if depth == 0:
                break
            if token[0] == "," and depth == 1:
                args.append([])
            elif len(args[-1]) or depth > 1 or token[0] != "(":
                args[-1].append(token)
        if not args[-1]:
            args.pop()
        if defining:  # ماکرو داخل ماکرو هنگام استفاده باز می‌شود، نه هنگام تعریف
            empty = self.constant(None, line)
            return [node(ast.Expr, line, value=empty)] if statement else empty
        main = self.scopes[0]
        if name not in main.macros:
            raise AHRError(f"ماکروی «{shown(name)}» پیش از اینجا تعریف نشده است", line)
        params, rest, body, single = main.macros[name]
        fixed = len(params) - bool(rest)
        if len(args) < fixed or (len(args) > fixed and not rest):
            raise AHRError(f"ماکروی «{shown(name)}» {fixed} ورودی می‌خواهد ولی {len(args)} ورودی گرفت", line)
        if not single and not statement:
            raise AHRError(f"ماکروی «{shown(name)}» چند دستور است و وسط عبارت نمی‌آید", line)

        def wrapped(tokens):
            return tokens if len(tokens) == 1 else [("(", "(", line), *tokens, (")", ")", line)]

        values = dict(zip(params, map(wrapped, args[:fixed])))
        if rest:
            values[rest] = [t for arg in args[fixed:] for t in (*wrapped(arg), (",", "،", line))][:-1]
        # متغیرهای خود ماکرو نام تازه می‌گیرند تا با متغیرهای برنامه قاطی نشوند
        main.counter = getattr(main, "counter", 0) + 1
        fresh = {n: f"{n}@{main.counter}" for n in self.macro_locals(body)}
        inner = self.child([*self.substitute(body, values, fresh, line), ("EOF", None, line)])
        if main.expanding > 50:
            raise AHRError(f"ماکروی «{shown(name)}» بی‌پایان خودش را باز می‌کند", line)
        main.expanding += 1
        try:
            made = inner.expression() if single else inner.block()
        finally:
            main.expanding -= 1
        if inner.peek() != "EOF":
            raise inner.expected("پایان ماکرو")
        return [node(ast.Expr, line, value=made)] if single and statement else made

    @staticmethod
    def macro_locals(body):
        found, i, start = set(), 0, True
        while i < len(body):
            if body[i][0] == "FOR" or start:
                j, names = i + (body[i][0] == "FOR"), []
                while j < len(body) and body[j][0] in ("IDENT", ",", "(", ")"):
                    if body[j][0] == "IDENT":
                        names.append(body[j][1])
                    j += 1
                if j < len(body) and body[j][0] == ("IN" if body[i][0] == "FOR" else "="):
                    found.update(names)
            start = body[i][0] in ("NEWLINE", ";")
            i += 1
        return found

    @staticmethod
    def substitute(body, values, fresh, line):
        made, i = [], 0
        while i < len(body):
            kind, value, _ = body[i]
            if kind == "$":
                made += values[body[i + 1][1]]
                i += 2
                continue
            if kind == "IDENT" and value in fresh and not (made and made[-1][0] == "."):
                value = fresh[value]
            elif kind == "FORMAT":
                value = MacroText(value)
                value.values, value.fresh = values, fresh
            made.append((kind, value, line))
            i += 1
        return made

    def child(self, tokens):
        return Parser(tokens, self.scopes)

    # ----- مالکیت: فقط متغیرهایی که با «مالک» ساخته شوند بررسی می‌شوند -----
    def do_own(self):
        line = self.advance()[2]
        made = self.simple()
        if not isinstance(made[0], ast.Assign) or not isinstance(made[0].targets[0], ast.Name):
            raise AHRError("«مالک» را این‌طور بنویسید: مالک نام = مقدار", line)
        made[0].owns = True
        return made

    def borrow_mode(self):
        self.expect("&")
        if self.peek() == "IDENT" and self.tokens[self.pos][1] in MUTABLE and self.peek(1) in ("IDENT", "FUNCTION"):
            self.advance()
            return "تغییر"
        return "خواندن"

    # ----- تطبیق الگو -----
    def do_match(self):
        opener = self.advance()
        line = opener[2]
        subject = node(ast.Assign, line, targets=[self.store("@m", line)], value=self.expression())
        self.take(":")
        self.skip_lines()
        cases, otherwise = [], []
        while self.peek() == "CASE":
            at = self.advance()[2]
            names = []
            pattern = self.pattern(names)
            found = node(ast.NamedExpr, at, target=self.store("@v", at),
                         value=self.helper("@match", at, self.load("@m", at), pattern))
            tests = [node(ast.Compare, at, left=found, ops=[ast.IsNot()], comparators=[self.constant(None, at)])]
            for i, name in enumerate(names):
                value = node(ast.Subscript, at, value=self.load("@v", at), slice=self.constant(i, at), ctx=ast.Load())
                keep = node(ast.NamedExpr, at, target=self.target(self.load(name, at)), value=value)
                tests.append(self.tuple([keep], at))  # چندتایی ناخالی همیشه درست است
            if self.take("IF"):
                tests.append(self.expression())
            self.take("=>")
            cases.append((at, node(ast.BoolOp, at, op=ast.And(), values=tests) if len(tests) > 1 else tests[0], self.body()))
        if not cases and self.peek() != "EOF":
            raise self.expected("«حالت»")
        if self.take("ELSE"):
            otherwise = self.body()
        self.expect_end(opener)
        for at, test, body in reversed(cases):
            otherwise = [node(ast.If, at, test=test, body=body, orelse=otherwise)]
        return [subject, *otherwise]

    def pattern(self, names):
        line = self.line()
        before = len(names)
        options = [self.one_pattern(names)]
        while self.take("|"):
            options.append(self.one_pattern(names))
        if len(options) == 1:
            return options[0]
        if len(names) > before:
            raise AHRError("در الگوی چندگزینه‌ای با «|» نمی‌شود نام گذاشت", line)
        return self.tuple([self.constant("|", line), self.tuple(options, line)], line)

    def one_pattern(self, names):
        kind, word, line = self.tokens[self.pos]

        def make(tag, *parts):
            return self.tuple([self.constant(tag, line), *parts], line)

        def capture(name):
            if name in names:
                raise AHRError(f"نام «{shown(name)}» در الگو تکراری است", line)
            names.append(name)

        if kind == "IDENT":
            self.advance()
            if word == "_":
                return make("_")
            if self.peek() not in (".", "("):
                capture(inner_name(word))
                return make("نام")
            known = rt.flat(word)
            maker = self.load("@type:" + known, line) if known in rt.TYPES else self.load(inner_name(word), line)
            while self.take("."):
                maker = self.attribute(maker, self.word_after_dot(), line)
            if not self.take("("):
                return make("=", maker)
            parts = []
            while self.peek() != ")":
                if parts:
                    self.expect(",")
                parts.append(self.pattern(names))
            self.advance()
            return make("()", maker, self.tuple(parts, line))
        if kind in ("[", "("):
            self.advance()
            sides, rest = [[], []], False
            while self.peek() != PAIRS[kind]:
                if sides[0] or rest:
                    self.expect(",")
                if self.take("*"):
                    if rest:
                        raise AHRError("در یک الگو فقط یک «*» می‌آید", line)
                    rest = True
                    capture(self.name())
                else:
                    sides[rest].append(self.pattern(names))
            self.advance()
            return make("[]", self.tuple(sides[0], line), self.constant(rest, line), self.tuple(sides[1], line))
        if kind in ("NUMBER", "STRING", "FORMAT", "TRUE", "FALSE", "NONE", "-"):
            low = self.unary()
            if self.peek() in ("..", "..="):
                inclusive = self.advance()[0] == "..="
                return make("..", low, self.unary(), self.constant(inclusive, line))
            return make("=", low)
        raise self.expected("یک الگو")

    # ----- عبارت‌ها -----
    def expressions(self):
        """یک عبارت، یا چند عبارت با کاما که چندتایی می‌سازند"""
        line = self.line()
        items = [self.star_or_expression()]
        if self.peek() != ",":
            if isinstance(items[0], ast.Starred):
                raise AHRError("«*» اینجا معتبر نیست", line)
            return items[0]
        while self.take(","):
            if self.at_line_end() or self.peek() == "=":
                break
            items.append(self.star_or_expression())
        return self.tuple(items, line)

    def star_or_expression(self):
        if self.peek() == "*":
            line = self.advance()[2]
            return node(ast.Starred, line, value=self.binary_level(0), ctx=ast.Load())
        return self.expression()

    def expression(self):
        """مقدار اگر شرط وگرنه مقدار دیگر"""
        value = self.either()
        if self.peek() == "IF":
            line = self.advance()[2]
            test = self.either()
            self.expect("ELSE")
            return node(ast.IfExp, line, test=test, body=value, orelse=self.expression())
        return value

    def logical(self, kind, op, lower):
        first = lower()
        if self.peek() != kind:
            return first
        values, line = [first], self.line()
        while self.take(kind):
            values.append(lower())
        return node(ast.BoolOp, line, op=op(), values=values)

    def either(self):
        return self.logical("OR", ast.Or, self.both)

    def both(self):
        return self.logical("AND", ast.And, self.negation)

    def negation(self):
        if self.peek() == "NOT":
            line = self.advance()[2]
            return node(ast.UnaryOp, line, op=ast.Not(), operand=self.negation())
        return self.comparison()

    def comparison(self):
        line = self.line()
        left = self.range()
        ops, others = [], []
        while True:
            if self.peek() in COMPARE:
                ops.append(COMPARE[self.advance()[0]]())
            elif self.take("IN"):
                ops.append(ast.In())
            elif self.peek() == "NOT" and self.peek(1) == "IN":
                self.pos += 2
                ops.append(ast.NotIn())
            else:
                break
            others.append(self.range())
        return node(ast.Compare, line, left=left, ops=ops, comparators=others) if ops else left

    def range(self):
        low = self.binary_level(0)
        if self.peek() in ("..", "..="):
            kind, _, line = self.advance()
            return self.helper("@range", line, low, self.binary_level(0), self.constant(kind == "..=", line))
        return low

    def binary(self, op, left, right, line):
        if op == "+":
            return self.helper("@add", line, left, right)
        cls = ast.Pow if op == "**" else next(level[op] for level in BINARY if op in level)
        return node(ast.BinOp, line, left=left, op=cls(), right=right)

    def binary_level(self, level):
        if level == len(BINARY):
            return self.unary()
        left = self.binary_level(level + 1)
        while self.peek() in BINARY[level]:
            op, _, line = self.advance()
            left = self.binary(op, left, self.binary_level(level + 1), line)
        return left

    def unary(self):
        if self.peek() == "&":
            line = self.line()
            mode = self.borrow_mode()
            value = self.postfix()
            if not isinstance(value, (ast.Name, ast.Subscript)) and not hasattr(value, "place"):
                raise AHRError("فقط متغیر یا بخشی از آن را می‌شود قرض داد", line)
            value.borrow = mode
            return value
        if self.peek() in UNARY:
            op, _, line = self.advance()
            return node(ast.UnaryOp, line, op=UNARY[op](), operand=self.unary())
        value = self.postfix()
        if self.peek() == "**":
            line = self.advance()[2]
            return self.binary("**", value, self.unary(), line)
        return value

    def word_after_dot(self):
        """بعد از نقطه کلمه‌های کلیدی هم نام معمولی‌اند، مثل فهرست.حذف"""
        kind, word, _ = self.tokens[self.pos]
        if kind != "IDENT" and kind not in WORDS:
            raise self.expected("یک نام")
        self.advance()
        return inner_name(word)

    def attribute(self, obj, name, line):
        made = self.helper("@get", line, obj, self.constant(name, line))
        made.place = (obj, name)  # تا target بتواند آن را به جای مقدار گرفتن تبدیل کند
        return made

    def postfix(self):
        value = self.primary()
        while True:
            kind, line = self.peek(), self.line()
            if kind == "(":
                value = self.call(value, line)
            elif kind == ".":
                self.advance()
                value = self.attribute(value, self.word_after_dot(), line)
            elif kind == "[":
                self.advance()
                value = node(ast.Subscript, line, value=value, slice=self.subscript(line), ctx=ast.Load())
                self.expect("]")
            elif kind == "?":
                self.advance()
                scope = self.function_scope()
                if scope is not None and scope.kind == "lambda":
                    raise AHRError("«؟» در تابع بی‌نام معتبر نیست", line)
                if scope is not None:
                    scope.propagates = True
                value = self.helper("@question", line, value, self.constant(scope is not None, line))
            else:
                return value

    def subscript(self, line):
        parts, slices = [None], False
        while self.peek() != "]":
            if self.take(":"):
                slices = True
                parts.append(None)
            else:
                parts[-1] = self.expressions()
                if self.peek() not in (":", "]"):
                    break
        if len(parts) > 3 or parts == [None]:
            raise self.expected("شمارهٔ عضو")
        if not slices:
            return parts[0]
        return node(ast.Slice, line, **dict(zip(("lower", "upper", "step"), parts + [None] * (3 - len(parts)))))

    def call(self, function, line):
        self.expect("(")
        args, keywords = [], []
        while self.peek() != ")":
            if args or keywords:
                self.expect("," if self.peek() == "," else ")")
                if self.peek() == ")":
                    break
            if self.take("**"):
                keywords.append(node(ast.keyword, line, arg=None, value=self.expression()))
            elif self.peek() == "IDENT" and self.peek(1) == "=":
                name = self.name()
                self.advance()
                if any(k.arg == name for k in keywords):
                    raise AHRError(f"ورودی «{shown(name)}» دو بار مقدار گرفته است", line)
                keywords.append(node(ast.keyword, line, arg=name, value=self.expression()))
            else:
                if keywords and self.peek() != "*":
                    raise AHRError("ورودی بی‌نام باید پیش از ورودی‌های نام‌دار بیاید", self.line())
                args.append(self.star_or_expression())
        self.advance()
        return node(ast.Call, line, func=function, args=args, keywords=keywords)

    def primary(self):
        kind, value, line = self.tokens[self.pos]
        if kind in ("NUMBER", "STRING"):
            self.advance()
            return self.constant(value, line)
        if kind in ("TRUE", "FALSE", "NONE"):
            self.advance()
            return self.constant({"TRUE": True, "FALSE": False, "NONE": None}[kind], line)
        if kind == "FORMAT":
            self.advance()
            return self.format_text(value, line)
        if kind == "$" and self.scope.defining and self.peek(1) in ("IDENT",):
            self.pos += 2
            return self.load(ZWNJ + "ماکرو", line)
        if kind == "IDENT" and self.peek(1) == "!" and self.peek(2) == "(":
            return self.expand()
        if kind == "IDENT" and self.soft() == "AWAIT":
            self.advance()
            self.check_async(line)
            return node(ast.Await, line, value=self.postfix())
        if kind == "IDENT":
            self.advance()
            if value == "self" and self.scope_is_method():
                value = SELF
            return self.load(inner_name(value), line)
        if kind == "FUNCTION":
            return self.anonymous()
        if kind == "SUPER":
            self.advance()
            if not self.scope_is_method():
                raise AHRError(f"«{value}» فقط داخل تابع‌های کلاس معتبر است", line)
            return self.helper("@super", line, self.load("__class__", line), self.load(SELF, line))
        if kind in ("ASK", "ASK_NUMBER"):
            self.advance()
            empty = self.at_line_end() or self.peek() in (")", "]", "}", ",")
            prompt = self.constant("", line) if empty else self.binary_level(ADDITIVE)
            return self.helper("@ask", line, prompt, self.constant(kind == "ASK_NUMBER", line))
        if kind == "(":
            self.advance()
            if self.take(")"):
                return self.tuple([], line)
            inside = self.expressions_until(")")
            self.expect(")")
            return inside
        if kind == "[":
            return self.list_literal()
        if kind == "{":
            return self.brace_literal()
        raise self.expected("یک مقدار")

    def scope_is_method(self):
        return any(scope.method for scope in self.scopes)

    def expressions_until(self, closer):
        line = self.line()
        items = [self.star_or_expression()]
        if self.peek() != ",":
            if isinstance(items[0], ast.Starred):
                raise AHRError("«*» اینجا معتبر نیست", line)
            return items[0]
        while self.take(","):
            if self.peek() == closer:
                break
            items.append(self.star_or_expression())
        return self.tuple(items, line)

    def generators(self):
        """برای x در فهرست اگر شرط"""
        found = []
        while self.take("FOR"):
            target = self.loop_target()
            items, tests = self.either(), []
            while self.take("IF"):
                tests.append(self.either())
            found.append(ast.comprehension(target=target, iter=items, ifs=tests, is_async=0))
        return found

    def list_literal(self):
        line = self.expect("[")[2]
        items = []
        while self.peek() != "]":
            if items:
                self.expect("," if self.peek() == "," else "]")
                if self.peek() == "]":
                    break
            items.append(self.star_or_expression())
            if len(items) == 1 and self.peek() == "FOR":
                made = node(ast.ListComp, line, elt=items[0], generators=self.generators())
                self.expect("]")
                return made
        self.advance()
        return node(ast.List, line, elts=items, ctx=ast.Load())

    def brace_literal(self):
        """واژه‌نامه {کلید: مقدار} یا مجموعه {۱، ۲}"""
        line = self.expect("{")[2]
        keys, values = [], []
        pairs = None
        while self.peek() != "}":
            if values:
                self.expect("," if self.peek() == "," else "}")
                if self.peek() == "}":
                    break
            if pairs is not False and self.take("**"):
                pairs = True
                keys.append(None)
                values.append(self.expression())
                continue
            item = self.star_or_expression()
            if pairs is None:
                pairs = self.peek() == ":"
            if pairs:
                self.expect(":")
                keys.append(item)
                item = self.expression()
            values.append(item)
            if len(values) == 1 and self.peek() == "FOR":
                loops = self.generators()
                self.expect("}")
                if pairs:
                    return node(ast.DictComp, line, key=keys[0], value=item, generators=loops)
                return node(ast.SetComp, line, elt=item, generators=loops)
        self.advance()
        if pairs is False:
            return node(ast.Set, line, elts=values)
        return node(ast.Dict, line, keys=keys, values=values)

    def format_text(self, text, line):
        """f"سلام {نام}" ؛ بعد از «:» قالب عدد می‌آید و {{ خود آکولاد است"""
        parts, plain, i = [], "", 0
        while i < len(text):
            letter = text[i]
            if letter == "\\" and i + 1 < len(text):
                plain += text[i:i + 2]
                i += 2
            elif letter in "{}" and text[i + 1:i + 2] == letter:
                plain += letter
                i += 2
            elif letter == "}":
                raise AHRError("«}» در متن قالب‌دار اضافی است", line)
            elif letter == "{":
                parts.append(self.constant(unescape(plain), line))
                plain = ""
                source, spec, i = self.format_field(text, i + 1, line)
                value = self.format_value(source, line, text)
                parts.append(self.helper("@format", line, value, self.constant(spec, line)))
            else:
                plain += letter
                i += 1
        parts.append(self.constant(unescape(plain), line))
        return self.helper("@join", line, *parts)

    def format_value(self, source, line, text):
        try:
            tokens = tokenize(source, line)
            if isinstance(text, MacroText):
                tokens = self.substitute(tokens, text.values, text.fresh, line)
            inner = self.child(tokens)
            if inner.peek() == "EOF":
                raise AHRError("داخل «{}» چیزی نوشته نشده است", line)
            value = inner.expression()
            if inner.peek() != "EOF":
                raise inner.expected("«}»")
            return value
        except AHRError as error:
            error.incomplete = False  # ادامهٔ برنامه این خطا را درست نمی‌کند
            raise

    @staticmethod
    def format_field(text, start, line):
        depth, quote, colon = 0, None, None
        for i in range(start, len(text)):
            letter = text[i]
            if quote:
                quote = None if letter == quote else quote
            elif letter in '"«':
                quote = {"«": "»"}.get(letter, letter)
            elif letter in "([{":
                depth += 1
            elif letter == "}" and depth == 0:
                end = i if colon is None else colon
                return text[start:end], text[end + 1:i], i + 1
            elif letter in ")]}":
                depth -= 1
            elif letter == ":" and depth == 0 and colon is None:
                colon = i
        raise AHRError("«{» در متن قالب‌دار بسته نشده است", line)


# ---------- ۳. اجرا ----------
SYNTAX_MESSAGES = [
    (r"no binding for nonlocal '(.+?)'", "«بیرونی {}»: چنین متغیری در تابع بیرونی نیست؛ شاید «سراسری» لازم باشد"),
    (r"name '(.+?)' is parameter and", "«{}» هم ورودی تابع است و هم بیرونی اعلام شده"),
    (r"name '(.+?)' is nonlocal and global", "«{}» هم «سراسری» و هم «بیرونی» اعلام شده است"),
]


TOP_AWAIT = ast.PyCF_ALLOW_TOP_LEVEL_AWAIT


def compile_code(code, path="", check=True):
    parser = None
    try:
        parser = Parser(tokenize(code))
        tree = parser.parse()
        if check:
            for problem in ahr_check.problems(tree):
                raise problem
        return compile(ast.fix_missing_locations(tree), FILE_TAG + path, "exec", flags=TOP_AWAIT)
    except (RecursionError, MemoryError):
        raise AHRError(TOO_NESTED, parser and parser.line(), path) from None
    except SyntaxError as error:
        for pattern, message in SYNTAX_MESSAGES:
            if found := re.search(pattern, error.msg):
                raise AHRError(message.format(shown(found[1])), error.lineno, path) from None
        raise AHRError(f"ساختار برنامه درست نیست ({error.msg})", error.lineno, path) from None
    except AHRError as error:
        error.file = error.file or path
        raise


class Program:
    """یک اجرا: فایل اصلی و همهٔ فایل‌هایی که وارد می‌کند"""

    def __init__(self, folder="."):
        self.folder = folder
        self.loaded = {}

    def namespace(self, folder):
        return {"__builtins__": rt.BUILTINS, "__name__": "ahr", "@import": lambda name: self.load(name, folder)}

    def load(self, name, folder):
        found = rt.library(name)
        if found:
            return found
        file = name if name.endswith(".ahr") else shown(name) + ".ahr"
        for place in (folder, os.getcwd()):
            path = os.path.abspath(os.path.join(place, file))
            if os.path.isfile(path):
                break
        else:
            raise rt.FileProblem(f"کتابخانه یا فایل «{shown(name)}» پیدا نشد")
        if path not in self.loaded:
            self.loaded[path] = None
            try:
                values = self.namespace(os.path.dirname(path))
                compiled = compile_code(read_source(path), os.path.basename(path))
                if compiled.co_flags & inspect.CO_COROUTINE:
                    raise rt.FileProblem(f"در فایل واردشدهٔ «{file}» «منتظر» باید داخل تابع باشد")
                exec(compiled, values)
            except BaseException:
                del self.loaded[path]
                raise
            self.loaded[path] = rt.Module(shown(name), values)
        if self.loaded[path] is None:
            raise rt.FileProblem(f"فایل «{file}» و این فایل همدیگر را وارد می‌کنند")
        return self.loaded[path]


def read_source(path):
    try:
        with open(path, encoding="utf-8-sig") as f:
            return f.read()
    except FileNotFoundError:
        raise AHRError(f"فایل «{path}» پیدا نشد") from None
    except OSError:
        raise AHRError(f"فایل «{path}» باز نشد") from None
    except UnicodeDecodeError:
        raise AHRError(f"فایل «{path}» باید با قالب UTF-8 ذخیره شود") from None


def execute(compiled, values):
    try:
        if compiled.co_flags & inspect.CO_COROUTINE:  # برنامهٔ اصلی «منتظر» دارد
            asyncio.run(eval(compiled, values))
        else:
            exec(compiled, values)
    except Exception as error:
        raise rt.report(error) from None


def prepare():
    if sys.version_info >= (3, 11):  # از این نسخه تابع‌های تودرتو پشتهٔ سیستم را پر نمی‌کنند
        sys.setrecursionlimit(6000)
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    rt.quiet_warnings()


def run(code, folder="."):
    prepare()
    program = Program(folder)
    execute(compile_code(code), program.namespace(folder))


def interactive():
    """محیط تعاملی: هر دستور همان لحظه اجرا می‌شود."""
    prepare()
    print("محیط تعاملی AHR — برای بستن «خروج()» را بنویسید")
    values = Program().namespace(".")
    scopes = [Scope("module")]
    pending = ""
    while True:
        try:
            pending += input("... " if pending else "AHR> ") + "\n"
        except EOFError:
            return
        except KeyboardInterrupt:
            pending = ""
            print()
            continue
        try:
            tree = Parser(tokenize(pending), scopes).parse()
            last = tree.body[-1] if tree.body else None
            if isinstance(last, ast.Expr) and getattr(getattr(last.value, "func", None), "id", "") != "@show":
                target = node(ast.Name, last.lineno, id="@last", ctx=ast.Store())
                tree.body[-1] = node(ast.Assign, last.lineno, targets=[target], value=last.value)
            values["@last"] = None
            execute(compile(ast.fix_missing_locations(tree), FILE_TAG, "exec", flags=TOP_AWAIT), values)
            if values["@last"] is not None:
                print(rt.to_text(values["@last"], nested=True))
        except AHRError as error:
            if error.incomplete and pending.strip():
                continue
            print(error)
        except SyntaxError as error:
            print(AHRError(f"ساختار برنامه درست نیست ({error.msg})", error.lineno))
        except KeyboardInterrupt:
            print("\n[AHR] متوقف شد")
        pending = ""


def check_file(path):
    """همهٔ خطاهای قابل تشخیص پیش از اجرا را نشان می‌دهد."""
    prepare()
    code = read_source(path)
    compile_code(code, check=False)
    found = ahr_check.problems(Parser(tokenize(code)).parse())
    for problem in found:
        print(problem)
    if not found:
        print("خطایی پیدا نشد")
    return 1 if found else 0


def build_file(path, output=None):
    import ahr_build  # فقط برای ساخت exe لازم است
    prepare()
    print("در حال ساخت…", flush=True)
    made, packages = ahr_build.build(path, output)
    print(f"ساخته شد: {made} ({made.stat().st_size / 1e6:.0f} مگابایت)")
    if packages:
        print(f"کتابخانه‌های همراه: {'، '.join(packages)}. اگر خودشان به کتابخانهٔ دیگری نیاز دارند، آن را هم در برنامه وارد کنید.")
    return 0


def bundle_file(output="ahr.exe"):
    import ahr_build
    print("در حال ساخت…", flush=True)
    made = ahr_build.bundle(output)
    print(f"ساخته شد: {made} ({made.stat().st_size / 1e6:.0f} مگابایت)")
    return 0


def main():
    # تا متن فارسی هنگام هدایت ورودی و خروجی در ویندوز خراب نشود
    for stream in (sys.stdin, sys.stdout, sys.stderr):
        stream.reconfigure(encoding="utf-8")

    if len(sys.argv) < 2:
        interactive()
        return 0

    path = sys.argv[1]
    if path in ("--تعاملی", "--repl"):
        interactive()
        return 0
    if path in ("--ویرایشگر", "--editor"):
        import editor
        editor.main(sys.argv[2:] or [os.getcwd()])
        return 0
    try:
        if path in ("--بسته", "--bundle"):
            return bundle_file(*sys.argv[2:3])
        if path in ("--بررسی", "--check", "--ساخت", "--build"):
            if len(sys.argv) < 3:
                raise AHRError(f"بعد از {path} نام فایل را بنویسید")
            return check_file(sys.argv[2]) if path in ("--بررسی", "--check") else build_file(*sys.argv[2:4])
        rt.LIBRARY["سامانه"]["ورودی_ها"] = sys.argv[2:]
        run(read_source(path), os.path.dirname(os.path.abspath(path)))
    except AHRError as error:
        message = str(error)
    except KeyboardInterrupt:
        message = "\n[AHR] برنامه متوقف شد"
    except Exception as error:
        message = f"[AHR] خطای داخلی زبان: {type(error).__name__}: {error}"
    else:
        return 0

    sys.stdout.flush()
    print(message, file=sys.stderr)
    return 1


if __name__ == "__main__":
    sys.exit(main())
