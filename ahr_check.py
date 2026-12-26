# ahr_check.py — بررسی برنامه پیش از اجرا
# ۱. نوع‌ها: فقط ناسازگاری‌های قطعی گزارش می‌شوند؛ هرجا نوع معلوم نباشد کار به زمان اجرا می‌ماند
# ۲. مالکیت: فقط متغیرهایی که با «مالک» ساخته شده‌اند و قرض‌های «&»
import ast

import ahr_runtime as rt
from ahr_runtime import AHRError, PY_TYPES, shown

FUNCTIONS = (ast.FunctionDef, ast.AsyncFunctionDef)
SCOPES = (*FUNCTIONS, ast.ClassDef)


def problems(tree):
    """همهٔ خطاهای پیدا‌شده به ترتیب خط"""
    found = Types(tree).errors + Ownership(tree).errors
    unique = {(e.line, e.message): e for e in found}
    return sorted(unique.values(), key=lambda e: e.line)


def helper_call(item, name=None):
    """اگر گره صدا زدن یک کمک‌کنندهٔ داخلی مثل @check باشد نام آن را می‌دهد."""
    if isinstance(item, ast.Call) and isinstance(item.func, ast.Name) and item.func.id.startswith("@"):
        return item.func.id if name is None else item.func.id == name
    return None if name is None else False


# ---------- نوع‌ها ----------
INT, FLOAT, TEXT, BOOL, NONE = "int", "float", "str", "bool", "NoneType"
NUMBERS = {INT, FLOAT, BOOL}
SEQUENCES = {TEXT, "list", "tuple"}
KNOWN = {INT, FLOAT, TEXT, BOOL, NONE, "list", "dict", "set", "tuple", "function"}
SPECS = {
    "عدد": {INT, FLOAT}, "صحیح": {INT}, "اعشاری": {FLOAT}, "متن": {TEXT}, "منطقی": {BOOL},
    "فهرست": {"list"}, f"واژه{rt.ZWNJ}نامه": {"dict"}, "مجموعه": {"set"}, "چندتایی": {"tuple"}, "تابع": {"function"},
}
RESULTS = {"طول": {INT}, "نوع": {TEXT}, "ارقام_فارسی": {TEXT}, "کد": {INT}, "حرف": {TEXT}, "مرتب": {"list"},
           "نگاشت": {"list"}, "پالایش": {"list"}, "همه": {BOOL}, "هرکدام": {BOOL}, "بنویس": {NONE}}


class Names:
    """نام‌های یک محدوده (برنامهٔ اصلی یا یک تابع) و مقدارهایی که گرفته‌اند"""

    def __init__(self, owner, body, parent):
        self.owner, self.parent = owner, parent
        self.values = {}  # نام -> فهرست عبارت‌ها؛ None یعنی نامعلوم
        self.definitions = {}
        self.globals, self.outer = set(), set()
        self.busy = set()
        if isinstance(owner, FUNCTIONS):
            args = owner.args
            for arg in (*args.args, *args.kwonlyargs, args.vararg, args.kwarg):
                if arg is not None:
                    self.unknown(arg.arg)
        for item in body:
            self.collect(item)

    def unknown(self, name):
        self.values.setdefault(name, []).append(None)

    def collect(self, item):
        if isinstance(item, SCOPES):
            self.definitions.setdefault(item.name, []).append(item)
            for extra in item.decorator_list:
                self.collect(extra)
            return
        if isinstance(item, ast.Global):
            self.globals.update(item.names)
        elif isinstance(item, ast.Nonlocal):
            self.outer.update(item.names)
        elif isinstance(item, ast.arg):
            self.unknown(item.arg)
        elif isinstance(item, ast.Assign) and len(item.targets) == 1 and isinstance(item.targets[0], ast.Name):
            self.values.setdefault(item.targets[0].id, []).append(item.value)
            self.collect(item.value)
            return
        elif isinstance(item, ast.Name) and not isinstance(item.ctx, ast.Load):
            self.unknown(item.id)
        for child in ast.iter_child_nodes(item):
            self.collect(child)


class Types:
    def __init__(self, tree):
        self.errors = []
        self.todo = []  # (گره، محدوده، آیا داخل «تلاش» است)
        self.module = Names(None, tree.body, None)
        self.scopes = []
        self.visit_body(tree.body, self.module)
        # نامی که تابعی با «سراسری» یا «بیرونی» عوضش می‌کند، نوع معلومی ندارد
        self.changed = {name for scope in self.scopes for name in scope.globals | scope.outer}
        for item, scope, guarded in self.todo:
            if not guarded:
                self.examine(item, scope)

    def visit_body(self, body, scope, guarded=False):
        for item in body:
            self.visit(item, scope, guarded)

    def visit(self, item, scope, guarded):
        """همهٔ گره‌ها را با محدودهٔ خودشان جمع می‌کند؛ داخل «تلاش» خطای نوع ممکن است عمدی باشد."""
        self.todo.append((item, scope, guarded))
        if isinstance(item, SCOPES):
            for extra in (*item.decorator_list, *(d for d in getattr(getattr(item, "args", None), "defaults", ()))):
                self.visit(extra, scope, guarded)
            if isinstance(item, ast.ClassDef):
                # نام‌های داخل کلاس از تابع‌هایش دیده نمی‌شوند
                inner = Names(item, item.body, scope)
                for part in item.body:
                    self.visit(part, scope if isinstance(part, SCOPES) else inner, guarded)
                return
            inner = Names(item, item.body, scope)
            self.scopes.append(inner)
            self.visit_body(item.body, inner, guarded)
            return
        if isinstance(item, ast.Try) and any(h.name == "@e" for h in item.handlers):
            self.visit_body(item.body, scope, True)
            for part in (*item.handlers, *item.finalbody):
                self.visit(part, scope, guarded)
            return
        for child in ast.iter_child_nodes(item):
            self.visit(child, scope, guarded)

    # ----- پیدا کردن نام‌ها -----
    def find(self, name, scope):
        """محدوده‌ای که این نام در آن ساخته شده، یا None"""
        if scope is not None and name in scope.globals:
            scope = self.module
        while scope is not None:
            if name in scope.outer:
                return None
            if name in scope.values or name in scope.definitions:
                return scope
            scope = scope.parent
        return None

    def definition(self, item, scope):
        """تابع یا کلاسی که این نام قطعاً به آن اشاره می‌کند"""
        if not isinstance(item, ast.Name) or item.id in self.changed:
            return None
        owner = self.find(item.id, scope)
        if owner is None or item.id in owner.values:
            return None
        found = owner.definitions[item.id]
        return found[0] if len(found) == 1 and not found[0].decorator_list else None

    def builtin(self, item, scope):
        if isinstance(item, ast.Name) and self.find(item.id, scope) is None and item.id not in self.changed:
            return rt.PUBLIC.get(item.id)
        return None

    # ----- نوع اعلام‌شده -> مجموعهٔ نوع‌ها، یا None اگر معلوم نباشد -----
    def spec(self, item, scope):
        if isinstance(item, ast.Constant) and item.value is None:
            return {NONE}
        if isinstance(item, ast.Name):
            if item.id.startswith("@type:"):
                return SPECS.get(rt.TYPES[item.id[6:]].name)
            found = self.definition(item, scope)
            if isinstance(found, ast.ClassDef):
                return {found}
            return {"نتیجه"} if self.builtin(item, scope) is rt.Result else None
        if isinstance(item, ast.Tuple):
            if item.elts[0].value == "[]":
                return self.spec(item.elts[1], scope)
            options = [self.spec(option, scope) for option in item.elts[1:]]
            return None if None in options else set().union(*options)
        return None

    def parents(self, cls, scope):
        """کلاس و همهٔ پدرهایش؛ None یعنی پدر ناشناخته دارد"""
        family = {cls}
        for parent in cls.parents:
            found = self.definition(parent, scope)
            if not isinstance(found, ast.ClassDef) or found is cls:
                return None
            more = self.parents(found, scope)
            if more is None:
                return None
            family |= more
        return family

    def fits(self, value, wanted, scope):
        """آیا ممکن است مقداری از نوع value با wanted جور باشد؟"""
        if value in wanted:
            return True
        if isinstance(value, ast.ClassDef):
            family = self.parents(value, scope)
            return family is None or bool(family & {w for w in wanted if isinstance(w, ast.ClassDef)})
        return False

    # ----- نوع یک عبارت -----
    def infer(self, item, scope):
        if isinstance(item, ast.Constant):
            return {type(item.value).__name__}
        if isinstance(item, (ast.List, ast.ListComp)):
            return {"list"}
        if isinstance(item, (ast.Dict, ast.DictComp)):
            return {"dict"}
        if isinstance(item, (ast.Set, ast.SetComp)):
            return {"set"}
        if isinstance(item, ast.Tuple):
            return {"tuple"}
        if isinstance(item, ast.Lambda):
            return {"function"}
        if isinstance(item, ast.IfExp):
            return self.union(self.infer(item.body, scope), self.infer(item.orelse, scope))
        if isinstance(item, ast.UnaryOp):
            if isinstance(item.op, ast.Not):
                return {BOOL}
            inner = self.infer(item.operand, scope)
            return {INT if t == BOOL else t for t in inner} if inner and inner <= NUMBERS else None
        if isinstance(item, ast.BinOp):
            return self.operation(self.symbol(item.op), item.left, item.right, scope)
        if isinstance(item, ast.Name):
            return self.infer_name(item, scope)
        if isinstance(item, ast.Call):
            return self.infer_call(item, scope)
        return None

    @staticmethod
    def union(a, b):
        return None if a is None or b is None else a | b

    @staticmethod
    def symbol(op):
        return {"Sub": "-", "Mult": "*", "Div": "/", "FloorDiv": "//", "Mod": "%", "Pow": "**"}.get(type(op).__name__)

    def operation(self, op, left, right, scope):
        a, b = self.infer(left, scope), self.infer(right, scope)
        if op == "+" and (a == {TEXT} or b == {TEXT}):
            return {TEXT}
        if not a or not b or not a <= NUMBERS or not b <= NUMBERS:
            return None
        if op == "/":
            return {FLOAT}
        if op in ("+", "-", "*", "//", "%"):
            if FLOAT not in a | b:
                return {INT}
            return {FLOAT} if a == {FLOAT} or b == {FLOAT} else {INT, FLOAT}
        return {INT, FLOAT} if op == "**" else None

    def infer_name(self, item, scope):
        found = self.definition(item, scope)
        if found is None and item.id not in self.changed:
            owner = self.find(item.id, scope)
            if owner is None or item.id in owner.definitions:
                return None
            if isinstance(owner.owner, FUNCTIONS) and item.id in owner.owner.specs:
                return self.spec(owner.owner.specs[item.id], owner.parent)
            key = item.id
            if key in owner.busy:
                return None
            owner.busy.add(key)
            try:
                found = set()
                for value in owner.values[key]:
                    kind = None if value is None else self.infer(value, owner)
                    if kind is None:
                        return None
                    found |= kind
                return found
            finally:
                owner.busy.discard(key)
        return {"function"} if isinstance(found, FUNCTIONS) else None

    def infer_call(self, item, scope):
        name = helper_call(item)
        if name == "@check":
            return self.spec(item.args[1], scope)
        if name in ("@join", "@format"):
            return {TEXT}
        if name == "@add":
            return self.operation("+", *item.args, scope)
        if name == "@range":
            return {"range"}
        if name:
            return None
        found = self.definition(item.func, scope)
        if isinstance(found, ast.FunctionDef):
            if found.result is None or found.generator:
                return None
            return self.spec(found.result, scope)
        if isinstance(found, ast.ClassDef):
            return {found} if found.kind in ("@Object", "@Struct") else None
        known = self.builtin(item.func, scope)
        if isinstance(known, rt.TypeFunction):
            return SPECS.get(known.name)
        if isinstance(known, rt.Variant):
            return {"نتیجه"}
        if known is not None:
            return RESULTS.get(getattr(known, "__name__", None))
        return None

    # ----- بررسی -----
    def error(self, line, message):
        self.errors.append(AHRError(message, line))

    @staticmethod
    def title(kinds):
        return " یا ".join(sorted(shown(k.name) if isinstance(k, ast.ClassDef) else PY_TYPES.get(k, k) for k in kinds))

    def compare(self, value, spec, label, line, scope):
        wanted = self.spec(spec, scope)
        if wanted is None:
            return
        found = self.infer(value, scope)
        if found and not any(self.fits(kind, wanted, scope) for kind in found):
            self.error(line, f"{label} باید {self.spec_title(spec)} باشد، نه {self.title(found)}")
            return
        # عضوهای فهرستی که همان‌جا نوشته شده: فهرست[عدد] = [۱، "a"]
        if isinstance(spec, ast.Tuple) and spec.elts[0].value == "[]" and isinstance(value, (ast.List, ast.Set)):
            for element in value.elts:
                self.compare(element, spec.elts[2].elts[0], f"عضو {label}", element.lineno, scope)

    def spec_title(self, item):
        if isinstance(item, ast.Constant):
            return "هیچ"
        if isinstance(item, ast.Tuple):
            if item.elts[0].value == "[]":
                return f"{self.spec_title(item.elts[1])}[{'، '.join(map(self.spec_title, item.elts[2].elts))}]"
            return " | ".join(map(self.spec_title, item.elts[1:]))
        return rt.TYPES[item.id[6:]].name if item.id.startswith("@type:") else shown(item.id)

    def examine(self, item, scope):
        if isinstance(item, ast.BinOp):
            self.check_operation(self.symbol(item.op), item.left, item.right, item.lineno, scope)
        elif isinstance(item, ast.Compare) and len(item.ops) == 1 and isinstance(item.ops[0], (ast.Lt, ast.LtE, ast.Gt, ast.GtE)):
            a, b = self.infer(item.left, scope), self.infer(item.comparators[0], scope)
            if a and b and a | b <= KNOWN and ((a == {TEXT} and b <= NUMBERS) or (b == {TEXT} and a <= NUMBERS)):
                op = {"Lt": "<", "LtE": "<=", "Gt": ">", "GtE": ">="}[type(item.ops[0]).__name__]
                self.error(item.lineno, f"عملگر «{op}» بین {self.title(a)} و {self.title(b)} معنی ندارد")
        elif isinstance(item, ast.Call):
            name = helper_call(item)
            if name == "@check" and isinstance(item.args[2], ast.Constant) and not hasattr(item, "implicit"):
                self.compare(item.args[0], item.args[1], item.args[2].value, item.lineno, scope)
            elif name == "@add":
                self.check_operation("+", *item.args, item.lineno, scope)
            elif not name:
                found = self.definition(item.func, scope)
                if isinstance(found, FUNCTIONS):
                    self.check_call(item, found, scope)
                elif isinstance(found, ast.ClassDef) and found.kind == "@Struct" and not found.parents:
                    self.check_struct(item, found, scope)

    def check_operation(self, op, left, right, line, scope):
        a, b = self.infer(left, scope), self.infer(right, scope)
        if op is None or not a or not b or not a | b <= KNOWN:
            return
        if any(self.possible(op, x, y) for x in a for y in b):
            return
        self.error(line, f"عملگر «{op}» بین {self.title(a)} و {self.title(b)} معنی ندارد")

    @staticmethod
    def possible(op, a, b):
        if a in NUMBERS and b in NUMBERS:
            return True
        if op == "+":
            return TEXT in (a, b) or (a == b and a in SEQUENCES)
        if op == "*":
            return (a in SEQUENCES and b in (INT, BOOL)) or (b in SEQUENCES and a in (INT, BOOL))
        if op == "%":
            return a == TEXT
        return op == "-" and a == b == "set"

    def check_call(self, call, function, scope):
        if any(isinstance(a, ast.Starred) for a in call.args) or any(k.arg is None for k in call.keywords):
            return
        args, title = function.args, shown(function.name)
        names = [a.arg for a in args.args]
        if len(call.args) > len(names) and not args.vararg:
            low = len(names) - len(args.defaults)
            wanted = f"{low} تا {len(names)}" if args.defaults else str(len(names))
            self.error(call.lineno, f"تابع «{title}» {wanted} ورودی می‌خواهد ولی {len(call.args)} ورودی گرفت")
            return
        given = dict(zip(names, call.args))
        for keyword in call.keywords:
            if keyword.arg in given:
                self.error(call.lineno, f"ورودی «{shown(keyword.arg)}» در «{title}» دو بار مقدار گرفته است")
                return
            if keyword.arg not in names and keyword.arg not in [a.arg for a in args.kwonlyargs] and not args.kwarg:
                self.error(call.lineno, f"«{title}» ورودی به نام «{shown(keyword.arg)}» ندارد")
                return
            given[keyword.arg] = keyword.value
        needed = names[:len(names) - len(args.defaults)]
        needed += [a.arg for a, d in zip(args.kwonlyargs, args.kw_defaults) if d is None]
        missing = [n for n in needed if n not in given]
        if missing:
            text = "، ".join(f"«{shown(n)}»" for n in missing)
            self.error(call.lineno, f"ورودی {text} برای «{title}» داده نشده است")
            return
        for name, value in given.items():
            if name in function.specs:
                self.compare(value, function.specs[name], f"ورودی «{shown(name)}»", value.lineno, scope)

    def check_struct(self, call, struct, scope):
        if any(isinstance(d, FUNCTIONS) and d.name == "سازنده" for d in struct.body):
            return
        if any(isinstance(a, ast.Starred) for a in call.args) or any(k.arg is None for k in call.keywords):
            return
        fields = {f.elts[0].value: f.elts[1] for f in struct.fields}
        given = [*zip(fields, call.args), *((k.arg, k.value) for k in call.keywords)]
        for name, value in given:
            if name in fields:
                self.compare(value, fields[name], f"«{shown(name)}» در «{shown(struct.name)}»", value.lineno, scope)


# ---------- مالکیت ----------
MUTATORS = {"افزودن", "گسترش", "درج", "حذف", "بردار", "مرتب", "وارونه", "پاک", "به_روز",
            "append", "extend", "insert", "remove", "pop", "sort", "reverse", "clear", "update", "add", "discard",
            "popitem", "setdefault"}


class State:
    """وضعیت متغیرها در یک نقطه از برنامه"""

    def __init__(self):
        self.owned = {}  # نام -> None اگر در دسترس است، یا خطی که منتقل شده
        self.loans = {}  # قرض‌گیرنده -> (صاحب، حالت)
        self.broken = {}  # قرض‌گیرنده -> پیام؛ اگر دوباره استفاده شود خطاست
        self.readonly = set()
        self.dead = False  # بعد از برگردان، بشکن و ...

    def copy(self):
        made = State()
        made.owned, made.loans = dict(self.owned), dict(self.loans)
        made.broken, made.readonly = dict(self.broken), set(self.readonly)
        made.dead = self.dead
        return made

    def merge(self, other):
        if other.dead:
            return self
        if self.dead:
            return other
        for name, line in other.owned.items():
            self.owned[name] = self.owned.get(name) or line
        self.loans.update(other.loans)
        self.broken.update(other.broken)
        self.readonly |= other.readonly
        return self


class Ownership:
    def __init__(self, tree):
        self.errors = []
        self.functions = {}
        for item in tree.body:
            if isinstance(item, FUNCTIONS):
                self.functions[item.name] = item
        self.state = State()
        self.body(tree.body)

    def error(self, line, message):
        self.errors.append(AHRError(message, line))

    # ----- دستورها -----
    def body(self, statements):
        for item in statements:
            self.statement(item)

    def branch(self, start, *steps):
        """چند دستور را از وضعیت start اجرا و وضعیت پایانی را برمی‌گرداند."""
        self.state = start.copy()
        for step in steps:
            step()
        return self.state

    def statement(self, item):
        if isinstance(item, FUNCTIONS):
            self.function(item)
        elif isinstance(item, ast.ClassDef):
            for part in item.body:
                if isinstance(part, FUNCTIONS):
                    self.function(part)
        elif isinstance(item, ast.Assign):
            self.assign(item)
        elif isinstance(item, ast.If):
            self.read(item.test)
            start = self.state
            first = self.branch(start, lambda: self.body(item.body))
            second = self.branch(start, lambda: self.body(item.orelse))
            self.state = first.merge(second)
        elif isinstance(item, (ast.While, ast.For, ast.AsyncFor)):
            self.loop(item)
        elif isinstance(item, ast.Try):
            start = self.state.copy()
            end = self.branch(start, lambda: self.body(item.body))
            middle = start.copy()
            reached = end.copy()
            reached.dead = False
            middle.merge(reached)  # خطا ممکن است هر جای بدنه رخ داده باشد
            for handler in item.handlers:
                end = end.merge(self.branch(middle, lambda: self.body(handler.body)))
            self.state = end
            self.body(item.finalbody)
        elif isinstance(item, (ast.With, ast.AsyncWith)):
            for part in item.items:
                self.read(part.context_expr)
            self.body(item.body)
        elif isinstance(item, ast.Return):
            self.leave(item.value)
            self.state.dead = True
        elif isinstance(item, ast.Raise):
            if item.exc is not None:
                self.take(item.exc)
            self.state.dead = True
        elif isinstance(item, (ast.Break, ast.Continue)):
            self.state.dead = True
        elif isinstance(item, ast.Delete):
            for target in item.targets:
                self.store(target)
        elif isinstance(item, ast.Expr):
            self.read(item.value)

    def loop(self, item):
        if isinstance(item, ast.While):
            self.read(item.test)
        else:
            self.read(item.iter)
        before = self.state.copy()
        for _ in range(2):  # دور دوم چیزهایی را نشان می‌دهد که دور اول منتقل کرده
            inside = self.branch(self.state, lambda: self.body(item.body))
            if inside.dead:  # بدنه همیشه با بشکن یا برگردان تمام می‌شود
                break
            self.state = inside
            if isinstance(item, ast.While):
                self.read(item.test)
        self.state.dead = False
        self.state = before.merge(self.state)

    def function(self, item):
        outside, self.state = self.state, State()
        for name, spec in item.specs.items():
            mode = getattr(spec, "borrow", None)
            if mode == "خواندن":
                self.state.readonly.add(name)
        self.body(item.body)
        self.state = outside

    def assign(self, item):
        value, target = item.value, item.targets[0]
        inner = value.args[0] if helper_call(value, "@check") else value
        temporary = isinstance(target, ast.Name) and target.id.startswith("@")
        source = inner.id if isinstance(inner, ast.Name) else None
        mode = getattr(inner, "borrow", None)
        owns = getattr(item, "owns", False)
        if temporary:
            self.read(value)
            if source:  # x[۰] += ۱ از راه متغیر کمکی، خود x را تغییر می‌دهد
                self.temporary = source
            return
        moved = source in self.state.owned and not mode
        self.take(inner)
        for place in item.targets:
            self.store(place)
        if isinstance(target, ast.Name):
            name = target.id
            for table in (self.state.loans, self.state.broken):
                table.pop(name, None)
            self.state.readonly.discard(name)
            if mode and owns:
                self.error(item.lineno, f"«{shown(name)}» نمی‌تواند مالک چیزی باشد که قرض گرفته است")
            elif mode:
                self.state.owned.pop(name, None)
                owner = self.base(inner)
                if owner is not None:
                    self.state.loans[name] = (owner, mode)
                if mode == "خواندن":
                    self.state.readonly.add(name)
            elif owns or moved:
                self.state.owned[name] = None

    temporary = None

    # ----- عبارت‌ها -----
    def base(self, item):
        """متغیری که x.a[۰].b از آن شروع می‌شود"""
        while True:
            if isinstance(item, ast.Name):
                return self.temporary if item.id == "@o" else item.id
            if isinstance(item, (ast.Attribute, ast.Subscript)):
                item = item.value
            elif helper_call(item, "@get"):
                item = item.args[0]
            else:
                return None

    def use(self, name, line, changes=False, mode=None):
        """هر بار که نام یک متغیر در برنامه می‌آید"""
        state = self.state
        if state.owned.get(name):
            self.error(line, f"مقدار «{shown(name)}» در خط {state.owned[name]} منتقل شده و دیگر در دسترس نیست؛ "
                             f"آنجا «&{shown(name)}» یا «{shown(name)}.کپی()» بنویسید")
            state.owned[name] = None  # یک بار گفتن کافی است
        if name in state.broken:
            self.error(line, state.broken.pop(name))
        exclusive = changes or mode == "تغییر"
        if exclusive and name in state.readonly:
            self.error(line, f"«{shown(name)}» فقط برای خواندن قرض گرفته شده است؛ برای تغییر «&تغییر» لازم است")
        for borrower, (owner, kind) in state.loans.items():
            if owner == name and borrower != name and (exclusive or kind == "تغییر"):
                what = "تغییر کرد" if exclusive else "استفاده شد"
                state.broken[borrower] = (
                    f"«{shown(borrower)}» دیگر معتبر نیست، چون «{shown(name)}» در خط {line} {what} در حالی که قرض داده شده بود")

    def store(self, target):
        if isinstance(target, ast.Name):
            name = target.id
            for borrower, (owner, _) in self.state.loans.items():
                if owner == name:
                    self.state.broken[borrower] = (
                        f"«{shown(borrower)}» دیگر معتبر نیست، چون «{shown(name)}» در خط {target.lineno} مقدار تازه گرفت")
            if name in self.state.owned:
                self.state.owned[name] = None
        elif isinstance(target, (ast.Tuple, ast.List)):
            for item in target.elts:
                self.store(item)
        elif isinstance(target, ast.Starred):
            self.store(target.value)
        else:
            name = self.base(target)
            if name is not None:
                self.use(name, target.lineno, changes=True)
            if isinstance(target, ast.Subscript):
                self.read(target.slice)

    def take(self, item):
        """عبارتی که مقدارش جای دیگری می‌رود؛ متغیر مالک با این کار منتقل می‌شود."""
        if isinstance(item, ast.Name) and not hasattr(item, "borrow"):
            self.use(item.id, item.lineno, changes=item.id in self.state.owned)
            if item.id in self.state.owned:
                self.state.owned[item.id] = item.lineno
        elif isinstance(item, (ast.Tuple, ast.List, ast.Set)):
            for element in item.elts:
                self.take(element)
        elif isinstance(item, ast.Dict):
            for element in (*item.keys, *item.values):
                if element is not None:
                    self.take(element)
        elif isinstance(item, ast.IfExp):
            self.read(item.test)
            start = self.state
            first = self.branch(start, lambda: self.take(item.body))
            self.state = first.merge(self.branch(start, lambda: self.take(item.orelse)))
        else:
            self.read(item)

    def leave(self, value):
        """مقدار برگشتی تابع"""
        if value is None:
            return
        inner = value.args[0] if helper_call(value, "@check") else value
        if isinstance(inner, ast.Name):
            loan = self.state.loans.get(inner.id)
            owner = inner.id if hasattr(inner, "borrow") else loan and loan[0]
            if owner in self.state.owned:
                self.error(inner.lineno, f"قرضِ «{shown(owner)}» را نمی‌شود برگرداند، چون صاحبش با تمام شدن تابع از بین می‌رود")
                return
        self.take(inner)

    def read(self, item):
        if item is None:
            return
        if isinstance(item, ast.Name):
            if isinstance(item.ctx, ast.Load) and not item.id.startswith("@"):
                self.use(item.id, item.lineno, mode=getattr(item, "borrow", None))
        elif isinstance(item, ast.Call):
            self.call(item)
        elif isinstance(item, ast.Lambda):
            self.read(item.body)
        elif isinstance(item, ast.IfExp):
            self.read(item.test)
            start = self.state
            first = self.branch(start, lambda: self.read(item.body))
            self.state = first.merge(self.branch(start, lambda: self.read(item.orelse)))
        elif isinstance(item, ast.Yield):
            self.take(item.value)
        elif isinstance(item, (ast.List, ast.Tuple, ast.Set, ast.Dict)):
            self.take(item)
        else:
            for child in ast.iter_child_nodes(item):
                self.read(child)

    def call(self, item):
        name = helper_call(item)
        if name == "@get":
            mode = getattr(item, "borrow", None)
            base = self.base(item)
            if mode and base is not None:
                self.use(base, item.lineno, mode=mode)
            else:
                self.read(item.args[0])
            return
        if name:
            for arg in item.args:
                self.take(arg) if name == "@throw" else self.read(arg)
            return
        method = item.func if helper_call(item.func, "@get") else None
        if method is not None:
            base = self.base(method.args[0])
            if base is not None and rt.flat(method.args[1].value) in MUTATORS:
                self.use(base, item.lineno, changes=True)
            else:
                self.read(method.args[0])
        else:
            self.read(item.func)
        args = [*item.args, *(k.value for k in item.keywords)]
        self.conflicts(item, args)
        public = isinstance(item.func, ast.Name) and item.func.id in rt.PUBLIC and item.func.id not in self.functions
        for arg in args:
            self.read(arg) if public else self.take(arg)

    def conflicts(self, call, args):
        """در یک صدا زدن، چیزی که برای تغییر قرض داده شده نباید جای دیگری هم بیاید."""
        changed = {self.base(a) for a in args if getattr(a, "borrow", None) == "تغییر"} - {None}
        for name in changed:
            count = sum(isinstance(x, ast.Name) and x.id == name for a in args for x in ast.walk(a))
            if count > 1:
                self.error(call.lineno, f"«{shown(name)}» هم‌زمان برای تغییر قرض داده شده و جای دیگری هم استفاده شده است")
        function = self.functions.get(call.func.id) if isinstance(call.func, ast.Name) else None
        if function is None:
            return
        names = [a.arg for a in function.args.args]
        for name, arg in [*zip(names, call.args), *((k.arg, k.value) for k in call.keywords)]:
            wanted = getattr(function.specs.get(name), "borrow", None)
            if wanted == "تغییر" and getattr(arg, "borrow", None) == "خواندن":
                self.error(call.lineno, f"ورودی «{shown(name)}» قرضِ «&تغییر» می‌خواهد، نه قرض خواندن")
