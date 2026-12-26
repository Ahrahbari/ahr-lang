# ahr_runtime.py — چیزهایی که برنامهٔ AHR هنگام اجرا لازم دارد:
# نوع‌ها، خطاها، دستورهای آماده، روش‌های متن و فهرست، و کتابخانهٔ استاندارد
import asyncio
import builtins
import copy
import datetime
import functools
import importlib
import inspect
import json
import math
import numbers
import os
import queue
import random
import re
import sys
import threading
import time
import types
import warnings

FILE_TAG = "<ahr>"  # کد کامپایل‌شدهٔ AHR با این پیشوند در traceback شناخته می‌شود
ZWNJ = "\u200c"
TOO_BIG = "عدد بیش از حد بزرگ است"
TOO_NESTED = "برنامه بیش از حد تودرتو است (شاید تابعی بی‌پایان خودش را صدا می‌زند)"


class AHRError(Exception):
    """خطایی که به کاربر نشان داده می‌شود: پیام، شمارهٔ خط و نام فایل."""

    def __init__(self, message, line=None, file=None, incomplete=False):
        super().__init__(message)
        self.message, self.line, self.file = message, line, file
        self.incomplete = incomplete  # یعنی برنامه ناتمام است، نه غلط

    def __str__(self):
        where = f"فایل «{self.file}»، " if self.file else ""
        if self.line:
            where += f"خط {self.line}: "
        return f"[AHR] {where}{self.message}"


def shown(name):
    """نام داخلی را به شکلی که کاربر نوشته برمی‌گرداند."""
    return name.rsplit(".", 1)[-1].lstrip(ZWNJ).split("@")[0]  # بعد از @ شمارهٔ متغیر داخلی ماکروست


def flat(name):
    return name.replace(ZWNJ, "_")


def is_number(value):
    if isinstance(value, (int, float)):
        return not isinstance(value, bool)
    return isinstance(value, numbers.Real)  # عددهای کتابخانه‌های پایتون مثل numpy


# ---------- شیء، ساختار، شمارش ----------
class Object:
    """پایهٔ همهٔ کلاس‌های AHR."""

    def __init__(self, *args, **kwargs):
        cls = type(self)
        if cls.__dict__.get("@required"):
            raise TypeProblem(f"«{shown(cls.__name__)}» انتزاعی است و مستقیم ساخته نمی‌شود؛ از آن ارث ببرید")
        self.سازنده(*args, **kwargs)

    def __init_subclass__(cls, **kwargs):
        super().__init_subclass__(**kwargs)
        if "@required" in cls.__dict__:  # خود ویژگی لازم نیست کامل باشد
            return
        for base in cls.__mro__:
            for name in base.__dict__.get("@required", ()):
                if not callable(getattr(cls, name, None)):
                    raise TypeProblem(
                        f"«{shown(cls.__name__)}» باید تابع «{shown(name)}» از ویژگی «{shown(base.__name__)}» را داشته باشد"
                    )

    def سازنده(self, *args, **kwargs):
        if isinstance(self, Bridge):  # پایه از پایتون یا نوع آماده است
            super(Bridge, self).__init__(*args, **kwargs)
        elif args or kwargs:
            raise TypeProblem(f"«{shown(type(self).__name__)}» ورودی نمی‌گیرد، چون تابع «سازنده» ندارد")

    def __iter__(self):
        method = getattr(self, "پیمایش", None)
        if method is None:
            raise TypeProblem(f"«{shown(type(self).__name__)}» قابل پیمایش نیست")
        return iter(method())

    def __le__(self, other):
        less = getattr(self, "کوچکتر", None)
        return NotImplemented if less is None else bool(less(other)) or self == other

    def __enter__(self):
        method = getattr(self, "ورود", None)
        return self if method is None else method()

    def __exit__(self, *_):
        method = getattr(self, "خروج", None)
        if method is not None:
            method()
        return False

    def __aiter__(self):
        method = getattr(self, "پیمایش", None)
        if method is None:
            raise TypeProblem(f"«{shown(type(self).__name__)}» قابل پیمایش نیست")
        return method().__aiter__()

    async def __aenter__(self):
        value = self.__enter__()
        return await value if inspect.isawaitable(value) else value

    async def __aexit__(self, *_):
        method = getattr(self, "خروج", None)
        value = method and method()
        if inspect.isawaitable(value):
            await value
        return False


def _operator(dunder, name):
    def method(self, *args):
        found = getattr(self, name, None)
        if found is None:
            if dunder in ("__getitem__", "__setitem__", "__contains__", "__neg__"):
                raise TypeProblem(f"«{shown(type(self).__name__)}» تابع «{name}» را ندارد")
            return NotImplemented
        return found(*args)

    setattr(Object, dunder, method)


# کلاس کاربر با تعریف این نام‌ها، عملگرها را برای خودش معنی می‌کند
OPERATORS = {
    "__add__": "جمع", "__sub__": "تفریق", "__mul__": "ضرب", "__truediv__": "تقسیم",
    "__neg__": "منفی", "__eq__": "برابر", "__lt__": "کوچکتر", "__contains__": "شامل",
    "__getitem__": "عضو", "__setitem__": "تغییر_عضو",
}
for _dunder, _name in OPERATORS.items():
    _operator(_dunder, _name)
Object.__hash__ = object.__hash__


class Trait(Object):
    pass


class Bridge:
    """جلوی پایه‌های غیر AHR می‌نشیند تا «سازنده» برای آن‌ها هم کار کند."""

    def __init__(self, *args, **kwargs):
        Object.__init__(self, *args, **kwargs)


def class_bases(default, *parents):
    """پایه‌های یک کلاس را مرتب می‌کند؛ پایه می‌تواند کلاس AHR، نوع آماده یا کلاس پایتون باشد."""
    found = [PY_BASES.get(p.name) if isinstance(p, TypeFunction) else p for p in parents]
    for parent, base in zip(parents, found):
        if not isinstance(base, type) or base is Enum or (issubclass(base, Enum)):
            raise TypeProblem(f"از {to_text(parent, True)} نمی‌شود ارث برد")
        if default is not Struct and issubclass(base, Struct):
            raise TypeProblem(f"فقط ساختار می‌تواند از ساختار «{shown(base.__name__)}» ارث ببرد")
    if any(not issubclass(base, Object) for base in found) and not any(issubclass(b, Bridge) for b in found):
        found.insert(0, Bridge)
    if not any(issubclass(base, default) for base in found):
        # ویژگی‌ها خودشان Object هستند؛ پایهٔ پیش‌فرض باید پیش از آن‌ها بیاید مگر خودش پدرشان باشد
        found.insert(0 if default is Struct else len(found), default)
    return found


class Struct(Object):
    def __init_subclass__(cls, **kwargs):
        fields = {}
        for base in reversed(cls.__mro__):  # بخش‌های پدر اول می‌آیند
            for field in base.__dict__.get("@own", ()):
                fields[field[0]] = field
        setattr(cls, "@fields", fields)
        super().__init_subclass__(**kwargs)

    def سازنده(self, *args, **kwargs):
        title = shown(type(self).__name__)
        fields = getattr(type(self), "@fields")
        if len(args) > len(fields):
            raise TypeProblem(f"«{title}» {len(fields)} مقدار می‌خواهد ولی {len(args)} مقدار گرفت")
        given = dict(zip(fields, args))
        for name, value in kwargs.items():
            if name in given:
                raise TypeProblem(f"«{shown(name)}» دو بار مقدار گرفته است")
            given[name] = value
        for name, (_, _, default) in fields.items():
            if name not in given:
                if default is None:
                    raise TypeProblem(f"مقدار «{shown(name)}» برای «{title}» داده نشده است")
                given[name] = default()
        for name, value in given.items():
            setattr(self, name, value)

    def __setattr__(self, name, value):
        fields = getattr(type(self), "@fields")
        title = shown(type(self).__name__)
        if name not in fields:
            raise NameProblem(f"«{title}» بخشی به نام «{shown(name)}» ندارد")
        object.__setattr__(self, name, check(value, fields[name][1], f"«{shown(name)}» در «{title}»"))

    def __eq__(self, other):
        if "برابر" in dir(type(self)):
            return self.برابر(other)
        return type(self) is type(other) and self.__dict__ == other.__dict__

    def __hash__(self):
        return hash((type(self), *self.__dict__.values()))


class Enum(Object):
    def __init__(self, *args, **kwargs):
        raise TypeProblem(f"یکی از حالت‌های «{shown(type(self).__name__)}» را با نقطه انتخاب کنید")

    def __init_subclass__(cls, **kwargs):
        super().__init_subclass__(**kwargs)
        for name, fields in cls.__dict__.get("@variants", ()):
            setattr(cls, name, make_variant(cls, name, (), ()) if fields is None else Variant(cls, name, fields))

    def __setattr__(self, name, value):
        raise TypeProblem("مقدار شمارش را نمی‌شود تغییر داد")

    def __eq__(self, other):
        return type(self) is type(other) and self.__dict__ == other.__dict__

    def __hash__(self):
        return hash((type(self), self.__dict__["@name"], self.__dict__["@values"]))


def make_variant(cls, name, fields, values):
    item = object.__new__(cls)
    item.__dict__.update(zip((field[0] for field in fields), values))
    item.__dict__["@name"], item.__dict__["@values"] = name, tuple(values)
    return item


class Variant:
    """سازندهٔ یک حالت دارای مقدار، مثل شکل.دایره"""

    def __init__(self, cls, name, fields):
        self.cls, self.name, self.fields = cls, name, fields

    def __call__(self, *args):
        title = f"{shown(self.cls.__name__)}.{shown(self.name)}"
        if len(args) != len(self.fields):
            raise TypeProblem(f"«{title}» {len(self.fields)} مقدار می‌خواهد ولی {len(args)} مقدار گرفت")
        values = [check(v, spec, f"«{shown(n)}» در «{title}»") for v, (n, spec) in zip(args, self.fields)]
        return make_variant(self.cls, self.name, self.fields, values)

    def has(self, value):
        return type(value) is self.cls and value.__dict__["@name"] == self.name


class PythonLibrary:
    """«از پایتون وارد numpy» هر کتابخانهٔ نصب‌شدهٔ پایتون را می‌آورد."""

    @staticmethod
    def find(name):
        return importlib.import_module(name)


class Module:
    def __init__(self, name, values):
        self.name, self.values = name, values

    def find(self, name):
        if not name.startswith(("@", "__")):
            for key in (name, flat(name)):
                if key in self.values:
                    return self.values[key]
        raise NameProblem(f"کتابخانهٔ «{self.name}» چیزی به نام «{shown(name)}» ندارد")


# ---------- خطاها ----------
class Khata(Object, Exception):
    پیام = ""
    خط = None

    def سازنده(self, پیام=""):
        self.پیام = پیام

    def __str__(self):
        return to_text(self.پیام)


Khata.__name__ = Khata.__qualname__ = "خطا"


def _problem(name):
    return type(name, (Khata,), {"__module__": __name__})


TypeProblem = _problem("خطای_نوع")
ValueProblem = _problem("خطای_مقدار")
NameProblem = _problem("خطای_نام")
DivisionProblem = _problem("خطای_تقسیم")
IndexProblem = _problem("خطای_اندیس")
KeyProblem = _problem("خطای_کلید")
FileProblem = _problem("خطای_فایل")
InputProblem = _problem("خطای_ورودی")
PROBLEMS = [Khata, TypeProblem, ValueProblem, NameProblem, DivisionProblem,
            IndexProblem, KeyProblem, FileProblem, InputProblem]


class Propagate(BaseException):
    """عملگر «؟» با این مقدار را از تابع برمی‌گرداند."""

    def __init__(self, value):
        self.value = value


PY_TYPES = {
    "int": "عدد صحیح", "float": "عدد اعشاری", "str": "متن", "bool": "منطقی", "NoneType": "هیچ",
    "list": "فهرست", "dict": "واژه‌نامه", "set": "مجموعه", "tuple": "چندتایی", "range": "بازه",
    "function": "تابع", "method": "تابع", "partial": "تابع", "generator": "مولد", "coroutine": "کار ناهمگام", "async_generator": "مولد ناهمگام", "type": "کلاس",
    "TypeFunction": "نوع", "Module": "کتابخانه", "Variant": "حالت شمارش",
}


def _py_type(name):
    return PY_TYPES.get(name, shown(name))


def _function(name):
    owner, _, last = name.replace("<locals>.", "").rpartition(".")
    if last == "سازنده" and owner:
        return shown(owner)
    return shown(last)


def _too_many(m):
    if "." in m[1].replace("<locals>.", ""):  # روش کلاس؛ عدد پایتون «خود» را هم می‌شمارد
        return f"ورودی‌های «{_function(m[1])}» بیش از حد است"
    wanted = m[2].replace("from ", "").replace(" to ", " تا ")
    return f"تابع «{_function(m[1])}» {wanted} ورودی می‌خواهد ولی {m[3]} ورودی گرفت"


def _missing(m):
    names = "، ".join(f"«{shown(n)}»" for n in re.findall(r"'([^']+)'", m[2]))
    return f"ورودی {names} برای «{_function(m[1])}» داده نشده است"


TYPE_MESSAGES = [
    (r"unsupported operand type\(s\) for (\S+?)(?: or pow\(\))?=?: '(.+?)' and '(.+?)'",
     lambda m: f"عملگر «{m[1]}» بین {_py_type(m[2])} و {_py_type(m[3])} معنی ندارد"),
    (r"'(\S+)' not supported between instances of '(.+?)' and '(.+?)'",
     lambda m: f"عملگر «{m[1]}» بین {_py_type(m[2])} و {_py_type(m[3])} معنی ندارد"),
    (r"bad operand type for unary (\S): '(.+?)'",
     lambda m: f"عملگر «{m[1]}» برای {_py_type(m[2])} معنی ندارد"),
    (r"can only concatenate (\w+) \(not \"(.+?)\"\)",
     lambda m: f"عملگر «+» بین {_py_type(m[1])} و {_py_type(m[2])} معنی ندارد"),
    (r"can't multiply sequence by non-int of type '(.+?)'",
     lambda m: f"متن یا فهرست را فقط می‌شود در عدد صحیح ضرب کرد، نه {_py_type(m[1])}"),
    (r"(\S+)\(\) missing \d+ required .*?arguments?: (.+)", _missing),
    (r"(\S+)\(\) takes ((?:from \d+ to )?\d+) positional arguments? but (\d+)", _too_many),
    (r"(\S+)\(\) got an unexpected keyword argument '(.+?)'",
     lambda m: f"«{_function(m[1])}» ورودی به نام «{shown(m[2])}» ندارد"),
    (r"(\S+)\(\) got multiple values for .*?argument '(.+?)'",
     lambda m: f"ورودی «{shown(m[2])}» در «{_function(m[1])}» دو بار مقدار گرفته است"),
    (r"'(.+?)' object is not callable", lambda m: f"{_py_type(m[1])} تابع نیست و نمی‌شود صدایش زد"),
    (r"'(.+?)' object is not (?:iterable|an iterator)|cannot unpack non-iterable (\S+) object",
     lambda m: f"{_py_type(m[1] or m[2])} قابل پیمایش نیست"),
    (r"argument of type '(.+?)' is not", lambda m: f"داخل {_py_type(m[1])} نمی‌شود دنبال چیزی گشت"),
    (r"object .+ can't be used in 'await'|'(.+?)' object can't be awaited",
     lambda m: "«منتظر» فقط برای کار ناهمگام معنی دارد"),
    (r"'(.+?)' object is not subscriptable", lambda m: f"{_py_type(m[1])} عضو ندارد"),
    (r"'(.+?)' object does(?: not|n't) support item (?:assignment|deletion)",
     lambda m: f"عضوهای {_py_type(m[1])} را نمی‌شود تغییر داد"),
    (r"indices must be integers", lambda m: "شمارهٔ عضو باید عدد صحیح باشد"),
    (r"must be real number|must be an integer|cannot be interpreted as an integer",
     lambda m: "ورودی این تابع باید عدد مناسب باشد"),
    (r"must be str|expected str|requires string", lambda m: "ورودی این تابع باید متن باشد"),
    (r"unhashable type: '(.+?)'", lambda m: f"{_py_type(m[1])} نمی‌تواند کلید یا عضو مجموعه باشد"),
]


def _translate(exc):
    """خطای پایتون -> (نوع خطای AHR, پیام فارسی)"""
    text = str(exc)
    if isinstance(exc, AHRError):
        return Khata, str(exc).removeprefix("[AHR] ")
    if isinstance(exc, UnboundLocalError):
        name = shown(re.search(r"'([^']+)'", text)[1])
        return NameProblem, (
            f"متغیر «{name}» اینجا هنوز مقدار ندارد؛ اگر منظورتان متغیر بیرون تابع است، اول «سراسری {name}» را بنویسید"
        )
    if isinstance(exc, NameError):
        found = re.search(r"'([^']+)'", text)
        return NameProblem, f"«{shown(found[1]) if found else text}» تعریف نشده است"
    if isinstance(exc, ZeroDivisionError):
        return DivisionProblem, "تقسیم بر صفر"
    if isinstance(exc, OverflowError):
        return ValueProblem, TOO_BIG
    if isinstance(exc, RecursionError):
        return Khata, TOO_NESTED
    if isinstance(exc, MemoryError):
        return Khata, "حافظه کافی نیست"
    if isinstance(exc, KeyError):
        return KeyProblem, f"کلید {to_text(exc.args[0], True) if exc.args else ''} وجود ندارد"
    if isinstance(exc, IndexError):
        return IndexProblem, "شمارهٔ عضو بیرون از محدوده است"
    if isinstance(exc, TimeoutError):
        return Khata, "مهلت تمام شد"
    if isinstance(exc, ModuleNotFoundError):
        name = (exc.name or "").split(".")[0]
        if sys.flags.isolated:  # پایتون همراه exe کتابخانه نصب نمی‌کند
            return NameProblem, f"کتابخانهٔ پایتون «{name}» همراه این exe نیست؛ برنامه را با پایتون نصب‌شده اجرا کنید یا بسازید"
        return NameProblem, f"کتابخانهٔ پایتون «{name}» نصب نیست؛ در ترمینال بنویسید: python -m pip install {name}"
    if isinstance(exc, FileNotFoundError):
        return FileProblem, f"فایل «{exc.filename}» پیدا نشد"
    if isinstance(exc, OSError):
        return FileProblem, f"کار با فایل «{exc.filename}» ممکن نشد"
    if isinstance(exc, UnicodeError):
        return FileProblem, "فایل باید با قالب UTF-8 ذخیره شده باشد"
    if isinstance(exc, AttributeError):
        return NameProblem, "به این مقدار نمی‌شود بخش تازه داد"
    if isinstance(exc, TypeError):
        for pattern, message in TYPE_MESSAGES:
            if found := re.search(pattern, text):
                return TypeProblem, message(found)
        return TypeProblem, f"نوع مقدار مناسب نیست ({text})"
    if isinstance(exc, ValueError):
        if "values to unpack" in text:
            return ValueProblem, "تعداد مقدارها با تعداد متغیرها برابر نیست"
        if "math domain" in text or re.match(r"expected a .*input", text):
            return ValueProblem, "این عدد برای این تابع مجاز نیست"
        return ValueProblem, f"مقدار نامعتبر است ({text})"
    return Khata, f"خطای پایتون: {type(exc).__name__}: {text}"


def error_place(exc):
    """آخرین جای برنامهٔ AHR که خطا از آن گذشته: (فایل، خط)"""
    place = (None, None)
    step = exc.__traceback__
    while step:
        name = step.tb_frame.f_code.co_filename
        if name.startswith(FILE_TAG):
            place = (name[len(FILE_TAG):], step.tb_lineno)
        step = step.tb_next
    return place


def convert(exc):
    """هر خطایی را به شیء «خطا» تبدیل می‌کند تا «گرفتن» و پیام نهایی یکسان باشند."""
    if isinstance(exc, Khata):
        problem = exc
    else:
        kind, message = _translate(exc)
        problem = kind(message)
        problem.__dict__["@cause"] = exc
    if "خط" not in problem.__dict__:
        file, line = error_place(exc)
        problem.__dict__["@file"], problem.__dict__["خط"] = file, line
    return problem


def caught(problem, kinds):
    """آیا «گرفتن» با این نوع‌ها این خطا را می‌گیرد؟ نوع خطای پایتون هم پذیرفته است."""
    return any(matches(problem, kind) or matches(problem.__dict__.get("@cause"), kind) for kind in kinds)


def report(exc):
    problem = convert(exc)
    message = str(problem)
    if type(problem) not in PROBLEMS:
        title = shown(type(problem).__name__)
        message = f"{title}: {message}" if message else title
    return AHRError(message or "خطا", problem.خط, problem.__dict__.get("@file") or None)


def throw(value):
    if isinstance(value, BaseException):
        return value
    if isinstance(value, type) and issubclass(value, BaseException):
        return value()
    return Khata(value)


# ---------- نمایش ----------
def to_text(value, nested=False):
    if isinstance(value, str):
        return '"' + value.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n") + '"' if nested else value
    if value is None:
        return "هیچ"
    if value is True:
        return "درست"
    if value is False:
        return "نادرست"
    if isinstance(value, (int, float)):
        return str(value)
    inner = functools.partial(to_text, nested=True)
    if isinstance(value, list):
        return "[" + "، ".join(map(inner, value)) + "]"
    if isinstance(value, tuple):
        return "(" + "، ".join(map(inner, value)) + ("،)" if len(value) == 1 else ")")
    if isinstance(value, dict):
        return "{" + "، ".join(f"{inner(k)}: {inner(v)}" for k, v in value.items()) + "}"
    if isinstance(value, set):
        return "{" + "، ".join(map(inner, value)) + "}" if value else "مجموعه()"
    if isinstance(value, range):
        return f"{value.start}..{value.stop}" if value.step == 1 else inner(list(value))
    if isinstance(value, Object):
        title = shown(type(value).__name__)
        custom = getattr(value, "به_متن", None) or getattr(value, "به‌متن", None)
        if custom:
            return to_text(custom())
        if isinstance(value, Khata):
            return to_text(value.پیام)
        if isinstance(value, Struct):
            return title + "(" + "، ".join(f"{shown(k)}: {inner(v)}" for k, v in value.__dict__.items()) + ")"
        if isinstance(value, Enum):
            values = value.__dict__["@values"]
            text = f"{title}.{shown(value.__dict__['@name'])}"
            return text + ("(" + "، ".join(map(inner, values)) + ")" if values else "")
        return f"<شیء {title}>"
    if isinstance(value, type):
        return f"<کلاس {shown(value.__name__)}>"
    if isinstance(value, TypeFunction):
        return f"<نوع {value.name}>"
    if isinstance(value, Variant):
        return f"{shown(value.cls.__name__)}.{shown(value.name)}"
    if isinstance(value, Module):
        return f"<کتابخانهٔ {value.name}>"
    if is_foreign(value):
        return str(value)
    if isinstance(value, functools.partial):
        value = value.func
    if callable(value):
        name = _function(getattr(value, "__qualname__", "تابع"))
        return "<تابع بی‌نام>" if name == "<lambda>" else f"<تابع {name}>"
    return f"<{_py_type(type(value).__name__)}>"


NATIVE = {"builtins", __name__, "functools", "ahr"}
EXTRA = (types.ModuleType, bytes, bytearray, complex, frozenset, memoryview, slice)


def is_foreign(value):
    """آیا این مقدار از کتابخانه‌های پایتون آمده است؟"""
    kind = value if isinstance(value, type) else type(value)
    return kind.__module__ not in NATIVE or isinstance(value, EXTRA)


def type_name(value):
    if isinstance(value, Object):
        return shown(type(value).__name__)
    return _py_type(type(value).__name__)


# ---------- نوع‌ها ----------
def parse_number(text):
    text = text.replace("٫", ".").replace("٬", "").replace("_", "").strip()
    if re.fullmatch(r"[+-]?\d+", text):
        return int(text)
    if re.fullmatch(r"[+-]?\d+(\.\d+)?([eE][+-]?\d+)?", text):
        return float(text)
    raise ValueProblem(f'"{text}" عدد نیست')


def _to_number(value=0):
    return parse_number(value) if isinstance(value, str) else value + 0


class TypeFunction:
    """نوع آماده‌ای مثل «عدد» که هم تبدیل می‌کند و هم در نشانهٔ نوع می‌آید."""

    def __init__(self, name, test, make):
        self.name, self.test, self.make = name, test, make

    def __call__(self, *args):
        if self.make is None:
            raise TypeProblem(f"«{self.name}» را نمی‌شود صدا زد")
        if len(args) > 1:
            raise TypeProblem(f"«{self.name}» فقط یک ورودی می‌گیرد")
        return self.make(*args)


def _callable(value):
    return callable(value) and not isinstance(value, Object)


TYPES = {}
for _names, _test, _make in [
    (("عدد", "number"), is_number, _to_number),
    (("صحیح", "int"), lambda v: is_number(v) and isinstance(v, int), lambda v=0: int(_to_number(v))),
    (("اعشاری", "float"), lambda v: isinstance(v, float), lambda v=0: float(_to_number(v))),
    (("متن", "str"), lambda v: isinstance(v, str), lambda v="": to_text(v)),
    (("منطقی", "bool"), lambda v: isinstance(v, bool), lambda v=False: bool(v)),
    (("فهرست", "list"), lambda v: isinstance(v, list), lambda v=(): list(v)),
    (("واژه_نامه", "dict"), lambda v: isinstance(v, dict), lambda v=(): dict(v)),
    (("مجموعه", "set"), lambda v: isinstance(v, set), lambda v=(): set(v)),
    (("چندتایی", "tuple"), lambda v: isinstance(v, tuple), lambda v=(): tuple(v)),
    (("تابع", "function"), _callable, None),
    (("هرچیز", "any"), lambda v: True, None),
]:
    for _name in _names:
        TYPES[_name] = TypeFunction(_names[0].replace("_", ZWNJ), _test, _make)


def matches(value, spec):
    if spec is None:
        return value is None
    if isinstance(spec, TypeFunction):
        return spec.test(value)
    if isinstance(spec, tuple):
        if spec[0] == "|":
            return any(matches(value, option) for option in spec[1:])
        _, base, args = spec  # نوع با ورودی، مثل فهرست[عدد]
        if not matches(value, base):
            return False
        if isinstance(value, dict) and len(args) == 2:
            return all(matches(k, args[0]) and matches(v, args[1]) for k, v in value.items())
        if isinstance(value, tuple) and len(args) > 1:
            return len(value) == len(args) and all(map(matches, value, args))
        return all(matches(item, args[0]) for item in value)
    if isinstance(spec, type):
        return isinstance(value, spec)
    raise TypeProblem(f"{to_text(spec, True)} نوع نیست")


def spec_text(spec):
    if spec is None:
        return "هیچ"
    if isinstance(spec, tuple):
        if spec[0] == "|":
            return " | ".join(map(spec_text, spec[1:]))
        return f"{spec_text(spec[1])}[{'، '.join(map(spec_text, spec[2]))}]"
    return spec.name if isinstance(spec, TypeFunction) else shown(getattr(spec, "__name__", "?"))


ANY = TYPES["هرچیز"]
PY_BASES = {"عدد": float, "صحیح": int, "اعشاری": float, "متن": str, "فهرست": list,
            f"واژه{ZWNJ}نامه": dict, "مجموعه": set, "چندتایی": tuple}


def check(value, spec, label):
    if spec is ANY or matches(value, spec):
        return value
    raise TypeProblem(f"{label} باید {spec_text(spec)} باشد، نه {type_name(value)}")


# ---------- کمک‌کننده‌های کد کامپایل‌شده ----------
def add(a, b):
    if isinstance(a, str) or isinstance(b, str):  # متن + هر چیز
        return to_text(a) + to_text(b)
    return a + b


def show(*values):
    print(*map(to_text, values))


def ask(prompt, as_number):
    while True:
        try:
            answer = input(to_text(prompt))
        except EOFError:
            raise InputProblem("ورودی تمام شد و پاسخی داده نشد") from None
        if not as_number:
            return answer
        try:
            return parse_number(answer)
        except Khata:
            print("لطفاً یک عدد وارد کنید.")


def make_range(start, stop, inclusive):
    if not isinstance(start, int) or not isinstance(stop, int):
        raise TypeProblem("دو سر بازه باید عدد صحیح باشند")
    return range(start, stop + 1 if inclusive else stop)


def formatted(value, spec):
    if not spec:
        return to_text(value)
    try:
        return format(value, spec)
    except (ValueError, TypeError):
        raise ValueProblem(f"قالب نمایش «{spec}» برای {type_name(value)} مناسب نیست") from None


def question(value, inside):
    """عملگر «؟»: مقدار موفق را باز می‌کند و ناموفق یا هیچ را از تابع برمی‌گرداند."""
    failed = value is None or Result.ناموفق.has(value)
    if not failed:
        return value.مقدار if Result.موفق.has(value) else value
    if inside:
        raise Propagate(value)
    raise ValueProblem(f"مقدار ناموفق: {to_text(value)}")


PY_DATA = {str, bytes, int, float, list, tuple, dict, set}


def get_attribute(obj, name):
    methods = METHODS.get(type(obj))
    if methods is not None:
        method = methods.get(flat(name))
        if method is not None:
            return functools.partial(method, obj)
    elif isinstance(obj, (Module, PythonLibrary)):
        return obj.find(name)
    elif isinstance(obj, (Object, super)) or (isinstance(obj, type) and issubclass(obj, Object)):
        for key in (name, flat(name)):
            try:
                return getattr(obj, key)
            except AttributeError:
                pass
    elif is_foreign(obj) and hasattr(obj, name):
        return getattr(obj, name)
    for base in type(obj).__mro__:  # کلاسی که از فهرست، متن و مانند آن ارث برده
        method = METHODS.get(base, {}).get(flat(name))
        if method is not None:
            return functools.partial(method, obj)
    # روش‌های خود پایتون، مثل "سلام".encode("utf-8")، برای کار با کتابخانه‌هایش
    if type(obj) in PY_DATA and name.isascii() and not name.startswith("_") and hasattr(obj, name):
        return getattr(obj, name)
    owner = f"«{shown(obj.__name__)}»" if isinstance(obj, type) else type_name(obj)
    raise NameProblem(f"{owner} چیزی به نام «{shown(name)}» ندارد")


def match(value, pattern):
    """اگر مقدار با الگو جور باشد فهرست مقدارهای گرفته‌شده را می‌دهد، وگرنه None."""
    captured = []
    return captured if _match(value, pattern, captured) else None


def _match(value, pattern, captured):
    kind = pattern[0]
    if kind == "_":
        return True
    if kind == "نام":
        captured.append(value)
        return True
    if kind == "=":
        wanted = pattern[1]
        if isinstance(wanted, Variant):
            return wanted.has(value)
        return isinstance(value, bool) == isinstance(wanted, bool) and value == wanted
    if kind == "..":
        _, low, high, inclusive = pattern
        return type(value) in (type(low), type(high)) and (low <= value <= high if inclusive else low <= value < high)
    if kind == "|":
        return any(_match(value, option, captured) for option in pattern[1])
    if kind == "[]":
        _, before, rest, after = pattern
        if not isinstance(value, (list, tuple)):
            return False
        extra = len(value) - len(before) - len(after)
        if extra < 0 or (extra and not rest):
            return False
        if not all(_match(v, p, captured) for v, p in zip(value, before)):
            return False
        if rest:
            captured.append(list(value[len(before):len(before) + extra]))
        return all(_match(v, p, captured) for v, p in zip(value[len(before) + extra:], after))
    _, maker, parts = pattern  # ساختار، حالت شمارش یا نوع با پرانتز
    if isinstance(maker, Variant):
        if not maker.has(value):
            return False
        values = value.__dict__["@values"]
    elif not matches(value, maker):
        return False
    elif isinstance(value, Struct):
        values = list(value.__dict__.values())
    else:
        values = [value] if isinstance(maker, TypeFunction) else []
    if not parts:
        return True
    if len(parts) != len(values):
        raise TypeProblem(f"الگوی «{to_text(maker)}» باید {len(values)} بخش داشته باشد، نه {len(parts)}")
    return all(_match(v, p, captured) for v, p in zip(values, parts))


def _unwrap(self):
    if Result.موفق.has(self):
        return self.مقدار
    raise ValueProblem(f"نتیجه ناموفق است: {to_text(self.خطا)}")


Result = type("نتیجه", (Enum,), {
    "@variants": (("موفق", (("مقدار", ANY),)), ("ناموفق", (("خطا", ANY),))),
    "بازکن": _unwrap,
    "یا": lambda self, جایگزین: self.مقدار if Result.موفق.has(self) else جایگزین,
    "موفق_است": lambda self: Result.موفق.has(self),
})


# ---------- دستورهای آماده ----------
def _named(functions, owner=""):
    """نام فارسی را روی تابع‌ها می‌گذارد تا پیام خطا هم فارسی باشد."""
    for name, function in functions.items():
        if hasattr(function, "__code__"):
            function.__name__ = name
            function.__qualname__ = f"{owner}.{name}" if owner else name
    return functions


def _length(x):
    if isinstance(x, Object):
        return get_attribute(x, "طول")()
    try:
        return len(x)
    except TypeError:
        raise TypeProblem(f"{type_name(x)} طول ندارد") from None


def _reduce(f, items, *start):
    items = iter(items)
    if start:
        result = start[0]
    else:
        try:
            result = next(items)
        except StopIteration:
            raise ValueProblem("کاهشِ فهرست خالی مقدار شروع می‌خواهد") from None
    for item in items:
        result = f(result, item)
    return result


def _extreme(choose):
    def pick(*items, کلید=None):
        items = list(items[0]) if len(items) == 1 else items
        if not items:
            raise ValueProblem("فهرست خالی است")
        return choose(items, key=کلید)
    return pick


def _sum(items):
    result = None
    for item in items:
        result = item if result is None else add(result, item)
    return 0 if result is None else result


def _exit(کد=0):
    sys.exit(کد)


def _write(*values):
    print(*map(to_text, values), end="", flush=True)


def _chr(code):
    return chr(code)


def _ord(letter):
    if not isinstance(letter, str) or len(letter) != 1:
        raise TypeProblem("«کد» یک حرف می‌خواهد")
    return ord(letter)


def _round(x, رقم=None):
    return round(x, رقم)


def _is_a(value, kind):
    return matches(value, kind)


FUNCTIONS = _named({
    "طول": _length,
    "نوع": lambda x: type_name(x),
    "از_نوع": _is_a,
    "بازه": lambda *a: range(*a),
    "مجموع": _sum,
    "کمینه": _extreme(min),
    "بیشینه": _extreme(max),
    "قدر_مطلق": lambda x: abs(x),
    "گرد": _round,
    "مرتب": lambda x, کلید=None, وارونه=False: sorted(x, key=کلید, reverse=وارونه),
    "وارونه": lambda x: x[::-1] if isinstance(x, str) else list(x)[::-1],
    "شماره_دار": lambda x, شروع=0: [(i, v) for i, v in enumerate(x, شروع)],
    "جفت": lambda *lists: list(zip(*lists)),
    "نگاشت": lambda f, x: [f(v) for v in x],
    "پالایش": lambda f, x: [v for v in x if f(v)],
    "کاهش": _reduce,
    "همه": lambda x: all(x),
    "هرکدام": lambda x: any(x),
    "بعدی": lambda x, *پایان: next(x, *(پایان or (None,))),
    "حرف": _chr,
    "کد": _ord,
    "کپی": lambda x: copy.deepcopy(x),
    "ارقام_فارسی": lambda x: to_text(x).translate(str.maketrans("0123456789.", "۰۱۲۳۴۵۶۷۸۹٫")),
    "بنویس": _write,
    "خروج": _exit,
})

ENGLISH = {
    "len": "طول", "type": "نوع", "range": "بازه", "sum": "مجموع", "min": "کمینه", "max": "بیشینه",
    "abs": "قدر_مطلق", "round": "گرد", "sorted": "مرتب", "enumerate": "شماره_دار", "zip": "جفت",
    "map": "نگاشت", "filter": "پالایش", "all": "همه", "next": "بعدی", "exit": "خروج",
}


# ---------- روش‌های نوع‌های آماده ----------
def _join(items, sep=""):
    return sep.join(map(to_text, items))


def _find(items, x):
    for i, item in enumerate(items):
        if item == x:
            return i
    return -1


def _remove(items, x):
    if x not in items:
        raise ValueProblem(f"{to_text(x, True)} در {type_name(items)} نیست")
    items.remove(x)


def _pop(items, شماره=-1):
    return items.pop(شماره)


def _sort(items, کلید=None, وارونه=False):
    items.sort(key=کلید, reverse=وارونه)


def _ends(items, i):
    return items[i] if items else None


_TEXT = {
    "طول": lambda s: len(s),
    "بزرگ": lambda s: s.upper(),
    "کوچک": lambda s: s.lower(),
    "پیراستن": lambda s: s.strip(),
    "جدا": lambda s, جداکننده=None: s.split(جداکننده),
    "خطوط": lambda s: s.splitlines(),
    "حروف": lambda s: list(s),
    "چسباندن": lambda s, items: _join(items, s),
    "جایگزین": lambda s, old, new: s.replace(old, new),
    "شامل": lambda s, x: x in s,
    "شروع_با": lambda s, x: s.startswith(x),
    "پایان_با": lambda s, x: s.endswith(x),
    "یافتن": lambda s, x: s.find(x),
    "شمردن": lambda s, x: s.count(x),
    "وارونه": lambda s: s[::-1],
    "عددی": lambda s: s.isdigit(),
}
_READ = {
    "طول": lambda x: len(x),
    "شامل": lambda x, v: v in x,
    "یافتن": _find,
    "شمردن": lambda x, v: x.count(v),
    "اولین": lambda x: _ends(x, 0),
    "آخرین": lambda x: _ends(x, -1),
    "نگاشت": lambda x, f: [f(v) for v in x],
    "پالایش": lambda x, f: [v for v in x if f(v)],
    "کاهش": lambda x, f, *شروع: _reduce(f, x, *شروع),
    "چسباندن": lambda x, جداکننده="": _join(x, جداکننده),
}
_LIST = {
    "افزودن": lambda x, v: x.append(v),
    "گسترش": lambda x, v: x.extend(v),
    "درج": lambda x, i, v: x.insert(i, v),
    "حذف": _remove,
    "بردار": _pop,
    "مرتب": _sort,
    "وارونه": lambda x: x.reverse(),
    "پاک": lambda x: x.clear(),
    "کپی": lambda x: x.copy(),
}
_DICT = {
    "طول": lambda d: len(d),
    "کلیدها": lambda d: list(d.keys()),
    "مقدارها": lambda d: list(d.values()),
    "جفت_ها": lambda d: list(d.items()),
    "بگیر": lambda d, k, جایگزین=None: d.get(k, جایگزین),
    "شامل": lambda d, k: k in d,
    "حذف": lambda d, k: d.pop(k),
    "به_روز": lambda d, other: d.update(other),
    "پاک": lambda d: d.clear(),
    "کپی": lambda d: d.copy(),
}
_SET = {
    "طول": lambda s: len(s),
    "افزودن": lambda s, v: s.add(v),
    "حذف": _remove,
    "شامل": lambda s, v: v in s,
    "اجتماع": lambda s, o: s | set(o),
    "اشتراک": lambda s, o: s & set(o),
    "تفاوت": lambda s, o: s - set(o),
    "پاک": lambda s: s.clear(),
    "کپی": lambda s: s.copy(),
}
METHODS = {
    str: _named(_TEXT, "متن"),
    tuple: _named(_READ, "فهرست"),
    range: _READ,
    list: {**_READ, **_named(_LIST, "فهرست")},
    dict: _named(_DICT, "واژه‌نامه"),
    set: _named(_SET, "مجموعه"),
}


# ---------- کتابخانهٔ استاندارد ----------
def _log(x, پایه=None):
    return math.log(x) if پایه is None else math.log(x, پایه)


def jalali(year, month, day):
    """تاریخ میلادی را به هجری شمسی تبدیل می‌کند."""
    offsets = (0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334)
    leap_year = year + 1 if month > 2 else year
    days = (355666 + 365 * year + (leap_year + 3) // 4 - (leap_year + 99) // 100
            + (leap_year + 399) // 400 + day + offsets[month - 1])
    result = -1595 + 33 * (days // 12053)
    days %= 12053
    result += 4 * (days // 1461)
    days %= 1461
    if days > 365:
        result += (days - 1) // 365
        days = (days - 1) % 365
    if days < 186:
        return result, 1 + days // 31, 1 + days % 31
    return result, 7 + (days - 186) // 30, 1 + (days - 186) % 30


def _today_jalali():
    today = datetime.date.today()
    return "{:04}/{:02}/{:02}".format(*jalali(today.year, today.month, today.day))


def _read_file(path):
    with open(path, encoding="utf-8-sig") as f:
        return f.read()


def _write_file(path, value, mode="w"):
    with open(path, mode, encoding="utf-8") as f:
        f.write(to_text(value))


class File(Object):
    def سازنده(self, path, حالت="خواندن"):
        modes = {"خواندن": "r", "نوشتن": "w", "افزودن": "a"}
        if حالت not in modes:
            raise ValueProblem("حالت فایل باید «خواندن»، «نوشتن» یا «افزودن» باشد")
        self.__dict__["@f"] = open(path, modes[حالت], encoding="utf-8-sig" if حالت == "خواندن" else "utf-8")

    def _do(self, action):
        try:
            return action(self.__dict__["@f"])
        except ValueError:
            raise FileProblem("فایل بسته است یا برای این کار باز نشده است") from None

    def خواندن(self):
        return self._do(lambda f: f.read())

    def نوشتن(self, value):
        self._do(lambda f: f.write(to_text(value)))

    def پیمایش(self):
        return self._do(lambda f: iter([line.rstrip("\n") for line in f]))

    def بستن(self):
        self.__dict__["@f"].close()

    خروج = بستن


File.__name__ = File.__qualname__ = "فایل"


def _json_default(value):
    if isinstance(value, Struct):
        return {shown(k): v for k, v in value.__dict__.items()}
    if isinstance(value, set):
        return list(value)
    raise TypeProblem(f"{type_name(value)} را نمی‌شود به جیسون تبدیل کرد")


def _from_json(text):
    try:
        return json.loads(text)
    except json.JSONDecodeError as error:
        raise ValueProblem(f"متن جیسون در خط {error.lineno} درست نیست") from None


def _regex(action):
    def run(pattern, *args):
        try:
            return action(re.compile(pattern), *args)
        except re.error:
            raise ValueProblem(f"الگوی «{pattern}» درست نیست") from None
    return run


def _search(pattern, text):
    found = pattern.search(text)
    return found and ([found[0], *found.groups()])


class Task(Object):
    def سازنده(self, f, *args):
        box = self.__dict__["@box"] = {}

        def work():
            try:
                box["value"] = f(*args)
            except BaseException as error:  # خطا در نتیجه() به صاحب کار می‌رسد
                box["error"] = error

        thread = self.__dict__["@thread"] = threading.Thread(target=work, daemon=True)
        thread.start()

    def نتیجه(self):
        self.__dict__["@thread"].join()
        box = self.__dict__["@box"]
        if "error" in box:
            raise box["error"]
        return box["value"]

    def تمام_شد(self):
        return not self.__dict__["@thread"].is_alive()


Task.__name__ = Task.__qualname__ = "کار"


class Channel(Object):
    def سازنده(self):
        self.__dict__["@queue"] = queue.Queue()

    def فرستادن(self, value):
        self.__dict__["@queue"].put(value)

    def گرفتن(self):
        return self.__dict__["@queue"].get()

    def خالی(self):
        return self.__dict__["@queue"].empty()


Channel.__name__ = Channel.__qualname__ = "کانال"


class Lock(Object):
    def سازنده(self):
        self.__dict__["@lock"] = threading.Lock()

    def ورود(self):
        self.__dict__["@lock"].acquire()
        return self

    def خروج(self):
        self.__dict__["@lock"].release()


class AsyncQueue(Object):
    def سازنده(self):
        self.__dict__["@queue"] = asyncio.Queue()

    async def فرستادن(self, value):
        await self.__dict__["@queue"].put(value)

    async def گرفتن(self):
        return await self.__dict__["@queue"].get()


AsyncQueue.__name__ = AsyncQueue.__qualname__ = "صف"
Lock.__name__ = Lock.__qualname__ = "قفل"


async def _gather(*jobs):
    return list(await asyncio.gather(*jobs))


async def _spawn(job):
    return await job


LIBRARY = {
    "ریاضی": {
        "پی": math.pi, "ای": math.e, "بی_نهایت": math.inf,
        "جذر": lambda x: math.sqrt(x), "توان": lambda x, y: x ** y, "لگاریتم": _log,
        "سینوس": lambda x: math.sin(x), "کسینوس": lambda x: math.cos(x), "تانژانت": lambda x: math.tan(x),
        "رادیان": lambda x: math.radians(x), "درجه": lambda x: math.degrees(x),
        "کف": lambda x: math.floor(x), "سقف": lambda x: math.ceil(x),
        "فاکتوریل": lambda x: math.factorial(x),
        "ب_م_م": lambda *x: math.gcd(*x), "ک_م_م": lambda *x: math.lcm(*x),
    },
    "تصادفی": {
        "صحیح": lambda a, b: random.randint(a, b), "اعشاری": lambda: random.random(),
        "انتخاب": lambda x: random.choice(list(x)), "نمونه": lambda x, n: random.sample(list(x), n),
        "بر_زدن": lambda x: random.shuffle(x), "بذر": lambda x: random.seed(x),
    },
    "زمان": {
        "اکنون": lambda: time.time(), "خواب": lambda s: time.sleep(s),
        "ساعت": lambda: time.strftime("%H:%M:%S"), "تاریخ": lambda: datetime.date.today().isoformat(),
        "تاریخ_شمسی": _today_jalali, "به_شمسی": lambda y, m, d: jalali(y, m, d),
    },
    "فایل": {
        "خواندن": _read_file, "نوشتن": lambda path, x: _write_file(path, x),
        "افزودن": lambda path, x: _write_file(path, x, "a"),
        "خطوط": lambda path: _read_file(path).splitlines(),
        "هست": lambda path: os.path.exists(path), "حذف": lambda path: os.remove(path),
        "فهرست": lambda path=".": sorted(os.listdir(path)), "باز": File,
    },
    "جیسون": {
        "به_متن": lambda x, تورفتگی=None: json.dumps(x, ensure_ascii=False, indent=تورفتگی, default=_json_default),
        "از_متن": _from_json,
    },
    "الگو": {
        "یافتن": _regex(_search), "همه": _regex(lambda p, s: p.findall(s)),
        "مطابق": _regex(lambda p, s: p.fullmatch(s) is not None),
        "جایگزین": _regex(lambda p, new, s: p.sub(new, s)), "جدا": _regex(lambda p, s: p.split(s)),
    },
    "همزمانی": {"اجرا": Task, "کانال": Channel, "قفل": Lock},
    "همروند": {
        "خواب": lambda s: asyncio.sleep(s), "همه": _gather,
        "کار": lambda job: asyncio.create_task(_spawn(job)),
        "مهلت": lambda job, s: asyncio.wait_for(job, s), "صف": lambda: AsyncQueue(),
    },
    "سامانه": {"ورودی_ها": [], "خروج": _exit},
}


def library(name):
    if name == "پایتون":
        return PythonLibrary()
    values = LIBRARY.get(name)
    return None if values is None else Module(name, _named(values))


def show_warning(message, category, *_):
    """هشدار پایتون برای «منتظر» فراموش‌شده را فارسی می‌کند."""
    found = re.search(r"coroutine '(.+?)' was never awaited", str(message))
    if found:
        print(f"[AHR] هشدار: تابع ناهمگام «{_function(found[1])}» صدا زده شد ولی «منتظر» نداشت، پس اجرا نشد",
              file=sys.stderr)


def quiet_warnings():
    warnings.showwarning = lambda message, category, *rest, **_: show_warning(message, category)


# ---------- نام‌هایی که همه جا در دسترس‌اند ----------
def _public():
    names = {**FUNCTIONS, **TYPES}
    names.update((english, FUNCTIONS[persian]) for english, persian in ENGLISH.items())
    names.update((problem.__name__, problem) for problem in PROBLEMS)
    names.update({"نتیجه": Result, "موفق": Result.موفق, "ناموفق": Result.ناموفق})
    del names["تابع"], names["function"]  # کلمهٔ کلیدی‌اند
    # «شماره_دار» و «شماره‌دار» هر دو پذیرفته می‌شوند
    names.update([(n.replace("_", ZWNJ), v) for n, v in names.items() if "_" in n])
    return names


PUBLIC = _public()
BUILTINS = {
    **PUBLIC,
    # پایتون و کتابخانه‌هایی مثل numpy به این دو نیاز دارند؛ برنامهٔ AHR به نام‌های __ دسترسی ندارد
    "__build_class__": builtins.__build_class__, "__import__": builtins.__import__,
    "@add": add, "@show": show, "@ask": ask, "@range": make_range, "@format": formatted,
    "@join": lambda *parts: "".join(parts), "@question": question, "@get": get_attribute,
    "@match": match, "@check": check, "@convert": convert, "@throw": throw, "@caught": caught,
    "@super": super, "@static": staticmethod, "@Exception": Exception, "@Propagate": Propagate,
    "@bases": class_bases, "@Object": Object, "@Struct": Struct, "@Enum": Enum, "@Trait": Trait, "@Khata": Khata,
    **{"@type:" + name: kind for name, kind in TYPES.items()},
}
