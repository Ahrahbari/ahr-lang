# ahr_build.py — ساخت فایل exe مستقل از یک برنامهٔ AHR (فقط ویندوز)
# exe یک راه‌انداز کوچک است که پایتون و برنامه را همراه خود دارد؛ بار اول آن‌ها را در
# %LOCALAPPDATA%\AHR باز می‌کند و دفعه‌های بعد از همان‌جا اجرا می‌شود.
# راه‌انداز با کامپایلر C# خود ویندوز ساخته می‌شود و چیزی دانلود نمی‌شود.
import ast
import hashlib
import importlib.util
import os
import shutil
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path

import ahr
import ahr_runtime as rt
from ahr_runtime import AHRError

HERE = Path(__file__).resolve().parent
CORE = ["ahr.py", "ahr_runtime.py", "ahr_check.py"]
TOOLS = ["ahr_build.py", "editor.py", "editor.html"]
SKIP_LIB = {"test", "idlelib", "turtledemo", "site-packages", "ensurepip", "__pycache__", "lib2to3"}
SKIP_DLL = {"python.cat"}
# فقط برنامه‌ای که پنجره دارد این‌ها را همراه می‌برد تا exeهای دیگر کوچک بمانند
WINDOW_DLL = {"_tkinter.pyd", "tcl90.dll", "tcl9tk90.dll", "tcl86t.dll", "tk86t.dll", "libtommath.dll", "zlib1.dll"}
WINDOW_LIB = {"tkinter", "turtle"}

LAUNCHER = r'''
using System;
using System.Diagnostics;
using System.IO;
using System.IO.Compression;
using System.Reflection;
using System.Text;

static class Launcher
{
    const string Id = "@ID@";

    static string Quote(string arg)
    {
        var made = new StringBuilder("\"");
        int slashes = 0;
        foreach (char c in arg)
        {
            if (c == '\\') { slashes++; continue; }
            made.Append('\\', c == '"' ? slashes * 2 + 1 : slashes);
            slashes = 0;
            made.Append(c);
        }
        return made.Append('\\', slashes * 2).Append('"').ToString();
    }

    static string Unpack()
    {
        string root = Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.LocalApplicationData), "AHR");
        string home = Path.Combine(root, Id);
        if (Directory.Exists(home)) return home;
        // اول در پوشهٔ موقت باز می‌شود تا قطع ناگهانی، نسخهٔ ناقص به جا نگذارد
        string temp = home + "." + Guid.NewGuid().ToString("N");
        Directory.CreateDirectory(temp);
        using (Stream data = Assembly.GetExecutingAssembly().GetManifestResourceStream("app"))
        using (var zip = new ZipArchive(data, ZipArchiveMode.Read))
            foreach (ZipArchiveEntry entry in zip.Entries)
            {
                string path = Path.Combine(temp, entry.FullName);
                Directory.CreateDirectory(Path.GetDirectoryName(path));
                using (Stream from = entry.Open())
                using (Stream to = File.Create(path))
                    from.CopyTo(to);
            }
        try { Directory.Move(temp, home); }
        catch (IOException)
        {
            if (!Directory.Exists(home)) throw;
            Directory.Delete(temp, true);  // همین برنامه هم‌زمان جای دیگری باز شده بود
        }
        return home;
    }

    static int Main(string[] args)
    {
        try
        {
            string home = Unpack();
            var command = new StringBuilder(Quote(Path.Combine(home, "start.py")));
            foreach (string arg in args) command.Append(' ').Append(Quote(arg));
            Console.CancelKeyPress += delegate(object s, ConsoleCancelEventArgs e) { e.Cancel = true; };
            var info = new ProcessStartInfo(Path.Combine(home, "python.exe"), command.ToString());
            info.UseShellExecute = false;
            using (Process process = Process.Start(info))
            {
                process.WaitForExit();
                return process.ExitCode;
            }
        }
        catch (Exception error)
        {
            Console.Error.WriteLine("[AHR] " + error.Message);
            return 1;
        }
    }
}
'''

START = '''import os, sys
sys.argv[1:1] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), "app", "main.ahr")]
import ahr
sys.exit(ahr.main())
'''


# ahr.exe: با دوبار کلیک ویرایشگر باز می‌شود و با نام فایل، برنامه اجرا می‌شود
START_LANGUAGE = '''import sys
if len(sys.argv) < 2:
    sys.argv.append("--editor")
import ahr
sys.exit(ahr.main())
'''


def find_compiler():
    windows = Path(os.environ.get("WINDIR", r"C:\Windows")) / "Microsoft.NET"
    for folder in ("Framework64", "Framework"):
        path = windows / folder / "v4.0.30319" / "csc.exe"
        if path.is_file():
            return path
    raise AHRError("کامپایلر C# ویندوز (NET Framework 4) پیدا نشد")


def collect(path):
    """برنامه، فایل‌های AHR واردشده و کتابخانه‌های پایتونی که لازم دارد"""
    folder = path.parent
    sources, packages, waiting = {}, set(), [("main.ahr", path)]
    while waiting:
        name, file = waiting.pop()
        if name in sources:
            continue
        code = ahr.read_source(str(file))
        sources[name] = code
        ahr.compile_code(code, "" if name == "main.ahr" else name)  # غلط برنامه پیش از ساخت معلوم شود
        tree = ahr.Parser(ahr.tokenize(code)).parse()
        for item in ast.walk(tree):
            if not (isinstance(item, ast.Call) and isinstance(item.func, ast.Name)):
                continue
            if item.func.id == "@get" and is_python(item.args[0], tree):
                packages.add(item.args[1].value.split(".")[0])
            if item.func.id != "@import":
                continue
            wanted = item.args[0].value
            if wanted == "پایتون" or wanted in rt.LIBRARY:
                continue
            target = wanted if wanted.endswith(".ahr") else rt.shown(wanted) + ".ahr"
            found = next((p for p in (file.parent / target, folder / target) if p.is_file()), None)
            if found is None:
                raise AHRError(f"کتابخانه یا فایل «{rt.shown(wanted)}» پیدا نشد", item.lineno)
            if ".." in Path(target).parts or Path(target).is_absolute():
                raise AHRError(f"فایل «{target}» باید در پوشهٔ برنامه باشد", item.lineno)
            waiting.append((Path(target).as_posix(), found))
    return sources, packages


def is_python(item, tree):
    """آیا این مقدار همان «پایتون» در «از پایتون وارد ...» است؟"""
    if not (isinstance(item, ast.Name) and item.id == "@o"):
        return isinstance(item, ast.Name) and item.id == "پایتون"
    values = [a.value for a in ast.walk(tree)
              if isinstance(a, ast.Assign) and isinstance(a.targets[0], ast.Name) and a.targets[0].id == "@o"
              and a.lineno == item.lineno]
    return any(isinstance(v, ast.Call) and v.args and isinstance(v.args[0], ast.Constant)
               and v.args[0].value == "پایتون" for v in values)


def add_tree(archive, folder, prefix, skip=()):
    for root, folders, files in os.walk(folder):
        folders[:] = [f for f in folders if f not in skip and f != "__pycache__"]
        for file in files:
            path = Path(root) / file
            archive.write(path, f"{prefix}{path.relative_to(folder).as_posix()}")


def add_package(archive, name):
    """کتابخانهٔ نصب‌شدهٔ پایتون را اضافه می‌کند؛ کتابخانه‌های خود پایتون از قبل هستند."""
    if name in sys.stdlib_module_names:
        if name in SKIP_LIB:
            raise AHRError(f"کتابخانهٔ «{name}» در فایل exe پشتیبانی نمی‌شود")
        return False
    spec = importlib.util.find_spec(name)
    if spec is None:
        raise AHRError(f"کتابخانهٔ پایتون «{name}» نصب نیست")
    if not spec.submodule_search_locations:
        archive.write(spec.origin, "packages/" + Path(spec.origin).name)
        return True
    for place in map(Path, spec.submodule_search_locations):
        add_tree(archive, place, f"packages/{name}/", {"tests"})
        libraries = place.parent / f"{name}.libs"
        if libraries.is_dir():
            add_tree(archive, libraries, f"packages/{name}.libs/")
    return True


def build(source, output=None):
    """exe یک برنامه"""
    source = Path(source).resolve()
    sources, packages = collect(source)
    extra = []

    def fill(archive):
        archive.writestr("start.py", START)
        for name, code in sources.items():
            archive.writestr("app/" + name, code)
        for name in sorted(packages):
            if add_package(archive, name):
                extra.append(name)

    return make_exe(Path(output or source.with_suffix(".exe")).resolve(), fill, bool(packages & WINDOW_LIB)), extra


def bundle(output):
    """exe خود زبان، همراه ویرایشگر و همین سازنده"""
    def fill(archive):
        archive.writestr("start.py", START_LANGUAGE)
        for name in TOOLS:
            archive.write(HERE / name, name)

    return make_exe(Path(output).resolve(), fill, True)


def make_exe(output, fill, window):
    if sys.platform != "win32":
        raise AHRError("ساخت exe فقط در ویندوز ممکن است")
    if output.exists() and b"AHR-LAUNCHER" not in output.read_bytes()[-4096:]:
        raise AHRError(f"فایل «{output}» از قبل هست و با AHR ساخته نشده؛ نام دیگری بدهید")
    compiler = find_compiler()
    base = Path(sys.base_prefix)
    version = f"python{sys.version_info.major}{sys.version_info.minor}"

    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        bundle = folder / "app.zip"
        with zipfile.ZipFile(bundle, "w", zipfile.ZIP_DEFLATED, compresslevel=6) as archive:
            for name in ("python.exe", "python3.dll", f"{version}.dll", "vcruntime140.dll", "vcruntime140_1.dll", "LICENSE.txt"):
                if (base / name).is_file():
                    archive.write(base / name, name)
            skip = SKIP_DLL if window else SKIP_DLL | WINDOW_DLL
            for file in (base / "DLLs").iterdir():
                if file.is_file() and file.name not in skip:
                    archive.write(file, "DLLs/" + file.name)
            library = base / f"{version}.zip"  # وقتی خود ahr.exe سازنده است، کتابخانه از قبل بسته‌بندی شده
            if not library.is_file():
                library = folder / "lib.zip"
                with zipfile.ZipFile(library, "w", zipfile.ZIP_STORED) as inner:
                    add_tree(inner, base / "Lib", "", SKIP_LIB)
            archive.write(library, f"{version}.zip")
            # این فایل پایتون همراه را از پایتون نصب‌شده روی سیستم کاملا جدا می‌کند
            archive.writestr(f"{version}._pth", f"{version}.zip\nDLLs\n.\npackages\n")
            for name in CORE:
                archive.write(HERE / name, name)
            fill(archive)

        code = folder / "launcher.cs"
        digest = hashlib.sha256(bundle.read_bytes()).hexdigest()[:20]
        code.write_text(LAUNCHER.replace("@ID@", digest), encoding="utf-8-sig")
        made = folder / "app.exe"
        done = subprocess.run(
            [str(compiler), "/nologo", "/optimize", "/target:exe", "/platform:x64" if sys.maxsize > 2**32 else "/platform:x86",
             f"/out:{made}", f"/resource:{bundle},app",
             "/reference:System.IO.Compression.dll", str(code)],
            capture_output=True, cwd=folder)
        if done.returncode:
            raise AHRError("ساخت راه‌انداز ممکن نشد: " + done.stdout.decode("utf-8", "replace").strip()[:500])
        with open(made, "ab") as f:
            f.write(b"AHR-LAUNCHER")  # نشانه‌ای برای تشخیص exeهای خودمان هنگام بازنویسی
        shutil.move(made, output)
    return output
