#!/usr/bin/env python3
"""Run the test groups of a stage check script in parallel. Optionally skip a group that already passed with
identical inputs. docs/phase26/test-groups.md is the manual.

    run_groups.py JOBS --logs DIR [--jobs N] [--serial REGEX] [--timeout SECONDS] [--reuse --records DIR] [--full]

One group in each line of JOBS: a name, then one Lean file, Lean modules (for leanchecker) or unittest names.

Reuse is off by default. A group is reused only if all its inputs are the same as in a complete pass. If the runner
is not sure about an input, the group runs.
"""
import argparse
import ast
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import ctypes
import functools
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import stat
import struct
import subprocess
import sys
import tempfile
import threading
import time

ROOT = Path(__file__).resolve().parents[1]
FORMAT = 2

# ---- Policy. Each list here is an exception to "the complete tree is an input", or a reason to run a group.

# The content of these files is an input only of the groups during which a program opened them. Their names and modes
# are inputs of all Python groups.
WATCHED = re.compile(r"README\.md|docs/.+|(region-core/)?tests/test_\w+\.py|tests/Region\w*\.lean|"
                     r"tests/run_groups\.reviewed")
# Scratch files of a phase. Their names and modes are inputs of all Python groups, because a group can ask whether a
# file exists. A group during which a program opened one of them is not recorded. The logs and records must be here or
# outside the checkout.
SCRATCH = re.compile(r"\.build/phase\w+")
# One reviewed file in each line: SHA-256, path and, for a test module that can be reused, the word "reuse". A
# reviewer looked for lookups of other files and for tests of replay or tampering. A changed file is not reviewed.
REVIEWED = "tests/run_groups.reviewed"
FOLDERS = ("tests", "region-core/tests")
# Groups about strict replay, tampering or the library audit always run. The expression applies to the test names, to
# all names and strings in the code that a test can reach in the test sources, and to the name of a Lean file.
ALWAYS = re.compile(r"replay|strict|forg(?!et)|tamper|corrupt|reseal|inject|refuse|(?<!per)mutat|mutant|audit|trust|"
                    r"leanchecker|print axioms|reject|hardening|handover", re.I)
# These tests read the Git index of the checkout, so the groups that run at the same time get no record. With --reuse
# they run after the other parallel groups. This list only saves time.
INDEX = re.compile(r"test_region_isolated_core\b|test_region_replay(\.Dependencies\b|$)")
# Library modules with such a command, but not in a tactic: Worker is the main program and Orc checks its axioms when
# Lake builds it. A Lean file that imports them reads no more files.
LIBRARY = {"GMIR/Worker.lean", "GMIR/Orc.lean"}
MARKS = {
    "names a path outside the tree": re.compile(
        rb"Path\.home|expanduser|XDG_|/home/|\$HOME|~/|gettempdir|TMPDIR|/tmp\b|Path\([\"']/|"
        rb"[\"'](/|\.\./)(usr|etc|proc|sys|var|opt|root|run|mnt|srv|bin|lib)\b"),
    "names the scratch directory": re.compile(rb"\.build\W{1,8}phase"),
    "asks for the size or time of a file": re.compile(rb"st_size|st_[acm]time|get[acm]time|getsize"),
    "reads a file in Lean": re.compile(rb"IO\.(FS|Process|getEnv|appPath)|include_str|run_cmd|run_elab|run_meta|"
                                      rb"\binitialize\b|\bunsafe\b|#eval")}
LEAN_IO = "reads a file in Lean"
# A group does not get these variables of the session. It gets all others, and they are inputs.
DROPPED = re.compile(r"_|OLDPWD|PWD|SHLVL|INVOCATION_ID|JOURNAL_STREAM|SYSTEMD_EXEC_PID|MANAGERPID|"
                     r"MEMORY_PRESSURE_\w+|AI_AGENT|(CLAUDE|CODEX|LOOPE)\w*")
# The files below a path in one of these variables are inputs. This includes the library caches.
PATHS = re.compile(r"(GMIR|LLVM|GIRS|LEAN|LAKE|PYTHON|REGION|PLUGIN|MUTANT|LD)_?\w*|(?!XDG_)\w*CACHE\w*")
RECORD = re.compile(r"[\w-]+\.[0-9a-f]{32}\.(json|log)|\.new-\w+")
TOOLS = ("bash", "bwrap", "cc", "clang", "clang++", "cmake", "FileCheck", "git", "lake", "ld.lld", "lean",
         "leanchecker", "llc", "llvm-as", "llvm-dis", "llvm-tblgen", "opt", "python3", "z3")


def digest(*parts):
    return hashlib.sha256(json.dumps(parts, sort_keys=True).encode()).hexdigest()


def signature(path):
    """The identity of a file. Each write changes the ctime. None: the file does not exist."""
    try:
        s = os.lstat(path)
        row = s.st_mode, s.st_size, s.st_mtime_ns, s.st_ctime_ns, s.st_ino
        if stat.S_ISLNK(s.st_mode):
            t = os.stat(path)
            row = t.st_mode, t.st_size, t.st_mtime_ns, t.st_ctime_ns, t.st_ino, os.readlink(path), *row
    except OSError:
        return None
    return row


def entry(path):
    """What a program sees of a path without its content: the mode, and the target of a link."""
    try:
        s = os.lstat(path)
        return [s.st_mode, os.readlink(path), os.path.exists(path)] if stat.S_ISLNK(s.st_mode) else [s.st_mode]
    except OSError:
        return None


class Contents:
    """The state of a file (mode, SHA-256 and link target) and its marks. An unchanged file is read once."""

    def __init__(self):
        self.memo = {}

    def __call__(self, path):
        path = str(path)
        sig = signature(path)
        if (known := self.memo.get(path)) and known[0] == sig:
            return known[1]
        if sig is None:
            return None, ()
        try:
            data = Path(path).read_bytes()
        except OSError:
            return f"{sig[0]:o} unreadable", ()
        if signature(path) != sig:
            return os.urandom(16).hex() + " changing", ()  # It is equal to nothing.
        text = path.endswith((".py", ".sh", ".lean"))
        state = " ".join([f"{sig[0]:o}", hashlib.sha256(data).hexdigest(), *sig[5:6]])
        result = state, tuple(k for k, v in MARKS.items() if text and v.search(data)
                              and (k == LEAN_IO) == path.endswith(".lean"))
        # Two writes in one clock tick have the same ctime.
        if time.time() - max(sig[3], sig[-2]) / 1e9 > 1:
            self.memo[path] = sig, result
        return result


class Tests:
    """The test sources as syntax, and the reviewed files. Call it with a test name: why does the test always run?"""
    FUNCTION = (ast.FunctionDef, ast.AsyncFunctionDef)
    FIXTURE = re.compile(r"(async)?(setUp|tearDown)\w*|load_tests", re.I)

    def __init__(self):
        rows = [x.split() for x in (ROOT / REVIEWED).read_text().splitlines()] if (ROOT / REVIEWED).is_file() else []
        self.reviewed = {row[1]: row[0] for row in rows if len(row) > 1}
        self.reusable = {row[1] for row in rows if row[2:] == ["reuse"]}
        self.paths, self.trees, self.hashes, self.index, self.imports = {}, {}, {}, {}, {}
        for folder in FOLDERS:
            for path in sorted((ROOT / folder).glob("*.py")):
                if path.stem not in self.paths:  # PYTHONPATH has the same order.
                    self.paths[path.stem] = f"{folder}/{path.name}"
                    data = path.read_bytes()
                    self.hashes[path.stem] = hashlib.sha256(data).hexdigest()
                    try:
                        self.trees[path.stem] = ast.parse(data)
                    except (SyntaxError, ValueError):
                        pass  # `used` finds no reviewed file with this text.
        for name, tree in self.trees.items():
            index = self.index[name] = defaultdict(list)
            for n in ast.walk(tree):
                if isinstance(n, (*self.FUNCTION, ast.ClassDef)):
                    index[n.name].append(n)
            for n in self.loose(tree.body):
                for x in ast.walk(n):
                    if isinstance(x, ast.Name) and isinstance(x.ctx, ast.Store):
                        index[x.id].append(n)
            self.imports[name] = {
                m for n in ast.walk(tree) if isinstance(n, (ast.Import, ast.ImportFrom))
                for m in ([n.module] if isinstance(n, ast.ImportFrom) else [a.name for a in n.names])
                if m in self.paths}

    @classmethod
    def loose(cls, body):
        """The statements that run when the module or class is made."""
        return [n for n in body if not isinstance(n, (*cls.FUNCTION, ast.ClassDef, ast.Import, ast.ImportFrom))]

    def used(self, module):
        """The test module and all test sources that it imports, also through other test sources."""
        found, todo = set(), [module]
        while todo:
            if (m := todo.pop()) not in found:
                found.add(m)
                todo += self.imports.get(m, ())
        return sorted(found)

    def parts(self, node, whole):
        """The code of a definition. A class that is not `whole` gives only its fixtures and statements."""
        if not isinstance(node, ast.ClassDef):
            return [node]
        return [*node.bases, *node.decorator_list, *self.loose(node.body),
                *(n for n in node.body if isinstance(n, ast.ClassDef)
                  or isinstance(n, self.FUNCTION) and (whole or self.FIXTURE.fullmatch(n.name)))]

    def about(self, module, rest):
        """The first name or string that is about replay, tampering or the audit, in all code that the test can reach.

        A name stands for each definition with this name in the same module and in the test modules that it imports.
        """
        body, index = self.trees[module].body, self.index[module]
        todo = [(module, n, not rest) for n in (self.loose(body) if rest else body)]
        todo += [(module, n, False) for n in body if isinstance(n, self.FUNCTION) and self.FIXTURE.fullmatch(n.name)]
        todo += [(module, n, len(rest) == 1) for n in index[rest[0]]] if rest else []
        todo += [(module, n, True) for name in rest[1:] for n in index[name]]
        seen = set()
        while todo:
            m, node, whole = todo.pop()
            if (id(node), whole) in seen:
                continue
            seen.add((id(node), whole))
            for part in self.parts(node, whole):
                texts = {id(n.value) for n in ast.walk(part) if isinstance(n, ast.Expr)}  # Documentation.
                for x in ast.walk(part):
                    if isinstance(x, ast.Constant):
                        word = x.value if isinstance(x.value, str) and id(x) not in texts else ""
                    else:
                        word = getattr(x, "id", None) or getattr(x, "attr", None) or getattr(x, "name", None) or ""
                    if isinstance(word, str) and (hit := ALWAYS.search(word)):
                        return f"{self.paths[m]}:{getattr(x, 'lineno', 0)} has \"{hit[0]}\""
                    if isinstance(x, (ast.Name, ast.Attribute)):
                        # A base class of a whole class gives all its tests.
                        base = whole and isinstance(node, ast.ClassDef) and part in node.bases
                        todo += [(o, n, base) for o in (m, *self.imports[m]) if o in self.index
                                 for n in self.index[o].get(word, ())]
        return None

    def __call__(self, item):
        module, *rest = item.split(".")
        if self.paths.get(module) not in self.reusable:
            return f"{module} is not reviewed for reuse"
        for m in self.used(module):
            if self.reviewed.get(self.paths[m]) != self.hashes[m]:
                return f"{self.paths[m]} is not reviewed in its present form"
        if len(rest) > 2 or any(name not in self.index[module] for name in rest):
            return f"{item} is not known"
        if hit := ALWAYS.search(item) or self.about(module, rest):
            return f"{item} is about replay, tampering or the audit" + (f": {hit}" if isinstance(hit, str) else "")
        return None


def derived(path):
    """Python wrote this bytecode file from the present source, or Python ignores the file."""
    source = path.parent.parent / (path.name.split(".")[0] + ".py")
    pyc, src = signature(path), signature(source)
    if pyc is None or src is None:
        return False
    try:
        with open(path, "rb") as f:
            _, flags, mtime, size = struct.unpack("<4sIII", f.read(16))
    except (OSError, struct.error):
        return False
    stale = mtime != src[2] // 10 ** 9 & 0xFFFFFFFF or size != src[1] & 0xFFFFFFFF
    return flags == 0 and (stale or pyc[3] > src[3])


def below(directory):
    """The identity of each file below a directory outside the tree. A bytecode file has its source as input."""
    rows, seen = [], set()
    for top, dirs, files in os.walk(directory, followlinks=True):
        real = os.path.realpath(top)
        dirs[:] = [] if real in seen else sorted(d for d in dirs if d != "__pycache__")
        if real not in seen:
            rows.append((top, real, entry(top)))
            rows += [(os.path.join(top, f), signature(os.path.join(top, f))) for f in sorted(files)]
        seen.add(real)
    return rows


class Inputs:
    """The present state of everything that a group can read."""

    def __init__(self, args, names, env):
        self.logs = {args.logs / f"{n}.log" for n in names}
        self.records, self.env = args.records, env
        self.contents = Contents()
        # The paths in variables, if `tree` does not have them. `outside` has the files below them.
        self.named = sorted({p for k, v in env.items() if PATHS.fullmatch(k) for x in v.split(os.pathsep) if x
                             for p in [(ROOT / x).resolve()] if not self.scanned(p)})
        self.find = functools.partial(shutil.which, path=env.get("PATH", ""))
        ask = functools.partial(subprocess.run, cwd=ROOT, env=env, capture_output=True, text=True, check=True)
        self.lean = ask(["lean", "--print-prefix"]).stdout.strip()
        self.index = (ROOT / ask(["git", "rev-parse", "--git-path", "index"]).stdout.strip()).resolve()
        self.refs = lambda: ask(["git", "show-ref", "--head"]).stdout

    def scanned(self, path):
        """Does `tree` have the content of this path?"""
        return (path == ROOT or ROOT in path.parents) and not SCRATCH.match(path.relative_to(ROOT).as_posix())

    def owned(self, path):
        """Did the runner write this file? Each other file in the same directory is an input."""
        return path in self.logs or path.parent == self.records and bool(RECORD.fullmatch(path.name))

    def tree(self):
        """The files with their identity, and the names: directories, watched files and scratch files with their mode.

        Not here: .git, the logs and records of the runner, bytecode, and the scratch directories in `named`.
        """
        found, names = {}, {}
        for top, dirs, files in os.walk(ROOT):
            base = Path(top)
            rel = base.relative_to(ROOT)
            scratch = SCRATCH.match(rel.as_posix())
            dirs[:] = [d for d in dirs if (rel / d).as_posix() != ".git" and base / d not in self.named]
            for d in dirs:
                if (base / d).is_symlink():
                    raise ValueError(f"{rel / d} is a link to a directory")
                if d != "__pycache__":
                    names[(rel / d).as_posix() + "/"] = entry(base / d)
            for f in files:
                name = (rel / f).as_posix()
                if scratch:
                    if not self.owned(base / f):
                        names[name] = entry(base / f)
                elif not (f.endswith(".pyc") and rel.name == "__pycache__" and derived(base / f)):
                    found[name] = signature(base / f)
                    if WATCHED.fullmatch(name):
                        names[name] = entry(base / f)
        return found, names

    def head(self):
        """The commit, the references and the settings of the repository."""
        return digest(self.refs(), [self.contents(self.index.parent / f)[0]
                                    for f in ("HEAD", "config", "info/exclude", "info/attributes")])

    def outside(self):
        """The toolchain, Python, the external tools and the other files outside the tree."""
        home = Path(self.env.get("HOME") or Path.home())
        cache = Path(self.env.get("XDG_CACHE_HOME") or home / ".cache")
        config = Path(self.env.get("XDG_CONFIG_HOME") or home / ".config")
        programs = {t: self.find(t) for t in TOOLS} | {"": sys.executable}
        files = [home / ".elan/settings.toml", home / ".lake/config.toml", home / ".gitconfig",
                 *(config / "git" / x for x in ("config", "ignore", "attributes")),
                 home / "gmir/p2-work/rd04.json",
                 *map(Path, ("/etc/gitconfig", "/etc/os-release", "/etc/ld.so.cache", "/var/lib/dpkg/status"))]
        folders = [Path(self.lean), cache / "lean-gmir/ir-tools"]
        for name in ("", "python3"):
            if programs[name]:
                folders += sorted((Path(programs[name]).resolve().parents[1] / "lib").glob("python3.*"))
        found = [(t, p and os.path.realpath(p), p and self.contents(p)[0]) for t, p in programs.items()]
        found += [(str(p), self.contents(p)[0]) for p in files]
        for p in self.env.get("PATH", "").split(os.pathsep):
            if os.path.isdir(p):
                found.append([(e, signature(os.path.join(p, e))) for e in sorted(os.listdir(p))])
                if Path(p).resolve().parts[:2] != ("/", "usr"):
                    found.append([(str(x), signature(x)) for x in sorted((Path(p) / "../lib").glob("*.so*"))])
        found += [(str(p), self.contents(p)[0]) for p in self.named if p.is_file()]
        folders += [p for p in self.named if p.is_dir()]
        return digest(found, [below(p) for p in folders], list(os.uname()))

    def now(self):
        tree, names = self.tree()
        return dict(tree=tree, names=names, outside=self.outside(), head=self.head())


class Opens:
    """Which watched files did a program open during a group? Linux inotify reports each open, of any process.

    The report has no process, so an open counts for all groups that run at that time.
    """
    OPEN, NEW, OVERFLOW, GONE, FOLDER = 0x20, 0x100 | 0x80, 0x4000, 0x8000, 0x40000000

    def __init__(self, inputs, tree):
        self.lock, self.active = threading.Lock(), []
        self.libc = ctypes.CDLL(None, use_errno=True)
        self.fd = self.libc.inotify_init1(os.O_NONBLOCK | os.O_CLOEXEC)
        if self.fd < 0:
            raise OSError(ctypes.get_errno(), "inotify is not available")
        self.folders = {}
        self.index, self.owned, self.named = inputs.index, inputs.owned, set(inputs.named)
        self.output = {os.path.realpath(f"/proc/self/fd/{k}") for k in (1, 2)}
        for folder in {str(Path(p).parent) for p in tree if WATCHED.fullmatch(p)}:
            self.watch(ROOT / folder)
            if (ROOT / folder / "__pycache__").is_dir():
                self.watch(ROOT / folder / "__pycache__")
        self.watch(self.index.parent)
        if (ROOT / ".build").is_dir():
            self.watch(ROOT / ".build")
        for scratch in ROOT.glob(".build/*"):
            if scratch.is_dir() and SCRATCH.fullmatch(scratch.relative_to(ROOT).as_posix()):
                for top, dirs, _ in os.walk(scratch):
                    dirs[:] = [d for d in dirs if Path(top, d) not in self.named]
                    if Path(top) not in self.named:
                        self.watch(Path(top))

    def watch(self, folder):
        wd = self.libc.inotify_add_watch(self.fd, os.fsencode(folder), self.OPEN | self.NEW)
        if wd < 0:
            raise OSError(ctypes.get_errno(), f"inotify cannot watch {folder}")
        self.folders[wd] = folder

    def drain(self):
        """Give the opens since the last call to the active groups."""
        while True:
            try:
                data = os.read(self.fd, 1 << 16)
            except BlockingIOError:
                return
            at = 0
            while at < len(data):
                wd, mask, _, size = struct.unpack_from("iIII", data, at)
                name = os.fsdecode(data[at + 16:at + 16 + size].rstrip(b"\0"))
                at += 16 + size
                self.event(self.folders.get(wd), mask, name)

    def event(self, folder, mask, name):
        doubt, read = None, None
        if folder and (self.owned(folder / name) or folder / name in self.named):
            return
        if mask & self.OVERFLOW or folder is None:
            doubt = "the list of opened files is not complete"
        elif mask & self.GONE:
            doubt = f"{folder} was removed"
        elif folder == self.index.parent:
            if name == self.index.name and mask & self.OPEN:
                doubt = "a program read the Git index"
        else:
            rel = (folder / name).relative_to(ROOT).as_posix()
            if mask & self.FOLDER:  # To list a directory gives only names, and they are inputs.
                if mask & self.NEW:
                    doubt = f"new directory {rel}"
            elif SCRATCH.match(rel):
                if str(folder / name) not in self.output:
                    doubt = f"a program opened {rel}"
            elif folder.name == "__pycache__":
                rel = (folder.parent / (name.split(".")[0] + ".py")).relative_to(ROOT).as_posix()
            if not doubt and mask & self.OPEN and WATCHED.fullmatch(rel):
                read = rel
        for group in self.active:
            if read:
                group["read"].add(read)
            if doubt:
                group["doubt"] = group["doubt"] or doubt

    def start(self):
        group = dict(read=set(), doubt=None)
        with self.lock:
            self.drain()
            self.active.append(group)
        return group

    def stop(self, group):
        with self.lock:
            self.drain()
            self.active = [g for g in self.active if g is not group]


class Job:
    def __init__(self, line):
        self.name, *self.what = line.split()
        if not re.fullmatch(r"[\w-]+", self.name) or not self.what:
            raise ValueError(f"not a group: {line!r}")
        if self.what[0].endswith(".lean"):
            if len(self.what) != 1:
                raise ValueError(f"{self.name}: one Lean file in each group")
            self.kind, self.argv = "lean", ["lake", "env", "lean", *self.what]
        elif re.match(r"(GMIR|RegionCore|AMDGCN)(\.|$)", self.what[0]):
            self.kind, self.argv = "leanchecker", ["lake", "env", "leanchecker", *self.what]
        else:
            self.kind, self.argv = "unittest", [sys.executable, "-B", "-S", "-m", "unittest", *self.what]

    def always(self, tests):
        """The reason to run this group in each case, or None."""
        if self.kind == "leanchecker":
            return "library audit"
        if self.kind == "lean":
            return f"{self.what[0]} is about the audit" if ALWAYS.search(self.what[0]) else None
        return next(filter(None, map(tests, self.what)), None)

    def passed(self, text):
        """The reason why an exit code of 0 is not a complete pass, or None."""
        if self.kind != "unittest":
            return "the log has sorry" if re.search(r"sorryAx|declaration uses .?sorry", text) else None
        lines = [x for x in text.splitlines() if x.strip()]
        ran = re.fullmatch(r"Ran (\d+) tests? in .*", lines[-2]) if len(lines) > 1 else None
        # A plain OK. The log does not say which test skipped itself, so a group with a skip is not a complete pass.
        if ran and re.fullmatch(r"OK \(.*skipped=.*\)", lines[-1]):
            return f"unexpected skip ({lines[-1]})"
        if not ran or lines[-1] != "OK":
            return "the log does not end with a plain OK"
        exact = all(x.count(".") == 2 for x in self.what)
        if int(ran[1]) == 0 or exact and int(ran[1]) != len(set(self.what)):
            return f"{ran[1]} tests ran"
        return None


class Runner:
    def __init__(self, args, names):
        self.args = args
        self.env = {k: v for k, v in os.environ.items() if not DROPPED.fullmatch(k)}
        self.env["PYTHONDONTWRITEBYTECODE"] = "1"
        self.lock, self.running, self.stopped = threading.Lock(), set(), False
        self.inputs = self.opens = None
        if args.reuse and not args.full:
            try:
                inputs = Inputs(args, names, self.env)
                tree, _ = inputs.tree()
                self.tests = Tests()
                # Read each file before the watch starts. A later read of the runner counts as an open.
                with ThreadPoolExecutor(8) as pool:
                    list(pool.map(inputs.contents, [ROOT / p for p in tree]))
                self.opens = Opens(inputs, tree)
                self.inputs = inputs
            except (OSError, ValueError, AttributeError, subprocess.CalledProcessError) as e:
                error = getattr(e, "stderr", None) or ""
                print(f"reuse is off, the inputs are not known: {e} {error}".rstrip(), flush=True)

    # ---- The key

    def scope(self, job, state):
        """The tree files with their content as input in each case, and the names of files that are inputs."""
        plain = sorted(p for p in state["tree"] if not WATCHED.fullmatch(p))
        if job.kind == "lean":
            # `lean` reads the file and the compiled modules that it imports. All compiled modules count here.
            return [*job.what, *(p for p in plain if p.startswith((".lake/", "lake", "lean-toolchain")))], None
        return plain, state["names"]

    def doubt(self, job, state, scope):
        """Why are the inputs of this group not certain?"""
        if job.kind == "lean":
            library = [p for p in state["tree"]
                       if re.match(r"(GMIR|AMDGCN|region-core/lean)\b.*\.lean$", p) and p not in LIBRARY]
            return next((f"{p} {LEAN_IO}" for p in [*job.what, *library]
                         if LEAN_IO in self.inputs.contents(ROOT / p)[1]), None)
        used = {self.tests.paths[m] for x in job.what for m in self.tests.used(x.split(".")[0])}
        for p in [*sorted(used), *scope[0]]:
            now, marks = self.inputs.contents(ROOT / p)
            marks = [m for m in marks if m != LEAN_IO]
            if (p in used or marks) and (now is None or now.split()[1] != self.tests.reviewed.get(p)):
                return f"{p} {marks[0] if marks else 'changed'} and is not reviewed in its present form"
        return None

    def base(self, job, state, scope):
        """The hash of all inputs without the opened files, and the hash of each input."""
        env = {**self.env, **self.extra(job)}
        detail = {f"variable {k}": digest(v) for k, v in env.items()}
        detail |= {"toolchain, Python or tools": state["outside"], "commit": state["head"]}
        detail |= {p: self.inputs.contents(ROOT / p)[0] for p in scope[0]}
        return digest(FORMAT, job.name, job.argv, detail, scope[1]), {k: digest(v)[:12] for k, v in detail.items()}

    def same(self, job, a, b, scope, read):
        return (b is not None and a["outside"] == b["outside"] and a["head"] == b["head"]
                and scope == self.scope(job, b)
                and all(a["tree"].get(p) == b["tree"].get(p) for p in {*scope[0], *read}))

    # ---- Records

    def record_path(self, job, base):
        return self.args.records / f"{job.name}.{base[:32]}.json"

    def passes(self, job):
        """The records of the group, oldest first."""
        return sorted((p for p in self.args.records.glob(f"{job.name}.*.json") if RECORD.fullmatch(p.name)),
                      key=lambda p: (signature(p) or (0, 0, 0))[2])

    def forget(self, paths):
        """Remove these records and their logs, and no other file."""
        for path in paths:
            path.unlink(missing_ok=True)
            path.with_suffix(".log").unlink(missing_ok=True)

    def load(self, job, path):
        """A record of a complete pass, or None if it is damaged."""
        try:
            data = json.loads(path.read_text())
            body = data["body"]
            log = (self.args.records / body["log"]).read_bytes()
            good = (data["sha256"] == digest(body) and body["format"] == FORMAT and isinstance(body["detail"], dict)
                    and body["name"] == job.name and body["argv"] == job.argv
                    and self.record_path(job, body["base"]) == path
                    and body["key"] == digest(body["base"], sorted(body["read"].items()))
                    and body["logSha256"] == hashlib.sha256(log).hexdigest())
            return body if good else None
        except (OSError, ValueError, KeyError, TypeError, AttributeError):
            return None

    def lookup(self, job, base, detail):
        """The record of a complete pass with these inputs, or the reason why there is none."""
        path = self.record_path(job, base)
        if path.exists():
            body = self.load(job, path)
            if not body or body["base"] != base:
                return None, "the record is damaged"
            for p, old in body["read"].items():
                if self.inputs.contents(ROOT / p)[0] != old:
                    return None, f"changed: {p}"
            return body, None
        if not (last := self.passes(job)) or not (body := self.load(job, last[-1])):
            return None, "no record"
        old = body["detail"]
        names = sorted(k for k in old.keys() | detail.keys() if old.get(k) != detail.get(k)) or ["names of files"]
        return None, "changed: " + ", ".join(names[:3]) + (f" and {len(names) - 3} more" if len(names) > 3 else "")

    def write(self, path, data):
        fd, tmp = tempfile.mkstemp(dir=self.args.records, prefix=".new-")
        try:
            with os.fdopen(fd, "wb") as f:
                f.write(data)
                f.flush()
                os.fsync(f.fileno())
            os.replace(tmp, path)
        except BaseException:
            Path(tmp).unlink(missing_ok=True)
            raise

    def record(self, job, base, detail, read, log, began, seconds, note):
        path, data = self.record_path(job, base), log.read_bytes()
        body = dict(format=FORMAT, name=job.name, argv=job.argv, base=base, key=digest(base, sorted(read.items())),
                    read=read, passed=began, seconds=seconds, note=note, log=path.with_suffix(".log").name,
                    logSha256=hashlib.sha256(data).hexdigest(), detail=detail)
        self.write(path.with_suffix(".log"), data)
        self.write(path, json.dumps(dict(body=body, sha256=digest(body)), indent=1).encode())
        self.forget(self.passes(job)[:-4])

    # ---- One group

    def extra(self, job):
        return dict(PYTHONPATH="tests:region-core/tests") if job.kind == "unittest" else {}

    def execute(self, job, log):
        """Run the command. Return None for exit code 0, or the kind of the failure."""
        with open(log, "wb") as out:
            with self.lock:
                if self.stopped:
                    return "interrupted"
                process = subprocess.Popen(job.argv, cwd=ROOT, env={**self.env, **self.extra(job)}, stdout=out,
                                           stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, start_new_session=True)
                self.running.add(process)
                if self.stopped:
                    self.kill(process)
            try:
                code = process.wait(self.args.timeout)
                failure = f"exit {code}" if code else None
            except subprocess.TimeoutExpired:
                failure = f"timeout after {self.args.timeout:g} s"
            self.kill(process)
            process.wait()
            with self.lock:
                self.running.discard(process)
                return "interrupted" if self.stopped else failure

    @staticmethod
    def kill(process):
        """End the group of processes, also the ones that the command left behind."""
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass

    def stop(self, *_):
        # The handler can interrupt a thread that has the lock, so it does not take the lock.
        self.stopped = True
        for process in list(self.running):
            self.kill(process)

    def __call__(self, job):
        try:
            return self.group(job)
        except Exception as e:  # A defect of the runner is a failure of the group.
            print(f"FAIL {job.name} ({type(e).__name__}: {e})", flush=True)
            return "failed"

    def look(self):
        """The present inputs, or None if the runner cannot read them all."""
        try:
            return self.inputs.now()
        except (OSError, ValueError, subprocess.CalledProcessError) as e:
            print(f"the inputs are not known: {e}", flush=True)
            return None

    def group(self, job):
        log = self.args.logs / f"{job.name}.log"
        seen = why = base = None
        if self.inputs:
            seen = self.opens.start()
        try:
            if self.inputs and not (why := job.always(self.tests)) and not (before := self.look()):
                why = "the inputs are not known"
            if self.inputs and not why:
                scope = self.scope(job, before)
                if not (why := self.doubt(job, before, scope)):
                    base, detail = self.base(job, before, scope)
                    body, why = self.lookup(job, base, detail)
                    if body:
                        old = self.args.records / body["log"]
                        print(f"reused {job.name} key {body['key']} passed {body['passed']} ({body['seconds']} s) "
                              f"{body['note']} log {old}".replace("  ", " "), flush=True)
                        return "reused"
            began, start = time.strftime("%Y-%m-%dT%H:%M:%S%z"), time.monotonic()
            failure = self.execute(job, log)
            seconds = round(time.monotonic() - start)
            text = log.read_text(errors="replace") if log.exists() else ""
            if not failure and job.kind == "lean":
                failure = job.passed(text)
            if failure:
                if self.args.records and failure != "interrupted":
                    # The group can fail with inputs that passed before. Forget the passes.
                    self.forget(self.passes(job))
                found = re.search(r"^(FAIL|ERROR):.*|^.*error:.*", text, re.M)
                part = text[found.start():].splitlines()[:15] if found else text.splitlines()[-15:]
                print("\n".join([f"FAIL {job.name} ({seconds} s, {failure}) log {log}", *part]), flush=True)
                return "failed"
            note = " ".join(re.findall(r"^Ran \d+ tests?|^OK \(.*\)", text, re.M)[-2:])
            line = f"ok   {job.name} ({seconds} s) {note}".rstrip()
            if self.inputs:
                self.opens.stop(seen)
                if job.kind == "lean":  # It reads no watched file.
                    seen = dict(read=set(), doubt=None)
                # Hash the opened files before the second look at the inputs. The look finds a later change.
                read = {p: self.inputs.contents(ROOT / p)[0] for p in seen["read"]}
                if base is None:
                    kept = why
                elif incomplete := job.passed(text):
                    kept = incomplete
                elif seen["doubt"]:
                    kept = seen["doubt"]
                elif not self.same(job, before, self.look(), scope, read):
                    kept = "the inputs changed during the run"
                else:
                    kept = None
                if kept:
                    line += f" [not recorded: {kept}]"
                else:
                    self.record(job, base, detail, read, log, began, seconds, note)
                    line += f" [recorded, {why}]"
            print(line, flush=True)
            return "ran"
        finally:
            if seen:
                self.opens.stop(seen)


def ignored(path):
    """Is this a place for output: outside the checkout, or in a scratch directory that Git ignores?"""
    path = path.resolve()
    if ROOT not in path.parents:
        return path != ROOT and path not in ROOT.parents
    if not SCRATCH.match(path.relative_to(ROOT).as_posix() + "/"):
        return False
    git = functools.partial(subprocess.run, cwd=ROOT, capture_output=True)
    return (git(["git", "check-ignore", "-q", str(path / "x")]).returncode == 0
            and git(["git", "ls-files", "--error-unmatch", str(path)]).returncode == 1)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("list", type=Path, metavar="JOBS", help="file with one group in each line")
    ap.add_argument("--logs", type=Path, required=True, help="directory for one log of each group that runs")
    ap.add_argument("--jobs", type=int, default=12, help="how many groups run at the same time (default: 12)")
    ap.add_argument("--serial", type=re.compile, metavar="REGEX",
                    help="groups with such a name run after the others, one at a time")
    ap.add_argument("--timeout", type=float, metavar="SECONDS", help="time limit of one group (default: none)")
    ap.add_argument("--reuse", action="store_true", help="skip a group that passed with identical inputs")
    ap.add_argument("--records", type=Path, metavar="DIR", help="directory of the records of passes, for --reuse")
    ap.add_argument("--full", action="store_true", help="run all groups and ignore all records, also with --reuse")
    args = ap.parse_args()
    if args.reuse != bool(args.records):
        ap.error("--reuse and --records DIR need each other")
    if args.jobs < 1:
        ap.error("--jobs must be 1 or more")
    jobs = [Job(x) for x in args.list.read_text().splitlines() if x.strip()]
    names = [j.name for j in jobs]
    if not jobs or len(set(names)) != len(names):
        ap.error("the list needs one or more groups, and each group needs its own name")
    for path in filter(None, (args.logs, args.records)):
        if not ignored(path):
            ap.error(f"{path} is not in .build/phase* or outside the checkout")
        path.mkdir(parents=True, exist_ok=True)
    args.logs, args.records = args.logs.resolve(), args.records and args.records.resolve()
    if args.records and (args.logs == args.records or args.logs in args.records.parents
                         or args.records in args.logs.parents):
        ap.error("the logs and the records need separate directories")

    start = time.monotonic()
    runner = Runner(args, names)
    for s in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(s, runner.stop)
    print(f"{len(jobs)} groups, {args.jobs} at a time, "
          + ("reuse from " + str(args.records) if runner.inputs else "full run, no reuse"), flush=True)
    serial = [j for j in jobs if args.serial and args.serial.search(j.name)]
    late = [j for j in jobs if runner.inputs and j not in serial and any(map(INDEX.match, j.what))]
    with ThreadPoolExecutor(args.jobs) as pool:
        results = list(pool.map(runner, [j for j in jobs if j not in serial and j not in late]))
        results += pool.map(runner, late)
    results += [runner(j) for j in serial]
    count = {k: results.count(k) for k in ("ran", "reused", "failed")}
    print(f"groups: {len(jobs)}, run: {count['ran'] + count['failed']}, reused: {count['reused']}, "
          f"failed: {count['failed']}, {round(time.monotonic() - start)} s", flush=True)
    if runner.stopped:
        print("interrupted", flush=True)
        return 130
    return 1 if count["failed"] or len(results) != len(jobs) else 0


if __name__ == "__main__":
    sys.exit(main())
