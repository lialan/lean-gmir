"""Reuse one successful `leanchecker` run of the compiled library between tests.

The cache is off unless GMIR_TEST_LIBRARY_CACHE names a directory. It then serves the check before the proof
search. GMIR_TEST_LIBRARY_CACHE_REPLAY=1 also lets it serve the replay of new certificates that a command
makes itself (proof.checked_results). Strict replay never calls this module.
The key is the content of every input of the check, so a changed library, tool, module list or Lean
setting gives a different key. Only a success is stored. If anything about the inputs or the entry is
unclear, the caller's full check runs. See docs/phase26/library-cache.md.
"""
from concurrent.futures import ThreadPoolExecutor
import fcntl
import hashlib
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import tempfile
import time

from worker import LIBRARY_LIMIT, ROOT, canonical, digest

VARIABLE = "GMIR_TEST_LIBRARY_CACHE"
REPLAY = "GMIR_TEST_LIBRARY_CACHE_REPLAY"
FORMAT = 4
# Longer than one library check (LIBRARY_LIMIT). After it, a waiting process runs its own check.
WAIT = LIBRARY_LIMIT + 60
# The files that Lean and the loader read: module parts and shared libraries. Lean does not read Lake's
# .hash and .trace files.
INPUT = re.compile(r"\.(olean(\.(server|private))?|ir(\.sig)?|so(\.[0-9.]+)?|dylib)$")
# The settings of Lean and of the loader. elan counts nested calls in LEAN_RECURSION_COUNT.
SETTING = re.compile(r"(?!LEAN_RECURSION_COUNT$)(LEAN|LAKE|ELAN|LD_|DYLD_|MIMALLOC_|MALLOC_|GLIBC_TUNABLES)")
UNCLEAR = (OSError, subprocess.SubprocessError, ValueError, KeyError)


def directory():
    """The cache directory, or None if the cache is off."""
    setting = os.environ.get(VARIABLE)
    if not setting:
        return None
    path, root = Path(setting), ROOT.resolve()
    if not path.is_absolute():
        raise ValueError(f"{VARIABLE} must be an absolute path: {setting}")
    real = path.resolve()
    if real.is_relative_to(root) and real.relative_to(root).parts[:1] != (".build",):
        raise ValueError(f"{VARIABLE} must be outside the checkout or below its .build directory: {setting}")
    return path


def replays():
    """True if the replay of new certificates can use the cache. The second variable alone has no effect."""
    if directory() is None:
        return False
    setting = os.environ.get(REPLAY)
    if setting not in (None, "", "1"):
        raise ValueError(f"{REPLAY} must be 1 or unset: {setting}")
    return setting == "1"


def disable():
    """Remove both variables from this process and its later child processes."""
    for name in (VARIABLE, REPLAY):
        os.environ.pop(name, None)


def listing(root):
    """Map every folder below `root` to its real path and entry names, and every input file to its real path.

    An empty folder matters: Lean takes a package from the first search root that has a folder or an
    .olean file with its name, also if the module is then missing there. The real path matters too:
    `leanchecker` gets the module name from it and ignores a file whose real path is outside the roots.

    Lean reads the metadata of every entry before it looks at the name, and an error stops the check. So
    each entry counts here, and each error is an error. `os.walk` hides such errors.
    """
    folders, files, waiting = {}, {}, [str(root)]
    while waiting:
        folder = waiting.pop()
        real, names = os.path.realpath(folder, strict=True), sorted(os.listdir(folder))
        folders[folder] = [real, names]
        for name in names:
            path = os.path.join(folder, name)
            if stat.S_ISDIR(os.stat(path).st_mode):
                waiting.append(path)
            elif INPUT.search(name):
                files[path] = os.path.realpath(path, strict=True) if os.path.islink(path) else os.path.join(real, name)
    return folders, files


def state(path):
    x = os.stat(path)
    return [x.st_dev, x.st_ino, x.st_size, x.st_mtime_ns, x.st_ctime_ns]


def read(path):
    with open(path, "rb") as data:
        return hashlib.file_digest(data, "sha256").hexdigest()


def output(args, env):
    return subprocess.run(args, cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                          timeout=60, check=True).stdout.decode()


def tool(name, env):
    path = shutil.which(name, path=env["PATH"])
    if path is None or not os.path.isabs(path):
        raise ValueError("no absolute path for " + name)
    return path


def snapshot(env):
    """Everything about the inputs except the content of the files."""
    # `lake env` decides the module path, the library path and the binary that the check uses.
    inner = dict(row.split("=", 1) for row in output(["lake", "env", "env", "-0"], env).split("\0") if row)
    tools = {"launcher": tool("lake", env), **{name: tool(name, inner) for name in ("lake", "lean", "leanchecker")}}
    core = os.path.join(inner["LEAN_SYSROOT"], "lib/lean")
    paths = [entry for name in ("LEAN_PATH", "LD_LIBRARY_PATH") if inner.get(name)
             for entry in inner[name].split(os.pathsep)]
    if "" in paths:
        raise ValueError("an empty search path entry means the current folder")
    # The order of the roots and the folder behind each root decide which file Lean and the loader find.
    roots = [[entry, str((ROOT / entry).resolve(strict=True))] for entry in [*paths, core]]
    folders, files = {}, {path: os.path.realpath(path, strict=True) for path in tools.values()}
    for root in dict.fromkeys(real for _, real in roots):
        below, found = listing(root)
        folders.update(below)
        files.update(found)
    return dict(inner=inner, tools=tools, roots=roots, folders=folders, files=files,
                states={path: state(path) for path in [*folders, *files]})


def identity(command, env):
    """Describe every input of the check `command`. Return the description and the snapshot.

    The description becomes the key. The snapshot has the file and folder states. They only detect a
    change during this scan, during the check or during a reuse.
    """
    seen = snapshot(env)
    inner, files = seen["inner"], seen["files"]
    with ThreadPoolExecutor(8) as pool:
        content = dict(zip(files, pool.map(read, files), strict=True))
    described = dict(format=FORMAT, command=command, version=output([seen["tools"]["lean"], "--version"], inner),
                     tools=seen["tools"], roots=seen["roots"], folders=seen["folders"],
                     files={path: [real, content[path]] for path, real in files.items()},
                     environment={k: v for k, v in inner.items() if SETTING.match(k)})
    # A file can change after it was read. Without this comparison its old content would count as current.
    if snapshot(env) != seen:
        raise ValueError("an input changed during the scan")
    return described, seen


def current(command, env):
    try:
        return identity(command, env)
    except UNCLEAR:
        return None


def acquire(handle):
    """Wait for the owner of the lock, at most WAIT seconds. The kernel releases the lock of a dead process."""
    end = time.monotonic() + WAIT
    while time.monotonic() < end:
        try:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
            return
        except BlockingIOError:
            time.sleep(0.1)
        except OSError:
            return


def stored(path, entry):
    try:
        return path.read_bytes() == entry
    except OSError:
        return False


def store(path, entry):
    """Write a complete entry or none. A cache that cannot be written does not change the result."""
    name = None
    try:
        handle, name = tempfile.mkstemp(dir=path.parent)
        with os.fdopen(handle, "wb") as out:
            out.write(entry)
        os.replace(name, path)
    except OSError:
        if name is not None:
            Path(name).unlink(missing_ok=True)


def reuse(command, env, check):
    """Return True if a stored success replaces `check`. Otherwise call `check` and return False.

    An exception from `check` leaves nothing in the cache.
    """
    root, before = directory(), current(command, env)
    if before is None:
        check()
        return False
    # The entry has no input values, because a setting can be a secret.
    key = digest(before[0])
    path, entry = root / (key + ".json"), canonical(dict(result="success", key=key, command=command)) + b"\n"

    def hit():
        # The library can change after the key was computed. Then the key describes an old library.
        return stored(path, entry) and current(command, env) == before

    if hit():
        return True
    try:
        root.mkdir(mode=0o700, parents=True, exist_ok=True)
        lock = open(root / (key + ".lock"), "ab")
    except OSError:
        check()
        return False
    with lock:
        acquire(lock)
        # Another process can store the success before this process gets the lock.
        if hit():
            return True
        check()
        # Store the success only if the check read the files that the key describes.
        if current(command, env) == before:
            store(path, entry)
    return False
