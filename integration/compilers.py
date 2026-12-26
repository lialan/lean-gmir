"""Build exact llvm-project objects. Host builds require explicit trust."""
import argparse
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from worker import HEADER, require


CACHE = Path(os.environ.get("XDG_CACHE_HOME", Path.home()/".cache")).resolve()/"lean-gmir"
REPO = CACHE/"llvm.git"
TARGETS = ("AArch64", "AMDGPU", "RISCV", "X86", "ARM", "Mips")
SOURCES = ("cmake", "llvm", "third-party", "libc")


def build_flags(revision, targets, tests=False, assertions=False):
    require(re.fullmatch("[a-f0-9]{40}", revision), "invalid compiler revision")
    require(targets and all(t in TARGETS for t in targets), "unsupported LLVM target")
    return ["-DCMAKE_BUILD_TYPE=Release", "-DCMAKE_CXX_FLAGS_RELEASE=-O0 -DNDEBUG",
            "-DLLVM_INCLUDE_TESTS=" + ("ON" if tests else "OFF"), "-DLLVM_INCLUDE_BENCHMARKS=OFF",
            "-DLLVM_ENABLE_ASSERTIONS=" + ("ON" if assertions else "OFF"),
            "-DLLVM_ENABLE_ZSTD=OFF", "-DLLVM_ENABLE_ZLIB=OFF", "-DLLVM_TARGETS_TO_BUILD=" + ";".join(targets),
            "-DLLVM_APPEND_VC_REV=OFF", "-DLLVM_FORCE_VC_REVISION=" + revision,
            "-DLLVM_VERSION_SUFFIX=-gmir-" + revision]


@lru_cache(maxsize=64)
def version(binary, sha256, revision):
    # Key by digest too. A rebuild at the same path must be checked again.
    require(re.fullmatch("[a-f0-9]{40}", revision), "invalid compiler revision")
    result = subprocess.run([binary, "--version"], stdin=subprocess.DEVNULL, capture_output=True, timeout=15)
    versions = re.findall(r"\bLLVM version (\S+)", result.stdout.decode(errors="replace"))
    require(not result.returncode and len(versions) == 1 and versions[0].endswith("-gmir-" + revision),
            f"{binary}: expected LLVM build for {revision}, got {versions or 'unknown version'}")
    return versions[0]


def local_manifest(revision, targets, bindir, *, expected=None):
    entries, versions = {}, set()
    for tool in ("llc", "FileCheck"):
        path = (bindir/tool).resolve(strict=True)
        with path.open("rb") as stream:
            sha = hashlib.file_digest(stream, "sha256").hexdigest()
        for key in targets if tool == "llc" else [tool]:
            entries[key] = dict(path=str(path), sha256=sha)
    if expected is not None:
        require(expected == entries, f"changed LLVM cache at {bindir}")
    for key in (targets[0], "FileCheck"):
        entry = entries[key]
        versions.add(version(Path(entry["path"]), entry["sha256"], revision))
    require(len(versions) == 1, "llc and FileCheck versions differ")
    return entries


def local_build(revision, targets, jobs):
    """Explicit trusted host build. No checkout, PATH tools or PR-supplied commands as fallback."""
    flags = build_flags(revision, targets)
    require(jobs > 0, "expected positive job count")
    root = CACHE.resolve()/"local-tools"/revision/"-".join(targets)
    record = root/"tools.json"
    if record.is_file():
        return local_manifest(revision, targets, root, expected=json.loads(record.read_text()))
    root.parent.mkdir(parents=True, exist_ok=True)
    log = root.with_suffix(".log")
    with tempfile.TemporaryDirectory(dir=root.parent) as tmp, log.open("wb") as output:
        work = Path(tmp)
        archive = work/"source.tar"
        git("archive", "-o", archive, revision, *SOURCES, stderr=output)
        for cmd in (["tar", "-xf", archive], ["cmake", "-G", "Ninja", "-S", "llvm", "-B", "out", *flags],
                    ["ninja", "-C", "out", "-j", str(jobs), "llc", "FileCheck"]):
            result = subprocess.run(cmd, cwd=work, stdin=subprocess.DEVNULL, stdout=output,
                                    stderr=output, timeout=7200)
            require(not result.returncode, f"LLVM build failed, see {log}")
        products = work/"products"
        products.mkdir()
        for name in ("llc", "FileCheck"):
            (work/"out"/"bin"/name).rename(products/name)
        entries = local_manifest(revision, targets, products)
        for entry in entries.values():
            entry["path"] = str(root/Path(entry["path"]).name)
        (products/"tools.json").write_text(json.dumps(entries, indent=2) + "\n")
        products.rename(root)
    return entries


def main():
    parser = argparse.ArgumentParser(description="Build trusted LLVM revisions from " + str(REPO))
    parser.add_argument("--trusted-local", required=True, action="store_true",
                        help="allow local compilation and execution of these trusted sources without bubblewrap")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=min(10, os.cpu_count() or 2))
    parser.add_argument("--target", action="append", choices=TARGETS)
    parser.add_argument("revisions", nargs="*", default=[HEADER["llvm"]], help="full commit or tree IDs")
    args = parser.parse_args()
    targets = [t for t in TARGETS if not args.target or t in args.target]
    tools = {r: local_build(r, targets, args.jobs) for r in dict.fromkeys(args.revisions)}
    args.output.write_text(json.dumps(tools, indent=2) + "\n")


def git(*args, **kwargs):
    return subprocess.check_output(["git", "-C", REPO, *args], timeout=600, **kwargs)


def sandbox():
    require(shutil.which("bwrap"), "building and running PR code requires bubblewrap")
    return ["bwrap", "--unshare-all", "--die-with-parent", "--new-session",
            "--clearenv", "--setenv", "PATH", "/usr/bin", "--setenv", "HOME", "/tmp",
            "--ro-bind", "/usr", "/usr", "--symlink", "usr/bin", "/bin",
            "--symlink", "usr/lib", "/lib", "--symlink", "usr/lib64", "/lib64",
            "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp"]


def compiler(revision, target, directory, *, tests=False, assertions=False):
    flags = build_flags(revision, [target], tests, assertions)
    product = "GlobalISelTests" if tests else "llc"
    executable = "unittests/CodeGen/GlobalISel/GlobalISelTests" if tests else "bin/llc"
    binary = CACHE/"trees"/revision/(target + ("-assert" if assertions else ""))/product
    box = sandbox()
    require(not binary.exists() or binary.is_file(), f"invalid compiler cache entry {binary}")
    products = {product: executable}
    if not tests:
        products["FileCheck"] = "bin/FileCheck"
    if all(p.is_file() and p.stat().st_size and os.access(p, os.X_OK)
           for p in (binary.parent/name for name in products)):
        return binary
    binary.parent.mkdir(parents=True, exist_ok=True)
    directory.mkdir(parents=True, exist_ok=True)
    log = directory/f"{revision}-{binary.parent.name}-{product}.log"
    with tempfile.TemporaryDirectory(dir=binary.parent) as tmp, log.open("wb") as output:
        root = Path(tmp)
        work = root/"work"
        work.mkdir()
        archive = root/"source.tar"
        git("archive", "-o", archive, revision, *SOURCES, stderr=output)
        # pip installs CMake outside /usr. Mount only the CMake distribution.
        script = root/"locate.cmake"
        script.write_text('message("${CMAKE_COMMAND}")\n')
        lines = subprocess.check_output(["cmake", "-P", script], stderr=subprocess.STDOUT,
                                        text=True).strip().splitlines()
        paths = [Path(s) for s in lines if Path(s).is_absolute() and Path(s).name == "cmake"]
        require(len(paths) == 1, "cannot locate CMake executable")
        cmake = paths[0].resolve()
        if not cmake.is_relative_to("/usr"):
            require((cmake.parents[1]/"share").is_dir() and cmake.parent.name == "bin",
                    "cannot locate CMake distribution")
            box.extend(["--ro-bind", str(cmake.parents[1]), "/cmake"])
            cmake = Path("/cmake/bin/cmake")
        prefix = [*box, "--bind", str(work), "/build", "--chdir", "/build"]
        commands = [
            ["--ro-bind", str(archive), "/src.tar", "--", "tar", "-xf", "/src.tar"],
            ["--", str(cmake), "-G", "Ninja", "-S", "llvm", "-B", "out",
             "-DCMAKE_C_COMPILER=clang", "-DCMAKE_CXX_COMPILER=clang++", "-DLLVM_USE_LINKER=lld", *flags],
            ["--", "ninja", "-C", "out", "-j", str(min(16, os.cpu_count() or 2)), *products]]
        for cmd in commands:
            result = subprocess.run([*prefix, *cmd], stdin=subprocess.DEVNULL,
                                    stdout=output, stderr=output, timeout=7200)
            require(not result.returncode, f"LLVM build failed, see {log.name}")
        # Resolve any paths created by the build inside the sandbox too.
        for name, source in products.items():
            with (root/name).open("wb") as out:
                try:
                    subprocess.run([*prefix, "--", "cat", "out/" + source], stdout=out,
                                   stderr=output, check=True, timeout=60)
                except subprocess.SubprocessError as exc:
                    raise ValueError(f"cannot export {name}, see {log.name}") from exc
                require(out.tell(), f"empty {name}, see {log.name}")
            (root/name).chmod(0o700)
        for name in products:
            (root/name).replace(binary.parent/name)
    return binary


def invocation(binary, path, args):
    name = "/test.mir" if path.suffix == ".mir" else "/test.ll"
    return [*sandbox(), "--ro-bind", str(binary), "/llc", "--ro-bind", str(path), name,
            "--chdir", "/tmp", "--", "/llc", *args, name]


if __name__ == "__main__":
    main()
