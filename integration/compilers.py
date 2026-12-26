"""Build pinned LLVM revisions and run their llc in disposable Linux sandboxes."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from worker import require


CACHE = Path(os.environ.get("XDG_CACHE_HOME", Path.home()/".cache")).resolve()/"lean-gmir"
REPO = CACHE/"llvm.git"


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
    require(re.fullmatch("[a-f0-9]{40}", revision), "invalid compiler revision")
    require(target in ("AArch64", "AMDGPU", "RISCV", "X86", "ARM", "Mips"), "unsupported LLVM target")
    product = "GlobalISelTests" if tests else "llc"
    executable = "unittests/CodeGen/GlobalISel/GlobalISelTests" if tests else "bin/llc"
    binary = CACHE/"trees"/revision/(target + ("-assert" if assertions else ""))/product
    box = sandbox()
    require(not binary.exists() or binary.is_file(), f"invalid compiler cache entry {binary}")
    if binary.is_file() and binary.stat().st_size and os.access(binary, os.X_OK):
        return binary
    binary.parent.mkdir(parents=True, exist_ok=True)
    directory.mkdir(parents=True, exist_ok=True)
    log = directory/f"{revision}-{binary.parent.name}-{product}.log"
    with tempfile.TemporaryDirectory(dir=binary.parent) as tmp, log.open("wb") as output:
        root = Path(tmp)
        work = root/"work"
        work.mkdir()
        archive = root/"source.tar"
        git("archive", "-o", archive, revision, "cmake", "llvm", "third-party", "libc", stderr=output)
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
             "-DCMAKE_BUILD_TYPE=Release", "-DCMAKE_CXX_FLAGS_RELEASE=-O0 -DNDEBUG",
             "-DCMAKE_C_COMPILER=clang", "-DCMAKE_CXX_COMPILER=clang++", "-DLLVM_USE_LINKER=lld",
             "-DLLVM_INCLUDE_TESTS=" + ("ON" if tests else "OFF"), "-DLLVM_INCLUDE_BENCHMARKS=OFF",
             "-DLLVM_ENABLE_ASSERTIONS=" + ("ON" if assertions else "OFF"),
             "-DLLVM_ENABLE_ZSTD=OFF", "-DLLVM_ENABLE_ZLIB=OFF", f"-DLLVM_TARGETS_TO_BUILD={target}"],
            ["--", "ninja", "-C", "out", "-j", str(min(16, os.cpu_count() or 2)), product]]
        for cmd in commands:
            result = subprocess.run([*prefix, *cmd], stdin=subprocess.DEVNULL,
                                    stdout=output, stderr=output, timeout=7200)
            require(not result.returncode, f"LLVM build failed, see {log.name}")
        # Resolve any paths created by the build inside the sandbox too.
        with (root/"llc").open("wb") as out:
            try:
                subprocess.run([*prefix, "--", "cat", "out/" + executable], stdout=out,
                               stderr=output, check=True, timeout=60)
            except subprocess.SubprocessError as exc:
                raise ValueError(f"cannot export {product}, see {log.name}") from exc
            require(out.tell(), f"empty {product}, see {log.name}")
        (root/"llc").chmod(0o700)
        (root/"llc").replace(binary)
    return binary


def invocation(binary, path, args):
    name = "/test.mir" if path.suffix == ".mir" else "/test.ll"
    return [*sandbox(), "--ro-bind", str(binary), "/llc", "--ro-bind", str(path), name,
            "--chdir", "/tmp", "--", "/llc", *args, name]
