"""Link a native tool or restore the last identical link from another worktree."""

import fcntl
import hashlib
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def identity(path):
    # LLVM's static archives are large. Reuse only the same physical files.
    st = path.stat()
    return str(path), st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns


def restore(slot, stage, fingerprint, outputs):
    record = slot / "complete"
    if not record.is_file():
        return False
    saved = record.read_bytes().splitlines()
    if saved[:1] != [fingerprint.encode()]:
        return False
    if not os.access(slot / outputs[0], os.X_OK):
        return False
    for name in outputs:
        if not (slot / name).is_file():
            return False
        shutil.copy(slot / name, stage)
    return saved[1:] == [digest(stage / name).encode() for name in outputs]


def main():
    cache, llvm, compiler, linker, objcopy, target, *inputs = sys.argv[1:]
    target = Path(target)
    outputs = [target.name]
    if target.name == "mir-llc" and objcopy:
        outputs.append("mir-llc.debug")

    command = [compiler]
    if Path(linker).name == "ld.lld":
        command.append("--ld-path=" + linker)
    key = [
        digest(Path(__file__)),
        target.name,
        llvm,
        identity(Path(compiler)),
        identity(Path(linker)),
    ]
    if len(outputs) == 2:
        key.append(identity(Path(objcopy)))
    for name in (
        "LIBRARY_PATH",
        "COMPILER_PATH",
        "SDKROOT",
        "MACOSX_DEPLOYMENT_TARGET",
    ):
        key.append(os.getenv(name))
    deps = set()
    for path in map(Path, inputs):
        if path.suffix == ".rsp":
            command.append("@" + str(path.absolute()))
            key.append((path.name, digest(path)))
            for arg in shlex.split(path.read_text()):
                if not arg.startswith("-") and (Path(llvm) / arg).is_file():
                    deps.add(Path(llvm) / arg)
        else:
            command.append(str(path.absolute()))
            if path.suffix == ".o":
                key.append((path.name, digest(path)))
            else:
                key.append(identity(path))

    # Report archives inside llc's response file to Ninja even on cache hits.
    key.extend(identity(path) for path in sorted(deps))
    Path(str(target) + ".d").write_text(
        str(target) + ": " + " ".join(map(str, sorted(deps))) + "\n"
    )
    fingerprint = hashlib.sha256(repr(key).encode()).hexdigest()

    # Bound disk use to one slot per tool. Publish private copies so rebuilding
    # cannot modify a binary already staged by an isolated test.
    slot = Path(cache) / target.name
    slot.mkdir(parents=True, exist_ok=True)
    with (slot / "lock").open("w") as lock, tempfile.TemporaryDirectory(
        dir=target.parent
    ) as tmp:
        fcntl.flock(lock, fcntl.LOCK_EX)
        stage = Path(tmp).absolute()
        if restore(slot, stage, fingerprint, outputs):
            print("Restored", target.name)
        else:
            subprocess.run(
                command + ["-o", str(stage / target.name)], cwd=llvm, check=True
            )
            if len(outputs) == 2:
                subprocess.run(
                    [objcopy, "--only-keep-debug", *outputs], cwd=stage, check=True
                )
                subprocess.run(
                    [
                        objcopy,
                        "--strip-all",
                        "--add-gnu-debuglink=mir-llc.debug",
                        target.name,
                    ],
                    cwd=stage,
                    check=True,
                )
            record = slot / "complete"
            record.write_text("")
            for name in outputs:
                shutil.copy(stage / name, slot)
            record.write_text(
                "\n".join([fingerprint] + [digest(stage / name) for name in outputs])
            )
        for name in reversed(outputs):
            (stage / name).replace(target.parent / name)


if __name__ == "__main__":
    main()
