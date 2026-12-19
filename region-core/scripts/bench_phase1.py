"""Measure real GMIR runs or synthetic Lean chunk transport. Run from the repository root."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import time

import transport

ROOT = transport.ROOT
GMIR = ROOT / ".lake/build/bin/gmir"
FIXTURES = ROOT / "tests/gmir/fixtures/24.0.0git"


def measure(argv, *, env=None, cwd=ROOT, expected=0):
    """A fresh supervisor isolates child rusage from earlier measurements."""
    script = """import json, resource, subprocess, sys, time
start = time.monotonic()
r = subprocess.run(sys.argv[1:], stdout=subprocess.DEVNULL)
usage = resource.getrusage(resource.RUSAGE_CHILDREN)
print(json.dumps([r.returncode, time.monotonic()-start, usage.ru_utime+usage.ru_stime, usage.ru_maxrss]))
"""
    child = subprocess.run([sys.executable, "-S", "-c", script, *argv], cwd=cwd, env=env,
                           check=True, text=True, capture_output=True)
    status, wall, cpu, rss = json.loads(child.stdout)
    if status != expected:
        raise RuntimeError(f"{argv[0]} returned {status}, expected {expected}\n{child.stderr[-2000:]}")
    return dict(wallSeconds=wall, cpuSeconds=cpu, peakRssBytes=rss * (1 if sys.platform == "darwin" else 1024))


def emit(**values):
    print(json.dumps(dict(platform=platform.platform(), cpuCount=os.cpu_count(),
                          threads=os.environ.get("LEAN_NUM_THREADS"), **values)), flush=True)


def real(folder, size, warm):
    n = (size - 9) // 2
    identity = json.loads((FIXTURES / "identity.json").read_text())
    source = folder / "input.mir"
    source.write_bytes(subprocess.check_output([sys.executable, ROOT / "tests/gmir/gen_chain.py", str(n)]))
    before, after = folder / "before.mir", folder / "after.mir"
    captures = [measure(["llc", *identity["flags"], "-run-pass=" + name, source, "-o", path])
                for name, path in (("none", before), ("amdgpu-postlegalizer-combiner", after))]
    env = dict(os.environ, GMIR_CACHE=str(folder / "cache"))
    for trial in range(warm + 1):
        out = folder / f"out{trial}"
        verify = measure([GMIR, "diff", before, after, "--forward", "--output", out], env=env)
        replay = measure([GMIR, "replay", "--evidence", out, "--strict"], env=env)
        report = json.loads((out / "report.json").read_text())
        row = report["functions"]["long_chain"]
        if row["beforeInstructions"] != size or len(row["regions"]) != 1:
            raise RuntimeError("unexpected chain size or number of changed regions")
        if size > 200 and (report["rewrites"]["legacy"]["requests"] or row["legacy"]["status"] != "SKIPPED"):
            raise RuntimeError("whole rewrite reached the batch")
        timing = json.loads((out / "timing.jsonl").read_text().splitlines()[-1])
        emit(kind="gmir", instructions=size, trial=trial, capture=captures if trial == 0 else None,
             verify=verify, strictReplay=replay, stages=timing, composition=None,
             status=row["status"], local=row["regions"][0], rewrites=report["rewrites"],
             cache=report["cache"], bindingChecks=row["bindingChecks"])


def parts(rows, width):
    return [rows[k:k+width] for k in range(0, len(rows), width)]


def shared(folder, chunks, env):
    """Build identical sides in separate modules and always re-elaborate their ordered composition."""
    names, runs = [], []
    for block in chunks:
        content = transport.literal(block)
        name = "Piece" + hashlib.sha256(content.encode()).hexdigest()
        names.append(name)
        path = folder / (name + ".lean")
        obj = path.with_suffix(".olean")
        source = (f"import RegionCore\nopen RegionCore\nnamespace {name}\nset_option maxRecDepth 1000000\n"
                  f"def a : List Node := {content}\ndef b : List Node := {content}\n"
                  f"theorem checked : a = b := by decide +kernel\nend {name}\n")
        if obj.is_file() and path.is_file() and path.read_text() == source:
            continue
        path.write_text(source)
        runs.append(measure(["lean", f"--root={folder}", "-o", obj, path], env=env))
    root = folder / "Joined.lean"
    imports = "".join(f"import {s}\n" for s in dict.fromkeys(names))
    left, right, proof = [names[-1] + "." + n for n in ("a", "b", "checked")]
    for name in reversed(names[:-1]):
        left, right = f"{name}.a ++ ({left})", f"{name}.b ++ ({right})"
        proof = f"(RegionCore.append_congr {name}.checked {proof})"
    root.write_text(f"{imports}set_option maxRecDepth 1000000\ntheorem ordered : {left} = {right} := {proof}\n")
    joined = measure(["lean", f"--root={folder}", root], env=env)
    return dict(rebuilt=len(runs), chunks=len(names), build=runs, composition=joined,
                order=hashlib.sha256(" ".join(names).encode()).hexdigest())


def synthetic(folder, size, warm):
    """No compiled result or imported module is used to issue a GMIR certificate."""
    begin = time.monotonic()
    checker = transport.compile_checker(folder)
    build = time.monotonic() - begin
    lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
    env = dict(os.environ, LEAN_PATH=str(folder) + os.pathsep + lean_path)
    rows = transport.nodes(size)
    width = min(1000, size // 2)
    blocks = parts(rows, width)
    a, b = folder / "a", folder / "b"

    def write(path, groups):
        path.write_text("\n".join(" ".join(map(str, r)) for group in groups for r in group))
    write(a, blocks)
    write(b, blocks)
    for trial in range(warm + 1):
        base = transport.chunked(folder, size, width)
        result = shared(folder, blocks, env)
        fast = measure([checker, a, b])
        emit(kind="synthetic", instructions=size, trial=trial, kernel=base, shared=result,
             compiled=fast, compilerBuildWallSeconds=build if trial == 0 else None, strictReplay=None)
    changed = [list(x) for x in blocks]
    op, *args = changed[1][0]
    changed[1][0] = (op + 1, *args)
    swapped = [blocks[1], blocks[0], *blocks[2:]]
    for label, variant, expected in (("edit", changed, 1), ("swap", swapped, 0)):
        write(b, variant)
        different = measure([checker, a, b], expected=1)
        updated = shared(folder, variant, env)
        if updated["rebuilt"] != expected or updated["order"] == result["order"]:
            raise RuntimeError("unexpected reuse of a block or its ordering")
        emit(kind=label, instructions=size, shared=updated, compiledMismatch=different, strictReplay=None)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("gmir", "synthetic"))
    parser.add_argument("sizes", type=int, nargs="*")
    parser.add_argument("--warm", type=int, default=5)
    args = parser.parse_args()
    if args.warm < 0 or any(s not in transport.SIZES for s in args.sizes):
        parser.error("use a nonnegative warm count and sizes 29 209 10009 100009")
    for size in args.sizes or transport.SIZES:
        with tempfile.TemporaryDirectory() as tmp:
            (real if args.mode == "gmir" else synthetic)(Path(tmp), size, args.warm)
