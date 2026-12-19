"""Measure two ways to show Lean a pair of complete programs (task 1.0).

Usage: transport.py [SIZE ...]. Each size is an instruction count. The output
has CPU seconds and peak memory of one Lean process, or of the compiled
checker with its input files.
"""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "region-core/lean/RegionCore/Coverage.lean"
SIZES = (29, 209, 10009, 100009)


def nodes(count):
    return [(1 + k % 5, 32, max(0, k - 1), k // 2) for k in range(count)]


def literal(rows):
    return "[" + ",\n".join(f"⟨{op},[{ty}],[{a},{b}]⟩" for op, ty, a, b in rows) + "]"


def measured(argv, cwd):
    """Run one process and return its own CPU time and peak memory."""
    start = time.monotonic()
    code = ("import json,resource,subprocess,sys\np=subprocess.run(sys.argv[1:],stdout=subprocess.DEVNULL)\n"
            "r=resource.getrusage(resource.RUSAGE_CHILDREN)\n"
            "print(json.dumps([p.returncode,r.ru_utime+r.ru_stime,r.ru_maxrss]))")
    out = subprocess.run([sys.executable, "-c", code, *map(str, argv)], cwd=cwd, capture_output=True, text=True, check=True)
    status, cpu, rss = json.loads(out.stdout)
    if status:
        raise SystemExit(f"{argv[0]} failed: {out.stderr[-2000:]}")
    return dict(cpuSeconds=round(cpu, 2), wallSeconds=round(time.monotonic() - start, 2), peakRssMb=rss // 1024)


def chunked(directory, count, size):
    rows = nodes(count)
    parts = [rows[i:i + size] for i in range(0, count, size)]
    text = "import RegionCore\nopen RegionCore\nset_option maxRecDepth 1000000\n"
    for k, part in enumerate(parts):
        for side in "ab":
            text += f"def {side}{k} : List Node := {literal(part)}\n"
        text += f"theorem c{k} : a{k} = b{k} := by decide +kernel\n"
    whole = {s: " ++ (".join(f"{s}{k}" for k in range(len(parts))) + ")" * (len(parts) - 1) for s in "ab"}
    joined = f"c{len(parts) - 1}"
    for k in range(len(parts) - 2, -1, -1):
        joined = f"(append_congr c{k} {joined})"
    text += f"theorem whole : {whole['a']} = {whole['b']} := {joined}\n"
    path = directory / f"Chunks{count}.lean"
    path.write_text(text)
    return measured(["lake", "env", "lean", path], ROOT)


def compile_checker(directory):
    text = SOURCE.read_text() + """
open RegionCore
def node (s : String) : Node :=
  match (s.splitOn " ").map String.toNat! with
  | op :: ty :: args => ⟨op, [ty], args⟩
  | _ => ⟨0, [], []⟩
def load (file : String) : IO (List Node) := do
  return ((← IO.FS.lines file).map node).toList
def main (files : List String) : IO UInt32 := do
  let [a, b] ← files.mapM load | return 2
  return if sameNodes a b then 0 else 1
"""
    (directory / "Checker.lean").write_text(text)
    names = [str(directory / n) for n in ("Checker.c", "Checker.lean", "checker")]
    for argv in (["lean", f"--root={directory}", "-c", *names[:2]], ["leanc", "-O2", "-o", names[2], names[0]]):
        # The repository directory selects the pinned toolchain.
        subprocess.run(argv, cwd=ROOT, check=True)
    return directory / "checker"


def main(sizes):
    result = []
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        checker = compile_checker(tmp)
        for count in sizes:
            for side in "ab":
                (tmp / side).write_text("\n".join(" ".join(map(str, r)) for r in nodes(count)))
            result.append(dict(instructions=count, kernelChunks=chunked(tmp, count, 1000),
                               compiledChecker=measured([checker, tmp / "a", tmp / "b"], tmp)))
            print(json.dumps(result[-1]), flush=True)
    return result


if __name__ == "__main__":
    main([int(x) for x in sys.argv[1:]] or SIZES)
