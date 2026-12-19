"""Compare three ways to give Lean the proof of a whole function (milestone P2.0, row S25).

A  kernel-chunks     the single file that `region_program.render` writes today.
B  olean-chunks      the same declarations in several modules. Each module is
                     compiled to its own `.olean` file. A top module imports them.
C  compiled-checker  `render(..., compiled=True)`. Screening only, not a proof.

For each input and scheme the script measures:
  full     one complete check, from no cached files.
  incr     the check after one region in the middle of the function changes.
           A and C check everything again. B reuses each `.olean` file whose
           module text and imports did not change.
  replay   a fresh check from the stored Lean files, with no cache.

Run it with the project interpreter:
  . ~/gmir/bin/env.sh; unset PYTHONPATH PYTHONHOME
  python3 -S region-core/scripts/transport_probe.py [--inputs chain5k,chain20k,diamonds50] [--repeat 2]

Work files go to ~/gmir/p2-work/transport. The result is results.json there.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
for _p in ("integration", "tests", "region-core/python"):
    if str(ROOT / _p) not in sys.path:
        sys.path.insert(0, str(ROOT / _p))

import region_fixtures as fx  # noqa: E402
import region_chunks  # noqa: E402
import region_compose  # noqa: E402
import region_program  # noqa: E402
from region_core.canon import canonical, loads  # noqa: E402
from test_region_compose import diamonds  # noqa: E402

WORK = Path.home() / "gmir/p2-work/transport"
BIN = ROOT / ".lake/build/bin/gmir"
AXIOMS = sorted(region_program.AXIOMS)
LONG = 60  # seconds. A measurement that takes this long runs once; a shorter one runs `--repeat` times.


class Failed(Exception):
    """A command failed. The message holds its exit status and the end of its output."""


# Inputs ---------------------------------------------------------------------------------------

def llc_pair(text, directory):
    """Write before.mir (no pass) and after.mir (the combiner) for one input module."""
    identity = json.loads((fx.FROZEN / "identity.json").read_text())
    (directory / "input.mir").write_text(text)
    for name, passes in (("before.mir", "none"), ("after.mir", fx.PASS)):
        run = subprocess.run(["llc", *identity["flags"], "input.mir", "-o", name, "-run-pass=" + passes],
                             cwd=directory, capture_output=True, text=True)
        if run.returncode:
            raise Failed(f"llc -run-pass={passes} failed ({run.returncode}): {run.stderr[-2000:]}")


def chain_texts(n, mask):
    """The long chain of tests/gmir/gen_chain.py. `mask` is the constant of the region in the middle."""
    run = subprocess.run([sys.executable, "-S", str(ROOT / "tests/gmir/gen_chain.py"), str(n)],
                         capture_output=True, text=True)
    if run.returncode:
        raise Failed("gen_chain.py failed: " + run.stderr[-2000:])
    text = run.stdout
    if mask != 15:
        assert text.count("G_CONSTANT i32 15") == 1
        text = text.replace("G_CONSTANT i32 15", f"G_CONSTANT i32 {mask}")
    return text


def diamond_pair(n, edit):
    """`n` diamonds. With `edit`, the join of the middle diamond subtracts in place of adding,
    on both sides. One shared instruction changes. The regions stay the same."""
    pair = [diamonds(n, new) for new in (False, True)]
    if edit:
        for lines in pair:
            at = lines.index(f"bb.{3 * (n // 2) + 3}:")
            assert " = G_ADD " in lines[at + 2]
            lines[at + 2] = lines[at + 2].replace(" = G_ADD ", " = G_SUB ")
    return pair


INPUTS = {
    # name: (kind, size). The size of a chain is the N of gen_chain.py: 2N + 8 instructions.
    "chain5k": ("chain", 2500),
    "chain20k": ("chain", 10000),
    "chain50k": ("chain", 25000),
    "diamonds50": ("diamonds", 50),
}


def state():
    """The commit and a hash of the uncommitted changes of the checkout. Other sessions may edit it.
    A copy made by `git archive` has no .git: its file .snapshot names the commit."""
    if (ROOT / ".snapshot").exists():
        return "snapshot " + (ROOT / ".snapshot").read_text().strip()
    head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True).stdout.strip()
    diff = subprocess.run(["git", "diff", "HEAD"], cwd=ROOT, capture_output=True).stdout
    return f"{head[:12]}+{hashlib.sha256(diff).hexdigest()[:12]}"


def prepare(name, edited):
    """Run `gmir diff` once for this checkout state and keep its evidence. Return the evidence directory."""
    kind, size = INPUTS[name]
    directory = WORK / "inputs" / (name + ("-edit" if edited else ""))
    done = directory / "done"
    if done.exists():
        path, made = done.read_text().split("\n")
        if made == state():
            return Path(path)
    shutil.rmtree(directory, ignore_errors=True)
    directory.mkdir(parents=True)
    if kind == "chain":
        llc_pair(chain_texts(size, 7 if edited else 15), directory)
    else:
        for k, lines in enumerate(diamond_pair(size, edited)):
            (directory / ("before.mir", "after.mir")[k]).write_text(fx.module({"diamonds": lines}))
    # The function theorem of `gmir diff` is scheme A again. One second skips it: this script runs it.
    env = {**os.environ, "GMIR_LEAN_SECONDS": "1"}
    run = subprocess.run([str(BIN), "diff", "before.mir", "after.mir", "--forward", "--output", "out"],
                         cwd=directory, capture_output=True, text=True, env=env)
    (directory / "diff.log").write_text(run.stdout + run.stderr)
    if run.returncode:
        raise Failed(f"gmir diff failed ({run.returncode}), log {directory / 'diff.log'}")
    evidence, = (directory / "out/evidence").glob("*")
    done.write_text(f"{evidence}\n{state()}")
    return evidence


def load(evidence):
    """The composition document, the graphs and the certificates, as in tests/test_region_compose.py."""
    graphs = {s: loads((evidence / f"graph.{s}.json").read_bytes()) for s in ("old", "new")}
    records = loads((evidence / "instances.json").read_bytes())["instances"]
    jobs = {x["certificate"]: ((evidence / x["certificate"]).read_bytes(), (evidence / x["rewrite"]).read_bytes())
            for x in records}
    coverage = loads((evidence / "coverage.json").read_bytes())
    doc = region_compose.compose(graphs, coverage, records)
    return doc, graphs, jobs


# Running Lean ------------------------------------------------------------------------------------

_LEAN_PATH = []


def lean_path():
    """LEAN_PATH of `lake env`. The script calls `lean` directly so that each process is measured alone."""
    if not _LEAN_PATH:
        run = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, capture_output=True, text=True)
        if run.returncode or not run.stdout.strip():
            raise Failed("lake env printenv LEAN_PATH failed: " + run.stderr[-2000:])
        _LEAN_PATH.append(run.stdout.strip())
    return _LEAN_PATH[0]


def lean(path, *, olean=None, extra=None, log=None):
    """Run one Lean process. Return wall seconds, CPU seconds, peak RSS in MB and the output text."""
    # A module needs --root: its name is its path below the root, and -o needs the file inside it.
    argv = ["lean", str(path)] + (["--root=" + str(path.parent), "-o", str(olean)] if olean else [])
    env = {**os.environ, "LEAN_NUM_THREADS": os.environ.get("LEAN_NUM_THREADS", "4"),
           "LEAN_PATH": lean_path() + (":" + str(extra) if extra else "")}
    start = time.monotonic()
    proc = subprocess.Popen(argv, cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    # wait4 gives the usage of this one process. communicate() first, so the pipes do not fill.
    out, err = proc.communicate()
    wall = time.monotonic() - start
    usage = _usage.pop(proc.pid, None)
    text = out.decode(errors="replace") + err.decode(errors="replace")
    if log:
        Path(log).write_text(f"$ {' '.join(argv)}\n{text}")
    if proc.returncode:
        raise Failed(f"lean {path.name} failed ({proc.returncode}). Log {log}. Output: {text[:1600]}")
    return dict(wall=wall, cpu=usage["cpu"] if usage else None, rss=usage["rss"] if usage else None, out=text)


# Popen reaps the child itself. A small reaper keeps the usage of each child that it reaps.
_usage = {}
_real_wait = subprocess.Popen._try_wait


def _try_wait(self, wait_flags):
    try:
        pid, status, usage = os.wait4(self.pid, wait_flags)
    except ChildProcessError:
        return self.pid, 0
    if pid == self.pid:
        _usage[pid] = dict(cpu=usage.ru_utime + usage.ru_stime, rss=usage.ru_maxrss // 1024)
    return pid, status


subprocess.Popen._try_wait = _try_wait


def report(text):
    """The program echo and the axiom list that the trailer prints."""
    lines = [json.loads(x) for x in text.splitlines() if x.startswith("{")]
    echo = [x for x in lines if x.keys() == {"old", "new"}]
    axioms = [x for x in lines if len(x) == 1 and next(iter(x)) in ("composed", "compiled")]
    if len(echo) != 1 or len(axioms) != 1:
        raise Failed("missing program echo or axiom report")
    return echo[0], sorted(next(iter(axioms[0].values())))


def audit(text, sides, expect_compiled=False):
    """Check the echo against the projected graphs and the axioms against the three standard ones.
    Return the standard axioms and the number of other axioms (native_decide adds one per use)."""
    echo, axioms = report(text)
    for side in ("old", "new"):
        if canonical(echo[side]) != canonical(sides[side].echo()):
            raise Failed(f"Lean read a different {side} program")
    extra = [a for a in axioms if a not in AXIOMS]
    if not expect_compiled and extra:
        raise Failed(f"unexpected axioms {extra}")
    if expect_compiled and not all(".native_decide." in a for a in extra):
        raise Failed(f"unexpected axioms {extra}")
    return [a for a in axioms if a in AXIOMS], len(extra)


# Scheme B: the modules of integration/region_chunks.py ----------------------------------------

def build_modules(modules, directory, cache, jobs):
    """Compile the modules with `region_chunks.build` and measure each Lean process.
    Return the measurements and the output of the top module."""
    directory.mkdir(parents=True, exist_ok=True)
    usage = {}

    def runner(path, olean, root, timeout):
        try:
            row = lean(path, olean=olean, extra=root, log=root / (path.stem + ".log"))
        except Failed as exc:
            return 1, str(exc)
        usage[path.stem] = row
        return 0, row["out"]
    start = time.monotonic()
    rows, out = region_chunks.build(modules, directory, cache, timeout=86400, jobs=jobs, runner=runner)
    wall = time.monotonic() - start
    built = [n for n in modules if not rows[n]["reused"]]
    stats = {n: dict(reused=rows[n]["reused"], **{k: usage[n][k] for k in ("wall", "cpu", "rss")} if n in usage else {})
             for n in modules}
    return dict(wall=wall, rss=max(usage[n]["rss"] for n in built), cpu=sum(usage[n]["cpu"] for n in built),
                serial=sum(usage[n]["wall"] for n in built), built=built,
                reused=[n for n in modules if rows[n]["reused"]], modules=stats), out


# Measurements --------------------------------------------------------------------------------

def scheme_single(source, sides, path, compiled, repeat):
    """Run one file `repeat` times. Return the list of runs."""
    path.write_text(source)
    runs = []
    for k in range(repeat):
        row = lean(path, log=path.with_suffix(f".{k}.log"))
        axioms, native = audit(row["out"], sides, expect_compiled=compiled)
        runs.append(dict(wall=row["wall"], cpu=row["cpu"], rss=row["rss"], axioms=axioms, nativeAxioms=native))
        if row["wall"] >= LONG:
            break
    return runs


def scheme_modules(modules, sides, directory, repeat, jobs, cache=None):
    """Build all modules from nothing `repeat` times. Return the list of runs."""
    runs = []
    for k in range(repeat):
        target = directory / f"run{k}"
        shutil.rmtree(target, ignore_errors=True)
        row, out = build_modules(modules, target, cache if k == 0 else None, jobs)
        row["axioms"], row["nativeAxioms"] = audit(out, sides)
        runs.append(row)
        if row["wall"] >= LONG:
            break
    return runs


def compact(row):
    keep = ("wall", "cpu", "rss", "serial", "built", "nativeAxioms")
    return {k: (round(v, 1) if isinstance(v, float) else v) for k, v in row.items() if k in keep}


def probe(name, repeat, count, jobs):
    base_doc, graphs, certs = load(prepare(name, False))
    edit_doc, edit_graphs, edit_certs = load(prepare(name, True))
    directory = WORK / name
    shutil.rmtree(directory, ignore_errors=True)
    directory.mkdir(parents=True)
    kernel, sides, theorem = region_program.render(base_doc, graphs, certs)
    kernel_edit, sides_edit, theorem_edit = region_program.render(edit_doc, edit_graphs, edit_certs)
    compiled, _, theorem_c = region_program.render(base_doc, graphs, certs, compiled=True)
    compiled_edit, _, _ = region_program.render(edit_doc, edit_graphs, edit_certs, compiled=True)
    if not theorem == theorem_c == theorem_edit:
        raise Failed("the three renderings state different theorems")
    changed = sum(x != y for x, y in zip(kernel.splitlines(), kernel_edit.splitlines()))
    result = dict(input=name, theorem=theorem, stateBefore=state(), blocks=len(sides["old"].blocks), leanBytes=len(kernel.encode()),
                  instructions={s: sum(len(b[0]) for b in p.blocks) for s, p in sides.items()},
                  editChangedLines=changed)

    # A and C. The incremental case is the whole edited file again: nothing is reused.
    for label, text, text_edit, flag in (("A", kernel, kernel_edit, False), ("C", compiled, compiled_edit, True)):
        full = scheme_single(text, sides, directory / f"{label}.lean", flag, repeat)
        incr = scheme_single(text_edit, sides_edit, directory / f"{label}-edit.lean", flag, repeat)
        # Replay: a copy of the stored file, checked again by a new process.
        (directory / "store").mkdir(exist_ok=True)
        shutil.copy(directory / f"{label}.lean", directory / "store" / f"{label}.lean")
        replay = scheme_single(text, sides, directory / "store" / f"{label}.lean", flag, repeat)
        result[label] = dict(full=full, incr=incr, replay=replay)
        print(json.dumps({name: {label: {k: [compact(r) for r in v] for k, v in result[label].items()}}}), flush=True)

    # B. The first full build fills a content-addressed cache of .olean files. The edited
    # input then builds from a copy of that cache: only modules whose text or imports changed
    # rebuild. Replay builds every module again from the stored .lean files with no cache.
    cuts = region_chunks.plan(kernel, len(kernel) // count)
    modules = region_chunks.split(kernel, cuts)
    edit_modules = region_chunks.split(kernel_edit, cuts)
    chunks = [n for n in modules if n.startswith("FnChunk_")]
    shape = dict(chunks=len(chunks), cuts=cuts, chunkBytes=[len(modules[n]) for n in chunks])
    cache = directory / "B-cache"
    full = scheme_modules(modules, sides, directory / "B", repeat, jobs, cache)
    incr = []
    for k in range(repeat):
        copy = directory / f"B-cache-copy{k}"
        shutil.rmtree(copy, ignore_errors=True)
        shutil.copytree(cache, copy)
        target = directory / f"B-edit{k}"
        shutil.rmtree(target, ignore_errors=True)
        row, out = build_modules(edit_modules, target, copy, jobs)
        row["axioms"], row["nativeAxioms"] = audit(out, sides_edit)
        incr.append(row)
        if row["wall"] >= LONG:
            break
    stored = {n: (directory / "B/run0" / (n + ".lean")).read_text() for n in modules}
    replay = scheme_modules(stored, sides, directory / "B-replay", repeat, jobs)
    result["B"] = dict(full=full, incr=incr, replay=replay, shape=shape,
                       changedModules=[n for n in edit_modules if modules.get(n) != edit_modules[n]])
    print(json.dumps({name: {"B": {k: [compact(r) for r in v] for k, v in result["B"].items()
                                   if k in ("full", "incr", "replay")}}}), flush=True)

    # The statement, the trailer, the programs and every declaration of A are in B.
    # The axioms of A and B are the three standard ones in every run.
    in_b = region_chunks.statements([x for text in modules.values() for x in text.splitlines()])
    in_a = region_chunks.statements(kernel.partition("namespace Composition\n")[2]
                                    .partition("end Composition\n")[0].splitlines())
    trailer = kernel.partition("end Composition\n")[2]
    axioms = {s: sorted({tuple(r["axioms"]) for k in ("full", "incr", "replay") for r in result[s][k]})
              for s in "ABC"}
    result["check"] = dict(
        declarationsOfAInB=in_a <= in_b, extraInB=sorted(x[:60] for x in in_b - in_a),
        trailerMatch=modules[region_chunks.TOP].endswith("\n" + trailer) and kernel.endswith(trailer),
        axiomsA=[list(x) for x in axioms["A"]], axiomsB=[list(x) for x in axioms["B"]],
        axiomsC=[list(x) for x in axioms["C"]],
        nativeAxiomsC=sorted({r["nativeAxioms"] for k in ("full", "incr", "replay") for r in result["C"][k]}))
    result["check"]["match"] = (axioms["A"] == axioms["B"] == [tuple(AXIOMS)] and in_a <= in_b
                                and result["check"]["trailerMatch"])
    result["stateAfter"] = state()
    if not result["check"]["match"]:
        raise Failed(f"scheme B does not match scheme A: {result['check']}")
    return result


def machine():
    mem = next(x for x in Path("/proc/meminfo").read_text().splitlines() if x.startswith("MemTotal"))
    cpu = next((x.split(":", 1)[1].strip() for x in Path("/proc/cpuinfo").read_text().splitlines()
                if x.startswith("model name")), "unknown")
    lean_version = subprocess.run(["lean", "--version"], capture_output=True, text=True).stdout.strip()
    return dict(cpus=os.cpu_count(), memTotal=mem.split(":", 1)[1].strip(), cpu=cpu, lean=lean_version,
                load=os.getloadavg(), leanThreads=os.environ.get("LEAN_NUM_THREADS", "4"))


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--inputs", default="chain5k,chain20k,diamonds50")
    parser.add_argument("--repeat", type=int, default=2)
    parser.add_argument("--modules", type=int, default=8, help="about this many chunk modules in scheme B")
    parser.add_argument("--jobs", type=int, default=4, help="chunk modules built at the same time in scheme B")
    parser.add_argument("--output", type=Path, default=WORK / "results.json")
    args = parser.parse_args()
    WORK.mkdir(parents=True, exist_ok=True)
    results = dict(machine=machine(), modules=args.modules, jobs=args.jobs, repeat=args.repeat, inputs=[])
    for name in args.inputs.split(","):
        results["inputs"].append(probe(name, args.repeat, args.modules, args.jobs))
        results["machineAfter"] = dict(load=os.getloadavg())
        args.output.write_text(json.dumps(results, indent=1, default=str))
    print("results:", args.output)


if __name__ == "__main__":
    main()
