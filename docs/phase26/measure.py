#!/usr/bin/env python3
"""Run the Phase 2.6 corpus or the performance workloads with one lean-gmir checkout.

    measure.py corpus CHECKOUT CORPUS OUT [--jobs N] [--replay] [--only NAME..]
    measure.py perf CHECKOUT OUT [--repeat N] [--only NAME..]

The same script runs the baseline and the current tree, so the inputs and the measurements are the same. CHECKOUT is a
built tree, CORPUS has a directory with before.mir and after.mir for each fixture, and OUT is a new directory outside
the checkouts' sources. The script writes OUT/<name>/ (the evidence of the run), OUT/<name>.log and OUT/runs.json.
Use docs/phase26/report.py to compare two runs.

Each command holds one slot of tests/slots.py, so the runs and the tests share one limit. The time of a command does not
contain the wait for the slot.

Peak memory is the largest resident size of one process of the command, from its `rusage`. It is not a sum.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import resource
import subprocess
import sys

HERE = Path(__file__).resolve()
sys.path.insert(0, str(HERE.parents[2] / "tests"))
from slots import slot  # noqa: E402
WRAP = ("import json, resource, subprocess, sys, time\n"
        "start = time.monotonic()\ncode = subprocess.call(sys.argv[2:])\n"
        "u = resource.getrusage(resource.RUSAGE_CHILDREN)\n"
        "json.dump(dict(seconds=round(time.monotonic() - start, 2), cpu=round(u.ru_utime + u.ru_stime, 2), "
        "peakKB=u.ru_maxrss, code=code), open(sys.argv[1], 'w'))\n")


class Runs:
    def __init__(self, checkout, out):
        self.checkout, self.out, self.rows = checkout.resolve(), out.resolve(), {}
        self.out.mkdir(parents=True)
        (self.out / "usage").mkdir()

    def __call__(self, name, *args, output=True, env=None):
        """Run one command. `name` is also the name of its output directory."""
        usage, target = self.out / "usage" / (name + ".json"), self.out / name
        with slot(), (self.out / (name + ".log")).open("wb") as log:
            subprocess.run([sys.executable, "-I", "-c", WRAP, usage, ".lake/build/bin/gmir", *map(str, args),
                            *(["--output", str(target)] if output else [])], cwd=self.checkout, stdout=log,
                           stderr=subprocess.STDOUT, env={**os.environ, **(env or {})})
        row = json.loads(usage.read_text())
        if output and (target / "report.json").is_file():
            row["counts"] = json.loads((target / "report.json").read_text()).get("counts")
        if args[0] == "replay":
            found = [x for x in (self.out / (name + ".log")).read_text(errors="replace").splitlines() if x.startswith("{")]
            row["replay"] = json.loads(found[-1]).get("status") if found else None
        self.rows[name] = row
        print(name, json.dumps(row), flush=True)
        return row

    def finish(self, **facts):
        rev = self.checkout / ".revision"
        revision = rev.read_text().strip() if rev.is_file() else subprocess.run(
            ["git", "describe", "--always", "--dirty", "--abbrev=40"], cwd=self.checkout, capture_output=True, text=True).stdout.strip()
        doc = dict(facts, checkout=revision, cpus=os.cpu_count(), load=os.getloadavg(), runs=self.rows)
        (self.out / "runs.json").write_text(json.dumps(doc, indent=1, sort_keys=True) + "\n")


def corpus(args):
    run = Runs(args.checkout, args.out)
    pairs = sorted(p.parent for p in args.corpus.glob("*/before.mir") if (p.parent / "after.mir").is_file())
    pairs = [p for p in pairs if not args.only or p.name in args.only]
    if not pairs:
        sys.exit("no pair in " + str(args.corpus))
    with ThreadPoolExecutor(args.jobs) as pool:
        def pair(p):
            run(p.name, "diff", p / "before.mir", p / "after.mir", "--forward")
            if args.replay:
                run(p.name + ".replay", "replay", "--evidence", run.out / p.name, "--strict", output=False)
        list(pool.map(pair, pairs))
    run.finish(kind="corpus", jobs=args.jobs, pairs=len(pairs))


def workloads():
    """Name to {function: (old lines, new lines)}. The text is fixed here, so both checkouts get the same input."""
    import bit_cases
    import choice_flows
    import fact_cases
    import join_cases
    import legal_mir
    import region_fixtures as fx
    import test_multi_result
    import vector_ops_cases
    from test_region_compose import diamonds
    from test_regions import cases, chain
    old = cases()

    def some(table, *names):
        return {n: table[n][:2] for n in names}
    flags = fx.block("%a = nsw G_ADD %x, #1\n%r = nuw G_MUL %a, #4", "%r"), fx.block("%a = G_ADD %x, #1\n%r = G_SHL %a, #2", "%r")
    pairs = dict(
        small={"f": old["two_adjacent"]},
        flags={"f": flags},
        choices=some(choice_flows.build(), "c09_zext_wide", "c18_multi_region"),
        results=some(test_multi_result.cases(), *list(test_multi_result.cases())[:2]),
        bits=some(bit_cases.build(), "unmerge_merge_i64", "insert_extract"),
        blocks={"f": (diamonds(2, False), diamonds(2, True))},
        loop={"f": old["count_mask"]},
        large={"f": chain(512, lambda k: 15)})
    texts = {n: tuple(fx.module({f: p[k] for f, p in group.items()}) for k in (0, 1)) for n, group in pairs.items()}
    # Forms of Phase 2.7. An older checkout has no verdict for them, so its time is no baseline.
    facts = some(fact_cases.build(), "extend_ult_128") | some(join_cases.build(), "join_and_63", "join_umin_63")
    vectors = some(vector_ops_cases.build(), "c10_add", "c12_ult", "c15_round_trip")
    texts |= {n: tuple(make({f: p[k] for f, p in group.items()}) for k in (0, 1)) for n, make, group in (
        ("facts", legal_mir.module, facts), ("vectors", legal_mir.declared, vectors))}
    return texts


def perf(args):
    run = Runs(args.checkout, args.out)
    for name, texts in workloads().items():
        if args.only and name not in args.only:
            continue
        for side, text in zip(("before", "after"), texts):
            (run.out / f"{name}.{side}.mir").write_text(text)
        files = [run.out / f"{name}.{side}.mir" for side in ("before", "after")]
        for k in range(args.repeat):
            run(f"{name}-{k}", "diff", *files, "--forward")
        run(f"{name}-replay", "replay", "--evidence", run.out / f"{name}-0", "--strict", output=False)
        if name == "large":
            env = {"GMIR_CHUNK_CACHE": str(run.out / "chunks"), "GMIR_CACHE": str(run.out / "cache")}
            run("incremental-cold", "diff", *files, "--forward", env=env)
            for k in range(args.repeat):
                run(f"incremental-warm-{k}", "diff", *files, "--forward", env=env)
    run.finish(kind="perf", repeat=args.repeat)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(required=True)
    for name, function in dict(corpus=corpus, perf=perf).items():
        p = sub.add_parser(name)
        p.set_defaults(run=function)
        p.add_argument("checkout", type=Path)
        if name == "corpus":
            p.add_argument("corpus", type=Path)
            p.add_argument("--jobs", type=int, default=6)
            p.add_argument("--replay", action="store_true", help="also give each output to strict replay")
        else:
            p.add_argument("--repeat", type=int, default=3)
        p.add_argument("out", type=Path)
        p.add_argument("--only", nargs="+")
    args = ap.parse_args()
    if args.out.exists():
        ap.error(f"{args.out} exists")
    # A long expression makes deep Lean terms.
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    if soft != resource.RLIM_INFINITY and (hard == resource.RLIM_INFINITY or hard >= 1 << 26):
        resource.setrlimit(resource.RLIMIT_STACK, (max(soft, 1 << 26), hard))
    args.run(args)


if __name__ == "__main__":
    main()
