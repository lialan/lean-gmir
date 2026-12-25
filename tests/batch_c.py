#!/usr/bin/env python3
"""Acceptance batch C of Phase 2.7: the cases 27C01 to 27C20 in one run of the product and of strict replay.

    python3 -B -S tests/batch_c.py inputs IN --llc LLC                      IN must not exist
    python3 -B -S tests/verdicts.py commands IN COMMANDS.json --replay      then run the commands (tests/verdicts.py `record`)
    python3 -B -S tests/batch_c.py check IN OUT READ                        compare the output with LEDGER and with the record
    python3 -B -S tests/batch_c.py record IN OUT READ                       write docs/phase27/batch-c.json and batch-c.md

`inputs` writes the pairs of the case tables in MODULES, the boundary cases (27C19), the input of the two real
passes and the variants of their snapshots (vector_passes.py). llc makes these snapshots. LEDGER has the expected result of
each case before the run. `inputs` fails if MachineVerifier of LLC rejects a file. The forms of `illegal` have files of their own,
and it must reject each of these functions because of its form.
`check` and `record` start no command of the product and write nothing into OUT. The reader is that of batch A
(`batch_a.read_cases`), and these are faults too:

- the input of a refutation is no counterexample in the interpreters of the tests, which read only the MIR text;
- a variant of a real pass is refuted for another lane than the changed one, or this lane has no defined value;
- a variant differs from the capture of the product in more than its one change (`vector_passes.differences`).

READ/cases.json has each claim with the digests of its input and of its manifest. For a variant of a real pass it also has
all observed lanes of both sides (27C18).
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import batch_a
import batch_results
import flag_cases
from flag_cases import OPEN, PROVED, REFUTED, VALID
import legal_mir
import region_fixtures as fx
import register_view_cases
import vector_cases
import vector_flow_cases
import vector_ops_cases
import vector_passes

RECORD = fx.ROOT / "docs/phase27/batch-c.json"
AUDIT = "RegionVectors"
GROUP = 14      # The pairs of one command.
MODULES = dict(vectors=vector_cases, lanes=vector_ops_cases, flow=vector_flow_cases, views=register_view_cases, scalars=flag_cases)
# The class whose test compares the results of a table with an interpreter.
CHECKS = dict(vectors="test_vector", lanes="test_vector_ops", flow="test_vector_flow", views="test_register_views", scalars="test_flags")
REAL = {f"real_{n}": PROVED for n in vector_passes.CHANGED} | {f"real_{n}": x for n, x in vector_passes.UPSTREAM_CASES.items()} | {
    f"mutant_{n}": REFUTED for n in vector_passes.VARIANTS}
OPS = "test_vector_ops.Production."
# ID -> the cases, the theorems of tests/RegionVectors.lean, and the tests that show a refusal.
LEDGER = {
    "27C01": dict(cases=r"c01_\w+ phi_\w+ lane_to_part\w*", theorems="GMIR.VectorOp.lower_sound GMIR.Lanes.extract_lane"),
    "27C02": dict(cases=r"c02_\w+ splat_trunc\w*", theorems="GMIR.VectorOp.lower_sound"),
    "27C03": dict(cases=r"c03_\w+ splat(?!_trunc)\w*", theorems="GMIR.Lanes.freeze_splat_to_splat_freeze GMIR.Lanes.splat_freeze_to_freeze_splat"),
    "27C04": dict(cases=r"c04_\w+ parts_to_whole\w*", theorems="GMIR.Lanes.subvector_concat"),
    "27C05": dict(cases=r"c05_\w+ index_\w+", theorems="GMIR.Lanes.extract_insert GMIR.Lanes.extract_insert_other"),
    "27C06": dict(cases=r"c06_\w+", theorems="GMIR.Lanes.extract_outside", refusals="test_vector.Import"),
    "27C07": dict(cases=r"c07_\w+", theorems="GMIR.Lanes.subvector_insert GMIR.Lanes.insertSubvector_outside", refusals="test_vector.Import"),
    "27C08": dict(cases=r"c08_\w+", theorems="GMIR.Lanes.shuffle_shuffle"),
    "27C09": dict(cases=r"c09_\w+", theorems="GMIR.Lanes.shuffle_undef", refusals="test_vector.Import"),
    "27C10": dict(cases=r"c10_\w+ each_\w+ two_(?!exits)\w+ \w*anyext\w*", theorems="GMIR.LaneOp.lower_sound GMIR.LaneOp.lower_traps GMIR.LanePair.lower_sound",
                  refusals=OPS + "test_an_opcode_without_a_fixed_meaning_has_no_proof"),
    "27C11": dict(cases=r"c11_\w+ division_\w+", theorems="GMIR.LaneOp.lower_sound GMIR.LaneOp.lower_traps"),
    "27C12": dict(cases=r"c12_\w+", theorems="GMIR.LaneOp.lower_sound", refusals="test_vector_ops.Import"),
    "27C13": dict(cases=r"c13_\w+ fact_\w+", theorems="GMIR.LaneOp.lower_sound GMIR.Program.refines_of_factBlocks"),
    "27C14": dict(cases=r"c14_\w+ wide_\w+", theorems="GMIR.Reduction.lower_sound GMIR.Lanes.reduce_perm GMIR.Lanes.reduce_poison"),
    "27C15": dict(cases=r"c15_\w+ vector_to_integer\w* integer_to_vector\w*",
                  theorems="GMIR.Cast.lower_sound GMIR.Lanes.round_trip GMIR.Lanes.round_trip_poison"),
    "27C16": dict(cases=r"c16_\w+", theorems="GMIR.Cast.lower_sound", refusals=OPS + "test_a_big_endian_module_has_no_claim"),
    "27C17": dict(cases=r"fact_\w+ choice_\w+ both_\w+ two_exits\w*",
                  theorems="GMIR.ChoiceProgram.refines_of_factBlocks GMIR.ChoiceProgram.Refines.reorder RegionVectors.splat_lanes_equal "
                           "RegionVectors.split_lanes_differ", refusals="test_vector_flow.Production"),
    "27C18": dict(cases=r"(real|mutant)_\w+", theorems="GMIR.Program.refines_of_factBlocks", refusals="test_vector_flow.Passes"),
    "27C19": dict(cases=r"(outside|names|alias|unmodeled)_\w+", theorems="", refusals="test_vector.Import test_vector_ops.Import"),
    # Each case of this table has only scalar values.
    "27C20": dict(cases="scalar:", theorems="GMIR.LaneOp.lower_sound", refusals="test_vector_flow.Scalar"),
}


def boundary_cases():
    """27C19 pairs, including the control with unchanged floating-point lanes."""
    return {**{f"outside_{n}": c[:2] for n, c in vector_flow_cases.outside().items() if not n.startswith("supported")},
            **{f"names_{n}": c[:2] for n, c in vector_cases.rejected().items()},
            **{f"alias_{n}": c[:2] for n, c in register_view_cases.aliased().items()},
            **{f"unmodeled_{n}": c[:2] for n, c in vector_ops_cases.unmodeled().items()}}


def illegal():
    """The cases of `boundary_cases` with a form that LLVM rejects: name -> what MachineVerifier says about each side, or None."""
    out = {f"outside_{n}": (c[2], c[2]) for n, c in vector_flow_cases.outside().items() if c[2]}
    return out | {"names_wide_index_lanes": ("Index type must match VectorIdxTy", None)}


def expectations():
    controls = {f"outside_{name}" for name in vector_flow_cases.CONTROLS}
    found = dict(REAL) | {name: PROVED if name in controls else OPEN for name in boundary_cases()}
    for module in MODULES.values():
        rows = {n: c[2] for n, c in module.build().items()}
        assert not found.keys() & rows.keys(), found.keys() & rows.keys()
        found |= rows
    return found


def migrated_cases(archived):
    """Require exactly the Bvec upgrades without changing the historical record."""
    previous = {
        "c02_overflow_is_lost": VALID,
        "c02_overflow_is_lost_back": VALID,
        "c10_packed_xor_i16": OPEN,
        "c10_packed_xor_i8": OPEN,
        "c10_packed_xor_i8_back": VALID,
        "c11_other_lane_back": VALID,
        "c15_round_trip_back": OPEN,
        "c15_rotate_is_shuffle_back": OPEN,
        "c16_high_half_is_lane_1_back": OPEN,
        "real_v2s16_undefhi": VALID,
        "real_v2s32_undefhi": VALID,
    }
    cases = dict(archived)
    for name, expected in previous.items():
        if archived.get(name, {}).get("expected") != expected:
            raise ValueError(f"{name}: expected {expected} in the batch C archive")
        kind = "ChoiceProgram" if name.startswith("real_") else "Program"
        cases[name] = dict(archived[name], expected=PROVED, status=PROVED, scope="Function", reason=None,
                           theorem=f"GMIR.{kind}.Refines Composition.old Composition.new")
    return cases


def cases_of(number, names):
    scalars = flag_cases.build().keys()
    if number == "27C20":
        return [n for n in names if n in scalars]
    return [n for n in names if n not in scalars and any(re.fullmatch(p, n) for p in LEDGER[number]["cases"].split())]


def unknown_names():
    """Each theorem of LEDGER that tests/RegionVectors.lean does not audit, and each test that does not exist."""
    audited = set(re.findall(r"^#print axioms (\S+)$", (fx.ROOT / f"tests/{AUDIT}.lean").read_text(), re.M))
    for number, x in LEDGER.items():
        yield from (f"{number}: no Lean test file audits {t}" for t in x["theorems"].split() if t not in audited)
        for test in x.get("refusals", "").split():
            module, *parts = test.split(".")
            text = (fx.ROOT / f"tests/{module}.py").read_text()
            if not all(re.search(rf"^ *(class|def) {p}\b", text, re.M) for p in parts):
                yield f"{number}: no test {test}"


def make_inputs(out, llc):
    out.mkdir(parents=True)
    jobs, places = {}, {}

    def pair(job, before, after, names):
        (out / job).mkdir()
        for side, text in (("before", before), ("after", after)):
            (out / job / f"{side}.mir").write_text(text)
        jobs[job] = dict(command=["diff", f"{job}/before.mir", f"{job}/after.mir", "--forward"])
        places.update({case: [job, name] for case, name in names.items()})

    def text(functions, kind):
        # The scalar table has the short form of the inputs.
        return legal_mir.declared({n: legal_mir.valid(x) for n, x in functions.items()} if kind == "scalars" else functions)
    bad, forms = illegal(), boundary_cases()
    tables = {k: m.build() for k, m in MODULES.items()} | dict(
        refused={n: c for n, c in forms.items() if n not in bad}, illegal={n: forms[n] for n in bad})
    for kind, cases in tables.items():
        names = list(cases)
        for k in range(0, len(names), GROUP):
            part = {n: cases[n] for n in names[k:k + GROUP]}
            pair(f"{kind}-{k // GROUP}", *(text({n: c[s] for n, c in part.items()}, kind) for s in (0, 1)), {n: n for n in part})
    # The real passes. A run without proofs gives the snapshots for the variants. llc writes the path of its input into them, so
    # they get another text there: equal inputs have equal files.
    places.update({f"real_{n}": ["real", f"{x[0]}:functions:{n}"] for n, x in vector_passes.CHANGED.items()})
    places.update({f"real_{n}": ["upstream", f"0:functions:{n}"] for n in vector_passes.UPSTREAM_CASES})
    for job, source, runs in (("real", vector_passes.INPUT, {0: vector_passes.LEGALIZER, 1: vector_passes.COMBINER}),
                              ("upstream", vector_passes.UPSTREAM, {0: vector_passes.POSTLEGALIZER})):
        (out / f"{job}.mir").write_bytes(source.read_bytes())
        jobs[job] = dict(command=["pass", f"{job}.mir", "--llc", llc])
        with tempfile.TemporaryDirectory() as tmp:
            raw = Path(tmp).resolve() / "raw"
            run = subprocess.run([".lake/build/bin/gmir", "pass", str(source), "--llc", llc, "--diff-only", "--output", str(raw)],
                                 cwd=fx.ROOT, capture_output=True, text=True)
            if run.returncode:
                raise SystemExit(run.stdout + run.stderr)
            for number, k in runs.items():
                sides = ((raw / f"{number}-{side}.mir").read_text().replace(str(raw), "OUTPUT") for side in ("base", "head"))
                pair(f"mutant-{k}", *vector_passes.variant(k, *sides), {f"mutant_{n}": n for n, x in vector_passes.VARIANTS.items() if x[0] == k})
    if missed := legal_mir.unnoticed(llc):
        raise SystemExit(f"MachineVerifier gives a wrong answer for {missed}")
    for name, reasons in bad.items():
        for lines, reason in zip(forms[name], reasons, strict=True):
            said = legal_mir.errors(llc, text({name: lines}, "illegal"))
            found = {None} if said is None else set(re.findall(r"^\*\*\* Bad machine code: (.*?) \*\*\*$", said, re.M))
            if found != {reason}:
                raise SystemExit(f"{name}: expected the error {reason!r} of MachineVerifier, got {found}")
    legal = {str(p.relative_to(out)): p.read_text() for p in sorted(out.rglob("*.mir")) if not p.parent.name.startswith("illegal-")}
    with ThreadPoolExecutor(8) as pool:
        found = {n: x for n, x in zip(legal, pool.map(lambda x: legal_mir.errors(llc, x), legal.values()), strict=True) if x}
    for n, x in found.items():
        print(f"FAIL MachineVerifier rejects {n}:\n{x[:3000]}", file=sys.stderr)
    if found or not legal:
        raise SystemExit("an input is no MIR that LLVM accepts")
    (out / "jobs.json").write_text(json.dumps(jobs, indent=1) + "\n")
    (out / "cases.json").write_text(json.dumps(places, indent=1) + "\n")
    print(len(places), "cases,", len(jobs), "commands. MachineVerifier accepts the", len(legal), "MIR files with legal forms and rejects the",
          len(bad), "cases with an illegal one")


def interpreted(kind, rows):
    """The test of one table that compares its results with an interpreter, on the rows of this run. Return the fault or None.

    `rows` is case -> the input of its refutation. The test reads the case table and these inputs only.
    """
    module = __import__(CHECKS[kind])
    test = module.Production("test_the_verdicts_agree_with_langref")
    test.cases = MODULES[kind].build()
    test.rows = {n: dict(function=dict(inputs=x)) for n, x in rows.items()}
    try:
        test.debug()
    except AssertionError as error:
        return f"{kind}: the interpreter does not agree: {str(error)[:600]}"


def measure(args):
    """The row of each case, and each fault as text."""
    expected = expectations()
    rows, wrong, answers = batch_a.read_cases(args, expected)
    wrong += unknown_names()
    if not answers:
        return rows, wrong
    if not wrong:       # Else a refutation can have no input.
        with ProcessPoolExecutor(len(MODULES)) as pool:
            wrong += filter(None, pool.map(interpreted, MODULES, [{n: rows[n]["inputs"] for n in m.build()} for m in MODULES.values()]))
    for name, (k, *_, changed) in vector_passes.VARIANTS.items():
        job, number = ("upstream", 0) if k == vector_passes.POSTLEGALIZER else ("real", k)
        captured, given = ([(folder / f"{side}.mir").read_text() for side in sides] for folder, sides in (
            (args.outputs / job / "out", (f"{number}-base", f"{number}-head")), (args.inputs / f"mutant-{k}", ("before", "after"))))
        wrong += vector_passes.differences(name, captured, given)
        row = rows.get(f"mutant_{name}")
        if row is None or row["status"] != REFUTED:
            continue
        sides = [vector_passes.functions_of((args.inputs / f"mutant-{k}/{s}.mir").read_text())[name] for s in ("before", "after")]
        old, new = vector_passes.lanes(sides, row["inputs"])
        row["lanes"] = dict(old=old, new=new, wrong=vector_passes.wrong(old, new))
        if row["lanes"]["wrong"] != changed:
            wrong.append(f"mutant_{name}: the wrong lanes are {row['lanes']}, and the change is in {changed}")
    for job, cuts in (("real", vector_passes.RUNS), ("upstream", vector_passes.UPSTREAM_RUNS)):
        if batch_a.passes(args.outputs, job) != cuts:
            wrong.append(f"{job}: the capture is from other passes")
    named = {number: cases_of(number, expected) for number in LEDGER}
    wrong += [f"{number}: no case" for number, x in named.items() if not x]
    if lost := expected.keys() - {n for x in named.values() for n in x}:
        wrong.append(f"no acceptance ID has the cases {sorted(lost)}")
    return rows, wrong


def document(rows):
    ledger = {n: dict(cases=cases_of(n, rows), theorems=x["theorems"].split(), refusals=x.get("refusals", "").split()) for n, x in LEDGER.items()}
    for x in ledger.values():
        x.update(outcomes=batch_a.outcomes(x, rows), scope="production function", state=None)
    cases = batch_a.stable(rows)
    for n, r in rows.items():
        if "lanes" in r:
            cases[n]["lanes"] = r["lanes"]
    return dict(batch="C", tool="tests/batch_c.py", evidence="tests/batch_c.py `inputs`, tests/verdicts.py `record --replay`",
                scope="Production function, one direction (the new program refines the old one), with strict replay", ledger=ledger, cases=cases)


def table(doc):
    out = ["# Acceptance batch C of Phase 2.7", "",
           "[batch_c.py](../../tests/batch_c.py) makes this file from [batch-c.json](batch-c.json). Nobody edits it.",
           "The state column gives the reference for the named tests and Lean files. See [stage D](acceptance.md#post-p0-candidate) for the current run.",
           "[vectors.md](vectors.md), [vector-operations.md](vector-operations.md) and [vector-flow.md](vector-flow.md) explain the",
           "cases. Each result has the scope of the production function, and strict replay accepted it. The record has the names of",
           "all cases. This table has their numbers.", "",
           "P is a function proof, R is a refutation, G is a refusal, T is a general theorem and I is the captured run.",
           "`batch_c.py check` decides P, R and I. T needs [RegionVectors.lean](../../tests/RegionVectors.lean), and G needs the",
           "named tests. In 27C19 the control with unchanged floating-point lanes has a proof. The other cases have no claim.",
           f"MachineVerifier accepts every input except the {len(illegal())} illegal pairs of 27C19. `batch_c.py inputs` checks each diagnostic.", "",
           "| ID | State | Outcomes | Proved | Refuted | No verdict | Theorems | Refusals |", "|" + " --- |" * 8]
    for number, x in doc["ledger"].items():
        states = Counter(doc["cases"][n]["status"] for n in x["cases"])
        numbers = states[PROVED], states[REFUTED], sum(states.values()) - states[PROVED] - states[REFUTED]
        out.append(f"| {number} | {x['state']} | {x['outcomes']} | " + " | ".join(
            [*map(str, numbers), *(", ".join(f"`{n}`" for n in x[k]) or "-" for k in ("theorems", "refusals"))]) + " |")
    out += ["", "## The real passes (27C18)", "",
            "The captures are from [vectors.mir](../../tests/codegen/vectors.mir) and from an untouched test of LLVM at the model pin,",
            f"[{vector_passes.UPSTREAM.name}](../../tests/codegen/{vector_passes.UPSTREAM.name}).",
            "Each variant has one changed lane. A change of the new side leaves the captured source as it is. Each variant of the",
            "LLVM test is such a change. The lanes are those of the interpreter of the tests for the input of the refutation.", "",
            "| Variant | Changed side | Input | Lanes of the old side | Lanes of the new side | Wrong lane |", "|" + " --- |" * 6]
    sides = dict(head="new", base="old", both="both")
    for n, x in doc["cases"].items():
        if "lanes" in x:
            given = ", ".join(f"`{k}` = {v}" for k, v in x["inputs"].items())
            where = sides[vector_passes.VARIANTS[n.removeprefix("mutant_")][1]]
            out.append(f"| `{n}` | {where} | {given} | {x['lanes']['old']} | {x['lanes']['new']} | {x['lanes']['wrong']} |")
    count = Counter(x["status"] for x in doc["cases"].values())
    facts = sum(x["contexts"] > 0 for x in doc["cases"].values())
    out += ["", f"{len(doc['cases'])} cases: " + ", ".join(f"{n} {s}" for s, n in sorted(count.items())) +
            f". {facts} function theorems use a contextual statement."]
    return "\n".join(out) + "\n"


def settled(rows, folders):
    """The record, with the state of each ID from the logs of the tests. Without them an ID that names a test is NOT RUN."""
    return batch_results.fill(document(rows), folders, "refusals", (AUDIT,))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("inputs")
    p.add_argument("inputs", type=Path)
    p.add_argument("--llc", required=True)
    for name in ("check", "record"):
        p = sub.add_parser(name)
        for x in ("inputs", "outputs", "read"):
            p.add_argument(x, type=Path)
        p.add_argument("--record", type=Path, default=RECORD)
        p.add_argument("--tests", type=Path, nargs="*", default=[], help="directories with the logs of the named tests and Lean files")
    args = parser.parse_args()
    if args.command == "inputs":
        make_inputs(args.inputs, args.llc)
        return 0
    rows, wrong = measure(args)
    args.read.mkdir(parents=True, exist_ok=True)
    (args.read / "cases.json").write_text(json.dumps(rows, indent=1, sort_keys=True) + "\n")
    if not wrong and args.command == "record":
        doc = settled(rows, args.tests)
        args.record.write_text(json.dumps(doc, indent=1, sort_keys=True) + "\n")
        args.record.with_suffix(".md").write_text(table(doc))
    elif args.command == "check":
        saved = json.loads(args.record.read_text())
        now = settled(rows, args.tests) if rows else {}
        if rows and args.record.resolve() == RECORD:
            import batch_d
            wrong += batch_d.compare_batch(saved, now, migration=True, logs=args.tests)
        else:
            wrong += batch_results.faults(saved, now, args.tests)
    for x in wrong:
        print("FAIL", x[:1500])
    print(f"batch C: {len(rows)} cases, {len(wrong)} faults")
    return bool(wrong)


if __name__ == "__main__":
    sys.exit(main())
