#!/usr/bin/env python3
"""Acceptance batch A of Phase 2.7: the cases 27A01 to 27A18 in one run of the product and of strict replay.

    python3 -B -S tests/batch_a.py inputs IN --llc LLC                      IN must not exist
    python3 -B -S tests/verdicts.py commands IN COMMANDS.json --replay      then run the commands (tests/verdicts.py `record`)
    python3 -B -S tests/batch_a.py check IN OUT READ                        compare the output with LEDGER and with the record
    python3 -B -S tests/batch_a.py record IN OUT READ                       write docs/phase27/batch-a.json and batch-a.md

`inputs` writes the pairs of fact_cases.py, join_cases.py and context_choice_cases.py, the input of the real combiner and the
variants of its two snapshots (combiner_cases.py). llc makes these snapshots. LEDGER has the expected result of each case
before the run. legal_mir.py gives the snapshots, and `inputs` fails if MachineVerifier of LLC rejects one of the MIR files.
`check` and `record` start no command of the product and write nothing into OUT. They fail in these cases:

- a case has another result than LEDGER says, or no result, or an answer belongs to no case;
- a claim has no evidence of its own that strict replay accepted (`verdicts.faults`);
- the input of a refutation is no counterexample in the interpreter of the tests, which reads only the MIR text;
- the change of the real combiner is proved without a fact of the code before the region.

READ/cases.json has each claim with its theorem, the digests of its input and of its manifest, the contextual statements, and
with `--times DIR` the seconds of its command (`DIR/COMMAND.json` of the capture). The record in docs/ has the fields that do not depend on the checker files or on the run.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import batch_results
import combiner_cases
import context_choice_cases
import fact_cases
from flag_cases import OPEN, PROVED, REFUTED, VALID
import join_cases
import legal_mir
import region_fixtures as fx
import verdict
import verdicts

RECORD = fx.ROOT / "docs/phase27/batch-a.json"
TABLE = fx.ROOT / "docs/phase27/batch-a.md"
LEAN = ("RegionFacts", "RegionJoins")     # The Lean files that print the axioms of the theorems.
GROUP = 12      # The pairs of one command.
SHARED = ("real", "snapshots", "reachable", "mutant")     # The commands on the snapshots of the real pass.
MODULES = dict(facts=fact_cases, joins=join_cases, choices=context_choice_cases)
REAL = {**{f"real_{n}": PROVED for n in combiner_cases.USED},
        **{f"{kind}_{n}": REFUTED for kind in ("reachable", "mutant") for n in combiner_cases.USED}}
FREE = "test_facts.Production.test_lean_rejects_a_changed_fact"
# ID -> the cases of the function pipeline (P and R), the theorems (T) and the tests that show a refusal (G). The Lean files
# RegionFacts.lean and RegionJoins.lean print the axioms of each theorem, and `Meaning` of the two test modules reads them.
LEDGER = {
    "27A01": dict(cases="zext_and_255 zext_and_255_in_arm free_and_255 zext_and_127 zext_and_127_in_arm",
                  theorems="GMIR.InstsSimUnder.context", refusals=FREE),
    "27A02": dict(cases="sext_again sext_inreg_in_arm free_sext zext_then_sext zext_inreg_in_arm",
                  theorems="GMIR.InstsSimUnder.context", refusals=FREE),
    "27A03": dict(cases="or_again or_says_nothing_of_input known_bits_and_248 known_bits_and_240 known_bit_8_is_8 known_bit_4_is_0 "
                        "known_bit_16_is_0 known_bit_16_is_16 two_masks_15 two_masks_31", theorems="GMIR.InstsSimUnder.context"),
    "27A04": dict(cases="extend_ult_128 extend_ult_129 extend_sgt_minus_1 extend_slt_0", theorems="GMIR.Context.given_holds"),
    "27A05": dict(cases="wrap_250_255 wrap_245_255 wrap_full wrap_one wrap_empty wrap_ignored wrap_exact_value",
                  theorems="GMIR.Context.given_holds"),
    "27A06": dict(cases="nuw_below_255 nuw_other_edge nuw_no_bound nsw_below_127 nsw_unsigned_bound",
                  theorems="GMIR.Context.given_holds", refusals=FREE),
    "27A07": dict(cases="self_division self_division_free self_division_free_back early_division late_division",
                  theorems="GMIR.TrapValid.contextKeep"),
    "27A08": dict(cases="equal_edge unequal_edge freeze_exchanged", theorems="GMIR.Inst.edge_on", refusals=FREE),
    "27A09": dict(cases="power_of_two power_of_two_back three three_back power_or_zero power_or_zero_back",
                  theorems="GMIR.TrapValid.contextKeep"),
    "27A10": dict(cases="shift_below_32 shift_up_to_31 shift_up_to_32 shift_other_edge shift_other_amount",
                  theorems="GMIR.Context.given_holds", refusals=FREE),
    "27A11": dict(cases=r"join_\w+", theorems="GMIR.FactFlow.deduce GMIR.Context.Gives.of_rule GMIR.FactFlow.append",
                  refusals="test_joins.Production.test_lean_rejects_a_changed_reason"),
    "27A12": dict(cases=r"loop_\w+", theorems="GMIR.FactFlow.deduce RegionJoins.induction_step RegionJoins.entry_case RegionJoins.wrong_latch",
                  refusals="test_joins.Production.test_the_kernel_decides_the_reasons"),
    "27A13": dict(cases="upstream_two upstream_first_changed upstream_second_changed two_facts_mask_and_edge two_facts_edge_only "
                        "two_facts_mask_only", theorems="GMIR.InstsSimUnder.context",
                  refusals="test_joins.Production.test_old_support_does_not_prove_a_changed_program"),
    "27A14": dict(cases=r"assert_\w+", theorems="GMIR.InstsSimUnder.context", refusals="test_joins.Alignments"),
    "27A15": dict(cases="zero_of_poison zero_of_poison_back zero_of_value zero_of_value_back branch_on_zero_of_poison "
                        "branch_on_zero_of_poison_back", theorems="GMIR.Program.refines_of_factBlocks"),
    "27A16": dict(cases=r"freeze_\w+", theorems="GMIR.Inst.On.site GMIR.ChoiceProgram.refines_of_factBlocks RegionJoins.repeated_refines "
                                                "RegionJoins.independent_differs RegionJoins.pair_differs RegionJoins.second_is_free",
                  refusals="test_joins.Choices.test_lean_rejects_a_fact_about_the_other_freeze"),
    "27A17": dict(cases="arm_unreachable arm_reachable", theorems="RegionJoins.no_circle GMIR.FactFlow.mk",
                  refusals=FREE + " test_facts.Production.test_replay_binds_the_contextual_certificate "
                           "test_joins.Production.test_lean_rejects_a_changed_reason test_joins.Production.test_the_kernel_decides_the_reasons"),
    "27A18": dict(cases=r"(real|reachable|mutant)_\w+", theorems="GMIR.Program.refines_of_factBlocks", refusals="test_joins.Combiner"),
}


def expectations():
    """Case -> expected result."""
    found = dict(REAL)
    for module in MODULES.values():
        rows = {n: c[2] for n, c in module.build().items()}
        assert not found.keys() & rows.keys()
        found |= rows
    return found


def cases_of(number):
    names = expectations()
    chosen = [n for p in LEDGER[number]["cases"].split() for n in names if re.fullmatch(p, n)]
    return list(dict.fromkeys(chosen))


def unknown_names():
    """Each theorem of LEDGER that no Lean test file audits, and each test that does not exist."""
    audited = set()
    for name in LEAN:
        for x in re.findall(r"^#print axioms (\S+)$", (fx.ROOT / f"tests/{name}.lean").read_text(), re.M):
            audited.add(x if x.startswith(("GMIR.", name + ".")) else f"{name}.{x}")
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
        (out / job / "before.mir").write_text(before)
        (out / job / "after.mir").write_text(after)
        jobs[job] = dict(command=["diff", f"{job}/before.mir", f"{job}/after.mir", "--forward"])
        places.update({case: [job, name] for case, name in names.items()})
    for kind, module in MODULES.items():
        cases = module.build()
        names = list(cases)
        for k in range(0, len(names), GROUP):
            part = {n: cases[n] for n in names[k:k + GROUP]}
            pair(f"{kind}-{k // GROUP}", *(legal_mir.module({n: c[s] for n, c in part.items()}) for s in (0, 1)), {n: n for n in part})
    # The real pass. A run without proofs gives the snapshots. llc writes the path of its input into them, so they get another
    # text there: equal inputs have equal files.
    (out / "real.mir").write_bytes(combiner_cases.INPUT.read_bytes())
    jobs["real"] = dict(command=["pass", "real.mir", "--llc", llc])
    places.update({f"real_{n}": ["real", f"0:functions:{n}"] for n in combiner_cases.USED})
    with tempfile.TemporaryDirectory() as tmp:
        raw = Path(tmp).resolve() / "raw"
        run = subprocess.run([".lake/build/bin/gmir", "pass", str(combiner_cases.INPUT), "--llc", llc, "--diff-only", "--output", str(raw)],
                             cwd=fx.ROOT, capture_output=True, text=True)
        if run.returncode:
            raise SystemExit(run.stdout + run.stderr)
        before, after = ((raw / f"0-{side}.mir").read_text().replace(str(raw), "OUTPUT") for side in ("base", "head"))
    # The same pair by the other command must give the same answer.
    pair("snapshots", before, after, {})
    for kind, (source, target) in combiner_cases.variants(before, after).items():
        pair(kind, source, target, {f"{kind}_{n}": n for n in combiner_cases.USED})
    if missed := legal_mir.unnoticed(llc):
        raise SystemExit(f"MachineVerifier gives a wrong answer for {missed}")
    files = sorted(out.rglob("*.mir"))
    with ThreadPoolExecutor(8) as pool:
        found = {p: x for p, x in zip(files, pool.map(lambda p: legal_mir.errors(llc, p.read_text()), files), strict=True) if x}
    for p, x in found.items():
        print(f"FAIL MachineVerifier rejects {p.relative_to(out)}:\n{x[:3000]}", file=sys.stderr)
    if found or not files:
        raise SystemExit("an input is no MIR that LLVM accepts")
    (out / "jobs.json").write_text(json.dumps(jobs, indent=1) + "\n")
    (out / "cases.json").write_text(json.dumps(places, indent=1) + "\n")
    print(len(places), "cases,", len(jobs), "commands. MachineVerifier accepts the", len(files), "MIR files")


def agrees(expected, row, whole=True):
    """The result is the expected one. OPEN and VALID are the expectations of flag_cases.py. `whole`: a claim must be about the function."""
    status, function = row["status"], (row.get("function") or {}).get("status")
    if expected in (PROVED, REFUTED):
        return status == expected and (not whole or (row.get("scope"), function) == ("Function", expected))
    if expected == OPEN:
        return status not in (PROVED, REFUTED) and function not in (PROVED, REFUTED)
    if expected == VALID:
        return REFUTED not in (status, function)
    return status == expected


def counterexample(kind, name, given):
    """The input `given` shows the difference in the interpreter of the tests. It reads the MIR text only."""
    import test_joins
    from test_control import run
    from test_flags import allowed, registers
    if kind == "choices":
        return test_joins.choice_difference(name, given) is not None
    source, target = (legal_mir.readable(x) for x in MODULES[kind].build()[name][:2])
    values = registers((None, None)) | given
    return not allowed(run(test_joins.lower(source), values, 5000), run(test_joins.lower(target), values, 5000))


def table_of(row):
    """The answers of one command: name -> row, or position -> row for standalone rewrites."""
    answer = row["answer"]
    return answer["functions"] if "functions" in answer else dict(enumerate(answer.get("results", ())))


def case_table(row):
    """Include unchanged functions in the historical pass comparison, never as proof claims."""
    table = table_of(row)
    report = row["answer"].get("report", {})
    if not report.get("forwardOnly"):
        return table
    from region_core.contract import DIRECTION, REFINES
    result = table.copy()
    for i, run in enumerate(report["runs"]):
        for name in run.get("unchangedFunctions", ()):
            key = f"{i}:functions:{name}"
            if key in result:
                raise ValueError(f"duplicate unchanged function {key}")
            result[key] = dict(status="NO_GMIR_CHANGE", direction=DIRECTION, conclusion=REFINES)
    if len(result) - len(table) != report.get("unchangedFunctions", 0):
        raise ValueError("inconsistent unchanged function count")
    return result


def passes(out, job):
    """The passes of a capture, in the order of its runs. The report of another command has none."""
    return [x["cut"] for x in json.loads((out / job / "out/report.json").read_text()).get("runs", ())]


def evidence_of(out, job, at):
    """The evidence directory of one answer and its entry in the index of the output, or None.

    A capture with several passes has a manifest of one function for each pass. `at` is then `RUN:functions:NAME`.
    A comparison of given files has the name of the comparison in its answers. `at` is then `COMPARISON:NAME`.
    """
    run, _, function = at.rpartition(":functions:")
    comparison, _, function = function.rpartition(":")
    cut = passes(out, job)[int(run)].removeprefix("-run-pass=") if run else None
    path = out / job / "out/run.json"
    index = json.loads(path.read_text())["manifests"] if path.is_file() else []
    found = [x for x in index if x["function"] == function and (cut is None or x["pass"] == cut)
             and (not comparison or x["comparison"] == comparison)]
    return (out / job / "out" / found[0]["path"], found[0]) if len(found) == 1 else None


def read_cases(args, expected):
    """Read the output. Return the row of each case, each fault as text, and the answers of all commands.

    `expected` is case -> result, and cases.json of the inputs is case -> [command, name or position of the answer].
    """
    wrong, rows, seen = [], {}, set()
    if verdicts.read(argparse.Namespace(inputs=args.inputs, outputs=args.outputs, out=args.read, only="", replay=True, checkout=fx.ROOT)):
        return {}, ["an output is not complete, or a claim in it has no evidence that strict replay accepted"], {}
    answers = json.loads((args.read / "verdicts.json").read_text())
    jobs, places = (json.loads((args.inputs / n).read_text()) for n in ("jobs.json", "cases.json"))
    for job, row in answers.items():
        status = row["answer"].get("status")
        # integration/cli.py: a report has exit code 0 if its own status is no rejection.
        if row["code"] != (verdict.EXIT[status] if status in ("INVALID_INPUT", "UNSUPPORTED", "PATCH_CONFLICT") else 0):
            stderr = (args.outputs / job / "stderr").read_text(errors="replace").strip()
            wrong.append(f"{job}: exit code {row['code']} for the status {status}\n{stderr[-2000:]}")
    if places.keys() != expected.keys():
        wrong.append(f"the inputs are for other cases: {sorted(places.keys() ^ expected.keys())}")
    tables = {job: case_table(row) for job, row in answers.items()}
    for case in sorted(places.keys() & expected.keys()):
        job, at = places[case]
        row = tables.get(job, {}).get(at)
        if row is None:
            wrong.append(f"{case}: no answer")
            continue
        seen.add((job, at))
        function = row.get("function") or {}
        rows[case] = found = dict(
            expected=expected[case], status=row["status"], scope=row.get("scope"), reason=row.get("reason") or function.get("reason"),
            direction=row.get("direction"), conclusion=row.get("conclusion"), theorem=function.get("theorem"), inputs=function.get("inputs"),
            contexts=0, joins=0, command=job, sources=[verdicts.sha(x) for x in verdicts.sources(jobs[job], args.inputs)])
        place = evidence_of(args.outputs, job, at) if isinstance(at, str) else None
        if isinstance(at, str) and not place and row["status"] in (PROVED, REFUTED):
            wrong.append(f"{case}: the claim has not one manifest of its own")
        if place:
            found.update(evidence=str(place[0].relative_to(args.outputs)), manifest=place[1]["sha256"])
            if (place[0] / "composition.json").is_file():
                doc = json.loads((place[0] / "composition.json").read_text())
                found.update(contexts=sum("context" in s for b in doc["blocks"] for s in b["steps"]), joins=len(doc.get("joins", [])))
        if row.get("direction", "new_refines_old") != "new_refines_old":
            wrong.append(f"{case}: the direction is {row['direction']}")
        if not agrees(expected[case], row, isinstance(at, str)):
            wrong.append(f"{case}: expected {expected[case]}, the product says {row['status']} ({found['reason']})")
    # Each other answer. The real input has functions without a case.
    for job, table in tables.items():
        for at, x in table.items():
            if (job, at) in seen:
                continue
            if job not in SHARED:
                wrong.append(f"{job}: the answer {at} belongs to no case")
            elif x["status"] == REFUTED:
                wrong.append(f"{job}: {at} is refuted, and the combiner is right there")
    return rows, wrong, answers


def measure(args):
    """The row of each case, and each fault as text."""
    expected = expectations()
    rows, wrong, answers = read_cases(args, expected)
    wrong += unknown_names()
    if not answers:
        return rows, wrong
    for case, found in rows.items():
        job, name = found["command"], case
        kind = job.rpartition("-")[0]
        if expected[case] == REFUTED == found["status"] and kind in MODULES and not counterexample(kind, name, found["inputs"]):
            wrong.append(f"{case}: the input of the refutation is no counterexample")
        if job == "real" and found["status"] == PROVED:
            name, here = case.removeprefix("real_"), args.outputs / found["evidence"]
            row = answers[job]["answer"]["functions"][f"0:functions:{name}"]
            doc, graph, instances = (json.loads((here / n).read_text()) for n in ("composition.json", "graph.old.json", "instances.json"))
            if problem := combiner_cases.missing_context(name, row, doc, instances["instances"], graph):
                wrong.append(f"{case}: {problem}")
    # The two commands get the same snapshots of the real pass, so each function has the same answer and the same claim.
    both = [{k.rpartition(":")[2]: [x["status"], x["semanticKey"], (x.get("function") or {}).get("theorem")]
             for k, x in table_of(answers[job]).items()} for job in ("real", "snapshots")]
    if not both[0] or both[0] != both[1]:
        wrong.append("`gmir pass` and `gmir diff` have different answers for the snapshots of the real pass")
    for number in LEDGER:
        if not cases_of(number):
            wrong.append(f"{number}: no case")
    if lost := expected.keys() - {n for number in LEDGER for n in cases_of(number)}:
        wrong.append(f"no acceptance ID has the cases {sorted(lost)}")
    return rows, wrong


def stable(rows):
    """The part of the rows that does not depend on the checker files, the paths or the compiler binary."""
    return {n: {k: r[k] for k in ("expected", "status", "scope", "reason", "direction", "conclusion", "theorem", "inputs", "contexts", "joins")}
            for n, r in rows.items()}


def outcomes(x, rows):
    """The letters of the assignment: P and R from the cases, T and G if tests are named, I for the captured commands."""
    states = {rows[n]["status"] for n in x["cases"]}
    return "".join(k for k, has in (("P", PROVED in states), ("R", REFUTED in states), ("G", x["refusals"]), ("T", x["theorems"]), ("I", True)) if has)


def document(rows):
    ledger = {n: dict(cases=cases_of(n), theorems=x["theorems"].split(), refusals=x.get("refusals", "").split()) for n, x in LEDGER.items()}
    for x in ledger.values():
        x.update(outcomes=outcomes(x, rows), scope="production function", state=None)
    return dict(batch="A", tool="tests/batch_a.py", evidence="tests/batch_a.py `inputs`, tests/verdicts.py `record --replay`",
                scope="Production function, one direction (the new program refines the old one), with strict replay",
                ledger=ledger, cases=stable(rows))


def table(doc):
    out = ["# Acceptance batch A of Phase 2.7", "",
           "[batch_a.py](../../tests/batch_a.py) makes this file from [batch-a.json](batch-a.json). Nobody edits it.",
           "The state column gives the reference for the named tests and Lean files. See [stage D](acceptance.md#post-p0-candidate) for the current run.",
           "[facts.md](facts.md) and [joins.md](joins.md) explain the cases. Each result has the scope of the production function,",
           "and strict replay accepted it. A case with no verdict is expected to have none.",
           "MachineVerifier of LLVM accepts each input.", "",
           "The state of each ID is for the scope of the production function. P is a function proof, R is a refutation, G is a refusal,",
           "T is a general theorem and I is the captured run. `batch_a.py check` decides P, R and I. T needs",
           "[RegionFacts.lean](../../tests/RegionFacts.lean) and [RegionJoins.lean](../../tests/RegionJoins.lean), and G needs the named tests.", "",
           "| ID | State | Outcomes | Proved | Refuted | No verdict | Theorems | Refusals |", "|" + " --- |" * 8]
    for number, x in doc["ledger"].items():
        cells = []
        for want in ((PROVED,), (REFUTED,), None):
            found = [n for n in x["cases"] if (doc["cases"][n]["status"] in want if want else doc["cases"][n]["status"] not in (PROVED, REFUTED))]
            cells.append(", ".join(f"`{n}`" for n in found) or "-")
        out.append(f"| {number} | {x['state']} | {x['outcomes']} | " + " | ".join([*cells, *(", ".join(f"`{n}`" for n in x[k]) or "-" for k in ("theorems", "refusals"))]) + " |")
    count = Counter(x["status"] for x in doc["cases"].values())
    facts = sum(x["contexts"] > 0 for x in doc["cases"].values())
    out += ["", f"{len(doc['cases'])} cases: " + ", ".join(f"{n} {s}" for s, n in sorted(count.items())) +
            f". {facts} function theorems use a contextual statement."]
    return "\n".join(out) + "\n"


def settled(rows, folders):
    """The record, with the state of each ID from the logs of the tests. Without them an ID that names a test is NOT RUN."""
    return batch_results.fill(document(rows), folders, "refusals", LEAN)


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
        p.add_argument("--times", type=Path, help="the directory of the capture with COMMAND.json")
    args = parser.parse_args()
    if args.command == "inputs":
        make_inputs(args.inputs, args.llc)
        return 0
    rows, wrong = measure(args)
    args.read.mkdir(parents=True, exist_ok=True)
    if args.times:
        for x in rows.values():
            x["commandSeconds"] = json.loads((args.times / f"{x['command']}.json").read_text())["seconds"]
    (args.read / "cases.json").write_text(json.dumps(rows, indent=1, sort_keys=True) + "\n")
    if not wrong and args.command == "record":
        doc = settled(rows, args.tests)
        args.record.write_text(json.dumps(doc, indent=1, sort_keys=True) + "\n")
        args.record.with_suffix(".md").write_text(table(doc))
    elif args.command == "check":
        saved = json.loads(args.record.read_text())
        now = settled(rows, args.tests) if rows else {}
        wrong += batch_results.faults(saved, now, args.tests)
    for x in wrong:
        print("FAIL", x[:1500])
    print(f"batch A: {len(rows)} cases, {len(wrong)} faults")
    return bool(wrong)


if __name__ == "__main__":
    sys.exit(main())
