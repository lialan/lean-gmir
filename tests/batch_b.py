#!/usr/bin/env python3
"""Acceptance batch B of Phase 2.7: the cases 27B01 to 27B18 in one run of the product and of strict replay.

    python3 -B -S tests/batch_b.py inputs IN --llc LLC                      IN must not exist
    python3 -B -S tests/verdicts.py commands IN COMMANDS.json --replay      then run the commands (tests/verdicts.py `record`)
    python3 -B -S tests/batch_b.py check IN OUT READ                        compare the output with LEDGER and with the record
    python3 -B -S tests/batch_b.py record IN OUT READ                       write docs/phase27/batch-b.json and batch-b.md

`inputs` writes the pairs of the case tables in TABLES in the form of legal_pairs.py, and the three untouched captures of real passes with their mutants
(test_integer_flows.py). It fails if MachineVerifier of LLC rejects one of the MIR files. A case has the name TABLE:FUNCTION.
`check` and `record` start no command of the product and write nothing into OUT. The reader is that of batch A
(`batch_a.read_cases`). The input of each refutation must also be a counterexample in the interpreters of the tests, which read
only the MIR text.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
import importlib
import json
from pathlib import Path
import re
import sys
from unittest import mock

import batch_a
import batch_results
import bit_cases
import division_cases
import field_cases
import fixed_cases
from flag_cases import OPEN, PROVED, REFUTED
import legal_mir
import legal_pairs
import legalizer_cases
import region_fixtures as fx
import rounding_cases
import scalar_cases
import shared_choice_cases
import test_integer_flows as flows
import test_multi_result
import truth_cases
import wide_cases

RECORD = fx.ROOT / "docs/phase27/batch-b.json"
AUDITS = ("RegionScalars", "RegionReading", "RegionRange")
GROUP = 20      # The pairs of one command.
PART = 12       # The pairs of one process of the comparison with an interpreter.


def multiple():
    return {n: (*pair, PROVED if n in test_multi_result.PROVED else REFUTED) for n, pair in test_multi_result.cases().items()}


def remainders():
    """G_SREM has no counterexample in the other tables."""
    return {n: c for n, c in division_cases.build().items() if n.startswith("srem_") and c[2] in (PROVED, REFUTED)}


def shared():
    """The scalar integer operations that read one register without a value two times. The other forms are in test_shared_choices.py."""
    names = r"(select|icmp|uadd|usub|uadde|usube|uaddo|usubo|uaddsat|usubsat|merge|field|umulfixsat|smulfixsat)_\w+"
    return {n: (*c[:2], OPEN if c[2] == shared_choice_cases.REFUSED else c[2]) for n, c in shared_choice_cases.build().items()
            if re.fullmatch(names, n)}


# Table -> (its cases, the class whose test compares its refutations with an interpreter).
TABLES = dict(
    scalar=(scalar_cases.build, "test_scalar_pairs.Production"), several=(scalar_cases.several, "test_scalar_pairs.Several"),
    pinned=(scalar_cases.pinned, "test_scalar_pairs.Pinned"), field=(field_cases.build, "test_fields.Production"),
    fixed=(fixed_cases.build, "test_fixed_point.Production"), rounding=(rounding_cases.build, "test_fixed_point.Rounding"),
    wide=(wide_cases.build, "test_integer_flows.Wide"), legalizer=(legalizer_cases.build, "test_integer_flows.Legalizer"),
    truth=(truth_cases.build, "test_truths.Production"), multi=(multiple, None), bit=(bit_cases.build, None),
    remainder=(remainders, "test_divisions.Production"), copy=(scalar_cases.copies, "test_integer_flows.Copies"), shared=(shared, "test_shared_choices.Production"))
CAPTURES = dict(combiner=flows.Combiner, legalizer=flows.RealLegalizer, carry=flows.RealCarry)
OFFLINE = "base.after_refines_base.before:"
# A saved directory of these cases has no patched compiler. The report must say so. It must also say which functions did not change.
NO_PATCH, ABSENT, SAME = "patched.after_refines_patched.before", "NO_COMPARABLE_GMIR", "NO_GMIR_CHANGE"
# ID -> the cases, the theorems that a Lean test file audits, and the tests that show a refusal or a semantic comparison.
LEDGER = {
    "27B01": dict(cases=r"(scalar|several|pinned|bit|remainder|copy):\w+ shared:u(add|sub)sat_\w+",
                  tests="test_scalar_forms.Forms test_scalar_pairs.Inventory test_bits.Functions"),
    "27B02": dict(cases=r"field:([us]bfx|field|dynamic_field|real_[us]bfx)_\w+ shared:field_\w+",
                  theorems="GMIR.ChoiceProgram.inRange_of_rangesOK GMIR.EachSim.region", tests="test_bcore_semantics.Oracle"),
    "27B03": dict(cases=r"field:[us]bfx_(size_zero|offset_at_width|past_the_end|sum_wraps|dynamic_\w*(unbounded|too_large|zero|never)\w*) "
                        r"fixed:illegal_scale\w*", theorems="RegionRange.bound_too_large", tests="test_fields.Forms"),
    "27B04": dict(cases=r"field:(extract|insert|poison|real_insert)_\w+", tests="test_fields.Meaning test_fields.Forms"),
    "27B05": dict(cases=r"(fixed|rounding):[su]mulfix(?!sat)\w+", theorems="RegionRange.product RegionRange.product_too_large",
                  tests="test_fixed_point.Meaning test_fixed_point.RoundingMeaning"),
    "27B06": dict(cases=r"(fixed|rounding):[su]divfix\w+", theorems="RegionRange.quotient RegionReading.quotient_overflow",
                  tests="test_fixed_point.Meaning test_fixed_point.RoundingMeaning test_fixed_point.Standalone"),
    "27B07": dict(cases=r"(fixed|rounding):(\w+fixsat_\w+|sat_sign\w*) shared:[su]mulfixsat_\w+", tests="test_fixed_point.RoundingMeaning test_bcore_semantics.Oracle"),
    "27B08": dict(cases=r"(scalar|pinned):(icmp|[su]cmp)\w* truth:(icmp|select|branch|samesign|unpredictable|lanes)_\w+ shared:(select|icmp)_\w+",
                  theorems="RegionScalars.truth_values RegionScalars.truth_needs_the_bound GMIR.TruthFolds.sltSame",
                  tests="test_truths.Reference test_truths.Reader test_shared_choices"),
    "27B09": dict(cases=r"scalar:(rot|fsh)[lr]\w*", tests="test_scalar_domains"),
    "27B10": dict(cases=r"(scalar|pinned):ct[lt]z\w*", tests="test_scalar_domains"),
    "27B11": dict(cases=r"(scalar|pinned):([su]mulh|clmul|abd|[su]avg)\w*", tests="test_scalar_domains"),
    "27B12": dict(cases=r"(scalar|pinned):(trunc|[sz]ext|assert_[sz]ext|anyext)\w* (several|wide):anyext_\w+", tests="test_scalar_domains"),
    "27B13": dict(cases=r"multi:\w+ truth:[us](add|sub|mul)[oe]\w* (several|wide):(sadde|ssube|umulo|live|second_result)\w* shared:(uadde|usube|uaddo|usubo)_\w+",
                  theorems="GMIR.TruthFolds.umulLoss GMIR.TruthFolds.smulLoss GMIR.WordFolds.exactAddLoss GMIR.WordFolds.exactSubLoss",
                  tests="test_multi_result.Semantics"),
    "27B14": dict(cases=r"wide:(pieces|add_i128|sub_i128|undef)\w* legalizer:\w+ truth:words\w* multi:(wide|broken|real)_\w+ scalar:merge\w+ "
                        r"bit:(\w*merge|swap|undef_part|llvm|narrow|insert|extract)\w* shared:merge_\w+",
                  theorems="GMIR.WordFolds.addSpec GMIR.WordFolds.subSpec RegionScalars.carry_of_the_low_word", tests="test_bits.Import"),
    "27B15": dict(cases=r"wide:(barrier|freeze)_\w+"),
    "27B16": dict(cases=r"scalar:\w+_i(1|7|8|24|64|96|128)(_\w+)? scalar:(rot|fsh)[lr]_\w+ field:extract_i\d+\w* truth:(samesign|unpredictable)_\w+",
                  tests="test_scalar_forms.Forms test_flags.Production"),
    # The interpreter checks certified inputs. The scalar domain counts describe the saved run.
    "27B17": dict(cases="", tests="test_scalar_domains test_bcore_semantics test_bits.Semantics test_multi_result.Semantics"),
    "27B18": dict(cases=r"(real|mutant)-\w+:\w+", tests="test_integer_flows.RealLegalizer test_integer_flows.RealCarry"),
}


def preisel_reference(doc):
    """Strengthen the former open obligations without editing the historical measurements.

    These functions are identical in both runs of the capture. The mutations affect other functions.
    """
    cases = dict(doc["cases"])
    # Closure now retains unread rounding choices as explicit coverage gaps.
    for name in ("rounding:smulfix_new", "rounding:umulfix_new"):
        if cases[name].get("reason") == "unowned-node":
            cases[name] = dict(cases[name], reason="nondeterministic-value")
    widened = ["carry:test_add_s7", *(f"legalizer:{op}_i8" for op in
                                    ("add", "sub", "mul", "add_nuw", "shl", "lshr", "ashr", "freeze"))]
    for key in ["combiner:test_or_mask_hi_with_merge_unmerge", *widened]:
        program = "ChoiceProgram" if key in widened else "Program"
        for run in ("real", "mutant"):
            name = f"{run}-{key}"
            old = cases[name]
            if old["expected"] == OPEN and old["status"] in ("UNKNOWN", "UNSUPPORTED"):
                row = dict(old, expected=PROVED, status=PROVED, scope="Function",
                           theorem=f"GMIR.{program}.Refines Composition.old Composition.new")
                del row["reason"]
                cases[name] = row
    return dict(doc, cases=cases)


def expectations():
    """Case -> expected result."""
    found = {f"{kind}:{n}": c[2] for kind, (build, _) in TABLES.items() for n, c in build().items()}
    found.update({f"pinned:no_patch_{k}": ABSENT for k in range(-(-len(scalar_cases.pinned()) // GROUP))})
    for key, cls in CAPTURES.items():
        found.update({f"{side}-{key}:{n}": SAME for side in ("real", "mutant") for n in cls.UNCHANGED})
        if key != "combiner":
            found.update({f"{side}-{key}:no_patch": ABSENT for side in ("real", "mutant")})
        for n in flows.functions(cls.DIRECTORY / "after.mir").keys() - cls.UNCHANGED:
            found[f"real-{key}:{n}"] = OPEN if n in cls.UNPROVED else PROVED
            found[f"mutant-{key}:{n}"] = REFUTED if n in cls.MUTANTS else found[f"real-{key}:{n}"]
    return found


def cases_of(number, names):
    return [n for n in names if any(re.fullmatch(p, n) for p in LEDGER[number]["cases"].split())]


def unknown_names():
    """Each theorem of LEDGER that no Lean test file audits, and each test that does not exist."""
    audited = {x for name in AUDITS for x in re.findall(r"^#print axioms (\S+)$", (fx.ROOT / f"tests/{name}.lean").read_text(), re.M)}
    for number, x in LEDGER.items():
        yield from (f"{number}: no Lean test file audits {t}" for t in x.get("theorems", "").split() if t not in audited)
        for test in x.get("tests", "").split():
            module, *parts = test.split(".")
            text = (fx.ROOT / f"tests/{module}.py").read_text()
            if not all(re.search(rf"^ *(class|def) {p}\b", text, re.M) for p in parts):
                yield f"{number}: no test {test}"


def lines(side):
    return [s.strip() for s in side.splitlines() if s.strip()] if isinstance(side, str) else list(side)


def make_inputs(out, llc):
    out.mkdir(parents=True)
    jobs, places = {}, {}

    def pair(job, before, after, names, prefix=""):
        (out / job).mkdir()
        for side, text in (("before", before), ("after", after)):
            (out / job / f"{side}.mir").write_text(text)
        jobs[job] = dict(command=["diff", f"{job}/before.mir", f"{job}/after.mir", "--forward"])
        places.update({f"{prefix or job.rpartition('-')[0]}:{n}": [job, n] for n in names})

    def saved(job, sides, names, prefix, absent="no_patch", **how):
        """A saved directory for `gmir offline`."""
        fx.offline(out / job, dict(base=sides), **how)
        jobs[job] = dict(command=["offline", "{in}/" + job])
        places.update({f"{prefix}:{n}": [job, OFFLINE + n] for n in names} | {f"{prefix}:{absent}": [job, NO_PATCH]})
    for kind, (build, _) in TABLES.items():
        cases = build()
        names = list(cases)
        for k in range(0, len(names), GROUP):
            part = names[k:k + GROUP]
            before, after = (legal_pairs.text({n: cases[n][s] for n in part}, kind != "copy") for s in (0, 1))
            if kind != "pinned":
                pair(f"{kind}-{k // GROUP}", before, after, part)
                continue
            # The record names the pin. It is a statement of the test: no compiler wrote these texts (test_scalar_pairs.Pinned).
            import test_scalar_pairs
            (out / "identity").mkdir(exist_ok=True)
            (out / "identity/identity.json").write_text(json.dumps(dict(llc=test_scalar_pairs.Pinned.COMPILER)))
            with mock.patch.object(fx, "FROZEN", out / "identity"):
                saved(f"{kind}-{k // GROUP}", dict(before=before, after=after), part, kind, f"no_patch_{k // GROUP}")
    for key, cls in CAPTURES.items():
        before, after = ((cls.DIRECTORY / f"{s}.mir").read_text() for s in ("before", "after"))
        names = flows.functions(cls.DIRECTORY / "after.mir")
        for kind, new in (("real", after), ("mutant", flows.mutated(after, cls.MUTANTS))):
            if key == "combiner":
                pair(f"{kind}-{key}", before, new, names, f"{kind}-{key}")
                continue
            sides = dict(before=before, after=new)
            if kind == "real":      # No pass wrote a mutant, so it has no log.
                sides["log"] = (cls.DIRECTORY / "pass.log").read_text()
            saved(f"{kind}-{key}", sides, names, f"{kind}-{key}", name="legalizer")
    # Each file, without the untouched captures and their mutants, declares its registers in the function and in its entry block.
    for path in sorted(out.rglob("*.mir")):
        kind = path.relative_to(out).parts[0]
        if not kind.startswith(("real-", "mutant-")) and (bad := legal_pairs.faults(path.read_text())):
            raise SystemExit(f"{path.relative_to(out)}: {bad[:5]}")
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


def difference(source, target, inputs):
    """`inputs` is a counterexample in the interpreter of test_integer_flows.py. A register without a value is poison."""
    given = dict.fromkeys(flows.inputs([*source, *target]))
    for place, value in inputs.items():
        for k, r in enumerate(flows.parts(place)):
            given[r] = value >> 32 * k & 0xffffffff if isinstance(value, int) else None
    # In undef_part_expanded the source clears the high byte. Set its low bit
    # in the independent target byte. Deterministic targets never read it.
    return not flows.permitted(source, target, given, lambda w: 1)


def parts(kind):
    """The names of a table in small parts. test_scalar_pairs.Several compares its table with a second table, so it is one part."""
    if kind not in TABLES or kind == "several":
        return [None]
    names = list(TABLES[kind][0]())
    return [names[k:k + PART] for k in range(0, len(names), PART)]


def interpreted(kind, found, places, names=None):
    """Compare a table (its functions `names`) or a capture with an interpreter. `found` is function -> input of its refutation, and
    `places` is function -> evidence directory. Return each fault."""
    if kind.startswith("mutant-"):
        cls = CAPTURES[kind.partition("-")[2]]
        before = flows.functions(cls.DIRECTORY / "before.mir")
        after = flows.functions_of(flows.mutated((cls.DIRECTORY / "after.mir").read_text(), cls.MUTANTS))
        return [f"{kind}:{n}: the input is no counterexample" for n, x in found.items() if not difference(before[n], after[n], x)]
    build, name = TABLES[kind]
    cases = build()
    if names is not None:
        cases, found = {n: cases[n] for n in names}, {n: x for n, x in found.items() if n in names}
    if name is None:
        return [f"{kind}:{n}: the input is no counterexample" for n, x in found.items()
                if not difference(*(lines(s) for s in cases[n][:2]), x)]
    module, cls = name.split(".")
    test = getattr(importlib.import_module(module), cls)("test_the_verdicts_agree_with_langref")
    test.cases, test.rows = cases, {n: dict(function=dict(inputs=x)) for n, x in found.items()}
    test.evidence = places.__getitem__      # The choices of a counterexample are there (test_shared_choices.py).
    try:
        test.debug()
    except AssertionError as error:
        return [f"{kind}: the interpreter does not agree: {str(error)[:600]}"]
    return []


def measure(args):
    """The row of each case, and each fault as text."""
    expected = expectations()
    rows, wrong, answers = batch_a.read_cases(args, expected)
    wrong += unknown_names()
    if not answers:
        return rows, wrong
    if not wrong:       # Else a refutation can have no input.
        found, places = {}, {}
        for case, x in expected.items():
            if x == REFUTED:
                kind, _, name = case.partition(":")
                found.setdefault(kind, {})[name] = rows[case]["inputs"]
                places.setdefault(kind, {})[name] = args.outputs / rows[case]["evidence"]
        with ProcessPoolExecutor(8) as pool:
            runs = [pool.submit(interpreted, kind, x, places[kind], part) for kind, x in found.items() for part in parts(kind)]
            wrong += [x for run in runs for x in run.result()]
    named = {number: cases_of(number, expected) for number in LEDGER}
    wrong += [f"{number}: no case" for number, x in named.items() if not x and LEDGER[number]["cases"]]
    if lost := expected.keys() - {n for x in named.values() for n in x}:
        wrong.append(f"no acceptance ID has the cases {sorted(lost)}")
    return rows, wrong


def document(rows):
    ledger = {}
    for number, x in LEDGER.items():
        cases, theorems, tests = cases_of(number, rows), x.get("theorems", "").split(), x.get("tests", "").split()
        states = Counter(rows[n]["status"] for n in cases)
        letters = dict(P=states[PROVED], R=states[REFUTED], G=sum(states.values()) - states[PROVED] - states[REFUTED], T=theorems, I=cases)
        ledger[number] = dict(cases=cases, theorems=theorems, tests=tests, outcomes="".join(k for k, has in letters.items() if has),
                              scope="production function" if cases else "independent comparison", state=None)
    return dict(batch="B", tool="tests/batch_b.py", evidence="tests/batch_b.py `inputs`, tests/verdicts.py `record --replay`",
                scope="Production function, one direction (the new program refines the old one), with strict replay", ledger=ledger,
                cases={n: {k: v for k, v in x.items() if v} for n, x in batch_a.stable(rows).items()})


def table(doc):
    out = ["# Acceptance batch B of Phase 2.7", "",
           "[batch_b.py](../../tests/batch_b.py) makes this file from [batch-b.json](batch-b.json). Nobody edits it.",
           "The state column gives the reference for the named tests and Lean files. See [stage D](acceptance.md#post-p0-candidate) for the current run.",
           "[scalar-forms.md](scalar-forms.md), [fields-and-fixed-point.md](fields-and-fixed-point.md),",
           "[integer-flows.md](integer-flows.md) and [truths.md](../families/truths.md) explain the cases. Each result has the scope of the",
           "production function, and strict replay accepted it. The record has the names of all cases. This table has their numbers.",
           "MachineVerifier of LLVM accepts each input.", "",
           "P is a function proof, R is a refutation, G is a case that must have no verdict, T is a general theorem and I is the",
           "captured run. `batch_b.py check` decides P, R, G and I, and compares the input of each refutation with an interpreter.",
           "T needs [RegionScalars.lean](../../tests/RegionScalars.lean), [RegionReading.lean](../../tests/RegionReading.lean) and",
           "[RegionRange.lean](../../tests/RegionRange.lean). The named tests check refusals and semantic cases.",
           "The [domain counts](scalar-domains.json) describe the historical run.", "",
           "| ID | State | Outcomes | Proved | Refuted | No verdict | Theorems | Tests |", "|" + " --- |" * 8]
    for number, x in doc["ledger"].items():
        states = Counter(doc["cases"][n]["status"] for n in x["cases"])
        numbers = states[PROVED], states[REFUTED], sum(states.values()) - states[PROVED] - states[REFUTED]
        out.append(f"| {number} | {x['state']} | {x['outcomes'] or '-'} | " + " | ".join(
            [*map(str, numbers), *(", ".join(f"`{n}`" for n in x[k]) or "-" for k in ("theorems", "tests"))]) + " |")
    out += ["", "## The real passes (27B18)", "", "| Capture | Changed functions | Proved | No proof | Refuted mutants |", "|" + " --- |" * 5]
    for key, cls in CAPTURES.items():
        own = {n.partition(":")[2]: x["status"] for n, x in doc["cases"].items()
               if n.startswith(f"real-{key}:") and x["status"] not in (SAME, ABSENT)}
        out.append(f"| [{cls.DIRECTORY.name}](../../{cls.DIRECTORY.relative_to(fx.ROOT)}) | {len(own)} | {sum(s == PROVED for s in own.values())} | " +
                   (", ".join(f"`{n}`" for n, s in sorted(own.items()) if s != PROVED) or "-") + f" | {len(cls.MUTANTS)} |")
    count = Counter(x["status"] for x in doc["cases"].values())
    out += ["", f"{len(doc['cases'])} cases: " + ", ".join(f"{n} {s}" for s, n in sorted(count.items())) + "."]
    return "\n".join(out) + "\n"


def written(doc):
    """The record as text, with one line for each case."""
    head = {k: v for k, v in doc.items() if k != "cases"}
    body = ",\n".join(f"  {json.dumps(n)}: {json.dumps(x, sort_keys=True)}" for n, x in sorted(doc["cases"].items()))
    return json.dumps(head, indent=1)[:-2] + ',\n "cases": {\n' + body + "\n }\n}\n"


def settled(rows, folders):
    """The record, with the state of each ID from the logs of the tests. Without them an ID that names a test is NOT RUN."""
    return batch_results.fill(document(rows), folders, "tests", AUDITS)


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
        args.record.write_text(written(doc))
        args.record.with_suffix(".md").write_text(table(doc))
    elif args.command == "check":
        import batch_d
        saved = json.loads(args.record.read_text())
        now = settled(rows, args.tests) if rows else {}
        if rows:
            wrong += batch_d.compare_batch(saved, now, migration=True, logs=args.tests)
        else:
            wrong.append("no batch B rows")
    for x in wrong:
        print("FAIL", x[:1500])
    print(f"batch B: {len(rows)} cases, {len(wrong)} faults")
    return bool(wrong)


if __name__ == "__main__":
    sys.exit(main())
