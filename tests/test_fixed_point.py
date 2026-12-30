"""The fixed-point operations in the program models (Phase 2.7, 27B05 to 27B07).

`Meaning` compares the executor with the oracle of test_bcore_semantics.py. `Choices` compares fixed traces of the
choice programs with the oracle. `Lean` checks the refutations of the choice programs in the kernel. `Production` and
`Rounding` run the pairs of `fixed_cases.build` and rounding_cases.py through `gmir diff` and strict replay. `Standalone`
checks the range that a rewrite without a function needs.
"""
import itertools
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

import native_report
import region_fixtures as fx
import fixed_cases
import fixed_point
import flag_cases
import legal_mir
import legal_pairs
import mir
import models
import proof
import region_choice
from explicit_semantics import execute as execute_choice
import region_compose
import region_partial
import region_program
import region_replay
import rounding_cases
from slots import each
import test_bcore_semantics as oracle
import test_fields
import test_flags
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check
from mir import Invalid
from region_choice import ChoiceProgram
from region_core.exec import POISON
from explicit_semantics import Semantics
from test_regions import gmir
from test_region_choice import AXIOMS, entry_text, graph, registers

WORKERS = min(8, os.cpu_count() or 1)
CHOICES = fixed_cases.choices()


def rounded(name, directions=None, edge=False):
    """The oracle as an operation of `test_fields.run`. `directions` gives the rounding of each execution."""
    signed, div, sat = name[2] == "S", "DIV" in name, name.endswith("SAT")

    def value(w, given, sizes, code):
        scale = int(code.rpartition(", ")[2])
        up = next(directions) if directions else False
        if not runs((signed, div, sat), w, scale, edge, up, *given):
            return test_flags.TRAP if div else test_fields.OUTSIDE
        return None if None in given else oracle.value((signed, div, sat), w, scale, edge, up, *given)
    return value


def state(name):
    """The state of the operands of an operation without saturation. A zero divisor is undefined behavior that LLVM states."""
    op = name[2] == "S", "DIV" in name, False

    def check(w, given, sizes, code):
        a, b = given
        if None in given:
            return test_fields.UNDEFINED
        x, y = (oracle.read(w, op[0], v) for v in given)
        fits = op[1] and y == 0 or all(oracle.good(op, w, int(code.rpartition(", ")[2]), False, up, x, y) for up in (False, True))
        return test_fields.INSIDE if fits else test_fields.OUTSIDE
    return check


def runs(op, w, scale, edge, up, a, b):
    """The oracle: no undefined behavior for each value of a poison operand (None).

    The extrema bound a product and a quotient with fixed divisor. A poison divisor can be zero.
    """
    signed, div, sat = op
    if div and b in (None, 0):
        return False
    if sat:
        return True
    lo, hi = oracle.limits(w, signed)
    if a is not None and b is not None:
        return oracle.good(op, w, scale, edge, up, oracle.read(w, signed, a), oracle.read(w, signed, b))

    # The exact result lies in [low / d, high / d] with d positive.
    if div:
        divisor = oracle.read(w, signed, b)
        d = abs(divisor)
        low, high = (lo << scale, hi << scale) if divisor > 0 else (-hi << scale, -lo << scale)
    else:
        d = 1 << scale
        if a is None and b is None:
            low, high = (lo * hi, lo * lo) if signed else (0, hi * hi)
        else:
            factor = oracle.read(w, signed, b if a is None else a)
            low, high = (lo * factor, hi * factor) if factor >= 0 else (hi * factor, lo * factor)
    # At an edge either rounding may fit. Otherwise the chosen direction must fit.
    lower = -(-low // d) if edge or up else low // d
    upper = high // d if edge or not up else -(-high // d)
    return lo <= lower and upper <= hi


test_fields.REFERENCES.update({name: rounded(name) for name in fixed_point.NAMES})
test_fields.RANGES.update({name: state(name) for name in fixed_point.NAMES if not name.endswith("SAT")})
# rounding_cases.py makes small signed operands with it.
test_fields.REFERENCES.setdefault("G_SEXT_INREG", lambda w, given, sizes, code: None if given[0] is None else
                                  oracle.read(n := int(code.rpartition(", ")[2]), True, given[0] % (1 << n)) % (1 << w))


class Meaning(unittest.TestCase):
    def test_the_executor_and_the_oracle_agree(self):
        """A half product and a recurring quotient distinguish the two rounding directions."""
        for name in fixed_point.NAMES:
            div = "DIV" in name
            key = f"{name}:1"
            types = ("i4", "i4", "i1")
            execute = Semantics.function(key, (), types, ("i4",))
            self.assertEqual(execute(1, 3, 0), (0 if div else 1,))
            self.assertEqual(execute(1, 3, 1), (1 if div else 2,))
            self.assertEqual(execute(POISON, 3, 0), (POISON,))
            self.assertEqual(Semantics.traps(key, types, [1, 0, 0]), div)

    def test_poison_bounds(self):
        mul, div = (True, False, False), (True, True, False)
        self.assertTrue(runs(mul, 4, 0, False, False, None, 0))
        self.assertFalse(runs(mul, 4, 0, False, False, None, None))
        self.assertTrue(runs((False, False, True), 4, 0, False, False, None, None))
        self.assertFalse(runs(div, 4, 0, False, False, 1, None))
        self.assertFalse(runs(div, 4, 0, False, False, None, 15))  # -8 / -1
        self.assertTrue(runs(div, 4, 0, False, False, None, 1))

    def test_a_quotient_that_does_not_fit_is_undefined_behavior(self):
        """LangRef.md:19976 and 20029. With saturation the quotient is a limit. A product does not trap here."""
        types = ("i32", "i32", "i1")
        for sign, a in (("S", 1 << 30), ("U", 1 << 31)):
            for tail, want in ((":1", True), (":1:edge", True), (":0", False)):
                self.assertEqual(Semantics.traps(f"G_{sign}DIVFIX{tail}", types, [a, 1, 0]), want)
            self.assertFalse(Semantics.traps(f"G_{sign}DIVFIXSAT:1", types, [a, 1, 0]))
            self.assertFalse(Semantics.traps(f"G_{sign}MULFIX:0", types, [a, 4, 0]))

    def test_the_examples_of_the_assignment(self):
        for sign in "SU":
            self.assertEqual({fixed_point.value(f"G_{sign}MULFIX:2", 32, 12, 8, up) for up in (0, 1)}, {24})
            self.assertEqual({fixed_point.value(f"G_{sign}DIVFIX:2", 32, 12, 8, up) for up in (0, 1)}, {6})
        minus = (1 << 32) - 12
        self.assertEqual(fixed_point.value("G_SMULFIX:2", 32, minus, 8), (1 << 32) - 24)
        self.assertEqual(fixed_point.value("G_SDIVFIX:2", 32, minus, 8), (1 << 32) - 6)


class Forms(unittest.TestCase):
    def test_illegal_forms(self):
        def one(code):
            return graph(fx.block(code, "%r"))
        for name in fixed_point.NAMES:
            limit = 31 if name[2] == "S" else 32
            for scale in (0, 1, limit):
                self.assertTrue(ChoiceProgram(one(f"%r = {name} %x, %y, {scale}")).blocks)
            for scale in (limit + 1, 999):
                with self.subTest(name=name, scale=scale), self.assertRaises(region_program.Unsupported):
                    ChoiceProgram(one(f"%r = {name} %x, %y, {scale}"))
            with self.subTest(name), self.assertRaises(Invalid):
                one(f"%n:_(i8) = G_TRUNC %y(i32)\n%r = {name} %x, %n, 1")
            # The production model has no rounding direction, so it accepts the exact products only.
            for scale in (0, 1):
                doc = one(f"%r = {name} %x, %y, {scale}")
                if "MUL" in name and not scale:
                    self.assertTrue(region_program.program(doc).blocks)
                else:
                    with self.assertRaisesRegex(region_program.Unsupported, "nondeterministic-value|unmodeled-effect"):
                        region_program.program(doc)

    def test_a_rounding_direction_gives_a_verdict_in_all_readings_only(self):
        """`programs` is the gate of each proof and each refutation, also in strict replay.

        It accepts a rounding direction, and `needs_check` then selects the claim about all readings.
        """
        def one(code):
            return graph(fx.block(code, "%r"))
        for name in fixed_point.NAMES:
            for scale in (0, 1):
                sides = dict(old=one("%z = G_FREEZE %x\n%r = G_XOR %z, %y"), new=one(f"%r = {name} %x, %y, {scale}"))
                for side, graphs in (("new", sides), ("old", dict(old=sides["new"], new=sides["old"]))):
                    with self.subTest(name=name, scale=scale, side=side):
                        exact, sat = "MUL" in name and not scale, name.endswith("SAT")
                        found = region_program.programs(graphs)
                        self.assertTrue(all(p.CHOICES for p in found.values()))
                        ups = {s: sum(n.endswith(region_program.UP) for n in p.names) for s, p in found.items()}
                        self.assertEqual(ups, {s: int(s == side and not exact) for s in ("old", "new")})
                        # Only a saturated result has one reading and no range.
                        self.assertEqual(region_partial.needs_check(*found.values()), not sat)

    def test_a_rounding_direction_does_not_stop_the_plan(self):
        """The model has an instruction for the direction that `where` does not have, so no other order is tried.

        `plan_choices` must then use `region_plan`. Another error of the first composition stops the complete batch.
        """
        for name in fixed_point.NAMES:
            line = f"%r = {name} %x, %y, 2"
            case, _ = fx.extract((fx.block("%c = G_CONSTANT i32 7\n" + line, "%r"), fx.block(line, "%r")))
            graphs = {s: case.files[f"graph.{s}.json"] for s in ("old", "new")}
            coverage, records = case.files["coverage.json"], case.files["instances.json"]["instances"]
            with self.subTest(name):
                self.assertTrue(case.nondeterministic() and case.ready())
                for scheduled in (False, True):
                    with self.assertRaisesRegex(region_compose.Failure, "need-stronger-fact"):
                        region_compose.Composer(graphs, coverage, records, scheduled)
                case.plan_choices()
                self.assertIs(type(case.plan), tuple, case.plan)


def program(lines, edge=False):
    """The choice program, with the second answer for a result that fits on one side only if `edge` is set."""
    p = ChoiceProgram(graph(lines))
    if edge:
        p.blocks = [([i if region_program.is_site(i) else region_partial.at_edge(i) for i in insts], term)
                    for insts, term in p.blocks]
    return p


def result(lines, given, edge, directions, outside=None, states=None):
    saved = dict(test_fields.REFERENCES)
    try:
        test_fields.REFERENCES.update({n: rounded(n, directions, edge) for n in fixed_point.NAMES})
        out = test_fields.run(lines, {"$vgpr1": None, **given}, outside, states)
        return out if out == test_flags.TRAP else test_flags.observed(out)["$vgpr0"]
    finally:
        test_fields.REFERENCES.update(saved)


def results(lines, given, edge, outside=None, states=None):
    """The single fixed-point operation in a production pair permits floor and ceiling."""
    def endpoint(up):
        return result(lines, given, edge, itertools.repeat(up), outside, states)
    return {endpoint(False), endpoint(True)}


def operands(name):
    """Inputs for the four-bit regressions, independent of both executors."""
    div = "div" in name
    top = 3 if name.startswith("s") else 4
    if name.endswith("_no_scale"):
        return 8, 8  # The shifted operands have magnitude two.
    if name.endswith("_scale"):
        # Consecutive shifts of an exact power of two give one and two.
        scale = min(int(name.split("_")[1]), top - 1)
        return (1 if div else 2), 1 << scale
    if name.endswith("_exchanged"):
        return 0, 1
    if name.endswith("_new_division"):
        return 1, 0
    if name.endswith("_from_sat"):
        limit = (1 << top) - 1
        return limit, 1 if div else limit
    if name.endswith("_early_truncation"):
        return 3, 3  # floor(9/4) differs from floor(3/2) squared.
    if "_overflow_" in name:
        return 1, 2  # xor differs from both subtraction and the false arm.
    return 1, 3  # Inexact at scale one for both product and quotient.


def assignment(name):
    return {f"$vgpr{k}": (4, value) for k, value in enumerate(operands(name))}


def trace(p):
    # The second independent rounding goes up. A shared rounding always goes down.
    sites = [k for k, i in enumerate(p.blocks[0][0]) if region_choice.is_site(i)]
    return [[0] * sites[1] + [1]] if len(sites) == 2 else [[]]


class Choices(unittest.TestCase):
    def test_the_choice_programs_and_the_oracle_agree(self):
        for name, (source, target, _) in CHOICES.items():
            entry = assignment(name)
            for edge in (False, True):
                for lines in (source, target):
                    p = program(lines, edge)
                    end = execute_choice(p, trace(p), registers(entry))
                    want = result(lines, {k: v for k, (_, v) in entry.items()}, edge, iter((False, True)))
                    got = test_flags.TRAP if end[0] == "undefined" else end[2][0][-1]
                    self.assertEqual(got, POISON if want is None else want, name)

    def test_the_legal_form_of_each_pair(self):
        """MachineVerifier accepts the legal form, and it has the results of the model input for the same low bits."""
        sides = [{n: fixed_cases.legal(c[k]) for n, c in CHOICES.items()} for k in (0, 1)]
        if fx.LLC:
            self.assertEqual([legal_mir.errors(fx.LLC, fx.module(x)) for x in sides], [None, None])
        for name in ("smulfix_floor", "udivfixsat_2_same", "sdivfix_1_scale", "umulfix_twice_to_once"):
            for small, full in zip(CHOICES[name][:2], (x[name] for x in sides)):
                low, high = program(small), program(full)
                entry = assignment(name)
                given = {n: (32, v | 0xabcd0) for n, (_, v) in entry.items()}
                def observe(p, e):
                    end = execute_choice(p, trace(p), registers(e))
                    return end if end[0] != "returns" else end[2][0][-1]
                self.assertEqual(observe(high, given), observe(low, entry), name)

    def test_there_is_a_wrong_and_a_correct_pair_for_each_operation(self):
        for name in fixed_point.NAMES:
            found = {expected for source, target, expected in CHOICES.values()
                     if any(re.search(name + " %", x) for x in source)}
            self.assertEqual(found, {True, False}, name)


def refute(name):
    """The Lean text of the refutation of one wrong pair in each reading."""
    source, target, _ = CHOICES[name]
    text = []
    for edge in (False, True):
        a, b = (program(x, edge) for x in (source, target))
        entry, fuel, coins = assignment(name), 1, trace(b)
        here = name + "_edge" * edge
        text += [f"def {here}_old : ChoiceProgram := {a.lean()}", f"def {here}_new : ChoiceProgram := {b.lean()}",
                 f"theorem {here} : ¬ {here}_old.Refines {here}_new :=",
                 f"  ChoiceProgram.not_refines_of_refutes (z := {entry_text(entry)}) (fuel := {fuel})",
                 f"    (coins := {coins}) (by decide +kernel)", f"#print axioms {here}",
                 f"#guard !{here}_old.refutes {here}_old {entry_text(entry)} {fuel} {coins}"]
    return text


class Lean(unittest.TestCase):
    """These tests run `lake env lean`, so they need the built library."""

    def lean(self, texts):
        """Run some files at the same time. Return their output lines."""
        def one(path):
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=fx.ROOT, capture_output=True, text=True,
                                  env={"LEAN_NUM_THREADS": "2", **os.environ})
        with tempfile.TemporaryDirectory() as tmp:
            paths = [Path(tmp) / f"Fixed{k}.lean" for k in range(len(texts))]
            for path, text in zip(paths, texts):
                path.write_text("\n".join(["import GMIR.Choice", "open GMIR Lean", *text]) + "\n")
            runs = each(one, paths)
        for run in runs:
            self.assertEqual(run.returncode, 0, run.stdout[:3000] + run.stderr[:1000])
        return [run.stdout for run in runs]

    def test_refutations(self):
        names = [n for n, (_, _, expected) in CHOICES.items() if not expected]
        texts = list(map(refute, names))
        output = "".join(self.lean([[x for text in texts[k::WORKERS] for x in text] for k in range(WORKERS)]))
        audits = dict(re.findall(r"'(\w+)' depends on axioms: \[([^\]]*)\]", output))
        self.assertEqual(sorted(audits), sorted(n + s for n in names for s in ("", "_edge")))
        for name, axioms in audits.items():
            self.assertLessEqual({a.strip() for a in axioms.split(",")}, AXIOMS, name)

    def test_programs_and_executions_agree(self):
        """Check the named rounding trace for each side and reading."""
        parts = [([], []) for _ in range(WORKERS)]
        for k, (name, lines, edge) in enumerate((n, x, e) for n, (*sides, _) in CHOICES.items() for x in sides for e in (False, True)):
            text, want = parts[k % WORKERS]
            p = program(lines, edge)
            text += [f"def p{k} : ChoiceProgram := {p.lean()}", f"#eval IO.println p{k}.json.compress"]
            want.append(p.echo())
            entry, coins = assignment(name), trace(p)
            text.append(f"#eval IO.println (p{k}.traceEnd {coins} {entry_text(entry)}).compress")
            end = execute_choice(p, coins, registers(entry))
            want.append(list(end) if end[0] != "returns" else
                        ["returns", end[1], [None if v == POISON else v for *_, v in end[2]]])
        for output, (_, want) in zip(self.lean([text for text, _ in parts]), parts, strict=True):
            self.assertEqual([json.loads(s) for s in output.splitlines()], json.loads(json.dumps(want)))


def permits(source, target):
    """Each target result has a source result that permits it."""
    trap = test_flags.TRAP
    return all(any(s in (trap, t) or s is None and t != trap for s in source) for t in target)


# (edge, a product that does not fit): the points that the pin does not decide (docs/phase27/fields-and-fixed-point.md).
READINGS = [(edge, outside) for edge in (False, True) for outside in (None, test_flags.TRAP)]


class Readings(legal_pairs.Verified, test_flags.Pairs):
    """`Pairs` for operations with operands without a result. `test_fields.run` decides in both readings."""
    SHARDS = test_fields.SHARDS
    # Pairs whose source has a choice. `test_fields.run` has one result for each input, so another test decides them.
    CHOSEN = ()
    READINGS = (None, test_flags.TRAP)

    @staticmethod
    def permitted(source, target, given, reading):
        return test_flags.allowed(*(test_fields.run(x, given, reading) for x in (source, target)))

    def test_the_verdicts_agree_with_langref(self):
        for name, (source, target, expected) in self.cases.items():
            if expected == flag_cases.OPEN or name in self.CHOSEN:
                continue
            with self.subTest(name):
                given = test_flags.registers((3, 1))
                if expected == flag_cases.REFUTED:
                    # The input of the kernel theorem is a counterexample here too.
                    given = test_flags.registers((None, None)) | self.rows[name]["function"]["inputs"]
                for reading in self.READINGS:
                    self.assertEqual(self.permitted(source, target, given, reading), expected != flag_cases.REFUTED)


@real_library_check
class Production(Readings, unittest.TestCase):
    """An inexact operation has several results, so this class compares the complete sets of results."""
    CASES = fixed_cases
    READINGS = READINGS

    @staticmethod
    def permitted(source, target, given, reading):
        return permits(*(results(x, given, *reading) for x in (source, target)))

    def test_the_theorem_has_the_range(self):
        """A claim about a product without saturation is the claim with the range. A saturating one has no range."""
        for name, want in dict(smulfix_is_mul="Program.RefinesInRangeOn ", umulfix_wrong_operand="Program.RefutedInRangeOn ",
                               smulfixsat_commutes="Program.RefinesOn ", sdivfix_2="ChoiceProgram.RefutedInRangeOn ").items():
            self.assertTrue(self.rows[name]["function"]["theorem"].startswith("GMIR." + want), name)
        for name in ("smulfix_is_mul_unbounded", "umulfix_is_mul_bound_too_large", "umulfix_commutes_unbounded"):
            self.assertIn("unspecified-result: no proof that each operand of G_", json.dumps(self.rows[name]), name)

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_operation_is_in_the_theorem(self):
        for name, want in dict(smulfix_is_mul=".fix ⟨true, false, false⟩ 0", umulfixsat_commutes=".fix ⟨false, false, true⟩ 0").items():
            path, = self.root.glob(f"*/out/evidence/*-{name}")
            doc = json.loads((path / "graph.old.json").read_bytes())
            text = "".join(map(region_program.lean_inst, region_program.program(doc).blocks[0][0]))
            self.assertEqual(text.count(want), 1, name)

    @native_report.retired(native_report.DOCUMENTS)
    def test_evidence_with_another_operation_is_rejected(self):
        """A graph without the saturation, with correct digests, is not a graph of the captured MIR."""
        path, = self.root.glob("*/out/evidence/*-smulfixsat_is_not_mul")
        before = {p: p.read_bytes() for p in path.iterdir() if p.is_file()}

        def change(doc):
            ins, = [x for x in doc["instrs"] if x["opKey"] == "G_SMULFIXSAT:0"]
            ins["opKey"] = "G_SMULFIX:0"
        try:
            test_fields.edit(path, "graph.old.json", change)
            test_fields.reseal(path)
            with self.assertRaises((region_replay.RegionError, region_replay.proof.Rejected)):
                region_replay.strict(path)
        finally:
            for p, data in before.items():
                p.write_bytes(data)


class Rounded(unittest.TestCase):
    def test_the_rounding_operand_of_a_statement_is_a_literal(self):
        """A product with the scale 0 is exact. A JSON statement cannot give its direction from a register or as another bit."""
        def text(direction):
            product = ["%r", "G_SMULFIXSAT:0", [8], ["%x", "%y", direction]]
            return json.dumps(dict(inputs=[["%x", 8], ["%y", 8], ["%d", 1]], guard=["true"], outputs=[["%r", "%r"]],
                                   source=[product], target=[product]))
        mir.read_rewrite(text(["lit", 1, "0"]))
        for wrong in ("%d", ["lit", 1, "1"]):
            with self.subTest(wrong), self.assertRaisesRegex(Invalid, "rounding operand of G_SMULFIXSAT:0"):
                mir.read_rewrite(text(wrong))


class Standalone(unittest.TestCase):
    """A standalone rewrite of a quotient without saturation. No function shows that the quotient fits, so its form must."""

    def accepted(self, *args):
        try:
            return models.quotient_fits(*args)
        except mir.Unsupported as exc:
            self.assertIn("unspecified-result: no proof that each quotient of", str(exc))

    def test_the_range_theorem_for_each_form(self):
        unsigned, signed = "G_UDIVFIX", "G_SDIVFIX"
        def mask(m):
            return "G_AND", 4, 0, models.lit(4, m)
        self.assertIn("unsignedZeroFits", self.accepted(unsigned, 4, 0, 0, 1))
        self.assertIn("maskedFits", self.accepted(unsigned, 4, 1, mask(7), 1))
        self.assertIsNone(self.accepted(unsigned, 4, 1, mask(8), 1))
        self.assertIn("maskedFits", self.accepted(signed, 4, 1, mask(3), 1))
        self.assertIsNone(self.accepted(signed, 4, 1, mask(4), 1))
        self.assertIn("signedExtendFits", self.accepted(signed, 4, 1, ("G_SEXT_INREG:2", 4, 0), 1))
        self.assertIsNone(self.accepted(signed, 4, 1, ("G_SEXT_INREG:3", 4, 0), 1))
        self.assertIn("signedConstantFits", self.accepted(signed, 4, 1, 0, models.lit(4, 2)))
        self.assertIsNone(self.accepted(signed, 4, 1, 0, models.lit(4, 14)))  # min / -1

    @staticmethod
    def files():
        """name: a text that a complete lowering theorem covers, but some quotient does not fit."""
        def example(name):
            return (fx.ROOT / "examples" / (name + ".mir")).read_text()
        out = {"scale_15": example("sdivfix16").replace("DIVFIXSAT", "DIVFIX").replace("G_TRUNC_SSAT_S", "G_TRUNC")}
        for name in ("sdivfix", "sdivfix-zero"):
            text = example(name)
            out[name] = "".join(s for s in text.splitlines(True) if "G_AND %x" not in s).replace("%v", "%x")
        # One bit more than the largest mask, one bit more in the dividend, and the reduced divisor -1.
        out["mask"] = example("sdivfix").replace("8388607", "16777215")
        out["sext"] = example("sdivfix-sext").replace("%x, 16", "%x, 24")
        out["constant"] = example("sdivfix-constant").replace("i32 768", "i32 -256").replace("i32 3", "i32 -1")
        return out

    def test_a_form_without_a_range_gives_no_verdict(self):
        for name, text in self.files().items():
            with self.subTest(name):
                with self.assertRaisesRegex(mir.Unsupported, "unspecified-result: no proof that each quotient of G_SDIVFIX fits"):
                    mir.read_rewrite(text)

    @real_library_check
    def test_an_old_certificate_without_a_range_is_rejected(self):
        """The commands refuse the text, and replay refuses a certificate with the theorem that has the range as its premise."""
        text = self.files()["scale_15"]
        with tempfile.TemporaryDirectory() as tmp:
            path, cert = Path(tmp) / "a.mir", Path(tmp) / "a.gmir"
            path.write_text(text)
            for command in ("prove", "verify", "export-lean"):
                run = gmir(command, path)
                self.assertEqual(run.returncode, 3, run.stdout + run.stderr)
                self.assertIn("unspecified-result", run.stdout)
            good = gmir("prove", fx.ROOT / "examples/sdivfix16.mir", "--certificate", cert)
            self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
            self.assertEqual(gmir("replay", cert).returncode, 0)
            package = json.loads(cert.read_bytes())
            package["body"]["rewrite"] = text
            package["sha256"] = proof.digest(package["body"])
            cert.write_bytes(proof.canonical(package) + b"\n")
            run = gmir("replay", cert, "--rewrite", path)
            self.assertNotEqual(run.returncode, 0, run.stdout)
            self.assertNotIn("ACCEPTED", run.stdout)

    def test_the_theorem_has_the_range(self):
        for name, theorem in dict([("sdivfix", "maskedFits"), ("sdivfix-zero", "maskedFits"), ("udivfix-zero", "unsignedZeroFits"),
                                   ("sdivfix-sext", "signedExtendFits"), ("sdivfix-constant", "signedConstantFits")]).items():
            _, dag, layout = mir.read_rewrite((fx.ROOT / "examples" / (name + ".mir")).read_text())
            self.assertIn(f"claim (And.intro (FixedDivision.{theorem} ", proof.statement(dag, layout), name)


class RoundingMeaning(unittest.TestCase):
    """The expected verdicts of rounding_cases.py and fixed_cases.py against the oracle, without the pipeline."""

    def test_the_expected_verdicts(self):
        # Refutations are checked on their certified inputs by Production and Rounding.
        for table in (rounding_cases, fixed_cases):
            for name, (source, target, expected) in table.build().items():
                if expected in (flag_cases.PROVED, flag_cases.VALID):
                    for reading in READINGS:
                        states = set()
                        self.assertTrue(permits(*(results(x, test_flags.registers((3, 1)), *reading, states)
                                                  for x in (source, target))), name)
                        self.assertNotIn(test_fields.OUTSIDE, states, name)

    def test_another_scale_is_wrong_at_five_bits(self):
        """An exact power of two has disjoint results for adjacent scales."""
        for name in fixed_point.NAMES:
            op = name[2] == "S", "DIV" in name, name.endswith("SAT")
            top = 5 - op[0]
            for scale in (0, 2) if op[1] else (1, top - 1):
                a, b = (1 if op[1] else 2), 1 << scale
                for edge in (False, True):
                    for up in (False, True):
                        def value(s):
                            self.assertTrue(runs(op, 5, s, edge, up, a, b))
                            return oracle.value(op, 5, s, edge, up, a, b)
                        self.assertEqual((value(scale), value(scale + 1)), (1, 2) if op[1] else (2, 1))


@real_library_check
class Rounding(legal_pairs.Verified, test_flags.Pairs, unittest.TestCase):
    """27B05 to 27B07 for inexact results. Each verdict is about the complete set of permitted results."""
    CASES = rounding_cases
    SHARDS = 6

    def test_the_verdicts_agree_with_langref(self):
        """The input of each kernel refutation gives a target result outside the source set, in each reading."""
        for name, (source, target, expected) in self.cases.items():
            if expected != flag_cases.REFUTED:
                continue
            given = test_flags.registers((None, None)) | self.rows[name]["function"]["inputs"]
            states = set()
            for reading in READINGS:
                with self.subTest(name, reading=reading):
                    self.assertFalse(permits(*(results(x, given, *reading, states) for x in (source, target))), given)
            self.assertLessEqual(states, {test_fields.INSIDE}, name)


if __name__ == "__main__":
    unittest.main()
