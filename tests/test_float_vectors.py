"""Fixed-length vectors with floating-point lanes (Phase 2.9, D1: 29D01 to 29D04).

`Model` compares each expected result with the independent interpreter of tests/float_text_model.py. `Import` tests the reader and
the executor of the product. `Production` uses `gmir diff` and strict replay. `Lean` checks tests/RegionFloatVector.lean.
`Historical` replays the pair of 29A08 as a vector function. `Ledger` tests tests/float_core_ledger.py. The combinations of
operation, format and number of lanes are in tests/test_float_matrix.py.
"""
import json
from pathlib import Path
import re
import sys
import unittest

import float_cases
import float_matrix_cases
import float_memory_cases
import float_text_model
import float_pairs
import float_vector_cases as cases
import region_fixtures as fx
import region_graph
from float_core_ledger import AXIOM_LISTS, BITS, CASES, FROZEN, LEDGER, REFUSED, WAITS
from float_pairs import ROOT, lanes
from mir import Invalid
from region_choice import refines
from explicit_semantics import behaviors
from region_float import Env, Unsupported, program_of
from region_program import location
from region_vector import place
if __package__:
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

CORPUS = Path.home() / "gmir/p2-work/corpus5/prelegalizer-combiner-fptrunc_fpext"
HISTORY = "fptrunc_fpext_v2s16_to_v2s32_to_v2s16"


def program(lines, **kw):
    return program_of(fx.module({"f": lines}, **kw), "f")


def shape(lines, register):
    """(number of lanes, width) of a vector register, or None."""
    m = re.search(rf"<(\d+) x \w*?(\d+)>\) = COPY {re.escape(register)}\b", "\n".join(lines))
    return m and (int(m[1]), int(m[2]))


def entry(lines, inputs):
    """The entry state of the executor: one register for each lane."""
    found = {}
    for register, value in inputs.items():
        if s := shape(lines, register):
            n, w = s
            values = value if isinstance(value, tuple) else [value >> k * w & (1 << w) - 1 for k in range(n)]
            found.update([((w, location(place(register, k, n, w))), x) for k, x in enumerate(values)])
        else:
            found[(32, location(register))] = value
    # A register that is not in the state is poison.
    return dict((k, x) for k, x in found.items() if x is not None)


def stated(lines, given):
    """{register: value} for the inputs of `WITNESS`, which has a list for the lanes of a vector."""
    return {r: sum(x << k * shape(lines, r)[1] for k, x in enumerate(v)) if isinstance(v, list) else v for r, v in given.items()}


def wrong_lanes(old, new, inputs):
    """[(index, bits of the source, bits of the target)] for a pair with one result on each side."""
    results = []
    for lines in (old, new):
        (registers, _), = float_text_model.outcomes(lines, inputs)
        (_, value), = registers
        results.append(float_text_model.flat(value))
    return [(k, x, y) for k, (x, y) in enumerate(zip(*results, strict=True)) if x != y]


def returned(lines, inputs, k=0):
    """The possible bits of the lane `k` of the only result."""
    return {float_text_model.flat(registers[0][1])[k] for registers, _ in float_text_model.outcomes(lines, inputs)}


class Model(float_pairs.Model, unittest.TestCase):
    CASES = cases

    @staticmethod
    def state(name, old):
        if name in cases.WITNESS:
            return (stated(old, cases.WITNESS[name]),)
        # The two zeros compare equal with different bits. Lane 1 carries a signaling NaN.
        values = {"$vgpr0": 0x7C018000, "$vgpr1": 0x3C000000,
                  "$vgpr0_vgpr1": 0xBF80000080000000, "$vgpr0_vgpr1_vgpr2_vgpr3": 0x80000000}
        if name == "add_nnan_v2f32":
            values["$vgpr0_vgpr1"] = 0x7FC0000000000000
        if name == "nnan_is_for_one_lane":
            values["$vgpr0_vgpr1"] = 0x3F8000007FC00000
        if name.startswith("splat"):
            values["$vgpr0"] = 0x7C01
        return ({r: values[r] for r in re.findall(r"= COPY (\$\w+)", "\n".join(old))},)

    def test_the_witnesses(self):
        """Each wrong pair with a choice has a stated input, and the wrong lane has a stated index."""
        self.assertEqual({n for n, c in cases.CHOICES.items() if not c[2]}, set(cases.WITNESS))
        for name, given in cases.WITNESS.items():
            old, new, _ = cases.CHOICES[name]
            inputs = stated(old, given)
            self.assertFalse(float_text_model.refines(old, new, inputs), name)
            if name in cases.WRONG_LANE:
                self.assertEqual([k for k, _, _ in wrong_lanes(old, new, inputs)], [cases.WRONG_LANE[name]], name)
        old, new, _ = cases.CHOICES["add_zero_lane_two"]
        self.assertEqual(wrong_lanes(old, new, stated(old, cases.WITNESS["add_zero_lane_two"])), [(2, 0, 0x80000000)])

    def test_a_nan_lane_is_not_poison(self):
        """29D02. The mask with an undefined lane gives poison there, and a NaN lane is one value."""
        nan = dict([("$vgpr0", 0x7C017C01)])
        self.assertEqual([returned(cases.shuffled("0, undef"), nan, k) for k in (0, 1)], [set([0x7C01]), set([None])])
        self.assertEqual([returned(cases.SAME, nan, k) for k in (0, 1)], [set([0x7C01]), set([0x7C01])])

    def test_a_poison_lane_decides_the_register_form(self):
        """29D02. The two forms are equal for values. With one poison lane the integer of the register loses the other lane."""
        for old, new in cases.OPEN.values():
            self.assertTrue(float_text_model.refines(old, new, dict([("$vgpr0", (0x3C00, 0x7C01))])))
            self.assertFalse(float_text_model.refines(old, new, dict([("$vgpr0", (None, 0x7C01))])))

    def test_a_flag_belongs_to_each_lane(self):
        """29D02: a NaN in one lane does not make another lane poison."""
        lines = cases.second("nnan ")
        for low, high, want in ((0x7FC00000, 0x3F800000, 0xBF800000), (0x3F800000, 0x7FC00000, None)):
            self.assertEqual(returned(lines, dict([("$vgpr0_vgpr1", high << 32 | low)])), set([want]))


class Import(unittest.TestCase):
    def test_gaps(self):
        for name, (lines, reason) in cases.GAPS.items():
            with self.subTest(name=name), self.assertRaisesRegex((Unsupported, Invalid), reason):
                program(lines)

    def test_pairs(self):
        """The imported program has the same answer on the named state, including a poison lane."""
        for name, (old, new, *_) in {**cases.BITS, **cases.CHOICES, **cases.OPEN}.items():
            sides = [program(x).at(Env()) for x in (old, new)]
            x = {"$vgpr0": (None, 0x7C01)} if name in cases.OPEN else Model.state(name, old)[0]
            with self.subTest(name=name, x=x):
                found = refines(*(behaviors(p, entry(old, x), limit=2000000) for p in sides))
                self.assertEqual(found, float_text_model.refines(old, new, x))

    def test_each_lane_has_a_choice_and_a_copy_has_none(self):
        """29D03: the number of sites in the imported program."""
        for lines, count in ((cases.splat(1), 1), (cases.splat(2), 2), (cases.trip(cases.V2H, "<2 x f32>"), 4),
                             (cases.trip(cases.V2B, "<2 x f32>"), 4), (cases.with_constant(cases.V4F, "G_FADD", *["1.0"] * 4), 4)):
            sites = [i for b, _ in program(lines).blocks for i in b if i[0] in ("cast", "arith")]
            self.assertEqual(len(sites), count, lines)


class Production(float_pairs.Pairs, unittest.TestCase):
    CASES = cases

    def located(self, rows):
        """29D01: reconstruct the wrong lane and bits from the checked function inputs."""
        for name in rows.keys() & cases.WRONG_LANE.keys():
            old, new, _ = cases.BITS[name]
            inputs = lanes(rows[name]["function"]["inputs"])
            found = wrong_lanes(old, new, inputs)
            self.assertEqual([k for k, _, _ in found], [cases.WRONG_LANE[name]], (name, inputs))
            # Check the bits independently on the exact entry of the replayed function proof.
            results = []
            for lines in (old, new):
                (kind, _, outputs), = behaviors(program(lines).at(Env()), entry(lines, inputs))
                self.assertEqual(kind, "returns", name)
                results.append([value for _, _, value in outputs])
            self.assertEqual([(k, x, y) for k, (x, y) in enumerate(zip(*results, strict=True)) if x != y],
                             found, (name, inputs))

    def test_verdicts_0(self):
        self.located(self.share(0, 3))

    def test_verdicts_1(self):
        self.located(self.share(1, 3))

    def test_verdicts_2(self):
        self.located(self.share(2, 3))

    def test_no_verdict_for_a_choice_or_a_gap(self):
        self.undecided(cases.masked(-1, -1))


# Strict replay of each pair that `Production` decides. `Ledger` in tests/test_float_vectors.py tests that none is missing.
@real_library_check
class Replay0(float_pairs.Pairs, unittest.TestCase):
    CASES, PART = cases, (0, 3)

    def test_strict_replay(self):
        self.replayed(*self.PART)


@real_library_check
class Replay1(float_pairs.Pairs, unittest.TestCase):
    CASES, PART = cases, (1, 3)

    def test_strict_replay(self):
        self.replayed(*self.PART)


@real_library_check
class Replay2(float_pairs.Pairs, unittest.TestCase):
    CASES, PART = cases, (2, 3)

    def test_strict_replay(self):
        self.replayed(*self.PART)


class Lean(float_pairs.Theorems, unittest.TestCase):
    FILE, SPACE, CASES = "tests/RegionFloatVector.lean", "RegionFloatVectorTest", cases

    @staticmethod
    def programs(old, new):
        return program(old), program(new)


class Historical(unittest.TestCase):
    """29D04. The captured function has no format, so it gets no verdict. With a stated format each direction has a theorem."""

    def test_the_captured_text_has_no_verdict(self):
        old, _ = float_cases.HISTORY
        with self.assertRaisesRegex(Unsupported, "fp-format-unknown"):
            program(old)

    def test_the_reason_for_the_old_verdict(self):
        """An earlier tool gave REFUTED. It read `s16` as f16, and let the source return only the quieted NaN."""
        x, source, target = cases.OLD_VERDICT
        inputs = dict([("$vgpr0", x)])
        # LangRef.md also permits the NaN operand without a change. That is the result of the target.
        self.assertLessEqual(set([source, target]), returned(cases.trip(cases.V2H, "<2 x f32>"), inputs))
        # The other direction has no such permission: the source returns only its operand.
        self.assertEqual(returned(cases.SAME, inputs), set([target]))
        # In bf16 the same bits are a number, and each conversion has one result.
        self.assertEqual(returned(cases.trip(cases.V2B, "<2 x f32>"), inputs), set([target]))

    @unittest.skipUnless(CORPUS.is_dir(), "the corpus is not on this machine")
    def test_the_capture(self):
        for side, body in zip(("before", "after"), float_cases.HISTORY):
            rows = region_graph.read_functions((CORPUS / f"{side}.mir").read_text())[HISTORY]["body"]
            rows = [x["text"].strip() for x in rows]
            self.assertEqual([x for x in rows if x and not x.startswith(("bb.", "liveins:"))], body)
        row = json.loads((CORPUS / "out/report.json").read_text())["functions"][HISTORY]
        self.assertEqual(row["status"], "REFUTED")
        found, (x, source, target) = row["forward"]["counterexample"], cases.OLD_VERDICT
        self.assertEqual(found["observed"]["outputs"][0], [format(v, "04x") for v in (source, target)])
        self.assertEqual(found["witness"]["%in0"][0][0], format(x, "04x"))


class Ledger(unittest.TestCase):
    def test_the_rows(self):
        self.assertEqual(list(LEDGER), [f"29D{k:02}" for k in range(1, 9)])
        decided = BITS
        for key, row in LEDGER.items():
            with self.subTest(key=key):
                self.assertLessEqual(set(row["production"]), decided.keys())
                self.assertLessEqual(set(row["functions"]), CASES.keys() - decided.keys())
                # A row with a theorem but no verdict names the stage that is missing.
                self.assertEqual(bool(row["functions"]), any(x.startswith("2.6 C2") for x in row["open"]))
                self.assertEqual({CASES[n][2] for n in (*row["production"], *row["functions"])}, {True, False})

    def test_each_case_has_one_row(self):
        self.assertEqual(sum(len(m.BITS) + len(m.CHOICES) for m in (cases, float_matrix_cases, float_memory_cases)), len(CASES))
        for fields, names in (("production", "functions"), CASES), (("refused",), REFUSED), (("waits",), WAITS):
            found = [n for row in LEDGER.values() for f in fields for n in row[f]]
            self.assertEqual(len(found), len(set(found)))
            self.assertEqual(set(found), set(names))

    def test_each_production_pair_is_checked_again(self):
        """The strict replay tests of the three modules cover the field `production`, and each pair one time."""
        import test_float_matrix
        import test_float_memory
        found = [n for m in (sys.modules[__name__], test_float_matrix, test_float_memory) for n in float_pairs.whole_replay(m)]
        self.assertEqual(len(found), len(set(found)))
        self.assertEqual(set(found), {n for row in LEDGER.values() for n in row["production"]})

    def test_the_frozen_cases(self):
        """Each case of the frozen ledger has pairs with its expected results, and each pair belongs to that ID."""
        self.assertEqual({"/".join(k) for k in FROZEN}, set("""29D01/add 29D01/mul 29D01/compare_select 29D01/convert 29D01/values
            29D01/lane 29D02/unselected 29D02/nan_not_poison 29D02/flags 29D03/shared 29D03/independent 29D04/typed 29D05/copy
            29D06/equal 29D06/wide 29D06/zext 29D06/format 29D06/address 29D06/environment 29D07/equal 29D07/rounding 29D07/wide
            29D07/masked 29D08/joint 29D08/independent 29D08/zero""".split()))
        for (key, case), kinds in FROZEN.items():
            for kind, names in kinds.items():
                with self.subTest(key=key, case=case, kind=kind):
                    self.assertTrue(names)
                    self.assertEqual({(CASES.get(n) or WAITS[n])[2] for n in names}, {kind == "P"})
                    row = LEDGER[key]
                    self.assertLessEqual(set(names), {*row["production"], *row["functions"], *row["waits"]})
        # Both directions of each mandatory form of a fused access.
        for kind, key in ("load", "29D06"), ("store", "29D07"):
            self.assertEqual(set(FROZEN[key, "equal"]["P"]), {
                f"{way}_{kind}_{a}_{b}" for way in ("fuse", "split") for a, b in float_memory_cases.FORMS[kind]})
            self.assertEqual(len(float_memory_cases.FORMS[kind]), 5)

    def test_each_theorem_exists(self):
        source = "\n".join((ROOT / "GMIR" / n).read_text() for n in ("FPLane.lean", "FPMemory.lean"))
        audited = "\n".join((ROOT / p).read_text() for p in AXIOM_LISTS)
        for row in LEDGER.values():
            for name in row["mathematics"]:
                self.assertRegex(source, rf"theorem {name}\b")
                self.assertRegex(audited, rf"#print axioms (?:GMIR\.)?{name}\n")


if __name__ == "__main__":
    unittest.main()
