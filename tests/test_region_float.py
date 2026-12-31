"""Floating-point formats and NaN results in the function pipeline (Phase 2.9, 29A01 to 29A08).

`Import` uses Python only. `Lean` runs tests/RegionFloat.lean and compares the Lean definitions with stated results. `Production` runs `gmir diff` and strict replay on each pair of float_cases.py. A method `test_29aNN` has the
acceptance ID 29ANN.
"""
import json
from pathlib import Path
import re
import tempfile
import unittest

import region_fixtures as fx
import float_cases
import native_report
from float_cases import FRACTION, INFINITY, LEAN, WIDTH
from float_verdicts import PROVED, REFUTED, REJECTED, Verdicts, modules, run_lean, run_legal
from slots import slot
from test_flags import AXIOMS

CASES = float_cases.build()
PAIRS = [(a, b) for a in WIDTH for b in WIDTH if WIDTH[a] != WIDTH[b]]
# 29A01: the frozen patterns of tests/data/float-ledger.json as numbers. The two signs of 0, the least and the largest subnormal, the
# least and the largest normal number, infinity, the quiet and the signaling NaN, then 1.0.
BOUNDARY = {ty: [int(x, 16) for x in text.split()] for ty, text in dict(
    f16="0000 8000 0001 8001 03ff 83ff 0400 8400 7bff fbff 7c00 fc00 7e00 fe00 7c01 fc01 3c00",
    bf16="0000 8000 0001 8001 007f 807f 0080 8080 7f7f ff7f 7f80 ff80 7fc0 ffc0 7f81 ff81 3f80",
    f32="""00000000 80000000 00000001 80000001 007fffff 807fffff 00800000 80800000 7f7fffff ff7fffff 7f800000 ff800000
        7fc00000 ffc00000 7f800001 ff800001 3f800000""",
    f64="""0000000000000000 8000000000000000 0000000000000001 8000000000000001 000fffffffffffff 800fffffffffffff
        0010000000000000 8010000000000000 7fefffffffffffff ffefffffffffffff 7ff0000000000000 fff0000000000000
        7ff8000000000000 fff8000000000000 7ff0000000000001 fff0000000000001 3ff0000000000000""").items()}


def with_attributes(names):
    """One module with the fold of `trip_f16` in each environment of float_cases.ENVIRONMENTS."""
    texts = []
    for text in modules({n: CASES["trip_f16"] for n in names}):
        groups = re.search(r"  attributes #0 = \{ (.*) \}\n", text)
        lines = []
        for k, name in enumerate(names):
            text = text.replace(f"@{name}() #0 ", f"@{name}() #{k} ")
            lines.append(f"  attributes #{k} = {{ {float_cases.ENVIRONMENTS[name][0]} {groups[1]} }}\n")
        texts.append(text.replace(groups[0], "".join(lines)))
    return texts


class Import(unittest.TestCase):
    def test_the_boundary_is_the_frozen_list(self):
        """29A01: each pattern that the ledger names is in the cases, and its negative form too."""
        rows = json.loads((fx.ROOT / "tests/data/float-ledger.json").read_text())["items"]["29A01"]["cases"]
        self.assertEqual(set(rows), set(WIDTH))
        for ty, w in WIDTH.items():
            with self.subTest(ty):
                self.assertEqual(float_cases.boundary(ty), BOUNDARY[ty])
                named = {int(x, 16) for x in re.findall(r"0x([0-9a-f]+)", rows[ty]["expected"])}
                self.assertEqual(bool(named), ty != "f64")
                self.assertLessEqual(named | {x | 1 << w - 1 for x in named}, set(BOUNDARY[ty]))


class Lean(unittest.TestCase):
    def test_theorems(self):
        """29A01, 29A04, 29A05, 29A07 and 29A08: the theorems, and their axioms."""
        self.assertEqual(run_lean(self, "tests/RegionFloat.lean").strip(), "5 theorems here, 20 in the library")

    def test_the_lean_functions_give_the_stated_results(self):
        rows = []
        for a, b in PAIRS:
            f, g = LEAN[a], LEAN[b]
            # Choice 4 carries the high payload and the signaling bit, even with discarded high choice bits.
            nan = INFINITY[a] | 1 << FRACTION[a] - 2
            want = INFINITY[b] | 1 << FRACTION[b] - 2
            rows.append(f"(castRun .none {f} {g} {nan} ((4 + 2 ^ FPFormat.coins {g}) % 2 ^ FPFormat.coins {g}), {want})")
            rows.append(f"(castRun .none {f} {g} {1 << WIDTH[a] - 1} 0, {1 << WIDTH[b] - 1})")
        parts = [rows[k:k + 200] for k in range(0, len(rows), 200)]
        text = "import GMIR.FPProgram\nopen GMIR\n" + "".join(
            f"example : ([{', '.join(p)}] : List (Nat × Nat)).all (fun x => x.1 == x.2) = true := by decide +kernel\n" for p in parts)
        # 29A01: `boundary_classes` is about the frozen patterns.
        text += "".join(f"example : (FPFormat.boundary {f}).map Prod.fst = {BOUNDARY[ty]} := by decide +kernel\n"
                        for ty, f in LEAN.items())
        run_lean(self, text=text)


@fx.real_library_check
class Production(Verdicts, unittest.TestCase):
    cases = CASES

    def test_no_counterexample_for_a_correct_pair(self):
        for name, (_, _, _, want) in CASES.items():
            if want == PROVED:
                with self.subTest(name):
                    self.assertNotEqual(self.rows[name]["status"], REFUTED)
                    self.assertNotEqual(self.replays[name]["claim"]["status"], REFUTED)

    def test_no_wrong_verdict(self):
        """Each pair has its expected verdict, and each other pair has none."""
        self.assertEqual(set(self.rows), set(CASES) - set(REJECTED))
        for want in (PROVED, REFUTED):
            self.decided(want, *(n for n, c in CASES.items() if c[3] == want))
        self.refused(*(n for n, c in CASES.items() if c[3] not in (PROVED, REFUTED)))
        self.assertEqual({n for n, c in CASES.items() if c[3] is None}, float_cases.OPEN)

    def test_29a01(self):
        for ty in WIDTH:
            self.decided(PROVED, "import_" + ty)
            self.decided(REFUTED, "import_quieted_" + ty)

    def test_29a02(self):
        self.decided(PROVED, "one_f16", "small_bf16")
        self.decided(REFUTED, "one_as_bf16")
        self.refused("trip_s16", "trip_i16", "neg_s16", "constant_half_s16", "constant_half_i16", "constant_bfloat_s16",
                     "constant_bfloat_i16")

    def test_29a03(self):
        self.decided(PROVED, "bitcasts")
        self.decided(REFUTED, "zero_sign")

    def test_29a05(self):
        self.decided(PROVED, *self.of("29A05.narrow", PROVED))
        self.decided(REFUTED, *self.of("29A05.widen", REFUTED))
        for name, bits in (("reverse_signaling_f16", 0x7c01), ("reverse_quiet_f16", 0x7e01)):
            text = "\n".join(CASES[name][1])
            self.assertIn(f"i16 {bits}", text)

    def test_29a06(self):
        """The evidence has one target execution, and the kernel excludes every source execution."""
        self.decided(PROVED, *self.of("29A06.merge", PROVED))
        self.decided(REFUTED, *self.of("29A06.split", REFUTED))
        if "split" not in self.gaps:
            self.assertEqual(self.rows["split"]["function"]["ends"], dict(old="returns", new="returns"))
            self.assertTrue(native_report.stated(self.rows["split"]["function"]), self.rows["split"]["function"]["theorem"])

    def test_29a07(self):
        self.decided(PROVED, *self.of("29A07.sign", PROVED), *self.of("29A07.canonicalize", PROVED))
        self.decided(REFUTED, *self.of("29A07.sign", REFUTED), *self.of("29A07.canonicalize", REFUTED))

    def test_29a08(self):
        """The frozen historical pair has no format, so it has no verdict. The scalar pairs with a format have one."""
        self.refused("history_s16")
        self.decided(PROVED, "trip_f16", "trip_bf16")
        self.decided(REFUTED, "reverse_signaling_f16", "reverse_quiet_f16")

    def test_a_larger_function(self):
        """Integer code that also changes, branches, other readers and dead conversions."""
        self.decided(PROVED, "trip_and_masks", "trip_in_branch", "context_only", "dead_removed", "dead_added")
        self.decided(REFUTED, "trip_and_wrong_mask", "reverse_in_branch", "trip_with_reader")
        if "reverse_in_branch" not in self.gaps:
            self.assertEqual(set(self.rows["reverse_in_branch"]["function"]["inputs"]), {"$vgpr0", "$vgpr1"})


@fx.real_library_check
class Environments(unittest.TestCase):
    def test_29a04(self):
        """The target has no flush and no NaN rule here. Each of these environments that is not the default one is dynamic, refused
        or stated by the attribute only, so it has no verdict. Strict replay gives the same answers."""
        with tempfile.TemporaryDirectory() as tmp, slot():
            rows, manifests = run_legal(Path(tmp) / "0", with_attributes(list(float_cases.ENVIRONMENTS)))
        replays = {x["name"]: x for x in manifests}
        self.assertEqual((set(rows), set(replays)), (set(float_cases.ENVIRONMENTS),) * 2)
        for name, (_, want) in float_cases.ENVIRONMENTS.items():
            with self.subTest(name):
                row, again = rows[name], replays[name]
                self.assertEqual(row["status"], again["claim"]["status"], row)
                if want:
                    self.assertIn(row["status"], native_report.OPEN, row)
                    self.assertTrue(row["reason"], row)
                    self.assertFalse(again.get("function"))
                else:
                    self.assertEqual((again["status"], again["function"]["status"]), ("ACCEPTED", PROVED))
                    self.assertTrue(native_report.stated(row["function"]), row["function"]["theorem"])
                    self.assertEqual(row["function"]["axioms"], AXIOMS)


if __name__ == "__main__":
    unittest.main()
