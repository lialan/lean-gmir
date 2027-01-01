"""Fixed-length vectors with floating-point lanes (Phase 2.9, D1: 29D01 to 29D04).

`Production` checks legality and `Replay` runs strict replay. `Lean` checks tests/RegionFloatVector.lean. `Capture` decides the
pair of 29A08 as a vector function. `Ledger` tests tests/float_core_ledger.py. The combinations of operation, format and number of lanes
are in tests/test_float_matrix.py.
"""
import hashlib
import json
import lzma
from pathlib import Path
import sys
import tempfile
import unittest

import float_matrix_cases
import float_memory_cases
import float_pairs
import float_verdicts
import float_vector_cases as cases
from float_core_ledger import AXIOM_LISTS, CASES, FROZEN, LEDGER, REFUSED
from float_pairs import ROOT
if __package__:
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

FIXTURE = ROOT / "tests/data/float-workload.json.xz"
HISTORY = "fptrunc_fpext_v2s16_to_v2s32_to_v2s16"


def historical():
    """The complete 29D04 pair and the earlier counterexample, distinct from the comparison baseline."""
    data = json.loads(lzma.decompress(FIXTURE.read_bytes()))
    return data["pairs"]["prelegalizer-combiner-fptrunc_fpext"], data["history"]


class Production(float_pairs.Pairs, unittest.TestCase):
    CASES = cases

    def test_machine_verifier(self):
        self.legal()

    def test_no_verdict_for_a_gap(self):
        self.undecided(cases.masked(-1, -1), ("two_formats", "build_other_format", "undefined_operand"))


class CheckedLanes(float_pairs.Pairs):
    def located(self, rows):
        """29D01: the counterexample of the product has one wrong lane, and it is the stated one."""
        for name in rows.keys() & cases.WRONG_LANE.keys():
            # A claim with a choice prints the end of each side: ["returns", terminator, lanes].
            ends = rows[name]["witness"][1]
            lanes = list(zip(*(end[2] for end in ends), strict=True)) if ends[0][0] == "returns" else ends
            self.assertEqual([k for k, (x, y) in enumerate(lanes) if x not in (None, y)], [cases.WRONG_LANE[name]], (name, lanes))


# Strict replay of each pair that `Production` decides. `Ledger` in tests/test_float_vectors.py tests that none is missing.
@real_library_check
class Replay0(CheckedLanes, unittest.TestCase):
    CASES, PART = cases, (0, 3)

    def test_strict_replay(self):
        rows = self.replayed(*self.PART)
        if rows is not None:
            self.located(rows)


@real_library_check
class Replay1(CheckedLanes, unittest.TestCase):
    CASES, PART = cases, (1, 3)

    def test_strict_replay(self):
        rows = self.replayed(*self.PART)
        if rows is not None:
            self.located(rows)


@real_library_check
class Replay2(CheckedLanes, unittest.TestCase):
    CASES, PART = cases, (2, 3)

    def test_strict_replay(self):
        rows = self.replayed(*self.PART)
        if rows is not None:
            self.located(rows)


class Lean(float_pairs.Theorems, unittest.TestCase):
    FILE, SPACE, CASES = "tests/RegionFloatVector.lean", "RegionFloatVectorTest", cases


@real_library_check
class Capture(unittest.TestCase):
    def test_both_directions(self):
        """Use the complete original snapshots. In particular do not add a format or a terminator."""
        pair, _ = historical()
        # Frozen identities of 29G04, including all other functions in each snapshot.
        texts = []
        for side, digest in (("before", "b257af8b19973edab45619f79caa746c4bc927cd6b3cb1dca7be59d7f7a8f77b"),
                             ("after", "2668bb77d99e6338b9e6ebb739d4fcf4e94150df785f84950e1faf9094347565")):
            raw = pair[side].encode()
            self.assertEqual(hashlib.sha256(raw).hexdigest(), digest)
            texts.append(raw.decode())
        for text in texts:
            self.assertIsNone(float_verdicts.rejected(text))
        with tempfile.TemporaryDirectory() as tmp:
            for direction, pair in (("forward", texts), ("reverse", texts[::-1])):
                path = Path(tmp) / direction
                rows, again = float_verdicts.run_texts(path, pair)
                item, = [x for x in again if x["name"] == HISTORY]
                float_verdicts.unanswered(self, rows[HISTORY], item)
                self.assertEqual(rows[HISTORY]["status"], "UNSUPPORTED")
                self.assertTrue(rows[HISTORY]["reason"])


class Ledger(unittest.TestCase):
    def test_the_rows(self):
        self.assertEqual(list(LEDGER), [f"29D{k:02}" for k in range(1, 9)])
        for row in LEDGER.values():
            self.assertLessEqual(set(row["production"]), CASES.keys())
            self.assertEqual({CASES[n][2] for n in row["production"]}, {True, False})

    def test_each_case_has_one_row(self):
        self.assertEqual(sum(len(float_pairs.table(m)) for m in (cases, float_matrix_cases, float_memory_cases)), len(CASES))
        for fields, names in ((("production",), CASES), (("refused",), REFUSED)):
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
                    self.assertEqual({CASES[n][2] for n in names}, {kind == "P"})
                    row = LEDGER[key]
                    self.assertLessEqual(set(names), set(row["production"]))
        # Both directions of each mandatory form of a fused access.
        for kind, key in ("load", "29D06"), ("store", "29D07"):
            self.assertEqual(set(FROZEN[key, "equal"]["P"]), {
                f"{way}_{kind}_{a}_{b}" for way in ("fuse", "split") for a, b in float_memory_cases.FORMS[kind]})
            self.assertEqual(len(float_memory_cases.FORMS[kind]), 5)
            # Each direction also has the two static mode profiles in the strict replay set.
            for prefix in ("base", "env"):
                for name in FROZEN[key, "equal"]["P"]:
                    mode = f"{prefix}_{name}"
                    self.assertIn(mode, LEDGER[key]["production"])
                    self.assertEqual(CASES[mode][:3], CASES[name])
                    self.assertEqual(CASES[mode][3], "float: preservesign" if prefix == "env" else "preservesign, float: ieee")

    def test_each_theorem_exists(self):
        source = "\n".join((ROOT / "GMIR" / n).read_text() for n in ("FPLane.lean", "FPMemory.lean"))
        audited = "\n".join((ROOT / p).read_text() for p in AXIOM_LISTS)
        for row in LEDGER.values():
            for name in row["mathematics"]:
                self.assertRegex(source, rf"theorem {name}\b")
                self.assertRegex(audited, rf"#print axioms (?:GMIR\.)?{name}\n")


if __name__ == "__main__":
    unittest.main()
