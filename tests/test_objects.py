"""Object identity and alignment facts in the function theorem (28A01, 28A04, 28A07, 28A08).

`Theorems` checks GMIR/Pointer.lean. The production groups run the pairs of object_cases.py through `gmir diff` and strict
replay. `Import` tests
the trusted reader without Lean proofs.
"""
import re
import unittest

import object_cases
import region_fixtures as fx
import test_flags
from flag_cases import OPEN

SOURCE = (fx.ROOT / "GMIR/Pointer.lean").read_text()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


class Theorems(test_flags.Comparison, unittest.TestCase):
    def test_the_theorems_use_standard_axioms(self):
        self.assertIsNone(re.search(r"\b(sorry|admit|native_decide|axiom|bv_decide)\b", SOURCE))
        names = re.findall(r"^theorem (\S+)", SOURCE, re.M)
        self.assertGreater(len(names), 25)
        output = "\n".join(self.lean("".join(f"#print axioms GMIR.Pointer.{n}\n" for n in names)))
        for name in names:
            with self.subTest(name):
                m = re.search(rf"'GMIR\.Pointer\.{re.escape(name)}' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
                              output)
                self.assertLessEqual({x.strip() for x in (m[2] or "").split(",") if x.strip()}, AXIOMS)


class Group:
    def __init__(self, pattern):
        self.pattern = pattern

    def build(self):
        return {k: v for k, v in object_cases.build().items() if re.fullmatch(self.pattern, k)}


@fx.real_library_check
class Production(test_flags.Pairs):
    # Each shard rechecks the complete library two times. Separate classes run at the same time instead.
    SHARDS = 1
    MODULE = staticmethod(object_cases.module)
    GAPS = {}

    def test_an_open_pair_names_its_gap(self):
        self.assertEqual({k for k, v in self.cases.items() if v[2] == OPEN} - set(self.gaps), set(self.GAPS))
        for name in set(self.GAPS) - set(self.ILLEGAL):
            with self.subTest(name):
                self.unsupported(name, self.rows[name])


UNMATCHED = "unmatched-object"
PLACE = "can depend on the place of the objects"
# A local difference only. The frame layout of the compiler hides the difference.
NEAR = "REGIONS_REFUTED"


def back(*names, gap=UNMATCHED):
    """The gap of each pair in both directions."""
    return {x + end: gap for x in names for end in ("", "_back")}


@fx.real_library_check
class Frames(Production, unittest.TestCase):
    CASES = Group("frame_.*")
    # The MIR parser of LLVM rejects a frame index without its object.
    ILLEGAL = ("frame_undeclared",)
    REFUSED = "use of undefined stack object"
    GAPS = dict(back("frame_exchanged", "frame_exchanged_index", "frame_moved", "frame_added_before", "frame_added_after",
                     "frame_added_between"), **back("frame_distance", "frame_end", gap=NEAR),
                **back("frame_constant", gap=PLACE), frame_mask_weak=PLACE, frame_apart=NEAR, frame_declared_twice=UNMATCHED,
                frame_undeclared="unmodeled-object", frame_sgpr_spill="unmodeled-object")


@fx.real_library_check
class Printed(Production, unittest.TestCase):
    """The pairs of the reviews in the printed form of llc, a new name (P) and another index (R)."""
    CASES = type("Cases", (), dict(build=staticmethod(object_cases.llc_pairs)))
    MODULE = staticmethod(object_cases.llc_module)
    GAPS = {**back("llc_moved", "llc_local"), **back("llc_distance", gap=NEAR)}


@fx.real_library_check
class Globals(Production, unittest.TestCase):
    CASES = Group("global_.*")
    GAPS = dict(global_weak="can have one address", global_external="can have one address",
                global_mergeable="can have one address", global_alias="unmodeled-object",
                global_declared_twice=UNMATCHED, global_local_empty="unmodeled-object",
                global_local=UNMATCHED, global_local_chain=UNMATCHED, global_local_range=UNMATCHED,
                global_local_constant=PLACE, global_local_mask=PLACE,
                global_metadata=UNMATCHED, global_callee_trap="unmodeled-object", global_renamed=UNMATCHED,
                global_local_dynamic="unmodeled-object", global_unmentioned=UNMATCHED, **back("global_exchanged"),
                **back("global_distance", gap=PLACE))


@fx.real_library_check
class Alignment(Production, unittest.TestCase):
    CASES = Group("assert_.*")


@fx.real_library_check
class Casts(Production, unittest.TestCase):
    CASES = Group("legalized_.*|null_.*|bitcast_.*|private_null")


@fx.real_library_check
class Local(Production, unittest.TestCase):
    CASES = Group("local_.*|flat_.*")
    GAPS = dict.fromkeys(("local_to_flat_unchecked", "local_to_flat_nonnull_add", "local_flat_local"),
                         "a refutation cannot select an aperture")


PRODUCTION = (Frames, Globals, Alignment, Casts, Local, Printed)


class Import(unittest.TestCase):
    def test_each_pair_is_in_one_group(self):
        names = [n for group in PRODUCTION for n in group.CASES.build()]
        self.assertEqual(sorted(names), sorted([*object_cases.build(), *object_cases.llc_pairs()]))


if __name__ == "__main__":
    unittest.main()
