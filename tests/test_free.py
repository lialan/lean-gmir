"""Values that the source leaves free, known overlaps, and the remaining lengths and spaces of copies (Phase 2.8 D).

The production classes run the pairs of free_cases.py through `gmir diff` and strict replay, and compare each verdict with a
model of the MIR text that uses nothing of the pipeline.
"""
import re
import unittest
from unittest.mock import patch

# This import gives the path of the product modules.
import byte_model
from byte_model import ModelPairs, select
import bulk_cases
import free_cases
import memory_cases
import region_fixtures as fx
import test_loads
import test_memory
import test_stores
from flag_cases import PROVED, REFUTED

CASES = free_cases.build()


@fx.real_library_check
class Values(test_loads.LoadPairs, unittest.TestCase):
    """28B07, 28B08 and 28C04: high bits without a rule, constant memory, and poison values of the source."""
    IDS = tuple(free_cases.VALUES)

    @classmethod
    def setUpClass(cls):
        with patch.object(test_loads, "select", lambda *ids: select(free_cases, ids)):
            super().setUpClass()

    def test_the_verdicts_agree_with_langref(self):
        cases = {n: x for n, x in self.cases.items() if n not in self.CONSTANT}
        with patch.object(type(self), "cases", cases):
            super().test_the_verdicts_agree_with_langref()

    # Correct only because of a rule of the contract, which the model of the parent does not have.
    CONSTANT = ("constant_forward", "constant_moved")

    def test_constant_memory_needs_the_rule_of_the_contract(self):
        """`MemoryContract.Entry.constant`: a byte that space 4 can read is not writable through the spaces 0 and 1."""
        class Contract(test_memory.State):
            def access(self, space, at, size, align, need):
                keys = super().access(space, at, size, align, need)
                return None if keys and space == 4 and any(self.rights[k] > 1 for k in keys) else keys

        for name in self.CONSTANT:
            source, target, expected = CASES[name]
            self.assertEqual(expected, PROVED)
            inputs, cells, rights = test_memory.word_state()
            old, new = (test_loads.run(x, test_memory.State(inputs, cells, rights), ()) for x in (source, target))
            self.assertEqual((old[0], new[0]), (7, 0x04030201))
            self.assertEqual(test_loads.run(source, Contract(inputs, cells, rights), ()), "undefined")
            inputs["$vgpr8_vgpr9"] = 0x2000
            cells[0, 0x2000] = 42
            cells.update({(0, 0x2001): 0, (0, 0x2002): 0, (0, 0x2003): 0})
            rights = dict.fromkeys(cells, 1) | rights
            old, new = (test_loads.run(x, Contract(inputs, cells, rights), ()) for x in (source, target))
            self.assertEqual(old[0], 42)
            self.assertEqual(old, new)

    def test_the_report_names_the_rule_of_constant_memory(self):
        """Only a pair that can read space 4 and write space 0 or 1 has the condition."""
        rule = "memory-constants:space-4-is-not-written-through-space-0-or-1"
        for name in self.known(*self.CONSTANT, "constant_other", "choice_masked"):
            row = self.rows[name]
            self.assertIn(row["status"], (PROVED, REFUTED), name)
            self.assertEqual(rule in row["assumptions"], name in self.CONSTANT, name)

    def test_no_verdict_depends_on_a_poison_or_fresh_byte(self):
        for name in ("part_of_wide", "fresh_wide"):
            self.unsupported(name, self.rows[name])


@fx.real_library_check
class Copies(ModelPairs, unittest.TestCase):
    """28D01, 28D02 and 28D04: the lengths 1 and 16, the other spaces, known overlaps and a source from a join."""
    TABLE, IDS = free_cases, tuple(free_cases.COPIES)
    # The source is undefined for each entry state, so the comparison of two results has no case here.
    NEVER = ("overlap_known", "overlap_down", "overlap_back")

    def test_the_verdicts_agree_with_langref(self):
        self.assertLessEqual(set(self.NEVER), self.cases.keys())
        cases, rows = ({n: x for n, x in table.items() if n not in self.NEVER} for table in (self.cases, self.rows))
        with patch.multiple(type(self), cases=cases, rows=rows):
            super().test_the_verdicts_agree_with_langref()

    def test_a_known_overlap_is_undefined_in_the_model(self):
        for name in self.NEVER:
            source, _, expected = CASES[name]
            self.assertEqual(expected, PROVED)
            # Each byte permits each access, so only the overlap can be the reason.
            self.assertEqual(byte_model.run(source, test_stores.State(*test_memory.disjoint_state())), "undefined", name)
        # The model does not call each copy undefined: the same copy with another distance has results.
        source = self.cases["overlap_none"][0]
        inputs = {place: 0x1000 if ty[0] == "p" else 0 for ty, place in memory_cases.INPUTS.values()}
        cells = {(s, a): 7 for s in (0, 3, 5) for a in range(0x0ff0, 0x1050)}
        self.assertNotEqual(byte_model.run(source, test_stores.State(inputs, cells, dict.fromkeys(cells, 2))), "undefined")

    def test_a_poison_lane_before_the_join_has_no_verdict(self):
        self.reasons(dict(join_copy_unsure="partly-undefined-copy", join_copy_unsure_other="partly-undefined-copy"))


class Table(unittest.TestCase):
    def test_join_sign_extends_the_byte_on_the_load_edge(self):
        source, target, expected = CASES["choice_join"]
        self.assertEqual(expected, REFUTED)
        inputs, cells, rights = test_memory.word_state()
        cells[0, 4096], cells[0, 4097] = 0x80, 0
        inputs["$vgpr6"] = 1
        # The sign of 0x0080 differs at widths 8 and 16. The free high bits are discarded.
        self.assertEqual(test_loads.outcome(source, inputs, cells, rights, (1,)), (0xffffff80, cells))
        self.assertEqual(test_loads.outcome(target, inputs, cells, rights), (128, cells))
        inputs["$vgpr6"] = 0
        inputs["$vgpr4"] = 7
        self.assertEqual(test_loads.outcome(source, inputs, cells, rights), (7, cells))
        self.assertEqual(test_loads.outcome(target, inputs, cells, rights), (7, cells))

    def test_mask_preserves_only_the_loaded_byte(self):
        source, target, expected = CASES["choice_masked"]
        self.assertEqual(expected, REFUTED)
        inputs, cells, rights = test_memory.word_state()
        cells[0, 4096] = 0x80
        self.assertEqual(test_loads.outcome(source, inputs, cells, rights, (1,)), (128, cells))
        self.assertEqual(test_loads.outcome(target, inputs, cells, rights), (0xffffff80, cells))

    def test_poison_gone_permits_the_old_bytes(self):
        source, target, expected = CASES["poison_gone"]
        self.assertEqual(expected, PROVED)
        inputs, cells, rights = test_memory.word_state()
        old, new = (test_loads.run(lines, test_memory.State(inputs, cells, rights), ()) for lines in (source, target))
        self.assertEqual(old, (7, dict.fromkeys(cells)))
        self.assertEqual(new, (7, cells))
        self.assertTrue(test_loads.allowed(old, new))

    def test_each_pair_belongs_to_an_acceptance_id(self):
        self.assertEqual(set(select(free_cases, free_cases.ID)), set(CASES))
        for i in free_cases.ID:
            self.assertLessEqual({PROVED, REFUTED}, {x[2] for x in select(free_cases, (i,)).values()}, i)

    def test_each_operation_has_each_frozen_length(self):
        """The rows bulk-copy, bulk-move and bulk-set of docs/phase26/coverage.json name the lengths 0, 1, 4, 8 and 16."""
        found = {}
        for old, new, want in (*CASES.values(), *bulk_cases.build().values()):
            if want in (PROVED, REFUTED):
                lengths = {m[1]: int(m[2]) for x in old for m in [re.search(r"(%\d+):_\(i(?:32|64)\) = G_CONSTANT i(?:32|64) (\d+)$", x)] if m}
                for m in (re.search(r"(G_MEM(?:CPY|MOVE|SET)) .*?(%\d+)\(i\d+\), 0 ::", x) for x in old):
                    if m and m[2] in lengths:
                        found.setdefault(m[1], {}).setdefault(lengths[m[2]], set()).add(want)
        for op in ("G_MEMCPY", "G_MEMMOVE", "G_MEMSET"):
            self.assertLessEqual({0, 1, 4, 8, 16}, found[op].keys(), op)
            for n in (1, 4, 8, 16):
                self.assertEqual(found[op][n], {PROVED, REFUTED}, (op, n))


class Verifier(test_stores.Verifier):
    """MachineVerifier of the pin accepts both sides of each pair."""
    TABLE = free_cases


if __name__ == "__main__":
    unittest.main()
