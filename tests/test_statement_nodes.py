"""Deterministic statement numbering and the proof references that use it."""
import unittest

import region_fixtures  # noqa: F401 (sets the module path)
import ir
import live_ir
import proof
import region_memory_search
import region_program
import region_traps
from region_core.canon import RegionError
from statement_nodes import NodeTable
from worker import call


class Statements(unittest.TestCase):
    def test_result_slots_share_one_node(self):
        args = [["in", 0, 32], ["in", 1, 32]]
        table = NodeTable()
        self.assertEqual(table.ref("G_UADDO", [32, 1], args, 1), ["n", 0, 1])
        self.assertEqual(table.ref("G_UADDO", [32, 1], args), ["n", 0, 0])
        self.assertEqual(table.ref("G_UADDO", [32, 1], args[::-1]), ["n", 1, 0])
        copied = NodeTable(table.nodes)
        self.assertEqual(copied.ref("G_UADDO", [32, 1], args), ["n", 0, 0])
        self.assertEqual(copied.guarded(args[0], 32, [args[1]]), ["n", 2, 0])
        self.assertEqual(len(table.nodes), 2)

    def test_registry_order(self):
        for i, dag in enumerate(call("capabilities", [])["checked"]):
            self.assertEqual(proof.direct([], dag), {"registry": i})

    def test_header_modes(self):
        text = 'i8 @f() prefix {i8} {i8 1} #2 { ret i8 0 }'
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            ir.header(ir.source_tokens(text), 0)
        name, refs, signature = live_ir.definition_header(live_ir.index_tokens(text), 0)
        self.assertEqual((name, refs, signature[-1]), ("f", [(text.index("#"), "#2")], "{"))

    def test_output_runs(self):
        self.assertEqual(region_program.first_outputs([0, 0, 1, 2, 2], 5, "slots"), [0, 2, 3])
        for slots in ([0, 1], [0, 0, 2], [0, 1, 0], [False, 0], [-1, 0], [1, 1]):
            with self.assertRaisesRegex(RegionError, "slots"):
                region_program.first_outputs(slots, len(slots), "slots")

    def test_repeated_conditions(self):
        plan = region_traps.positions(["a", "a", "b"], ["b", "a", "b", "c"], ["a"], ["c", "c"])
        self.assertEqual(plan, dict(assume=[0], show=[3, 3], shared=[2, 0], all=[2, 3, 2, 0]))
        with self.assertRaisesRegex(LookupError, "1 division"):
            region_traps.positions([], ["a", "a"], [], [])
        with self.assertRaisesRegex(LookupError, "local statement"):
            region_traps.positions([], [], ["a"], [])

    def test_nonempty_paths_on_both_sides(self):
        end = ([], ("ret", "exit", []))
        old = [([], ("br", 1, [])), end, end, end]
        new = [end, ([], ("brcond", 1, 0, [], 2, [])), end, end]
        self.assertEqual(region_memory_search.reachable_after(old, new), [{0, 1, 2}, {0, 1, 2}, set(), set()])
