"""The summary of the memory effects of a region (28C14 and 28C15).

Lean computes the summary from the program (`MemoryProgram.summary` in GMIR/MemorySummary.lean). `memory.json` stores it, and
strict replay compares it. The production classes run the pairs of summary_cases.py through `gmir diff` and strict replay,
and compare each verdict with byte_model.py.
"""
import json
import unittest

# This import gives the path of the product modules.
from byte_model import run, ModelPairs, WrongSearch, select
import native_report
import region_fixtures as fx
import region_memory
import region_memory_search
import region_summary
import store_cases
import summary_cases
import test_memory
import test_stores
from flag_cases import PROVED, REFUTED

CASES = summary_cases.build()


class SummaryPairs(ModelPairs):
    TABLE = summary_cases

    def summary(self, name, side="old"):
        """[(accesses, edges)] for each region."""
        doc = json.loads((self.evidence(name) / "memory.json").read_bytes())
        return [(b["accesses"], b["edges"]) for b in doc["summary"][side]]

    def output(self, name, region, reg):
        """What the summary says about a register at the end of a region."""
        doc = json.loads((self.evidence(name) / "memory.json").read_bytes())
        row, = (x for x in doc["summary"]["old"][region]["outputs"] if x["reg"] == reg)
        return row

    def changed(self, name, change):
        self.rejected(name, "memory.json", lambda d: change(d["summary"]["old"]), "different summary")


@fx.real_library_check
class Regions(SummaryPairs, unittest.TestCase):
    """28C14: a proof uses the summary in place of the instructions of a region."""
    IDS = ("28C14",)

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_region_step_is_a_part_of_the_proof(self):
        for name in ("region_reads", "region_frame", "region_keeps", "region_covered"):
            self.assertTrue(self.steps(name, "region"), name)

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_smaller_summary_is_rejected(self):
        def access(summary):
            return next(b["accesses"] for b in summary if b["accesses"])

        def drop(summary):
            access(summary).pop()

        def size(summary):
            access(summary)[-1]["range"]["size"] -= 1

        def kind(summary):
            access(summary)[-1]["write"] = False
        for change in (drop, size, kind):
            self.changed("region_covered", change)

        def need(summary):
            # The address of the last store comes from the first load.
            row = access(summary)[-1]
            self.assertTrue(row["needs"])
            row["needs"] = []
        self.changed("address_forward", need)

        def guard(summary):
            next(e for b in summary for e in b["edges"] if e["condition"] is not None)["value"] = None
        self.changed("guard_kept", guard)
        self.rejected("region_covered", "memory.json", lambda d: d.pop("summary"), "no summary")

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_forgotten_write_is_rejected(self):
        def clean(d):
            for m in d["memories"]:
                m["dirty"], m["lost"] = [], []
        self.rejected("region_covered", "memory.json", clean, "Lean rejected")

    @native_report.retired(native_report.DOCUMENTS)
    def test_an_address_from_a_load_has_no_range(self):
        accesses, _ = self.summary("address_forward")[0]
        self.assertIsNone(accesses[-1]["range"])
        self.assertEqual(accesses[-1]["needs"], [accesses[0]["at"]])

    @native_report.retired(native_report.DOCUMENTS)
    def test_an_address_from_another_region_keeps_its_source(self):
        """The load in the region 2 uses an address that the region 0 made from a loaded byte."""
        read, = self.summary("address_forward")[2][0]
        row = self.output("address_forward", 0, read["range"]["root"])
        self.assertEqual((row["root"], row["needs"]), (None, [self.summary("address_forward")[0][0][0]["at"]]))

        def cut(summary):
            for x in summary[0]["outputs"]:
                x["needs"] = []
        self.changed("address_forward", cut)


@fx.real_library_check
class Order(SummaryPairs, unittest.TestCase):
    """28C15: the summary keeps the order, the conditions and the dependencies. This is evidence about the representation. It
    says nothing about another wave or agent."""
    IDS = ("28C15",)

    @native_report.retired(native_report.DOCUMENTS)
    def test_read_then_write(self):
        (read, write), _ = self.summary("order_read_write")[0]
        self.assertEqual((read["write"], write["write"]), (False, True))
        self.assertLess(read["at"], write["at"])
        self.assertEqual((write["after"], write["needs"], read["range"]), ([read["at"]], [read["at"]], write["range"]))

    @native_report.retired(native_report.DOCUMENTS)
    def test_write_then_read(self):
        (write, read), _ = self.summary("order_write_read")[0]
        self.assertEqual((write["write"], read["write"]), (True, False))
        # Nothing shows that the two pointers are apart, so the order stays.
        self.assertEqual((read["after"], read["needs"]), ([write["at"]], []))
        (write, read), _ = self.summary("order_apart_swapped")[0]
        self.assertEqual(read["after"], [])

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_condition_of_a_branch(self):
        blocks = self.summary("order_branch")
        self.assertEqual([len(b[0]) for b in blocks], [0, 2, 0])
        edges = blocks[0][1]
        self.assertEqual([(e["to"], e["value"]) for e in edges], [(1, True), (2, False)])
        self.assertEqual(edges[0]["condition"], edges[1]["condition"])
        self.assertIsNotNone(edges[0]["condition"])

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_accesses_of_a_loop(self):
        blocks = self.summary("order_loop")
        self.assertEqual([len(b[0]) for b in blocks], [0, 2, 0])
        self.assertEqual([(e["to"], e["value"]) for e in blocks[1][1]], [(1, True), (2, False)])
        self.assertEqual(blocks[1][0][1]["after"], [blocks[1][0][0]["at"]])
        # The counter of the loop gets its next value on the edge back.
        self.assertEqual([len(e["moves"]) for e in (*blocks[0][1], *blocks[1][1])], [1, 1, 0])

    @native_report.retired(native_report.DOCUMENTS)
    def test_two_regions_with_one_object(self):
        blocks = self.summary("order_shared")
        write, read = blocks[0][0][-1], blocks[1][0][0]
        self.assertTrue(write["write"] and not read["write"])
        # The address register of the second region is the root of the first range.
        row = self.output("order_shared", 0, read["range"]["root"])
        self.assertEqual((row["root"]["base"], row["root"]["off"]), (write["range"]["root"], write["range"]["off"]))
        self.assertEqual([write["range"][k] for k in ("store", "size")], [read["range"][k] for k in ("store", "size")])
        self.assertEqual(read["range"]["off"], 0)

        def other(summary):
            for x in summary[0]["outputs"]:
                if x["reg"] == row["reg"]:
                    x["root"]["off"] = 4
        self.changed("order_shared", other)

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_lost_order_is_rejected(self):
        def order(summary):
            for b in summary:
                for a in b["accesses"]:
                    a["after"] = []

        def swap(summary):
            for b in summary:
                b["accesses"].reverse()

        def loop(summary):
            summary[1]["edges"] = [e for e in summary[1]["edges"] if e["to"] != 1]
        self.changed("order_read_write", order)
        self.changed("order_read_write", swap)
        self.changed("order_loop", loop)


class Table(unittest.TestCase):
    def test_each_pair_belongs_to_an_acceptance_id(self):
        self.assertEqual(set(select(summary_cases, summary_cases.ID)), set(CASES))
        self.assertEqual({*Regions.IDS, *Order.IDS}, set(summary_cases.ID))

    def test_read_after_write_on_alias(self):
        old, new, expected = CASES["order_write_read_swapped"]
        self.assertEqual(expected, REFUTED)
        self.assertEqual([run(x, test_memory.State(*test_memory.word_state()))[0] for x in (old, new)], [7, 0x04030201])


class Verifier(test_stores.Verifier):
    TABLE = summary_cases


@fx.real_library_check
class Kernel(WrongSearch, unittest.TestCase):
    def test_the_search_computes_the_summary_of_lean(self):
        """region_summary.py follows the Lean functions."""
        for name in ("order_loop", "order_shared", "address_stale", "region_frame", "region_unknown", "state_new"):
            graphs, made = test_memory.documents(name, CASES[name][0], CASES[name][0])
            found = region_memory.check(region_memory_search.compose(graphs, made), graphs, made, timeout=fx.COMMAND_LIMIT)["summary"]
            sides, memory = region_memory.programs(graphs, made)
            self.assertEqual(found, {s: region_summary.document(sides[s].blocks, memory) for s in ("old", "new")}, name)

    def test_no_write_of_a_region_can_be_ignored(self):
        names = ("region_changes", "region_unknown", "region_covered_part", "region_writes")
        self.refused([CASES[n] for n in names], region_summary, writes=lambda a: False)

    def test_no_value_stays_known_without_the_frame_condition(self):
        # The later store makes the memories equal again, but the value of the first load is old.
        pair = [store_cases.lines(store_cases.PATH.format(before=store_cases.ANY + "%v = load i32 %p", inside=a, after=b), "%r", "i32", False)
                for a, b in (("%w2 = load i32 %q\nstore i32 %y, %p", "%r = load i32 %p\nstore i32 %x, %p"),
                             ("", "%r:_(i32) = COPY %v\nstore i32 %x, %p"))]
        self.refused([pair], region_summary, untouched=lambda summary, span: True)


class Theorems(test_memory.Theorems):
    FILES = ("MemorySummary", "MemoryResize", "MemoryFlow", "MemorySim")

    def test_the_model_agrees_with_the_table(self):
        self.assertEqual({PROVED, REFUTED}, {x[2] for x in CASES.values()})


if __name__ == "__main__":
    unittest.main()
