"""The order of independent instructions in a composition (integration/region_schedule.py, GMIR/Reorder.lean).

The search gives an order, and Lean checks the way back to the order of the compiler. `Checked` changes the order in the
evidence of a real run: no wrong order passes. The lanes of a vector use this order (tests/test_float_vectors.py), and
tests/test_region_realign.py has the integer pair with strict replay.
"""
import json
from pathlib import Path
import tempfile
import unittest

import native_report
import region_fixtures as fx
import region_program
import region_schedule
from float_vector_cases import BITS
from region_core.canon import RegionError, canonical, loads
from test_region_realign import NEW, OLD, ended
from test_regions import gmir

AXIOMS = ["Classical.choice", "Quot.sound", "propext"]


class Order(unittest.TestCase):
    def test_the_way_back(self):
        """`codes` undoes an order with the rule of `pullInsts`."""
        self.assertEqual(region_schedule.codes([[], [0, 1]]), [[], []])
        row = [2, 0, 3, 1, 4]
        code, = region_schedule.codes([row])
        self.assertEqual(code, [1, 2])
        self.assertEqual([row.pop(k) for k in code] + row, [0, 1, 2, 3, 4])

    def test_long_mixed_order(self):
        row = [*range(0, 513, 2), *range(1, 513, 2)]
        code, = region_schedule.codes([row])
        self.assertEqual([row.pop(i) for i in code] + row, list(range(513)))
        self.assertNotEqual(code[-1], 0)

    def test_dependencies(self):
        """A read, a write after a read and a second write keep their order."""
        insts = [(32, 1, "a"), (32, 2, "b"), (32, 1, "c"), (32, 3, "d")]
        reads = dict(a=[(32, 9)], b=[(32, 1)], c=[(32, 8)], d=[(32, 8)])
        self.assertEqual(region_schedule.depends(insts, lambda i: reads[i[2]], lambda i: i[:2]), [set(), {0}, {0, 1}, set()])


@fx.real_library_check
class Checked(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        root = Path(tmp.name)
        pairs = dict(integer=(ended(OLD, "%r %s"), ended(NEW, "%r %s")), lanes=BITS["neg_v2f16"][:2])
        for k, which in enumerate(("before", "after")):
            (root / (which + ".mir")).write_text(fx.module({n: p[k] for n, p in pairs.items()}))
        run = gmir("diff", root / "before.mir", root / "after.mir", "--forward", "--output", root / "out")
        native_report.completed(run)
        cls.rows = native_report.functions(root / "out")
        cls.evidence = {p.name.split("-", 1)[1]: p for p in (root / "out/evidence").iterdir()}

    def load(self, name):
        self.assertEqual((self.rows[name]["status"], self.rows[name]["function"]["axioms"]), ("PROVED", AXIOMS), self.rows[name])
        path = self.evidence[name]
        graphs = {s: loads((path / f"graph.{s}.json").read_bytes()) for s in ("old", "new")}
        records = loads((path / "instances.json").read_bytes())["instances"]
        jobs = {x["certificate"]: ((path / x["certificate"]).read_bytes(), (path / x["rewrite"]).read_bytes()) for x in records}
        doc = loads((path / "composition.json").read_bytes())
        self.assertIn("schedule", doc)
        self.assertEqual(region_program.check(doc, graphs, jobs)["axioms"], AXIOMS)
        return doc, graphs, jobs

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_wrong_order_is_rejected(self):
        def longest(doc):
            return max((row for side in doc["schedule"].values() for row in side), key=len)

        def repeat(doc):
            longest(doc)[0] = longest(doc)[1]
        changes = dict(reverse=lambda d: longest(d).reverse(), repeat=repeat, missing=lambda d: d.pop("schedule"),
                       one_side=lambda d: d["schedule"].pop("new"), short=lambda d: longest(d).pop())
        for name in self.rows:
            doc, graphs, jobs = self.load(name)
            for change, edit in changes.items():
                with self.subTest(name=name, change=change):
                    forged = loads(canonical(doc))
                    edit(forged)
                    with self.assertRaises((region_program.Rejected, region_program.Unsupported, RegionError)):
                        region_program.check(forged, graphs, jobs)

    @native_report.retired(native_report.DOCUMENTS)
    def test_lean_finds_a_dependent_move(self):
        """The renderer accepts each permutation. An order that moves an instruction over its operand stops in the kernel."""
        doc, graphs, jobs = self.load("integer")
        forged = loads(canonical(doc))
        row = forged["schedule"]["new"][0]
        # The return copies are the last instructions, and they read the results.
        row[-1], row[-3] = row[-3], row[-1]
        with self.assertRaises((region_program.Rejected, region_program.Unsupported, RegionError)):
            region_program.check(forged, graphs, jobs)


if __name__ == "__main__":
    unittest.main()
