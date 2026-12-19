"""The theorem about a whole function: Lean decides it, and strict replay decides it again."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

import region_fixtures as fx
import proof
import region_compose
import region_program
import region_replay
from region_core.canon import canonical, digest, loads
from test_region_replay import edit, reseal
from test_regions import gmir

AXIOMS = ["Classical.choice", "Quot.sound", "propext"]


def rows(doc):
    """Every function row of a report."""
    if isinstance(doc, dict):
        if "regions" in doc and "function" in doc:
            yield doc
        for value in doc.values():
            yield from rows(value)
    elif isinstance(doc, list):
        for value in doc:
            yield from rows(value)


class Composition(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        cls.outputs = {}
        for name in ("chain-n10", "diamond", "count-mask"):
            source = fx.offline(cls.root / ("in-" + name), dict(base=fx.saved(name)), head="1" * 40)
            cls.outputs[name] = cls.root / name
            run = gmir("offline", source, "--output", cls.root / name)
            if run.returncode:
                raise AssertionError(run.stdout + run.stderr)

    def copy(self, name):
        target = Path(tempfile.mkdtemp(dir=self.root)) / "run"
        shutil.copytree(self.outputs[name], target)
        path, = target.glob("evidence/*")
        return path

    def load(self, path):
        graphs = {s: loads((path / f"graph.{s}.json").read_bytes()) for s in ("old", "new")}
        records = loads((path / "instances.json").read_bytes())["instances"]
        jobs = {x["certificate"]: ((path / x["certificate"]).read_bytes(), (path / x["rewrite"]).read_bytes())
                for x in records}
        return graphs, loads((path / "coverage.json").read_bytes()), records, jobs

    def rejected(self, path, field):
        with self.assertRaises(proof.Rejected) as caught:
            region_replay.strict(path)
        self.assertIn(field, str(caught.exception))

    def test_straight_line_branch_and_loop_are_proved(self):
        for name, path in self.outputs.items():
            with self.subTest(name):
                row, = (r for r in rows(json.loads((path / "report.json").read_bytes())) if r["regions"])
                self.assertEqual((row["status"], row["scope"]), ("PROVED", "Function"))
                self.assertEqual(row["function"]["axioms"], AXIOMS)
                evidence, = path.glob("evidence/*")
                manifest = loads((evidence / "manifest.json").read_bytes())
                self.assertEqual(manifest["trust"]["binding"], "lean-checked")
                function = loads((evidence / "function.json").read_bytes())
                self.assertEqual(function["graphs"], manifest["graphs"])
                self.assertEqual(function["contractHash"], manifest["contractHash"])
        row, = (r for r in rows(json.loads((self.outputs["count-mask"] / "report.json").read_bytes())) if r["regions"])
        # The kernel-checked theorem covers the loop. The Phase 1 gap is listed as closed, not hidden.
        self.assertEqual(row["function"]["closes"], ["loop-induction", "loop-induction"])

    def test_strict_replay_checks_the_theorem_again(self):
        for name in self.outputs:
            with self.subTest(name):
                answer, = region_replay.strict(self.copy(name))["manifests"]
                self.assertEqual(answer["status"], "ACCEPTED")
                self.assertEqual((answer["function"]["status"], answer["function"]["scope"]), ("PROVED", "Function"))
                self.assertIn("composition", answer["rechecked"])
                self.assertIn("GMIR program renderer", answer["trusted"])

    def test_the_composer_is_not_trusted(self):
        """A wrong proposal fails in Lean, whatever the search claims."""
        graphs, coverage, records, jobs = self.load(self.copy("count-mask"))
        good = region_compose.compose(graphs, coverage, records)
        self.assertEqual(region_program.check(good, graphs, jobs)["axioms"], AXIOMS)
        header = good["gamma"][1]
        self.assertTrue(good["relations"][header]["pairs"])
        faults = dict(
            # The loop header keeps no relation: the exit cannot relate the results.
            weak_invariant=lambda d: d["gamma"].__setitem__(1, good["gamma"][0]),
            # A register that a region defines is taken out of the kill set.
            no_kill=lambda d: d["kill"].clear(),
            # A relation claims a pair that nothing establishes.
            invented_pair=lambda d: d["relations"][d["gamma"][0]]["pairs"].append(
                good["relations"][header]["pairs"][0]),
            # A step is dropped, so the steps no longer cover the block.
            dropped_step=lambda d: d["blocks"][2]["steps"].pop())
        for name, change in faults.items():
            with self.subTest(name):
                doc = loads(canonical(good))
                change(doc)
                with self.assertRaises((region_program.Rejected, region_program.Unsupported, ValueError)):
                    region_program.check(doc, graphs, jobs)

    def test_a_certificate_of_another_region_is_rejected(self):
        graphs, coverage, records, jobs = self.load(self.copy("count-mask"))
        doc = region_compose.compose(graphs, coverage, records)
        names = sorted(jobs)
        self.assertGreater(len(names), 1)
        swapped = dict(zip(names, [jobs[n] for n in names[1:] + names[:1]]))
        with self.assertRaises((region_program.Rejected, region_program.Unsupported, ValueError)):
            region_program.check(doc, graphs, swapped)

    def test_replay_rejects_a_forged_function_proof(self):
        path = self.copy("count-mask")
        edit(path, "composition.json", lambda d: d["gamma"].__setitem__(1, d["gamma"][0]))
        composition = loads((path / "composition.json").read_bytes())
        edit(path, "function.json", lambda d: d.update(composition=digest(composition)))
        reseal(path)
        self.rejected(path, "function.json")

        for field, value in dict(theorem="True", axioms=[], lean="0" * 64, conclusion="total_on_admissible_inputs",
                                 contractHash="0" * 64).items():
            with self.subTest(field):
                path = self.copy("chain-n10")
                edit(path, "function.json", lambda d: d.update({field: value}))
                reseal(path)
                self.rejected(path, "function." + field)

    def test_trust_note_and_files_go_together(self):
        path = self.copy("chain-n10")
        old = loads((path / "manifest.json").read_bytes())
        reseal(path, trust=dict(old["trust"], binding="python-checked"))
        self.rejected(path, "manifest.trust.binding")

        path = self.copy("chain-n10")
        for name in ("function.json", "composition.json"):
            (path / name).unlink()
        self.rejected(path, "manifest.")
        reseal(path)
        self.rejected(path, "manifest.trust.binding")

        path = self.copy("chain-n10")
        (path / "composition.json").unlink()
        reseal(path)
        self.rejected(path, "function.json")

        path = self.copy("chain-n10")
        reseal(path, trust=dict(old["trust"], transport="compiled-checker"))
        self.rejected(path, "manifest.trust.transport")

    def test_a_refuted_region_is_never_a_function_proof(self):
        old = "%a = G_AND %x, #255\n%b = G_AND %a, #15\n%r = G_XOR %b, %y"
        new = "%b = G_AND %x, #14\n%r = G_XOR %b, %y"
        for k, which in enumerate(("before", "after")):
            (self.root / (which + ".mir")).write_text(fx.module(dict(f=fx.block((old, new)[k], "%r"))))
        out = self.root / "mask14"
        run = gmir("diff", self.root / "before.mir", self.root / "after.mir", "--forward", "--output", out)
        row, = (r for r in rows(json.loads((out / "report.json").read_bytes())) if r["regions"])
        self.assertNotEqual(row["status"], "PROVED")
        self.assertIsNone(row["function"])
        evidence, = out.glob("evidence/*")
        self.assertFalse((evidence / "function.json").exists())
        self.assertEqual(loads((evidence / "manifest.json").read_bytes())["trust"]["binding"], "python-checked")


if __name__ == "__main__":
    unittest.main()
