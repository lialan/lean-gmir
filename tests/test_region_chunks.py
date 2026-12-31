"""The opt-in incremental mode of the function theorem (S02): `.olean` modules with a cache.

`GMIR_CHUNK_CACHE` names the cache. The module set must prove the theorem of the
single file. A cache entry is reused only when its text and its imports are the
same. Strict replay never reads the cache.
"""
import json
import os
from pathlib import Path
import re
import shutil
import tempfile
import unittest

import native_report
import region_fixtures as fx
import region_chunks
import region_program
import region_replay
from region_core.canon import loads
from test_region_compose import AXIOMS, diamonds
from test_regions import gmir

SIZE = "1500"  # bytes of step text per chunk module: small inputs give several chunks


def setUpModule():
    # The subject is tampering and strict replay. ChunkRun.setUpClass copies the environment.
    fx.real_library_checks()


class ChunkRun(unittest.TestCase):
    """Helpers for runs of `gmir diff` in the chunk mode. This class has no tests."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        cls.env = {**os.environ, "GMIR_CACHE": str(cls.root / "proofs"), "GMIR_CHUNK_BYTES": SIZE}

    def diff(self, pair, cache, *flags, name="diamonds", proofs=None, report=None):
        """Run `gmir diff` on one function pair. Return its row and its evidence directory.
        `proofs` replaces the region proof cache of the class. `report` receives all of report.json."""
        work = Path(tempfile.mkdtemp(dir=self.root))
        for k, which in enumerate(("before", "after")):
            (work / (which + ".mir")).write_text(fx.module({name: pair[k]}))
        env = dict(self.env, **({"GMIR_CHUNK_CACHE": str(cache)} if cache else {}),
                   **({"GMIR_CACHE": str(proofs)} if proofs else {}))
        run = gmir("diff", work / "before.mir", work / "after.mir", "--forward", *flags, "--output", work / "out",
                   env=env)
        native_report.completed(run)
        evidence, = (work / "out").glob("evidence/*")
        doc = json.loads((work / "out/report.json").read_bytes())
        if report is not None:
            report.clear()
            report.update(doc)
        return doc["functions"][name], evidence

    def cache(self):
        return Path(tempfile.mkdtemp(dir=self.root)) / "chunks"

    def load(self, path):
        """The inputs of the function check, read back from one evidence directory."""
        graphs = {s: loads((path / f"graph.{s}.json").read_bytes()) for s in ("old", "new")}
        records = loads((path / "instances.json").read_bytes())["instances"]
        jobs = {x["certificate"]: ((path / x["certificate"]).read_bytes(), (path / x["rewrite"]).read_bytes())
                for x in records}
        return loads((path / "composition.json").read_bytes()), graphs, jobs, loads((path / "contract.json").read_bytes())

    def modules(self, path):
        doc, graphs, jobs, contract = self.load(path)
        source, _, _ = region_program.render(doc, graphs, jobs, contract=contract)
        return region_chunks.split(source, region_chunks.plan(source, int(SIZE)))

    def proved(self, row):
        self.assertEqual((row["status"], row["function"]["status"], row["function"]["axioms"]),
                         ("PROVED", "PROVED", AXIOMS))
        return row["function"]["transport"]

    def rebuilt(self, transport):
        return {x["module"] for x in transport["invalidated"]}

    def follows_the_rule(self, transport, before, after):
        """Built: FnTop, each module with a new text and each module that imports a built one."""
        reasons = {"FnTop": "always"}
        for name, text in after.items():
            if name == "FnTop":
                continue
            if before.get(name) != text:
                reasons[name] = "text-changed"
            elif reasons.keys() & set(re.findall(r"^import (Fn\w+)$", text, re.M)):
                reasons[name] = "import-changed"
        self.assertEqual({x["module"]: x["reason"] for x in transport["invalidated"]}, reasons)
        self.assertEqual(transport["modules"], len(after))
        return reasons

    def same_counts(self, transport):
        self.assertEqual(transport["scheme"], "olean-chunks")
        self.assertEqual(transport["built"], len(transport["invalidated"]))
        self.assertEqual(transport["built"] + transport["reused"], transport["modules"])


class Chunks(ChunkRun):
    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        cls.pair = [diamonds(4, new) for new in (False, True)]

    def test_strict_replay_does_not_read_the_cache(self):
        cache = self.cache()
        row, path = self.diff(self.pair, cache)
        self.proved(row)
        os.chmod(cache, 0)
        try:
            os.environ["GMIR_CHUNK_CACHE"] = str(cache)
            answer, = region_replay.strict(path)["manifests"]
        finally:
            os.environ.pop("GMIR_CHUNK_CACHE")
            os.chmod(cache, 0o700)
        self.assertEqual(answer["status"], "ACCEPTED")
        self.assertEqual((answer["function"]["status"], answer["function"]["scope"]), ("PROVED", "Function"))
        self.assertIn("composition", answer["rechecked"])
        shutil.rmtree(cache)
        answer, = region_replay.strict(path)["manifests"]
        self.assertEqual(answer["function"]["status"], "PROVED")

    def test_compiled_mode_ignores_the_cache(self):
        cache = self.cache()
        row, path = self.diff(self.pair, cache, "--compiled")
        self.assertEqual((row["status"], row["function"]["reason"]), ("REGIONS_PROVED", "compiled-transport"))
        self.assertNotIn("transport", row["function"])
        self.assertFalse(cache.exists())
        self.assertFalse((path / "function.json").exists())


if __name__ == "__main__":
    unittest.main()
