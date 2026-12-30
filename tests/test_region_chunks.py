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
from unittest import mock

import native_report
import region_fixtures as fx
import region_chunks
import region_program
import region_replay
from region_core.canon import digest, loads
from test_region_compose import AXIOMS, diamonds
from test_regions import gmir

SIZE = "1500"  # bytes of step text per chunk module: small inputs give several chunks


def setUpModule():
    # The subject is tampering and strict replay. ChunkRun.setUpClass copies the environment.
    fx.real_library_checks()


def renumber(lines, shift):
    """The same function with every virtual register number moved by `shift`."""
    return [re.sub(r"%(\d+)\b", lambda m: f"%{int(m[1]) + shift}", x) for x in lines]


def longer(lines, count):
    """The same function with `count` more shared instructions before the return."""
    last = lines[-2].split("COPY ")[1].removesuffix("(i32)")
    extra = []
    for k in range(count):
        extra.append(f"%{900 + k}:_(i32) = G_ADD {last}, %1")
        last = f"%{900 + k}"
    return [*lines[:-2], *extra, f"$sgpr0 = COPY {last}(i32)", lines[-1]]


def commuted(lines, k):
    """The new side of diamond `k` with the operands of its region swapped: same value, same interface."""
    at = lines.index(f"bb.{3 * k + 1}:") + 1
    dst, expr = lines[at].split(" = G_AND ")
    left, right = expr.split(", ")
    out = list(lines)
    out[at] = f"{dst} = G_AND {right}, {left}"
    return out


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

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_second_run_rebuilds_only_the_top(self):
        cache = self.cache()
        first, path = self.diff(self.pair, cache)
        cold = self.proved(first)
        self.same_counts(cold)
        self.assertGreater(sum(n.startswith("FnChunk_") for n in self.rebuilt(cold)), 2)
        self.assertEqual((cold["built"], cold["reused"]), (cold["modules"], 0))
        second, again = self.diff(self.pair, cache)
        warm = self.proved(second)
        self.same_counts(warm)
        self.assertEqual((warm["built"], warm["invalidated"]), (1, [dict(module="FnTop", reason="always")]))
        self.assertEqual(second["function"]["theorem"], first["function"]["theorem"])
        # The evidence names the single file, as the default mode does.
        plain, default = self.diff(self.pair, None)
        self.assertNotIn("transport", plain["function"])
        for p in (path, again):
            self.assertEqual(loads((p / "function.json").read_bytes()), loads((default / "function.json").read_bytes()))

    @native_report.retired(native_report.DOCUMENTS)
    def test_unchanged_module_texts_are_reused(self):
        cache = self.cache()
        _, path = self.diff(self.pair, cache)
        before = self.modules(path)
        # Other register numbers in the input: the Lean text does not change.
        row, _ = self.diff([renumber(x, 500) for x in self.pair], cache)
        self.assertEqual(self.proved(row)["built"], 1)
        # A longer function with the same prefix. Each module with the same text and the same imports is
        # reused. The composer numbers the new-only registers of the new side after the old instructions.
        # A longer function moves these numbers, so K and the chunks that hold a region change. See the report.
        row, path = self.diff([longer(x, 40) for x in self.pair], cache)
        transport = self.proved(row)
        self.same_counts(transport)
        reasons = self.follows_the_rule(transport, before, self.modules(path))
        self.assertNotIn("FnBase", reasons)
        self.assertFalse([n for n in reasons if n.startswith("FnCase_")])

    @native_report.retired(native_report.DOCUMENTS)
    def test_one_changed_region_of_32_rebuilds_its_modules(self):
        cache = self.cache()
        pair = [diamonds(32, new) for new in (False, True)]
        row, path = self.diff(pair, cache)
        before = self.modules(path)
        self.assertGreaterEqual(sum(n.startswith("FnChunk_") for n in before), 8)
        row, path = self.diff([pair[0], commuted(pair[1], 16)], cache)
        transport = self.proved(row)
        self.same_counts(transport)
        reasons = self.follows_the_rule(transport, before, self.modules(path))
        # Only the new certificate and the one chunk that holds the region. The cuts do not move. Nothing imports a chunk
        # but FnTop, so no module is built for an import.
        self.assertEqual(set(reasons.values()), {"always", "text-changed"})
        self.assertEqual(sum(n.startswith("FnCase_") for n in reasons), 1)
        self.assertEqual(sum(n.startswith("FnChunk_") for n in reasons), 1)
        self.assertGreaterEqual(transport["reused"], len(before) - 3)

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_tampered_or_wrong_cache_never_proves(self):
        cache = self.cache()
        _, path = self.diff(self.pair, cache)
        doc, graphs, jobs, contract = self.load(path)
        chunks = [p for p in sorted(cache.glob("*.olean")) if "theorem g_" in p.with_suffix(".lean").read_text()]
        self.assertGreater(len(chunks), 1)

        def run():
            return region_chunks.check_cached(doc, graphs, jobs, cache, contract=contract)
        self.enterContext(mock.patch.dict(os.environ, GMIR_CHUNK_BYTES=SIZE))

        def mismatch(facts):
            self.assertEqual((facts["axioms"], facts["transport"]["built"]), (AXIOMS, 2))
            self.assertIn(dict(module=next(x["module"] for x in facts["transport"]["invalidated"]
                                           if x["module"] != "FnTop"), reason="cache-mismatch"),
                          facts["transport"]["invalidated"])

        victim, other = chunks[:2]
        victim.with_suffix(".premises").unlink()
        mismatch(run())
        victim.with_suffix(".premises").write_bytes(b"{}")
        mismatch(run())
        saved = {x: victim.with_suffix(x).read_bytes() for x in (".olean", ".sha256")}
        # (i) The .olean of another module in place of a chunk: the entry is not used.
        shutil.copy(other, victim)
        mismatch(run())
        # The same with its hash file replaced too: Lean reads the wrong module and rejects the build.
        for x in (".olean", ".sha256"):
            shutil.copy(other.with_suffix(x), victim.with_suffix(x))
        with self.assertRaises(region_program.Rejected):
            run()
        for x, data in saved.items():
            victim.with_suffix(x).write_bytes(data)
        self.assertEqual(run()["transport"]["built"], 1)
        # (ii) The stored text of the entry differs from the module text: the entry is not used.
        text = victim.with_suffix(".lean")
        text.write_text(text.read_text() + "-- changed\n")
        mismatch(run())

        # A wrong program: the region of diamond 0 masks with 255 on the new side.
        wrong = loads(json.dumps(graphs))
        add = next(x for x in wrong["new"]["instrs"] if x["id"] == "bb.1/0")
        self.assertEqual(add["opKey"], "G_AND")
        add["reads"][1]["def"] = "bb.0/3#0"
        bad = dict(doc, graphs={s: digest(wrong[s]) for s in ("old", "new")})
        for _ in range(2):
            with self.assertRaises(region_program.Rejected) as caught:
                region_chunks.check_cached(bad, wrong, jobs, cache, contract=contract)
            self.assertIn("Lean rejected the composition: module FnChunk_", str(caught.exception))
        # The cache that saw the wrong program still proves the right one, and nothing else.
        self.assertEqual(run()["transport"]["built"], 1)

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
