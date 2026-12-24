"""Regressions of the Phase 01 audit on GMIR.

The branch snapshots come from llc 23.1.4. See the README next to them.
"""
import itertools
import json
from pathlib import Path
import re
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest import mock

import region_fixtures as fx
import proof
import region_capture as cap
import region_replay
import regions
from region_core import canon
from region_core.canon import RegionError, digest, loads, local_id
from region_core.exec import run
from region_core.graph.gate import check_plan
from region_replay import project
from region_semantics import Semantics
from test_region_repairs import case_of
from test_region_replay import edit, reseal
from test_regions import chain, gmir
from worker import BIN


def setUpModule():
    # The subject is strict replay, tampering or the library audit.
    fx.real_library_checks()


BRANCHES = fx.ROOT / "tests/gmir/fixtures/23.1.4/branches"


def outputs(text, name, entry):
    graph = project(text, name, "old")[2]
    from test_worker import explicit
    inputs = {k: v for k, v in entry.items() if k in graph.locations}
    with explicit(inputs):
        result = run(graph, inputs, Semantics)
    return result["status"], list((result["observed"] or {}).values())


class Branches(unittest.TestCase):
    """P0-2 on snapshots that llc wrote and verified."""
    # What each function returns for the entry values a and b.
    WANT = dict(
        same_jump=lambda a, b: a, same_fall=lambda a, b: a, same_phi=lambda a, b: b,
        two_jump=lambda a, b: a if a == b else b, two_fall=lambda a, b: b if a == b else a,
        two_inverted=lambda a, b: a if a == b else b,
        join_jump=lambda a, b: b if a == b else a + b, join_fall=lambda a, b: b if a == b else a + b)

    @classmethod
    def setUpClass(cls):
        cls.before, cls.after = ((BRANCHES / (w + ".mir")).read_text() for w in ("before", "after"))

    def test_behavior(self):
        for (name, want), text in itertools.product(self.WANT.items(), (self.before, self.after)):
            for a, b in ((1, 0), (5, 5), (0, 1), (2**32 - 1, 7)):
                with self.subTest(name=name, a=a, b=b):
                    self.assertEqual(outputs(text, name, {"$sgpr0": a, "$sgpr1": b}), ("done", [want(a, b) % 2**32]))

    def test_every_outcome_has_an_edge(self):
        for name in self.WANT:
            graph = project(self.before, name, "old")[2]
            rows = [graph.edges[e] for e in graph.out[graph.entry]]
            self.assertEqual(sorted(e["condition"]["when"] for e in rows), [False, True], name)
            self.assertEqual(len({e["id"] for e in rows}), 2)
            self.assertEqual({e["to"] for e in rows}, {"bb.1"} if name.startswith("same") else {"bb.1", "bb.2"})

    def test_poison_condition(self):
        """The branch reads its condition even when both outcomes agree."""
        self.assertEqual(outputs(self.before, "same_jump", {"$sgpr0": "poison", "$sgpr1": 0})[0], "undefined")

    def test_real_pass(self):
        for name in self.WANT:
            with self.subTest(name=name):
                same, real = case_of([self.before] * 2, name), case_of([self.before, self.after], name)
                self.assertEqual((same.files["coverage.json"]["status"], same.regions), ("complete", []))
                self.assertNotIn("refutation.json", real.files)
                self.assertIsNone(real.reason)

    def test_wrong_destination(self):
        wrong = self.before.replace("G_BRCOND %2(s1), %bb.1\n    G_BR %bb.2", "G_BRCOND %2(s1), %bb.2\n    G_BR %bb.1")
        self.assertNotEqual(wrong, self.before)
        entry = {"$sgpr0": 1, "$sgpr1": 0}
        self.assertEqual(outputs(wrong, "two_jump", entry), ("done", [1]))
        self.assertEqual(outputs(self.before, "two_jump", entry), ("done", [0]))
        # One value for both outcomes: the phi transfer of each edge changes.
        wrong = re.sub(r"G_PHI %1\(s32\), %bb\.0\n", "G_PHI %0(s32), %bb.0\n", self.before)
        self.assertNotEqual(wrong, self.before)
        case = case_of([self.before, wrong], "same_phi")
        self.assertEqual(outputs(wrong, "same_phi", entry), ("done", [1]))
        self.assertEqual(outputs(self.before, "same_phi", entry), ("done", [0]))
        uses = [u for r in case.regions for o in r["exits"][0]["outputs"] for u in o["uses"]]
        self.assertEqual([u["kind"] for u in uses], ["edge", "edge"])

    def test_ambiguous_control(self):
        text = self.before.replace("G_BRCOND %2(s1), %bb.1\n    G_BR %bb.2",
                                   "G_BRCOND %2(s1), %bb.1\n    G_BRCOND %2(s1), %bb.2\n    G_BR %bb.2", 1)
        self.assertNotEqual(text, self.before)
        case = case_of([text, text], "two_jump")
        self.assertTrue(case.reason or case.files["coverage.json"]["gaps"])


class LoopTransfer(unittest.TestCase):
    """P1-1 on the frozen loop of a real pass."""

    def test_phi_input(self):
        text = fx.saved("count-mask")["after"]
        old = "G_PHI %1(s32), %bb.0, %12(s32), %bb.2"
        self.assertIn("%7:_(s32) = " + old, text)
        changed = text.replace("%7:_(s32) = " + old, "%7:_(s32) = G_PHI %1(s32), %bb.0, %7(s32), %bb.2")
        case = case_of([text, changed], "count_mask", bytes=1)
        self.assertEqual(outputs(text, "count_mask", {"$sgpr0": 1}), ("done", [1]))
        self.assertEqual(outputs(changed, "count_mask", {"$sgpr0": 1}), ("done", [0]))
        region, = case.regions
        self.assertEqual((region["source"]["coveredIds"], region["target"]["coveredIds"]), ([], []))
        self.assertEqual(len(region["control"]["loops"]), 1)
        rows = {x["kind"]: x for x in case.relations["obligations"]}
        self.assertEqual(set(rows), {"init", "guard", "body", "backedge", "progress", "exit", "frame"})
        self.assertEqual({x["status"] for x in rows.values()}, {"unresolved"})
        self.assertEqual(rows["backedge"]["regions"], [region["id"]])
        case.settle({})
        with tempfile.TemporaryDirectory() as tmp:
            for t in case.texts:
                cap.store(Path(tmp), t.encode())
            path = Path(tmp) / "result"
            case.write(path, Path(tmp))
            region_replay.strict(path)
            loop, = [n for n in loads((path / "proof-plan.json").read_bytes())["nodes"] if n["kind"] == "loop"]
            self.assertTrue(loop["dependencies"])
            saved = {n: (path / n).read_bytes() for n in ("proof-plan.json", "relations.json")}

            def cut(doc):
                next(n for n in doc["nodes"] if n["kind"] == "loop")["dependencies"].clear()

            def forget(doc):
                for x in doc["obligations"]:
                    x["regions"].clear()
            for name, change in (("proof-plan.json", cut), ("relations.json", forget)):
                for n, data in saved.items():
                    (path / n).write_bytes(data)
                edit(path, name, change)
                reseal(path)
                with self.assertRaises(proof.Rejected):
                    region_replay.strict(path)


class Plans(unittest.TestCase):
    """P1-2. A fresh identity does not make a wrong plan right."""

    @classmethod
    def setUpClass(cls):
        saved = fx.saved("count-mask")
        cls.case = case_of([saved["before"], saved["after"]], "count_mask", bytes=1)
        cls.case.settle({})
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        for t in cls.case.texts:
            cap.store(cls.root, t.encode())
        cls.path = cls.root / "result"
        cls.case.write(cls.path, cls.root)

    def changes(self):
        def header(doc):
            return next(c for c in doc["cuts"] if c.get("role") == "header")

        def guarded(doc):
            return next(a for a in doc["arcs"] if a["guardRefs"])

        def between(doc):
            for side in ("oldPoint", "newPoint"):
                header(doc)[side][2] = 1

        def swap_sides(doc):
            c = header(doc)
            c["oldPoint"][0], c["newPoint"][0] = "new", "old"

        def flip(doc):
            row = guarded(doc)["guardRefs"][0]
            row["view"] = "not" if row["view"] == "same" else "same"

        def lose_arc(doc):
            gone = guarded(doc)["id"]
            doc["arcs"] = [a for a in doc["arcs"] if a["id"] != gone]
            for row in doc["pairCoverage"]:
                row["arcRefs"] = [x for x in row["arcRefs"] if x != gone]

        def invent_pair(doc):
            doc["pairCoverage"][0]["excludedPairs"].append(
                dict(oldPrefix=["bb.0@0"], newPrefix=["bb.0@0"], obligationId="0" * 16))
        yield "between phis", between
        yield "far offset", lambda d: header(d)["oldPoint"].__setitem__(2, 100000)
        yield "negative offset", lambda d: header(d)["oldPoint"].__setitem__(2, -1)
        yield "wrong graph", swap_sides
        yield "unknown block", lambda d: header(d)["newPoint"].__setitem__(1, "bb.77")
        yield "no guards", lambda d: [a.update(guardRefs=[]) for a in d["arcs"]]
        yield "flipped guard", flip
        yield "no pair coverage", lambda d: d.update(pairCoverage=[])
        yield "pair coverage without arcs", lambda d: [r.update(arcRefs=[]) for r in d["pairCoverage"]]
        yield "invented exclusion", invent_pair
        yield "unknown event", lambda d: d["arcs"][0]["eventRefs"]["old"].append("bb.9:9")
        yield "lost arc", lose_arc
        yield "repeated cut", lambda d: d["cuts"].append(dict(header(d), id="copy"))
        yield "false phase", lambda d: header(d).update(phase="half")
        yield "second entry", lambda d: header(d).update(role="entry")

    def test_gate(self):
        good = loads((self.path / "alignment.json").read_bytes())
        old, new = self.case.old, self.case.new
        check_plan(good, old, new)
        for name, change in self.changes():
            with self.subTest(name=name):
                doc = json.loads(json.dumps(good))
                change(doc)
                self.assertNotEqual(doc, good)
                doc["id"] = local_id({k: v for k, v in doc.items() if k != "id"})
                with self.assertRaises(RegionError):
                    check_plan(doc, old, new)

    def test_strict_replay(self):
        """Every other document follows the changed plan, and replay rejects it."""
        good = loads((self.path / "alignment.json").read_bytes())
        region_replay.strict(self.path)
        for name, change in self.changes():
            with self.subTest(name=name), tempfile.TemporaryDirectory(dir=self.root) as tmp:
                path = self.root / (Path(tmp).name + "-run")
                path.mkdir()
                for f in self.path.iterdir():
                    (path / f.name).write_bytes(f.read_bytes())

                def both(doc):
                    change(doc)
                    doc["id"] = local_id({k: v for k, v in doc.items() if k != "id"})
                edit(path, "alignment.json", both)
                names = {digest(good): digest(loads((path / "alignment.json").read_bytes()))}
                for r in loads((path / "regions.json").read_bytes())["regions"]:
                    body = {k: v for k, v in r.items() if k not in ("id", "coverageRef", "obligationIds")}
                    names[r["id"]] = local_id(dict(body, alignmentHash=names[digest(good)]))
                for f in path.glob("*.json"):
                    if f.name not in ("alignment.json", "manifest.json"):
                        text = f.read_text()
                        for a, b in names.items():
                            text = text.replace(a, b)
                        f.write_text(text)
                reseal(path)
                with self.assertRaises(proof.Rejected) as caught:
                    region_replay.strict(path)
                # The plan itself is at fault, not a digest.
                self.assertRegex(str(caught.exception), r"cuts\[\]|arcs\[\]|guardRefs|pairCoverage|Route|gaps\[\]|alignment\.")


class Operands(unittest.TestCase):
    """6.2. Wrong operand lists end in a diagnostic."""
    ROWS = ("%r:_(i1) = G_ICMP intpred(eq), %x", "%r = G_SELECT %x, %y", "%r = G_SEXT_INREG %x", "%r = G_ADD %x",
            "%r = G_ADD %x, %y, %x", "%r = G_ADD", "%r:_(i32) = G_CONSTANT i32", "%r:_(i32) = G_CONSTANT i32 abc",
            "%r:_(i8) = G_CONSTANT i8 4096", "%r = G_SEXT_INREG %x, 99", "%r = G_SEXT_INREG %x, 0", "%r = G_ZEXT %x",
            "%r:_(i64) = G_TRUNC %x", "%r:_(i64) = G_ADD %x, %y", "%r = G_BSWAP", "%r = G_MERGE_VALUES %x, %y",
            "%r = G_SELECT %x, %y, %x, %y", "%r = G_FSHL %x, %y", "%r:_(i1) = G_ICMP intpred(bad), %x, %y",
            "%r:_(i1) = G_ICMP %x, %y", "%r = G_SEXT_INREG %x, %y", "%r = G_CONSTANT i32 1.5",
            "%r = G_ASSERT_ALIGN %x, 3", "%r = G_ASSERT_ALIGN %x, 0", "%r = G_ASSERT_ALIGN %x", "%r = G_ASSERT_ALIGN %x, 8589934592")

    def test_diagnostics(self):
        good = fx.module(dict(f=fx.block("%r = G_ADD %x, %y", "%r")))
        for row in self.ROWS:
            for swap in (False, True):
                with self.subTest(row=row, swap=swap):
                    bad = fx.module(dict(f=fx.block(row, "%r")))
                    case = case_of([bad, good] if swap else [good, bad])
                    if case.reason:
                        self.assertIn(case.summary()[0], ("INVALID_INPUT", "UNSUPPORTED"))
                    else:
                        self.assertTrue(case.files["coverage.json"]["gaps"])
                        self.assertFalse(case.goals())

    def test_internal_errors_surface(self):
        """Only the two input errors become a row. A bug still raises."""
        text = fx.module(dict(f=fx.block("%r = G_ADD %x, %y", "%r")))
        with mock.patch.object(regions, "align", side_effect=KeyError("bug")), self.assertRaises(KeyError):
            case_of([text, text.replace("G_ADD", "G_SUB")])

    @unittest.skipUnless(BIN.is_file(), "requires a built GMIR worker and Lean")
    def test_batch_goes_on(self):
        good = fx.pairs()["two_adjacent"]
        wrong = fx.block("%r = G_SEXT_INREG %x", "%r"), fx.block("%r = G_ADD %x", "%r")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for k, name in enumerate(("a.mir", "b.mir")):
                (root / name).write_text(fx.module(dict(bad=wrong[k], good=good[k])))
            out = gmir("diff", root / "a.mir", root / "b.mir", "--forward", "--output", root / "out")
            self.assertEqual(out.returncode, 0, out.stderr)
            rows = json.loads((root / "out/report.json").read_text())["functions"]
            self.assertEqual(rows["bad"]["status"], "INVALID_INPUT")
            self.assertEqual(rows["good"]["regions"][0]["status"], "REGION_PROVED")


class Targets(unittest.TestCase):
    """6.3. A local statement is target-independent. An instance is not."""

    def target(self, old=None, new=None):
        pair = fx.pairs()["two_adjacent"]
        texts = [fx.module(dict(f=b), **(kw or {})) for b, kw in zip(pair, (old, new))]
        case = case_of(texts)
        return case, case.contract["targetCompatibility"], {g["name"] for g in case.files["coverage.json"]["gaps"]}

    def test_profiles(self):
        case, same, gaps = self.target()
        self.assertEqual((same["status"], same["differs"], gaps), ("same", [], set()))
        goals = [text for _, text in case.goals()]
        self.assertTrue(goals)
        for new, field in ((dict(cpu="gfx1200"), "targetId"), (dict(features="+wavefrontsize64"), "waveSize")):
            case, found, gaps = self.target(new=new)
            self.assertEqual(found["status"], "different")
            self.assertTrue(found["differs"])
            self.assertIn(field, found["differs"])
            self.assertIn("target-mismatch", gaps)
            # The pure integer statement stays provable and equal.
            self.assertEqual([text for _, text in case.goals()], goals)

    def test_open_profiles(self):
        both = dict(features="+wavefrontsize32,+wavefrontsize64")
        _, found, gaps = self.target(both, both)
        self.assertEqual((found["status"], "contradictory-target" in gaps), ("open", True))
        both = dict(features="+wavefrontsize32,+xnack,-xnack")
        self.assertIn("contradictory-target", self.target(both, both)[2])
        missing = dict(features="")
        self.assertIn("wavefrontsize not set", self.target(missing, missing)[1]["gaps"])
        strange = dict(triple="zed80-none-elf", features="", cpu="")
        case, found, _ = self.target(strange, strange)
        self.assertIn("unknown architecture zed80", found["gaps"])
        self.assertNotIn("gfx1250", json.dumps(case.profiles))


class Registers(unittest.TestCase):
    def test_fp_families(self):
        """On Arm $d0 holds $s1. On AArch64 they are separate registers."""
        def gaps(triple, names):
            rows = ["bb.0:", "%0:_(i64) = COPY $x0", "%1:_(i32) = COPY $w1", *names, "RET_ReallyLR implicit $d0"]
            text = fx.module(dict(f=rows), triple=triple, cpu="", features="")
            return [u["kind"] for u in project(text, "f", "old")[2].doc["unknowns"]]
        writes = ["$d0 = COPY %0(i64)", "$s1 = COPY %1(i32)"]
        self.assertIn("register-alias", gaps("armv7-none-eabi", writes))
        self.assertNotIn("register-alias", gaps("aarch64-linux-gnu", writes))


class Measurements(unittest.TestCase):
    def test_rss_units(self):
        usage = SimpleNamespace(ru_maxrss=4096)
        for platform, want in (("linux", 4096 * 1024), ("darwin", 4096)):
            with mock.patch.object(sys, "platform", platform):
                self.assertEqual(regions.rss_bytes(usage), want)

    def test_linear_work(self):
        """Count the hashed bytes per region. Wall time would depend on load."""
        real, total = canon.canonical, [0]

        def counted(x):
            data = real(x)
            total[0] += len(data)
            return data

        def work(count):
            texts = [fx.module(dict(f=b)) for b in chain(count, lambda k: 15)]
            total[0] = 0
            with mock.patch.object(canon, "canonical", counted):
                case = case_of(texts)
                self.assertEqual(len(case.regions), count)
                self.assertEqual(len({text for _, text in case.goals()}), 1)
                # The evidence of skipped statements needs no Lean.
                case = case_of(texts, bytes=1)
                case.settle({})
                with tempfile.TemporaryDirectory() as tmp:
                    for t in texts:
                        cap.store(Path(tmp), t.encode())
                    case.write(Path(tmp) / "result", Path(tmp))
                    region_replay.core.prepare(Path(tmp) / "result", region_replay.Adapter())
            return total[0]
        small, large = work(16), work(64)
        self.assertLess(large / small, 5, "hashed bytes grow faster than the region count")


if __name__ == "__main__":
    unittest.main()
