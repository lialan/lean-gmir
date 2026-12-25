"""gfx1250 opcode batch E. Function checks in addition to the frozen pairs."""
from dataclasses import replace
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import region_fixtures as fx
import families
from mir import Unsupported
import proof
import region_program
from region_core import check
from region_replay import project, strict
from test_choice_production import run_texts
from test_extension_reuse import seal
from test_smin3 import TARGET
from docs.gfx1250.capture import verify

RETURN = ["$vgpr0 = COPY %r(i32)", "S_ENDPGM 0, implicit $vgpr0"]


def pairs():
    x = "%x = COPY $vgpr0"
    live = [x, "%y = COPY $vgpr1", "%z = COPY $vgpr2"]
    undef = "%u:vgpr_32(i32) = IMPLICIT_DEF"
    use = ["G_BR %bb.1", "bb.1:", "%r = G_ADD %s, #1"]
    for order, lo in (("S", -12), ("U", 12)):
        op = f"G_AMDGPU_{order}MED3"
        yield ("blocks" + order, [x, f"%v = G_{order}MIN %x, #17", f"%s = G_{order}MAX %v, #{lo}", *use],
               [x, f"%s = {op} %x, #{lo}, #17", *use], "PROVED")
        yield ("exchange" + order, [*live, f"%r = {op} %x, %y, %z"],
               [*live, f"%r = {op} %x, %z, %y"], "PROVED")
        overflow = [x, "%a = nsw G_ADD %x, #1"]
        yield ("overflow" + order, [*overflow, f"%b = G_{order}MAX %a, #{lo}", f"%r = G_{order}MIN %b, #17"],
               [*overflow, f"%r = {op} %a, #{lo}, #17"], "PROVED")
        yield ("added_nsw" + order, [x, "%a = G_ADD %x, #1", f"%r = {op} %a, #{lo}, #17"],
               [*overflow, f"%r = {op} %a, #{lo}, #17"], "REFUTED")
        repeated = [undef, f"%r = {op} %u, #1, %u"]
        yield "pick" + order, [undef, "%r = G_OR %u, #0"], repeated, "PROVED"
        yield "escape" + order, ["%r = G_CONSTANT i32 0"], repeated, "REFUTED"
    # The two bounds are ordered only in the signed interpretation.
    yield ("invertedU", [x, "%v = G_UMAX %x, #-12", "%r = G_UMIN %v, #17"],
           [x, "%r = G_AMDGPU_UMED3 %x, #-12, #17"], "REFUTED")


@fx.real_library_check
class Production(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name) / "pairs"
        cls.texts = [fx.module({name: fx.number(body[side] + RETURN) for name, *body, _ in pairs()})
                     for side in (0, 1)]
        for text in cls.texts:
            verify(fx.LLC, TARGET, text.encode())
        cls.rows, checked = run_texts(cls.root, cls.texts)
        cls.again = {Path(r["evidence"]).name.split("-", 1)[1]: r for r in checked}

    def evidence(self, name):
        path, = self.root.glob(f"out/evidence/*-{name}")
        return path

    def test_functions(self):
        for name, _, _, expected in pairs():
            with self.subTest(name=name):
                row, again = self.rows[name], self.again[name]
                self.assertEqual((row["status"], row["scope"], row["function"]["status"]),
                                 (expected, "Function", expected))
                self.assertEqual((again["status"], again["claim"]["status"], again["function"]["status"]),
                                 ("ACCEPTED", expected, expected))
                self.assertEqual(row["semanticExtensions"], again["semanticExtensions"])
                model, = row["semanticExtensions"]
                self.assertEqual(model["operations"], [f"G_AMDGPU_{name[-1]}MED3"])
        self.assertGreater(self.rows["invertedU"]["function"]["inputs"]["$vgpr0"], 17)
        for order in "SU":
            self.assertEqual(self.rows["added_nsw" + order]["function"]["inputs"]["$vgpr0"], 0x7fffffff)

    def test_shared_pick(self):
        for order in "SU":
            for prefix in ("pick", "escape"):
                path = self.evidence(prefix + order)
                graphs = {s: json.loads((path / f"graph.{s}.json").read_bytes()) for s in ("old", "new")}
                (insts, _), = region_program.programs(graphs)["new"].blocks
                pick, = (i[2] for i in insts if i[0] == "pick")
                low, high, capped, result = (i for i in insts if not region_program.is_site(i)
                                             and i[2][0] == "op" and i[2][1] in (f"G_{order}MIN", f"G_{order}MAX"))
                self.assertEqual([i[2][3][0][1] for i in (low, high)], [pick, pick])
                self.assertEqual([a[1] for a in capped[2][3]], [high[1], pick])
                self.assertEqual([a[1] for a in result[2][3]], [low[1], capped[1]])
                if prefix == "escape":
                    ref = json.loads((path / "refutation.json").read_bytes())
                    self.assertTrue(ref["ends"]["new"]["coins"])

    def test_independent_uses_and_freeze(self):
        for order in "SU":
            op = f"G_AMDGPU_{order}MED3"
            text = fx.module({"uses": fx.number([
                "%u:vgpr_32(i32) = IMPLICIT_DEF", "%v:vgpr_32(i32) = IMPLICIT_DEF",
                f"%dead = {op} %u, %v, %u", "%f = G_FREEZE %u", f"%r = {op} %f, %v, %f", *RETURN])})
            verify(fx.LLC, TARGET, text.encode())
            _, _, graph = project(text, "uses", "new")
            (insts, _), = region_program.programs(dict(old=graph.doc, new=graph.doc))["new"].blocks
            a, b, u, v = (i[2] for i in insts if i[0] == "pick")
            self.assertEqual(len({a, b, u, v}), 4)
            freeze, = (i for i in insts if i[0] == "freeze")
            self.assertEqual(freeze[3], u)
            low, capped, low2, capped2 = (i for i in insts if not region_program.is_site(i)
                                         and i[2][:2] == ("op", f"G_{order}MIN"))
            self.assertEqual([r[1] for r in low[2][3]], [a, b])
            self.assertEqual(capped[2][3][1][1], a)
            self.assertEqual([r[1] for r in low2[2][3]], [freeze[2], v])
            self.assertEqual(capped2[2][3][1][1], freeze[2])

    def test_wrong_order_in_recipe(self):
        op = families.target_operation("G_AMDGPU_UMED3")
        wrong = replace(op, steps=(("G_SMIN", (0, 1)), *op.steps[1:]))
        with patch.dict(families.TABLES["operations"], {op.name: wrong}):
            with self.assertRaisesRegex(Unsupported, "rejected target expansion"):
                project(self.texts[1], "blocksU", "new")

    def test_replay_rebuilds_median(self):
        for name in ("blocksS", "escapeU"):
            with self.subTest(name=name), tempfile.TemporaryDirectory() as tmp:
                out = Path(tmp)
                source = self.evidence(name)
                path = out / "evidence" / source.name
                shutil.copytree(source, path)
                shutil.copyfile(self.root / "out/run.json", out / "run.json")
                shutil.copytree(self.root / "out/snapshots", out / "snapshots")
                files, _ = check.load(path)
                first = next(i for i in files["graph.new.json"]["instrs"] if "semanticOrigin" in i)
                first["opKey"] = {"G_SMIN": "G_UMIN", "G_UMIN": "G_SMIN"}[first["opKey"]]
                seal(out, path, files)
                with self.assertRaisesRegex(proof.Rejected, "graph.new.json"):
                    strict(out)
