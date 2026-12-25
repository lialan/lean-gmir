"""gfx1250 opcode batch C. Additional function checks outside the frozen denominator."""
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

HIGH, LOW = "G_AMDGPU_FFBH_U32", "G_AMDGPU_FFBL_B32"
RETURN = ["$vgpr0 = COPY %r(i32)", "S_ENDPGM 0, implicit $vgpr0"]


def pairs():
    live = ["%x = COPY $vgpr0"]
    yield "swap", [*live, f"%r = {HIGH} %x"], [*live, f"%r = {LOW} %x"], "REFUTED"
    wide = ["%x:_(i64) = COPY $vgpr0_vgpr1"]
    use = ["G_BR %bb.1", "bb.1:", "%r = G_ADD %s, #1"]
    yield ("blocks", [*wide, "%s = G_CTTZ %x(i64)", *use],
           [*wide, f"%n = {LOW} %x(i64)", "%s = G_UMIN %n, #64", *use], "PROVED")
    for op, count in ((HIGH, "G_CTLZ"), (LOW, "G_CTTZ")):
        yield ("zero_" + count, ["%r = G_CONSTANT i32 -1"],
               ["%x = G_CONSTANT i32 0", f"%r = {op} %x"], "PROVED")
        for kind, source in (("pick", ["%x:vgpr_32(i32) = IMPLICIT_DEF"]),
                             ("overflow", ["%a = COPY $vgpr0", "%x = nsw G_ADD %a, #1"])):
            yield (kind + "_" + count, [*source, f"%r = {count} %x"],
                   [*source, f"%n = {op} %x", "%r = G_UMIN %n, #32"], "PROVED")
        yield ("wrong_" + count, ["%r = G_CONSTANT i32 0"],
               ["%x:vgpr_32(i32) = IMPLICIT_DEF", f"%r = {op} %x"], "REFUTED")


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

    def test_results(self):
        for name, _, _, expected in pairs():
            with self.subTest(name=name):
                row, again = self.rows[name], self.again[name]
                self.assertEqual((row["status"], row["scope"], row["function"]["status"]),
                                 (expected, "Function", expected))
                self.assertEqual((again["status"], again["claim"]["status"], again["function"]["status"]),
                                 ("ACCEPTED", expected, expected))
                self.assertEqual(row["semanticExtensions"], again["semanticExtensions"])
        row = self.rows["swap"]
        model, = row["semanticExtensions"]
        self.assertCountEqual(model["operations"], [HIGH, LOW])
        x = row["function"]["inputs"]["$vgpr0"]
        self.assertNotEqual(x, 0)
        self.assertNotEqual(32 - x.bit_length(), (x & -x).bit_length() - 1)

    def test_one_pick_per_scan(self):
        for count in ("G_CTLZ", "G_CTTZ"):
            for prefix in ("pick_", "wrong_"):
                path = self.evidence(prefix + count)
                graphs = {s: json.loads((path / f"graph.{s}.json").read_bytes()) for s in ("old", "new")}
                (insts, _), = region_program.programs(graphs)["new"].blocks
                pick, = (i[2] for i in insts if i[0] == "pick")
                reads = [i[2][3][0][1] for i in insts if not region_program.is_site(i)
                         and i[2][0] == "op" and i[2][1] in (count, "G_ICMP:eq")]
                self.assertEqual(reads, [pick, pick])
                if prefix == "wrong_":
                    ref = json.loads((path / "refutation.json").read_bytes())
                    self.assertTrue(ref["ends"]["new"]["coins"])

    def test_wrong_recipe(self):
        op = families.target_operation(LOW)
        wrong = replace(op, steps=(("G_CTLZ", (0,)), *op.steps[1:]))
        with patch.dict(families.TABLES["operations"], {LOW: wrong}):
            with self.assertRaisesRegex(Unsupported, "rejected target expansion"):
                project(self.texts[1], "blocks", "new")

    def test_freeze_and_independent_uses(self):
        text = fx.module({"uses": fx.number([
            "%u:vgpr_32(i32) = IMPLICIT_DEF", "%v:vgpr_32(i32) = IMPLICIT_DEF",
            f"%dead = {LOW} %u", f"%a = {HIGH} %u", f"%b = {LOW} %v",
            "%f = G_FREEZE %u", f"%h = {HIGH} %f", f"%l = {LOW} %f",
            "%x = G_ADD %a, %b", "%y = G_ADD %h, %l", "%r = G_ADD %x, %y", *RETURN])})
        verify(fx.LLC, TARGET, text.encode())
        _, _, graph = project(text, "uses", "new")
        (insts, _), = region_program.programs(dict(old=graph.doc, new=graph.doc))["new"].blocks
        dead, a, b, u = (i[2] for i in insts if i[0] == "pick")
        self.assertEqual(len({dead, a, b, u}), 4)
        freeze, = (i for i in insts if i[0] == "freeze")
        self.assertEqual(freeze[3], u)
        reads = [i[2][3][0][1] for i in insts if not region_program.is_site(i)
                 and i[2][0] == "op" and i[2][1] in ("G_CTLZ", "G_CTTZ", "G_ICMP:eq")]
        self.assertEqual(reads, [dead, dead, a, a, b, b] + [freeze[2]] * 4)

    def test_replay_rebuilds_scan(self):
        for name in ("blocks", "swap"):
            with self.subTest(name=name), tempfile.TemporaryDirectory() as tmp:
                out = Path(tmp)
                source = self.evidence(name)
                path = out / "evidence" / source.name
                shutil.copytree(source, path)
                shutil.copyfile(self.root / "out/run.json", out / "run.json")
                shutil.copytree(self.root / "out/snapshots", out / "snapshots")
                files, _ = check.load(path)
                step, = (i for i in files["graph.new.json"]["instrs"] if i["opKey"] == "G_CTTZ")
                step["opKey"] = "G_CTLZ"
                seal(out, path, files)
                with self.assertRaisesRegex(proof.Rejected, "graph.new.json"):
                    strict(out)
