"""Pre-ISel verification G. Real mask folds, live mutants and missing wave state."""
from dataclasses import replace
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import region_fixtures as fx
import families
from mir import Unsupported
import proof
import region_program
from region_core import check
from region_core.canon import digest
from region_replay import project, strict
from test_choice_production import run_texts
from test_extension_reuse import seal
from test_region_repairs import case_of
from test_smin3 import PIN, TARGET
from docs.gfx1250.capture import bodies, verify

# Intrinsic ID, internal registry key, redundant mask, mask losing a live bit.
PARAMETERS = {
    "item": ("llvm.amdgcn.workitem.id.x", "G_AMDGPU_INTRINSIC_WORKITEM_ID_X", 1023, 1022),
    "size": ("llvm.amdgcn.groupstaticsize", "G_AMDGPU_INTRINSIC_GROUPSTATICSIZE", 524287, 524283),
}
RETURN = ["$vgpr0 = COPY %r(i32)", "S_ENDPGM 0, implicit $vgpr0"]


def intrinsic_text(ident):
    return f"G_INTRINSIC intrinsic(@{ident})"


def module(rows, **kwargs):
    return fx.module({k: fx.number(v + RETURN) for k, v in rows.items()}, **kwargs)


def controls():
    for name, (ident, _, _, bad) in PARAMETERS.items():
        x = intrinsic_text(ident)
        yield "lost_" + name, [f"%r = {x}"], [f"%x = {x}", f"%r = G_AND %x, #{bad}"], "REFUTED"
        yield "repeat_" + name, [f"%x = {x}", f"%y = {x}", "%r = G_XOR %x, %y"], ["%r = G_CONSTANT i32 0"], "PROVED"
        # The intrinsic itself has no register operands. Its user must keep one choice per register.
        pick = [f"%x = {x}", "%u:vgpr_32(i32) = IMPLICIT_DEF", "%z = G_XOR %u, %u", "%r = G_XOR %x, %z"]
        yield "pick_" + name, [f"%r = {x}"], pick, "PROVED"
        yield "wrong_pick_" + name, [f"%x = {x}", "%r = G_XOR %x, #1"], pick, "REFUTED"
    incoming = ["%x = COPY $vgpr2"]
    first = "%r = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.readfirstlane), %x(i32)"
    lane = "%r = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.readlane), %x(i32), "
    yield "first", incoming + [first], incoming + ["%r = G_OR %x, #0"], "UNSUPPORTED"
    yield "lane", incoming + [lane + "#1"], incoming + [lane + "#0"], "UNSUPPORTED"
    yield "other", ["%r = " + intrinsic_text("llvm.amdgcn.workitem.id.y")], ["%r = G_CONSTANT i32 0"], "UNSUPPORTED"


@fx.real_library_check
class Production(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        source = module({n: [f"%x = {intrinsic_text(i)}", f"%r = G_AND %x, #{mask}"]
                         for n, (i, _, mask, _) in PARAMETERS.items()}, legalized=True)
        cls.actual = [subprocess.check_output([fx.LLC, *TARGET, "-verify-machineinstrs", "-run-pass=" + step,
                                               "-x", "mir", "-", "-o", "-"], input=source.encode()).decode()
                      for step in ("none", "amdgpu-postlegalizer-combiner")]
        cls.extra = [module({n: pair[side] for n, *pair in controls()}) for side in (0, 1)]
        cls.rows, cls.checked = {}, {}
        for label, texts in (("fold", cls.actual), ("controls", cls.extra)):
            for text in texts:
                verify(fx.LLC, TARGET, text.encode())
            rows, answers = run_texts(cls.root / label, texts)
            cls.rows.update(rows)
            cls.checked.update({Path(a["evidence"]).name.split("-", 1)[1]: a for a in answers})

    def evidence(self, name):
        return Path(self.checked[name]["evidence"])

    def test_llvm(self):
        self.assertIn(PIN, (Path(fx.LLC).resolve().parents[1] / "include/llvm/Support/VCSRevision.h").read_text())
        before, after = [bodies(text.encode()) for text in self.actual]
        for name, (ident, _, mask, _) in PARAMETERS.items():
            for side in (before, after):
                self.assertIn("%0:_(i32) = " + intrinsic_text(ident), side[name])
            self.assertIn(f"G_CONSTANT i32 {mask}\n", before[name])
            self.assertIn("%2:_(i32) = G_AND %0, %1", before[name])
            self.assertIn("$vgpr0 = COPY %2(i32)", before[name])
            self.assertNotIn("G_AND", after[name])
            self.assertIn("$vgpr0 = COPY %0(i32)", after[name])

    def test_strict_claims(self):
        wants = {**dict.fromkeys(PARAMETERS, "PROVED"), **{n: w for n, _, _, w in controls()}}
        self.assertEqual(self.rows.keys(), wants.keys())
        self.assertEqual(self.checked.keys(), wants.keys())
        for name, want in wants.items():
            with self.subTest(name=name):
                row, again = self.rows[name], self.checked[name]
                self.assertEqual(row["status"], want, row)
                self.assertEqual(again["claim"]["status"], want)
                if want == "UNSUPPORTED":
                    self.assertNotIn(row["basis"], ("function-theorem", "function-refutation"))
                    continue
                proved = want == "PROVED"
                folder = self.evidence(name)
                contract = json.loads((folder / "contract.json").read_bytes())
                manifest = json.loads((folder / "manifest.json").read_bytes())
                record = json.loads((folder / ("function.json" if proved else "refutation.json")).read_bytes())
                self.assertEqual((contract["schema"], contract["executionScope"]), ("ComparisonContract/v3", "single-wave"))
                self.assertEqual(manifest["contractHash"], digest(contract))
                self.assertEqual(manifest["functionHash" if proved else "refutationHash"], digest(record))
                self.assertIsNone(manifest["refutationHash" if proved else "functionHash"])
                self.assertEqual(manifest["trust"]["binding"], "lean-checked")
                self.assertEqual(record["contractHash"], digest(contract))
                self.assertIn("GMIR.EntryContract.Holds", record["theorem"])
                if "pick" not in name:
                    self.assertEqual(record["theorem"], region_program.RESTRICTED if proved else region_program.REFUTATION)
                self.assertEqual((row["scope"], again["status"]), ("Function", "ACCEPTED"))
                self.assertIn("composition" if proved else "refutation", again["rechecked"])
                for view in (row, again):
                    self.assertEqual(view["direction"], "new_refines_old")
                    self.assertEqual(view["contractHash"], digest(contract))
                    self.assertEqual((view["function"]["status"], view["function"]["theorem"]), (want, record["theorem"]))
                ident, opcode, _, bad = PARAMETERS[name.split("_")[-1]]
                entry, = contract["entry"]["inputs"]
                self.assertEqual((entry["location"], entry["origin"], entry["type"]),
                                 ("$context." + ident, "physicalLiveIn", "i32"))
                self.assertEqual(contract["admissible"], {"and": [{"defined": 0}]})
                model, = row["semanticExtensions"]
                self.assertEqual(model["operations"], [opcode])
                self.assertEqual(again["semanticExtensions"], [model])
                if name.startswith("lost_"):
                    self.assertEqual(again["function"]["inputs"], record["inputs"])
                    word = record["inputs"][entry["location"]]
                    value = word & 1023 if name == "lost_item" else min(word, 327680)
                    self.assertNotEqual(value & bad, value)

    def test_wave_boundary(self):
        for name, detail in (("first", "first active source lane"), ("lane", "uniform selector and active source lane")):
            row = self.rows[name]
            self.assertEqual(row["status"], "UNSUPPORTED")
            self.assertIn("missing single-wave EXEC, consumer lane and per-lane values", row["reason"])
            self.assertIn(detail, row["reason"])
            _, _, graph = project(self.extra[0], name, "old")
            self.assertFalse(graph.extensions)
            ins, = (i for i in graph.instrs if i["opKey"].startswith("G_AMDGPU_INTRINSIC_"))
            self.assertIn("unmodeled-target-opcode", ins["effects"]["unknowns"])

    def test_import(self):
        _, _, unknown = project(self.extra[0], "other", "old")
        self.assertFalse(unknown.extensions)
        self.assertIn("unmodeled-opcode", unknown.instrs[0]["effects"]["unknowns"])
        ident, key, _, _ = PARAMETERS["item"]
        text = module({"f": ["%r = " + intrinsic_text(ident)]})
        for old, new, reason in (
                (intrinsic_text(ident), key, "expected G_INTRINSIC"),
                (intrinsic_text(ident), intrinsic_text(ident) + ", implicit $vgpr0", "effect"),
                (intrinsic_text(ident), "nsw " + intrinsic_text(ident), "flag"),
                ("i32", "i64", "operand shape"),
                ("gfx1250", "gfx900", "capability unavailable"),
                ("+wavefrontsize32", "+wavefrontsize64", "capability unavailable"),
                ('"target-cpu"', '"amdgpu-no-workitem-id-x" "target-cpu"', "launch range")):
            with self.subTest(new=new), self.assertRaisesRegex(Unsupported, reason):
                project(text.replace(old, new), "f", "old")
        for other in ("G_INTRINSIC_CONVERGENT", "G_INTRINSIC_W_SIDE_EFFECTS"):
            _, _, graph = project(text.replace("G_INTRINSIC", other), "f", "old")
            self.assertFalse(graph.extensions)
            self.assertTrue(graph.instrs[0]["effects"]["unknowns"])
        size = self.actual[0].replace("ldsSize:         0", "ldsSize:         4")
        with self.assertRaisesRegex(Unsupported, "missing static LDS layout constraints"):
            project(size, "size", "old")
        preload = module({"f": ["%r = COPY $vgpr31"]})
        for pair in ([text, preload], [preload, text]):
            for side in pair:
                verify(fx.LLC, TARGET, side.encode())
            self.assertIn("ABI workitem preload", case_of(pair, "f").reason)

    def test_binding(self):
        for name, (_, key, _, _) in PARAMETERS.items():
            op = families.target_operation(key)
            loc, step, limit = op.context
            other = families.target_operation(PARAMETERS["size" if name == "item" else "item"][1])
            for context in ((loc, step, limit - 1), (other.context[0], step, limit)):
                with patch.dict(families.TABLES["operations"], {key: replace(op, context=context)}):
                    with self.assertRaisesRegex(Unsupported, "rejected target expansion"):
                        project(self.actual[1], name, "new")
            for prefix in ("", "lost_"):
                with self.subTest(name=prefix + name), tempfile.TemporaryDirectory() as tmp:
                    out = Path(tmp)
                    src = self.evidence(prefix + name)
                    path = out / "evidence" / src.name
                    shutil.copytree(src, path)
                    shutil.copyfile(src.parents[1] / "run.json", out / "run.json")
                    shutil.copytree(src.parents[1] / "snapshots", out / "snapshots")
                    files, _ = check.load(path)
                    copy, decode = (i for i in files["graph.new.json"]["instrs"] if "semanticOrigin" in i)
                    self.assertEqual(copy["semanticOrigin"], decode["semanticOrigin"])
                    self.assertEqual(copy["semanticOrigin"]["opcode"], key)
                    self.assertEqual(copy["reads"], [dict(loc=loc, type="i32")])
                    self.assertEqual(decode["opKey"], step)
                    self.assertEqual(decode["reads"][1]["imm"], f"{limit:08x}")
                    if prefix:
                        for ins in (copy, decode):
                            ins["semanticOrigin"]["opcode"] = other.name
                    else:
                        decode["reads"][1]["imm"] = f"{limit - 1:08x}"
                    seal(out, path, files)
                    with self.assertRaisesRegex(proof.Rejected, "graph.new.json"):
                        strict(out)
