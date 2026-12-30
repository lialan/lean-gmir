"""Pre-ISel verification G. Real mask folds, live mutants and missing wave state."""
import json
import lzma
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import native_report
import region_fixtures as fx
from families import _amdgpu_intrinsics as intrinsics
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


def module(rows, *, layouts=None):
    text = fx.module({k: fx.number(v + RETURN) for k, v in rows.items()})
    for name, count in (layouts or {}).items():
        line = f"name:            {name}\n"
        assert text.count(line) == 1
        text = text.replace(line, line + f"machineFunctionInfo:\n  ldsSize:         {count}\n")
    return text


def controls():
    for name, (ident, _, _, bad) in PARAMETERS.items():
        x = intrinsic_text(ident)
        masked = [f"%x = {x}", f"%r = G_AND %x, #{bad}"]
        if name == "size":
            # Clearing bit 2 makes a difference only in the allocated layout.
            yield "lost_size", [f"%r = {x}"], masked, "PROVED"
            yield "allocated_size", [f"%r = {x}"], masked, "REFUTED"
        else:
            yield "lost_item", [f"%r = {x}"], masked, "REFUTED"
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
                         for n, (i, _, mask, _) in PARAMETERS.items()}, layouts={"size": 4})
        cls.actual = [subprocess.check_output([fx.LLC, *TARGET, "-verify-machineinstrs", "-run-pass=" + step,
                                               "-x", "mir", "-", "-o", "-"], input=source.encode()).decode()
                      for step in ("none", "amdgpu-prelegalizer-combiner")]
        cls.extra = [module({n: pair[side] for n, *pair in controls()}, layouts={"lost_size": 0, "allocated_size": 4})
                     for side in (0, 1)]
        cls.rows, cls.checked = {}, {}
        for label, texts in (("fold", cls.actual), ("controls", cls.extra)):
            for text in texts:
                verify(fx.LLC, TARGET, text.encode())
            rows, answers = run_texts(cls.root / label, texts)
            cls.rows.update(rows)
            cls.checked.update({a["name"]: a for a in answers})

    def evidence(self, name):
        return Path(self.checked[name]["evidence"])

    def test_llvm(self):
        self.assertIn(PIN, (Path(fx.LLC).resolve().parents[1] / "include/llvm/Support/VCSRevision.h").read_text())
        for text in self.actual:
            self.assertIn("ldsSize:         4", text)
            self.assertNotIn("legalized:       true", text)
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
                if name.endswith("item"):
                    entry, = contract["entry"]["inputs"]
                    self.assertEqual((entry["location"], entry["origin"], entry["type"]),
                                     ("$context." + ident, "physicalLiveIn", "i32"))
                    self.assertEqual(contract["admissible"], {"and": [{"defined": 0}]})
                else:
                    self.assertEqual(contract["entry"]["inputs"], [])
                    self.assertEqual(contract["admissible"], {"and": []})
                    count = 4 if name in ("size", "allocated_size") else 0
                    graph = json.loads((folder / "graph.old.json").read_bytes())
                    constants = [i["reads"][0]["imm"] for i in graph["instrs"]
                                 if "semanticOrigin" in i and i["opKey"] == "const"]
                    self.assertEqual(constants, [f"{count:08x}"] * (2 if name == "repeat_size" else 1))
                model, = row["semanticExtensions"]
                self.assertEqual(model["operations"], [opcode])
                self.assertEqual(again["semanticExtensions"], [model])
                if not proved:
                    self.assertEqual(again["function"]["inputs"], record["inputs"])
                    if name.endswith("size"):
                        self.assertEqual(record["inputs"], {})
                if name == "lost_item":
                    value = record["inputs"][entry["location"]] & 1023
                    self.assertNotEqual(value & bad, value)
                if name in ("lost_size", "allocated_size"):
                    self.assertEqual((count & bad) == count, proved)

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
        for old, new, reason in (
                ("ldsSize:         4", "ldsSize:         327681", "missing static LDS layout constraints"),
                ("dynLDSAlign:     1", "dynLDSAlign:     4", "missing static LDS layout constraints"),
                ("amdgcn-amd-amdhsa", "amdgcn-amd-mesa3d", "unresolved link-time LDS size")):
            with self.subTest(new=new), self.assertRaisesRegex(Unsupported, reason):
                project(self.actual[0].replace(old, new), "size", "old")
        with self.assertRaisesRegex(Unsupported, "preload or mask"):
            project(self.actual[0].replace("mask: 1023", "mask: 511"), "item", "old")
        changed = self.actual[1].replace("ldsSize:         4", "ldsSize:         0")
        verify(fx.LLC, TARGET, changed.encode())
        self.assertIn("inconsistent static LDS layout", case_of([self.actual[0], changed], "size").reason)
        preload = module({"f": ["%r = COPY $vgpr31"]})
        for pair in ([text, preload], [preload, text]):
            for side in pair:
                verify(fx.LLC, TARGET, side.encode())
            self.assertIn("ABI workitem preload", case_of(pair, "f").reason)

    @native_report.retired(native_report.DOCUMENTS)
    def test_binding(self):
        original = intrinsics.application

        def wrong_literal(*args):
            rows, layout = original(*args)
            literal, = (r for row in rows for r in row["reads"] if "imm" in r)
            literal["imm"] = "00000000"
            return rows, layout

        for name, (ident, key, _, _) in PARAMETERS.items():
            with patch.object(intrinsics, "application", wrong_literal), self.assertRaisesRegex(
                    Unsupported, "rejected target expansion"):
                project(self.actual[1], name, "new")
            if name == "item":
                with patch.object(intrinsics, "X_INPUT", "$context.invalid"), self.assertRaisesRegex(
                        Unsupported, "rejected target expansion"):
                    project(self.actual[1], name, "new")
            other = PARAMETERS["size" if name == "item" else "item"][1]
            negative = "lost_item" if name == "item" else "allocated_size"
            for case in (name, negative):
                with self.subTest(name=case), tempfile.TemporaryDirectory() as tmp:
                    out = Path(tmp)
                    src = self.evidence(case)
                    path = out / "evidence" / src.name
                    shutil.copytree(src, path)
                    shutil.copyfile(src.parents[1] / "run.json", out / "run.json")
                    shutil.copytree(src.parents[1] / "snapshots", out / "snapshots")
                    files, _ = check.load(path)
                    first, last = (i for i in files["graph.new.json"]["instrs"] if "semanticOrigin" in i)
                    self.assertEqual(first["semanticOrigin"], last["semanticOrigin"])
                    self.assertEqual(first["semanticOrigin"]["opcode"], key)
                    if name == "item":
                        self.assertEqual((first["opKey"], last["opKey"]), ("COPY", "G_AND"))
                        self.assertEqual(first["reads"], [dict(loc="$context." + ident, type="i32")])
                        literal = last["reads"][1]
                        self.assertEqual(literal["imm"], "000003ff")
                    else:
                        self.assertEqual((first["opKey"], last["opKey"]), ("const", "COPY"))
                        literal = first["reads"][0]
                        self.assertEqual(literal["imm"], "00000004")
                    if case == negative:
                        for ins in (first, last):
                            ins["semanticOrigin"]["opcode"] = other
                            ins["semanticOrigin"]["model"]["operations"] = [other]
                    else:
                        literal["imm"] = "00000000"
                    seal(out, path, files)
                    with self.assertRaisesRegex(proof.Rejected, "graph.new.json"):
                        strict(out)

    def test_historical_target_refusal(self):
        from docs.phase26 import report
        from target import subtargets

        fixture = "postlegalizercombiner-and"
        with lzma.open(fx.ROOT / "docs/phase29/workload.json.xz") as source:
            pair = json.load(source)["pairs"][fixture]
        expected = {"remove_and_65535_groupstaticsize", "no_remove_and_65536_groupstaticsize",
                    "no_remove_and_32767_groupstaticsize"}
        notes = json.loads((fx.ROOT / "docs/phase211/changes.json").read_bytes())
        prefix = "history-" + fixture + "/"
        for base in ("phaseStart", "before"):
            self.assertEqual({k for k, v in notes[base].items() if k.startswith(prefix) and v["reason"]},
                             {f"{prefix}{f}/new_refines_old/NO_GMIR_CHANGE/UNSUPPORTED" for f in expected})

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / fixture).mkdir()
            for path, side in (("before", "base"), ("after", "head")):
                (root / fixture / (path + ".mir")).write_text(pair[path])
                pair[side]["subtargets"] = subtargets(pair[path])
            equal, legacy = report.input_facts(root, {fixture: pair})
            self.assertEqual(legacy, {(fixture, f) for f in expected})
            self.assertTrue(legacy <= equal)
            pair["head"]["subtargets"]["remove_and_65535_groupstaticsize"] = {"target-cpu": "gfx1250"}
            self.assertNotIn((fixture, "remove_and_65535_groupstaticsize"), report.input_facts(root, {fixture: pair})[1])

        for name in expected:
            case = case_of([pair["before"], pair["after"]], name)
            case.settle({})
            old, new = pair["functions"][name], case.report()
            self.assertEqual((old["status"], new["status"]), ("NO_GMIR_CHANGE", "UNSUPPORTED"))
            self.assertEqual(new["reason"], "amdgpu-gmir-v1: architecture mismatch")
            self.assertNotIn("investigate", report.classify(old, new, True, legacy_target=True))
            self.assertIn("investigate", report.classify(old, new, True))
            self.assertIn("investigate", report.classify(old, new, False, legacy_target=True))
            for change in (dict(reason="unmodeled-effect", gaps=[dict(name="unmodeled-effect")]),
                           dict(function=dict(status="PROVED")), dict(regions=[dict(status="REGION_REFUTED")])):
                with self.subTest(name=name, change=change):
                    self.assertIn("investigate", report.classify(old, new | change, True, legacy_target=True))
