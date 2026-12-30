"""gfx1250 opcode batch Ubyte. Check the four byte selectors against the frozen pass output."""
from dataclasses import replace
import json
import lzma
from pathlib import Path
import shutil
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import native_report
import region_fixtures as fx
import families
import mir
import proof
import region_program
from region_core import check
from region_replay import project, strict
from test_amdgpu_integer import CASES
from test_choice_production import run_texts
from test_extension_reuse import seal
from test_region_repairs import case_of
from test_smin3 import TARGET
from docs.gfx1250.capture import verify

BYTE = "G_AMDGPU_CVT_F32_UBYTE"
RETURN = ["$vgpr0 = COPY %r(i32)", "S_ENDPGM 0, implicit $vgpr0"]


@fx.real_library_check
class ByteBoundary(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = {row["id"]: row for row in CASES if row["id"].startswith("D")}
        needed = {row[side] + ".mir" for row in cls.rows.values() for side in ("before", "after")}
        with tarfile.open(fx.ROOT / "docs/gfx1250/snapshots.tar.xz") as files:
            cls.texts = {m.name: files.extractfile(m).read().decode() for m in files if m.name in needed}

    def graph(self, key):
        row = self.rows[key]
        return project(self.texts[row["after"] + ".mir"], row["function"], "new")[2]

    def test_selectors(self):
        for k in range(4):
            with self.subTest(selector=k):
                graph = self.graph(f"D{k}-P")
                name = BYTE + str(k)
                shift, mask, convert = [i for i in graph.instrs if "semanticOrigin" in i]
                self.assertEqual([i["opKey"] for i in (shift, mask, convert)], ["G_LSHR", "G_AND", "G_UITOFP"])
                for ins in (shift, mask, convert):
                    self.assertEqual(ins["semanticOrigin"]["opcode"], name)
                    self.assertEqual(ins["defs"], ["i32"])
                self.assertEqual(shift["reads"][1]["imm"], f"{8 * k:08x}")
                self.assertEqual(mask["reads"][1]["imm"], "000000ff")
                self.assertEqual(mask["reads"][0]["def"], shift["id"] + "#0")
                self.assertEqual(convert["reads"][0]["def"], mask["id"] + "#0")

    def test_wrong_recipe(self):
        name = BYTE + "1"
        op = families.target_operation(name)
        for index, step in enumerate((("G_LSHR", (0, "16")), ("G_AND", (1, "127")))):
            steps = list(op.steps)
            steps[index] = step
            with self.subTest(step=step), patch.dict(families.TABLES["operations"], {name: replace(op, steps=tuple(steps))}):
                with self.assertRaisesRegex(mir.Unsupported, "rejected target expansion"):
                    self.graph("D1-P")

    def test_frozen_and_independent_reads(self):
        text = fx.module({"uses": fx.number([
            "%u:vgpr_32(i32) = IMPLICIT_DEF", "%v:vgpr_32(i32) = IMPLICIT_DEF",
            f"%dead = {BYTE}3 %u", f"%a = {BYTE}0 %u", f"%b = {BYTE}1 %v",
            "%f = G_FREEZE %u", f"%h = {BYTE}2 %f", f"%l = {BYTE}3 %f",
            "%x = G_ADD %a, %b", "%y = G_ADD %h, %l", "%r = G_ADD %x, %y", *RETURN])})
        verify(fx.LLC, TARGET, text.encode())
        _, _, graph = project(text, "uses", "new")
        (insts, _), = region_program.programs(dict(old=graph.doc, new=graph.doc))["new"].blocks
        dead, a, b, u = (i[2] for i in insts if i[0] == "pick")
        self.assertEqual(len({dead, a, b, u}), 4)
        freeze, = (i for i in insts if i[0] == "freeze")
        self.assertEqual(freeze[3], u)
        reads = [i[2][3][0][1] for i in insts if not region_program.is_site(i)
                 and i[2][0] == "op" and i[2][1] == "G_LSHR"]
        self.assertEqual(reads, [dead, a, b, freeze[2], freeze[2]])

    def test_following_truncation_has_its_own_format(self):
        for ty in ("s16", "f16", "bf16"):
            with self.subTest(ty=ty):
                text = fx.module({"cast": fx.number([
                    "%x = COPY $vgpr0", f"%f = {BYTE}0 %x", f"%t:_({ty}) = G_FPTRUNC %f(s32)",
                    f"%r = G_ZEXT %t({ty})", "$vgpr0 = COPY %r(s32)", "S_ENDPGM 0, implicit $vgpr0"], ty="s32")})
                verify(fx.LLC, TARGET, text.encode())
                _, _, graph = project(text, "cast", "new")
                cast, = (i for i in graph.instrs if i["opKey"].startswith("G_FPTRUNC"))
                if ty == "s16":
                    self.assertTrue(any(u.startswith("fp-format-unknown") for u in cast["effects"]["unknowns"]))
                    with self.assertRaises(region_program.Unsupported):
                        region_program.Program(graph.doc)
                else:
                    self.assertEqual(cast["opKey"], "G_FPTRUNC:f32:" + ty)

    def test_operand_limits(self):
        with self.assertRaisesRegex(mir.Unsupported, "unmodeled operand or effect"):
            self.graph("D0-B")
        with self.assertRaisesRegex(mir.Unsupported, "unmodeled flag"):
            self.graph("D3-B")
        for key in ("D1-B", "D2-B"):
            with self.subTest(case=key), self.assertRaisesRegex(mir.Unsupported, "unsupported operand shape"):
                self.graph(key)
        for src, dst in (("f32", "f32"), ("i32", "f16"), ("i32", "bf16"), ("i32", "f64")):
            text = fx.module({"typed": fx.number([f"%x:_({src}) = COPY $vgpr0", f"%f:_({dst}) = {BYTE}0 %x"])})
            with self.subTest(src=src, dst=dst), self.assertRaisesRegex(mir.Unsupported, "unsupported operand shape"):
                project(text, "typed", "new")

    def test_extended_destination(self):
        text = fx.module({"typed": fx.number([
            "%x = COPY $vgpr0", *(f"%f{k}:_(f32) = {BYTE}{k} %x" for k in range(4)),
            *(f"$vgpr{k} = COPY %f{k}(f32)" for k in range(4)),
            "S_ENDPGM 0, implicit $vgpr0, implicit $vgpr1, implicit $vgpr2, implicit $vgpr3"])})
        verify(fx.LLC, TARGET, text.encode())
        _, _, graph = project(text, "typed", "new")
        conversions = [i for i in graph.instrs if i["opKey"] == "G_UITOFP"]
        self.assertEqual([(i["semanticOrigin"]["opcode"], i["defs"]) for i in conversions],
                         [(BYTE + str(k), ["i32"]) for k in range(4)])

    def test_undeclared_selector(self):
        old, unknown = "G_AMDGPU_CVT_F32_UBYTE0", "G_AMDGPU_CVT_F32_UBYTE4"
        self.assertIsNone(families.target_operation(unknown))
        row = self.rows["D0-P"]
        text = self.texts[row["after"] + ".mir"].replace(old, unknown)
        _, _, graph = project(text, row["function"], "new")
        ins, = (i for i in graph.instrs if i["opKey"] == unknown)
        self.assertEqual(ins["effects"]["unknowns"], ["unmodeled-target-opcode"])
        self.assertFalse(graph.extensions)

    def test_historical_target_refusal(self):
        from docs.phase26 import report
        from target import subtargets

        fixture = "combine-amdgpu-cvt-f32-ubyte"
        with lzma.open(fx.ROOT / "docs/phase29/workload.json.xz") as source:
            pair = json.load(source)["pairs"][fixture]
        expected = {f for f, row in pair["functions"].items() if row["status"] == "NO_GMIR_CHANGE"}
        self.assertEqual(len(expected), 15)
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
            name = "cvt_f32_ubyte0_shl_8"
            pair["head"]["subtargets"][name] = {"target-cpu": "gfx1250"}
            self.assertNotIn((fixture, name), report.input_facts(root, {fixture: pair})[1])

        case = case_of([pair["before"], pair["after"]], name)
        case.settle({})
        old, new = pair["functions"][name], case.report()
        self.assertEqual(new["status"], "UNSUPPORTED")
        self.assertNotIn("investigate", report.classify(old, new, True, legacy_target=True))
        self.assertIn("investigate", report.classify(old, new, True))
        self.assertIn("investigate", report.classify(old, new, False, legacy_target=True))
        for change in (dict(reason="unmodeled-effect", gaps=[dict(name="unmodeled-effect")]),
                       dict(function=dict(status="PROVED")), dict(regions=[dict(status="REGION_REFUTED")])):
            with self.subTest(change=change):
                self.assertIn("investigate", report.classify(old, new | change, True, legacy_target=True))


def pairs():
    live = ["%x = COPY $vgpr0"]
    byte = [*live, f"%r = {BYTE}0 %x"]
    yield ("sign", [*live, "%b:_(i8) = G_TRUNC %x(i32)", "%s = G_SEXT %b(i8)", "%r = G_SITOFP %s(i32)"],
           byte, "REFUTED")
    yield "mask", [*live, "%b = G_AND %x, #127", "%r = G_UITOFP %b(i32)"], byte, "REFUTED"
    yield ("direction", [*live, "%s = G_SHL %x, #8", f"%r = {BYTE}0 %s"],
           [*live, f"%r = {BYTE}1 %x"], "REFUTED")
    use = ["G_BR %bb.1", "bb.1:", "%r = G_ADD %s, #1"]
    yield ("blocks", [*live, "%a = G_LSHR %x, #24", "%s = G_UITOFP %a(i32)", *use],
           [*live, f"%s = {BYTE}3 %x", *use], "PROVED")
    yield "poison", byte, [*live, "%p = G_LSHR %x, #32", f"%r = {BYTE}0 %p"], "REFUTED"
    # Every defined conversion would agree with the source after this mask.
    yield ("masked_poison", [*live, "%r = G_AND %x, #0"],
           [*live, "%p = G_LSHR %x, #32", f"%b = {BYTE}0 %p", "%r = G_AND %b, #0"], "REFUTED")

    narrow = [*live, "%n:_(i16) = G_TRUNC %x(i32)"]
    zext, anyext = ([*narrow, f"%z = {op} %n(i16)"] for op in ("G_ZEXT", "G_ANYEXT"))
    yield ("low", [*zext, "%b = G_AND %z, #255", "%r = G_UITOFP %b(i32)"],
           [*anyext, f"%r = {BYTE}0 %z"], "PROVED")
    yield "high", [*zext, f"%r = {BYTE}2 %z"], [*anyext, f"%r = {BYTE}2 %z"], "REFUTED"
    both = [f"%b = {BYTE}0 %z", "%r = G_XOR %b, %z"]
    yield "other_use", [*zext, *both], [*anyext, *both], "REFUTED"

    # Two original reads have independent choices. Each expansion reads the chosen word once.
    undef = "%u:vgpr_32(i32) = IMPLICIT_DEF"
    combine = "%r = G_XOR %s, %t"
    reads = [undef, f"%s = {BYTE}0 %u", f"%t = {BYTE}0 %u", combine]
    yield ("picks", [undef, "%a = G_AND %u, #255", "%s = G_UITOFP %a(i32)",
                     "%b = G_AND %u, #255", "%t = G_UITOFP %b(i32)", combine], reads, "PROVED")
    yield "shared", ["%r = G_CONSTANT i32 0"], reads, "REFUTED"


@fx.real_library_check
class Production(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name) / "pairs"
        texts = [fx.module({name: fx.number(body[side] + RETURN) for name, *body, _ in pairs()})
                 for side in (0, 1)]
        for text in texts:
            verify(fx.LLC, TARGET, text.encode())
        cls.rows, checked = run_texts(cls.root, texts)
        cls.again = {r["name"]: r for r in checked}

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
                model, = row["semanticExtensions"]
                self.assertTrue(all(op.startswith(BYTE) for op in model["operations"]))
        for name in ("sign", "mask"):
            self.assertTrue(self.rows[name]["function"]["inputs"]["$vgpr0"] & 128)
        self.assertTrue(self.rows["direction"]["function"]["inputs"]["$vgpr0"] & 0xff00)
        composition = json.loads((self.evidence("blocks") / "composition.json").read_bytes())
        self.assertEqual(len(composition["blocks"]), 2)

    @native_report.retired(native_report.DOCUMENTS)
    def test_two_original_uses(self):
        for name in ("picks", "shared"):
            path = self.evidence(name)
            graphs = {s: json.loads((path / f"graph.{s}.json").read_bytes()) for s in ("old", "new")}
            (insts, _), = region_program.programs(graphs)["new"].blocks
            picks = [i[2] for i in insts if i[0] == "pick"]
            self.assertEqual(len(set(picks)), 2)
            reads = [i[2][3][0][1] for i in insts if not region_program.is_site(i)
                     and i[2][0] == "op" and i[2][1] == "G_LSHR"]
            self.assertEqual(reads, picks)

    def test_typed_conversion_and_scan(self):
        # Keep both physical observations across a block edge. Only the selector changes in the refutation.
        def body(k, after):
            convert = [f"%r:_(f32) = {BYTE}{k} %x"] if after else ["%s = G_LSHR %x, #24", "%r:_(f32) = G_UITOFP %s(i32)"]
            count = ["%n = G_AMDGPU_FFBH_U32 %y", "%c = G_UMIN %n, #32"] if after else ["%c = G_CTLZ %y"]
            return fx.number(["%x = COPY $vgpr0", "%y = COPY $vgpr1", *convert, "G_BR %bb.1", "bb.1:", *count,
                              "$vgpr0 = COPY %r(f32)", "$vgpr1 = COPY %c(i32)", "S_ENDPGM 0, implicit $vgpr0, implicit $vgpr1"])

        cases = {"high_byte": (3, "PROVED", region_program.RESTRICTED),
                 "wrong_byte": (2, "REFUTED", region_program.REFUTATION)}
        texts = [fx.module({name: body(k, after) for name, (k, _, _) in cases.items()}) for after in (False, True)]
        for text in texts:
            verify(fx.LLC, TARGET, text.encode())
        rows, checked = run_texts(self.root.parent / "typed", texts)
        replay = {r["name"]: r for r in checked}
        for name, (k, expected, theorem) in cases.items():
            row, again = rows[name], replay[name]
            self.assertEqual((row["status"], row["scope"], row["direction"]), (expected, "Function", "new_refines_old"))
            self.assertEqual((again["status"], again["claim"]["status"]), ("ACCEPTED", expected))
            for result in (row, again):
                self.assertEqual((result["function"]["status"], result["function"]["theorem"]), (expected, theorem))
                self.assertEqual(result["semanticExtensions"], [
                    families.dependency("amdgpu-gmir-v1", {BYTE + str(k), "G_AMDGPU_FFBH_U32"})])
            for side in ("old", "new"):
                self.assertEqual([obs[side]["loc"] for obs in row["observations"]], ["$vgpr0", "$vgpr1"])
        x = rows["wrong_byte"]["function"]["inputs"]["$vgpr0"]
        self.assertNotEqual(x >> 24, (x >> 16) & 255)

    @native_report.retired(native_report.DOCUMENTS)
    def test_replay_rebuilds_selector(self):
        for name in ("blocks", "mask"):
            with self.subTest(name=name), tempfile.TemporaryDirectory() as tmp:
                out = Path(tmp)
                source = self.evidence(name)
                path = out / "evidence" / source.name
                shutil.copytree(source, path)
                shutil.copyfile(self.root / "out/run.json", out / "run.json")
                shutil.copytree(self.root / "out/snapshots", out / "snapshots")
                files, _ = check.load(path)
                shift, = (i for i in files["graph.new.json"]["instrs"] if i["opKey"] == "G_LSHR")
                shift["reads"][1]["imm"] = "00000008"
                seal(out, path, files)
                with self.assertRaisesRegex(proof.Rejected, "graph.new.json"):
                    strict(out)
