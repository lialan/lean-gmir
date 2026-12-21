from copy import deepcopy
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from pilot import INC, check_build, check_sources, files, selection
from catalog import XOR, JOINT, obligations
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


class Pilot(unittest.TestCase):
    def test_descriptors(self):
        certs = [dict(status="proved", dag=d) for _,_,_,d in obligations()] + [None]*4
        selected = selection(certs)
        data = files(selected)
        for i, field, value in [(0,"guard",["true"]), (1,"outputs",[[["n",0,0],["in",1,8]]]),
                                (-1,"guard",["true"]), (-1,"outputs",[[["n",1,0],["n",0,0]]])]:
            bad = deepcopy(selected)
            bad["records"][i][3]["dag"][field] = value
            with self.assertRaisesRegex(ValueError, "unsupported"):
                files(bad)
        td = "td/GISynthCombines.td"
        inc = INC+"GISynthGeneratedPredicates.inc"
        joint = INC+"GISynthJointRules.inc"
        self.assertEqual(data[td].count("GICombineRule<"), 2)
        self.assertEqual(data[joint].count("static const RuleDesc"), 1)
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for p, text in data.items():
                (root/p).parent.mkdir(parents=True, exist_ok=True)
                (root/p).write_text(text)
            check_sources(root, data)
            for p, old, new in [(td, "$x1, $x0", "$x0, $x1"), (inc, "8, 8, 8", "24, 24, 24"),
                                (inc, "getKnownBits(X1)", "getKnownBits(X0)"),
                                (joint, "G_XOR", "G_OR"), (joint, "Relax", "Erase"),
                                (joint, "tgt(0, 0)", "src(0, 0)")]:
                (root/p).write_text(data[p].replace(old, new))
                with self.assertRaisesRegex(ValueError, "source mismatch"):
                    check_sources(root, data)
                (root/p).write_text(data[p])

    def test_direct_emission(self):
        from emit import ordinary, joint
        certs = [dict(status="proved", dag=d) for _,_,_,d in obligations()] + [None]*4
        rows = selection(certs)["records"]
        xor = rows[:-1]
        for bad in (xor[:-1], xor + xor[:1], xor[::-1], xor[:1] + xor[:1] + xor[2:]):
            with self.subTest(size=len(bad)), self.assertRaises(ValueError):
                ordinary(bad)
        for i in (0, -1):
            for field, value in ((3, dict(rows[i][3], status="unknown")),
                                 (1, [[float(n) for n in rows[i][1][0]]])):
                bad = deepcopy(rows)
                bad[i][field] = value
                with self.subTest(i=i,field=field), self.assertRaises(ValueError):
                    if i == 0:
                        ordinary(bad[:-1])
                    else:
                        joint(bad[-1])

    def test_domain(self):
        rows = list(obligations())
        certs = [dict(status="proved", dag=d) for _,_,_,d in rows] + [None]*4
        self.assertEqual(len(selection(certs)["records"]), 9)
        for i,(name,_,_,_) in enumerate(rows):
            if name in (XOR, JOINT):
                with self.assertRaisesRegex(ValueError, "missing pilot replay"):
                    selection(certs[:i] + [dict(status="unknown")] + certs[i+1:])

    @real_library_check
    def test_replay_before_generation(self):
        from pilot import build
        with TemporaryDirectory() as tmp:
            manifest = Path(tmp)/"pilot.json"
            discovery = Path(tmp)/"discovery.json"
            discovery.write_bytes(b"{}")
            with patch("pilot.MANIFEST",manifest), patch("pilot.DISCOVERY",discovery), \
                    patch("pilot.files") as generate, patch("discover.run") as replay:
                manifest.write_bytes(b"old")
                replay.side_effect = ValueError("replay rejected")
                with self.assertRaisesRegex(ValueError, "replay rejected"):
                    build()
                replay.assert_called_once_with(resume=True)
                self.assertFalse(manifest.exists())
                replay.side_effect = lambda resume: discovery.write_bytes(b"[]")
                with self.assertRaisesRegex(ValueError, "changed during replay"):
                    build()
                generate.assert_not_called()

    def test_stale_build(self):
        ref = dict(artifacts={"llc":"abc", "combiner":"def"}, selected={"cpu":"gfx1100"})
        with patch("pilot.files"), patch("pilot.selection"), patch("pilot.identity",return_value=ref):
            for group, field in [("artifacts","llc"), ("artifacts","combiner"), ("selected","cpu")]:
                bad = deepcopy(ref)
                bad[group][field] = "stale"
                with patch("pilot.load", return_value=bad), self.assertRaisesRegex(ValueError, "stale"):
                    check_build([])

    @real_library_check
    def test_capture_replay(self):
        import json
        from applications import capture
        with TemporaryDirectory() as tmp, patch("applications.OUT",Path(tmp)):
            binary = Path(tmp)/"llc"
            binary.write_bytes(b"pinned")
            src = Path(tmp)/"test.mir"
            src.write_bytes(b"input")
            result = b"name: test\nbody: |\n  bb.0:\n...\n"
            (Path(tmp)/"capture.mir").write_bytes(result)
            def run(check):
                return capture("capture",src,"none",binary=binary,check=check)
            with patch("applications.subprocess.run"):
                run(False)
            with patch("applications.subprocess.check_output",return_value=result+b"extra"):
                with self.assertRaisesRegex(ValueError,"changed MIR capture"):
                    run(True)
            with patch("applications.subprocess.check_output",return_value=result):
                self.assertEqual(run(True), {"test":["bb.0:"]})
                path = Path(tmp)/"capture.json"
                saved = json.loads(path.read_text())
                for bad in [dict(command=[]), dict(seconds=True), dict(seconds=float("inf"))]:
                    path.write_text(json.dumps(dict(saved, **bad)))
                    with self.assertRaisesRegex(ValueError,"changed capture identity"):
                        run(True)

    @real_library_check
    def test_measurement_requires_replay(self):
        import codegen
        with TemporaryDirectory() as tmp, patch("codegen.RESULTS", Path(tmp)), \
                patch("codegen.measure") as measure, patch("codegen.check_instances") as replay:
            report = Path(tmp)/"measurements.json"
            report.write_bytes(b"old")
            replay.side_effect = ValueError("changed instance evidence")
            with self.assertRaisesRegex(ValueError, "changed instance evidence"):
                codegen.run()
            replay.assert_called_once_with(check=True)
            measure.assert_not_called()
            self.assertFalse(report.exists())

    def test_codegen(self):
        from codegen import check
        off = dict(guards=[], jointApplied=[], code="ff00", codeLenInByte=2, instructions=2)
        on = dict(guards=[XOR], jointApplied=[], code="ff", codeLenInByte=1, instructions=1)
        runs = dict(off=off, historical=on, pilot=on)
        check("xor", runs)
        for bad in (dict(runs, pilot=off), dict(runs, pilot=dict(on,jointApplied=[JOINT])),
                    dict(runs, off=dict(off,codeLenInByte=1)),
                    dict(runs, historical=dict(on,code="aa")), {"off":off}):
            with self.assertRaises(ValueError):
                check("xor", bad)

    def test_selection(self):
        from pilot import check_selection
        certs = [dict(status="proved", dag=d) for _,_,_,d in obligations()] + [None]*4
        selected = selection(certs)
        records = {i:dict(compiler="hash",retained=[]) for i in range(13)}
        for i,(_,_,_,cert) in enumerate(selected["records"]):
            records[i]["retained"].append(cert["dag"])
        check_selection(selected,records,"hash")
        with self.assertRaisesRegex(ValueError, "stale extractor"):
            check_selection(selected,records,"stale")
        records[8] = records[0]
        with self.assertRaisesRegex(ValueError, "selection mismatch"):
            check_selection(selected,records,"hash")

    def test_function_frame(self):
        from instances import check_frame
        module = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n...\n'
        header = "---\nname: first\nisSSA: true\nlegalized: false\ntracksRegLiveness: true\nselected: false\n"
        body = "body: |\n  bb.0:\n...\n"
        other = header.replace("first","next") + body
        check_frame(module + header + body + other, "first", "amdgcn")
        for bad in ("---\nname: first\n...\n", header + "isSSA: false\n" + body,
                    (header + body)*2, header + body.replace("body: |","absent: |")):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                check_frame(module + bad + other, "first", "amdgcn")

    def test_extraction_indices(self):
        from instances import check_xor, check_joint
        x = dict(reg="%1",w=8,type="s8",**{"def":"G_TRUNC"})
        z = dict(x,reg="%9",zero="0xFF",one="0x0",**{"def":"G_AND"})
        expr = dict(op="G_XOR",bb=0,flags=[],uses=1,reg="%10",type="s8",w=8,
                    args=[{"in":0},{"in":1}])
        xor = dict(fn="xor_8_fwd",bb=0,root="%10",interior=1,expr=expr,inputs=[x,z])
        check_xor(xor,8,False)
        for bad in (dict(xor,bb=False), dict(xor,expr=dict(expr,uses=True)),
                    dict(xor,expr=dict(expr,args=[{"in":False},{"in":1}])),
                    dict(xor,inputs=[dict(x,**{"def":"G_FREEZE"}),z])):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                check_xor(bad,8,False)

        def reg(n, uses):
            return dict(reg=f"%{n}",w=64,type="i64",uses=uses,defined=True)
        x = dict(reg(2,2),pos=2,**{"def":"G_MERGE_VALUES"})
        c = dict(reg(3,1),pos=3,const="0xF",**{"def":"G_CONSTANT"})
        m = dict(op="G_AND",pos=4,flags=[],defs=[reg(4,2)],args=expr["args"])
        s = dict(op="G_SUB",pos=5,flags=[],defs=[reg(5,1)],args=[{"in":0},{"node":0,"res":0}])
        joint = dict(kind="region",fn="and_sub",bb=0,chunk=0,args_noundef=True,
                     inputs=[x,c],instrs=[m,s])
        check_joint(joint,"and_sub")
        for bad in (dict(joint,fn="flag"), dict(joint,chunk=False),
                    dict(joint,instrs=[m,dict(s,pos=4)]),
                    dict(joint,instrs=[m,dict(s,args=[{"in":0},{"node":0,"res":False}])])):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                check_joint(bad,"and_sub")

    def test_frozen_reads(self):
        from applications import frozen_reads
        body = ["%a:_(i32) = G_FREEZE %input", "%b:_(i32) = G_FREEZE %input",
                "%r:_(i32) = G_XOR %z, %a", "$vgpr0 = COPY %r(i32)",
                "$vgpr1 = COPY %b(i32)", "$vgpr2 = COPY %a(i32)"]
        self.assertEqual(frozen_reads(body), [0, 1, 0])
        for bad in [body[:-1], body[1:], body + body[-1:],
                    body[:-1] + ["$vgpr2 = COPY %input(i32)"]]:
            with self.assertRaises(ValueError):
                frozen_reads(bad)

    def test_joint_returns(self):
        from applications import CASES, joint
        text = (CASES/"joint.before.mir").read_text()
        for fn in ("commuted", "flag", "swapped_users"):
            body = text.split(f"name: {fn}\n")[1].split("body: |")[1].split("...")[0]
            src = [s.strip() for s in body.splitlines() if s.strip()]
            dst = [s.replace("%5:_(i64)", "%10:_(i64)").replace("nsw ", "")
                   .replace("G_SUB", "G_XOR").replace("%5(i64)", "%10(i64)") for s in src]
            joint({fn:src}, {fn:dst}, fn)
            # A defect in both captures must not establish the required frame.
            for old, new in [("COPY %7", "COPY %6"), ("implicit $vgpr3", "implicit $vgpr2"),
                             ("COPY $vgpr1", "COPY $vgpr0"), ("VALUES %4(", "VALUES %2(")]:
                with self.subTest(fn=fn, old=old), self.assertRaises(ValueError):
                    joint({fn:[s.replace(old,new) for s in src]},
                          {fn:[s.replace(old,new) for s in dst]}, fn)
