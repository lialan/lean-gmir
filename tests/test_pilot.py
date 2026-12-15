from copy import deepcopy
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from pilot import INC, check_build, check_sources, files, selection
from catalog import XOR, JOINT, obligations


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

    def test_domain(self):
        rows = list(obligations())
        certs = [dict(status="proved", dag=d) for _,_,_,d in rows] + [None]*4
        self.assertEqual(len(selection(certs)["records"]), 9)
        for i,(name,_,_,_) in enumerate(rows):
            if name in (XOR, JOINT):
                with self.assertRaisesRegex(ValueError, "missing pilot replay"):
                    selection(certs[:i] + [dict(status="unknown")] + certs[i+1:])

    def test_stale_build(self):
        ref = dict(artifacts={"llc":"abc", "combiner":"def"}, selected={"cpu":"gfx1100"})
        with patch("pilot.files"), patch("pilot.selection"), patch("pilot.identity",return_value=ref):
            for group, field in [("artifacts","llc"), ("artifacts","combiner"), ("selected","cpu")]:
                bad = deepcopy(ref)
                bad[group][field] = "stale"
                with patch("pilot.load", return_value=bad), self.assertRaisesRegex(ValueError, "stale"):
                    check_build([])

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

    def test_codegen(self):
        from codegen import check
        off = dict(fired=[], code="ff00", codeLenInByte=2, instructions=2)
        on = dict(fired=[XOR], code="ff", codeLenInByte=1, instructions=1)
        runs = dict(off=off, historical=on, pilot=on)
        check("xor", runs)
        for bad in (dict(runs, pilot=off), dict(runs, off=dict(off,codeLenInByte=1)),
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
