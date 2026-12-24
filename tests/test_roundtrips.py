from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from roundtrips import request
from test_worker import evaluations
from worker import issue, replay


def window(fp):
    x = dict(type="i32", w=32, reg="%2", zero="0xffff0000", one="0", **{"def":"G_AND"})
    if fp:
        x = dict(type="f32", w=32, reg="%3", **{"def":"G_SITOFP"},
                 fp_facts=dict(classes=320,integral=True,lower="0x0",upper="0x477FFF00"))
    inner = dict(type="i32" if fp else "f32",w=32,reg="%4" if fp else "%3",flags=[],
                 bb=0,op="G_FPTOSI" if fp else "G_SITOFP",uses=1,args=[{"in":0}])
    outer = dict(type=x["type"],w=32,reg="%5" if fp else "%4",flags=[],bb=0,
                 op="G_SITOFP" if fp else "G_FPTOSI",args=[inner])
    return dict(fn=f"train_1_{int(fp)}",root=outer["reg"],inputs=[x],expr=outer,bb=0)


class RoundTrips(unittest.TestCase):
    def test_guard(self):
        for fp in (False,True):
            jobs = request(window(fp))
            good, bad = replay(jobs,issue(jobs))
            self.assertEqual((good["status"],bad["status"]),("proved","refuted"))
            self.assertEqual(bad["witness"],jobs[1]["witness"])
            self.assertEqual(bad["witness"][0][0], "80000000" if fp else "01000001")
            defined = ["477fff00","00000000","00000000"] if fp else ["0000ffff","ffff0000","00000000"]
            rows = evaluations(jobs[0]["dag"], [[defined], bad["witness"]])
            self.assertEqual([r["guard"] for r in rows],[True,False])

    def test_changed_window(self):
        for fp in (False,True):
            for key,value in (("type","s32"),("flags",["nnan"]),("bb",1),
                              ("uses",2),("op","G_UITOFP"),("args",[{"in":1}])):
                row = window(fp)
                row["expr"]["args"][0][key] = value
                with self.assertRaisesRegex(ValueError,"window"):
                    request(row)
        row = window(False)
        row["inputs"][0]["zero"] = "0"
        with self.assertRaisesRegex(ValueError,"precision"):
            request(row)
        for key,value in (("classes",352),("integral",False),("lower","0x80000000")):
            row = window(True)
            row["inputs"][0]["fp_facts"][key] = value
            with self.assertRaisesRegex(ValueError,"integral"):
                request(row)
