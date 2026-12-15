import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from fold_regions import cases, check_original, constant, obligation
from worker import call


class FoldRegions(unittest.TestCase):
    def test_changed_observer(self):
        body = """  bb.0:
    %4:_(s32) = G_CONSTANT i32 -3
    $vgpr0 = COPY %4(s32)
    SI_RETURN implicit $vgpr0
"""
        self.assertEqual(constant(body), -3)
        for mutation in [body.replace("COPY %4", "COPY %5"), body.replace("s32", "s16"),
                         body.replace("SI_RETURN", "$vgpr1 = COPY %4(s32)\n    SI_RETURN"),
                         body.replace("-3", "4294967293")]:
            with self.assertRaises(ValueError):
                constant(mutation)

    def test_original(self):
        _, _, nodes = next(cases())
        row = dict(constants=[dict(id=0,type="s32",value="0xFFFFFFFD"),
                              dict(id=1,type="s32",value="0x4")],
                   original=[dict(id=2,instr=2,reg="%2",uses=1,args=[0,1],
                                  op="G_ICMP",pred="eq",type="s1"),
                             dict(id=3,instr=3,reg="%3",uses=1,args=[2,0,1],
                                  op="G_SELECT",type="s32")])
        check_original(nodes, row)
        for i, change in [(0,dict(pred="ne")), (0,dict(flags=["nuw"])), (0,dict(uses=True)),
                          (1,dict(args=[2,1,0])), (1,dict(reg="%2")), (1,dict(imm=0))]:
            before = row["original"][i]
            row["original"][i] = before | change
            with self.assertRaises(ValueError):
                check_original(nodes, row)
            row["original"][i] = before
        row["constants"][0]["value"] = "0x3"
        with self.assertRaises(ValueError):
            check_original(nodes, row)

    def test_wrong_constant(self):
        name, _, nodes = next(cases())
        self.assertEqual(name, "compare_eq")
        row = dict(roots=[dict(reg="%3",original=3,optimized=1)],
                   original=[dict(op="G_ICMP",type="s1",best=2),
                             dict(op="G_SELECT",type="s32",best=1,id=3,reg="%3")],
                   optimized=[dict(id=1,type="s32",value="0x4"),dict(id=2,type="s1",value="0x0")])
        with self.assertRaisesRegex(ValueError, "extracted"):
            obligation(nodes, -3, row)
        jobs = [obligation(nodes, 4, row)]
        row["optimized"][1]["value"] = "0x1"
        jobs.append(obligation(nodes, 4, row))
        row["optimized"][0]["value"] = "0xFFFFFFFD"
        jobs.append(obligation(nodes, -3, row))
        rows = call("evalBatch", [dict(dag=d,samples=[[]]) for d in jobs])
        self.assertEqual([r["rows"][0]["refines"] for r in rows], [True,False,False])
        for bad in ("0x2","0x100000001"):
            row["optimized"][1]["value"] = bad
            with self.assertRaisesRegex(ValueError, "out of range"):
                obligation(nodes, -3, row)
