from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from test_worker import check_jobs
from worker import call


def job(op, result, widths, values):
    return dict(target="amdgcn-amd-amdhsa", cpu="gfx1100", mode="ieee-preserve",
                op="llvm.amdgcn." + op, width=result, inputs=widths, values=values)


class Intrinsics(unittest.TestCase):
    def test_eval(self):
        jobs = [job("mul.i24",64,[32,32],["99ffffff","00000002"]),
                job("mul.u24",32,[32,32],["99ffffff","00000002"]),
                job("sbfe",32,[32]*3,["80000000","0000003f","00000008"]),
                job("ubfe",32,[32]*3,["ffffffff","00000000","00000020"]),
                job("class",1,[16,32],["7d00","00000001"]),
                job("frexp.exp",16,[16],["0001"]),
                job("frexp.mant",16,[16],["8001"]),
                job("cvt.off.f32.i4",32,[32],["00000008"]),
                job("mul.u24",32,[32,32],["poison","00000000"])]
        self.assertEqual([r["value"] for r in call("evalIntrinsic",jobs)],
                         ["fffffffffffffffe","01fffffe","ffffffff","00000000","1",
                          "ffe9","b800","bf000000","poison"])

    def test_dag_signatures(self):
        from generic_cases import operation
        from intrinsics import signatures

        prefix = "G_INTRINSIC:amdgcn-amd-amdhsa:gfx1100:ieee-preserve:llvm.amdgcn."
        jobs = []
        for op,w,ws,_ in signatures():
            rows = [[None if i == j else 0 for i in range(len(ws))] for j in range(len(ws))]
            item = operation(prefix+op, ws, [w], rows)
            jobs.append(item)
            bad = operation(prefix+op, ws, [8], [])
            self.assertEqual(check_jobs([bad])[0]["reason"], "intrinsic signature")
        self.assertEqual(len(jobs), 20)
        for item, reply in zip(jobs,check_jobs(jobs),strict=True):
            self.assertEqual([r["outputs"] for r in reply["rows"]],
                             [[["poison","poison"]]] * len(item["samples"]))
        for other in ("gfx900", "gfx1101"):
            item = operation(prefix.replace("gfx1100",other)+"mulhi.i24", [32,32], [32], [])
            self.assertIn("diagnostic", check_jobs([item])[0])

    def test_high_word(self):
        jobs = [job("mulhi."+kind,32,[32,32],["ff800000","00000002"])
                for kind in ("i24","u24")]
        self.assertEqual(call("evalIntrinsic",jobs), [{"value":"ffffffff"},{"value":"00000000"}])

    def test_llvm_observations(self):
        from intrinsics import observation
        from opcheck import check_observations

        def signed(op, value):
            return observation(op,32,[32,32,32],[1<<31,63,8],value)

        check_observations([signed("sbfe",0xffffffff), signed("ubfe",1)], "AMDGCN", "intrinsic")
        for bad in [signed("sbfe",1), signed("ubfe",0xffffffff)]:
            with self.assertRaisesRegex(ValueError, "intrinsic proof failed"):
                check_observations([bad], "AMDGCN", "intrinsic")
        with self.assertRaisesRegex(ValueError, "signature"):
            observation("frexp.exp",64,[64],[1],0)
        with self.assertRaisesRegex(ValueError, "literal"):
            signed("sbfe",1<<32)

    def test_gate(self):
        x = job("frexp.exp",32,[64],["0000000000000000"])
        for change in [dict(cpu="gfx900"),dict(target="aarch64"),dict(mode="flush"),
                       dict(op="llvm.amdgcn.rcp"),dict(inputs=[32]),dict(width=64),
                       dict(values=[]),dict(flags=["nnan"]),dict(values=["poison","poison"])]:
            self.assertIn("diagnostic", call("evalIntrinsic",[dict(x,**change)])[0])
