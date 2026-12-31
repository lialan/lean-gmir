import unittest

from test_worker import call, check_jobs

# The intrinsics of the worker: name, result width and operand widths.
SIGNATURES = [
    ("mul.u24", 32, [32, 32]), ("mul.u24", 64, [32, 32]), ("mul.i24", 32, [32, 32]), ("mul.i24", 64, [32, 32]),
    ("mulhi.u24", 32, [32, 32]), ("mulhi.i24", 32, [32, 32]),
    ("ubfe", 32, [32, 32, 32]), ("ubfe", 64, [64, 32, 32]), ("sbfe", 32, [32, 32, 32]), ("sbfe", 64, [64, 32, 32]),
    ("class", 1, [16, 32]), ("class", 1, [32, 32]), ("class", 1, [64, 32]),
    ("frexp.mant", 16, [16]), ("frexp.mant", 32, [32]), ("frexp.mant", 64, [64]),
    ("frexp.exp", 16, [16]), ("frexp.exp", 32, [32]), ("frexp.exp", 32, [64]),
    ("cvt.off.f32.i4", 32, [32])]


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

        prefix = "G_INTRINSIC:amdgcn-amd-amdhsa:gfx1100:ieee-preserve:llvm.amdgcn."
        jobs = []
        for op, w, ws in SIGNATURES:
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

    def test_gate(self):
        x = job("frexp.exp",32,[64],["0000000000000000"])
        for change in [dict(cpu="gfx900"),dict(target="aarch64"),dict(mode="flush"),
                       dict(op="llvm.amdgcn.rcp"),dict(inputs=[32]),dict(width=64),
                       dict(values=[]),dict(flags=["nnan"]),dict(values=["poison","poison"])]:
            self.assertIn("diagnostic", call("evalIntrinsic",[dict(x,**change)])[0])
