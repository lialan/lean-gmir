"""Check a shared, bounded vector index at both target index widths."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from applications import BASELINE, CASES
from vectors import ir, ops, verify
from worker import require, unique
from girs import corpus


def extract(target, options):
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "roots.jsonl"
        subprocess.run([BASELINE, *options, "-verify-machineinstrs",
                        "-run-pass=gisel-synth-corpus", "-gisel-synth-corpus-max-depth=1",
                        "-gisel-synth-corpus-out=" + str(path), CASES / f"readback-{target}.mir",
                        "-o", "/dev/null"], check=True, timeout=30)
        rows = [json.loads(line, object_pairs_hook=unique) for line in path.read_bytes().splitlines()]
    return [r for r in rows if r["root"] in ("%9","%10","%11")]


def bind(rows, width):
    # The extractor presents the mask as a register, and cuts the same
    # AND at both uses. Recover one binding from the three depth-one roots.
    vec = ops.vec(2,32)
    expected = [
        ("%9","G_AND",width,2,("%7","%8")),
        ("%10","G_INSERT_VECTOR_ELT",vec,1,("%5","%6","%9")),
        ("%11","G_EXTRACT_VECTOR_ELT",32,1,("%10","%9")),
    ]
    bindings = {"%5":("var",0), "%6":("var",1), "%7":("var",2), "%8":("const",width,1)}
    types = {"%5":vec,"%6":32,"%7":width,"%8":width}
    defs = {"%5":"G_FREEZE","%6":"G_FREEZE","%7":"G_FREEZE","%8":"G_CONSTANT"}

    def check_type(node, t):
        require(node["w"] == ops.elem(t) and node.get("lanes",0) == ops.lanes(t)
                and node["type"] == ("<2 x i32>" if t == vec else f"i{t}"), "wrong LLT")

    for row, (reg,op,t,uses,regs) in zip(rows,expected,strict=True):
        e = row["expr"]
        require(row["fn"] == "readback" and row["bb"] == e["bb"] == 0
                and row["root"] == e["reg"] == reg and e["op"] == op
                and e["flags"] == [] and e["uses"] == uses, "wrong operation")
        check_type(e,t)
        for node, name in zip(row["inputs"],regs,strict=True):
            require(node["reg"] == name and node["def"] == defs[name], "wrong definition")
            check_type(node,types[name])
            if name in ("%5","%6","%7"):
                require(node["noundef"] is True, "unstable input")
            if name == "%8":
                require(node["const"] == "0x1", "wrong mask")
        inst = corpus.parse_record(row)
        args = [("var",i) for i in range(len(regs))]
        require(inst and inst.regs == regs and inst.vw == tuple(types[r] for r in regs)
                and inst.expr == (op,t,*args), "wrong operand binding")
        bindings[reg] = ir.substitute(inst.expr, {a:bindings[r] for a,r in zip(args,regs)})
        types[reg], defs[reg] = t, op
    return [vec,32,width], bindings["%11"], bindings["%6"]


class Readback(unittest.TestCase):
    def test_target_indices(self):
        for target, width, options in [
                ("amdgpu",32,["-mtriple=amdgcn-amd-amdhsa","-mcpu=gfx1100"]),
                ("aarch64",64,["-mtriple=aarch64"])]:
            with self.subTest(target=target):
                rows = extract(target,options)
                evidence = verify(*bind(rows,width))
                self.assertEqual(len(evidence["proofs"]),1)
                for i, j, key, value in [(0,1,"const","0x3"), (1,0,"noundef",False),
                                         (1,2,"w",8), (2,1,"reg","%7"), (1,0,"lanes",4)]:
                    bad = deepcopy(rows)
                    bad[i]["inputs"][j][key] = value
                    with self.assertRaises(ValueError):
                        bind(bad,width)
                bad = deepcopy(rows)
                bad[1]["expr"]["args"].reverse()
                with self.assertRaises(ValueError):
                    bind(bad,width)
