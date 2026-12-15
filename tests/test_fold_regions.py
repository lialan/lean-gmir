import subprocess
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from candidates import prove_chunk
from fold_regions import FOLD_PROVER, cases, check_original, constants, fold_coverage, obligation
from worker import call


class FoldRegions(unittest.TestCase):
    def test_hook_inventory(self):
        from collections import Counter
        from fold_hooks import inventory, propose
        from worker import canonical
        cases = list(inventory())
        jobs = [dag for _,dag,_ in cases if dag]
        skipped = [s for _,_,s in cases if s]
        self.assertEqual(len(cases), 1950)
        self.assertEqual(len({canonical(d) for d in jobs}), 1259)
        self.assertEqual(len({canonical(s) for s in skipped}), 691)
        self.assertEqual(len({name for name,d,_ in cases if d}), 90)
        self.assertEqual(sum(len(d["outputs"]) for d in jobs), 1361)
        self.assertEqual(Counter(s["reason"] for s in skipped), {
            "different bit-field index widths":588, "count result cannot represent input width":56,
            "non-saturating conversion outside f32 to i32":40, "more than eight split results":5,
            "only nonzero divisor is signed minus one":2})
        split = next(d for name,d,_ in cases if name == "fold-unmerge" and d and len(d["outputs"]) == 8)
        propose([split])
        self.assertEqual([int(x[2],16) for _,x in split["outputs"]], [1,0,0,0,0,0,0,0])

    def test_bad_hook_proposal(self):
        from unittest.mock import patch
        from fold_hooks import inventory, propose
        dag = next(d for _,d,_ in inventory() if d and len(d["outputs"]) == 1)
        for pair in [["poison","poison"], ["0","1"]]:
            with patch("fold_hooks.call",return_value=[dict(rows=[dict(guard=True,refines=True,outputs=[pair])])]):
                with self.assertRaisesRegex(ValueError, "undefined fold"):
                    propose([dag])

    def test_exact_fold(self):
        x, y = ["lit",8,"ff"], ["lit",8,"01"]
        zero = ["lit",8,"00"]
        result = ["n",0,0]
        carry = ["n",0,1]
        dag = dict(inputs=[], guard=["true"], nodes=[["G_UADDO",[8,1],[x,y]]],
                   outputs=[[result,zero],[carry,["lit",1,"1"]]])
        proof, = prove_chunk([dag], prover=FOLD_PROVER)
        self.assertEqual(proof["dag"], dag)
        # Directional refinement alone accepts a poison source.
        poison = dict(dag, nodes=[["G_SHL",[8],[x,x]]])
        for bad in [dict(dag,outputs=[[result,zero],[carry,["lit",1,"0"]]]),
                    dict(poison,outputs=[[result,zero]]),
                    dict(poison,outputs=[[result,result]])]:
            with self.subTest(outputs=bad["outputs"]), self.assertRaises(subprocess.CalledProcessError) as error:
                prove_chunk([bad], prover=FOLD_PROVER)
            self.assertIn(b"decide", error.exception.output)

    def test_observed_rules(self):
        names = ["fold-icmp-ult","fold-icmp-ugt","fold-uaddo","icmp-eq-self"]
        rows = [dict(fn="compare_ult", rules={"fold-icmp-ugt":1}),
                dict(fn="compare_ugt", rules={"fold-icmp-ugt":1}),
                dict(fn="uaddo_clear", rules={"fold-uaddo":2, "uaddo-0-to-add":1})]
        self.assertEqual(fold_coverage(rows,names),
                         dict(observed={"fold-icmp-ugt":2,"fold-uaddo":2}, unobserved=["fold-icmp-ult"]))
        for rules in ({}, {"fold-unknown":1}, {"fold-uaddo":True}, {"fold-uaddo":0}):
            with self.assertRaises(ValueError):
                fold_coverage([dict(rules=rules)],names)

    def test_fold_binding(self):
        from fold_regions import fold_signatures, check_folds, check_fold_dump
        lines = fold_signatures()
        self.assertEqual(len(lines), 90)
        self.assertEqual(lines["fold-fptosi"], "fold-fptosi: (G_FPTOSI #a) => $0 ; poison-exact")
        self.assertEqual(lines["fold-merge-3"], "fold-merge-3: (G_MERGE_VALUES #a #b #c) => $0")
        check_fold_dump(lines.values())
        for a, b in [(" ; poison-exact",""), ("#b","#a"), ("$0","$1"), ("G_ICMP:sle","G_ICMP:ule")]:
            with self.assertRaisesRegex(ValueError,"changed fold patterns"):
                check_fold_dump([line.replace(a,b) for line in lines.values()])
        fixtures = {name:nodes for name,_,nodes in cases()}
        for case, rule, count in [("compare_ult","fold-icmp-ugt",1), ("compare_sle","fold-icmp-sge",1),
                                  ("uaddo_clear","fold-uaddo",2), ("split","fold-unmerge",2),
                                  ("add","fold-add",1), ("merge3","fold-merge-3",1)]:
            nodes = fixtures[case]
            check_folds(nodes, {rule:count, "unrelated":1})
            for bad in ({"fold-sub":count}, {rule:True}, {rule:3-count}, {rule:count,"fold-sub":1}):
                with self.subTest(case=case, bad=bad), self.assertRaisesRegex(ValueError,"fold event"):
                    check_folds(nodes, bad)
        with self.assertRaisesRegex(ValueError,"fold event"):
            check_folds(fixtures["compare_ult"], {"fold-icmp-uge":1})

    def test_changed_observer(self):
        body = """  bb.0:
    %4:_(s32) = G_CONSTANT i32 -3
    $vgpr0 = COPY %4(s32)
    SI_RETURN implicit $vgpr0
"""
        self.assertEqual(constants(body, 1), [-3])
        for mutation in [body.replace("COPY %4", "COPY %5"), body.replace("s32", "s16"),
                         body.replace("SI_RETURN", "$vgpr1 = COPY %4(s32)\n    SI_RETURN"),
                         body.replace("-3", "4294967293")]:
            with self.assertRaises(ValueError):
                constants(mutation, 1)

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
                   original=[dict(op="G_ICMP",type="s1",best=2,id=2),
                             dict(op="G_SELECT",type="s32",best=1,id=3,reg="%3")],
                   optimized=[dict(id=1,type="s32",value="0x4"),dict(id=2,type="s1",value="0x0")])
        with self.assertRaisesRegex(ValueError, "extracted"):
            obligation(nodes, [-3], row)
        jobs = [obligation(nodes, [4], row)]
        row["optimized"][1]["value"] = "0x1"
        jobs.append(obligation(nodes, [4], row))
        row["optimized"][0]["value"] = "0xFFFFFFFD"
        jobs.append(obligation(nodes, [-3], row))
        rows = call("evalBatch", [dict(dag=d,samples=[[]]) for d in jobs])
        self.assertEqual([r["rows"][0]["refines"] for r in rows], [True,False,False])
        for bad in ("0x2","0x100000001"):
            row["optimized"][1]["value"] = bad
            with self.assertRaisesRegex(ValueError, "out of range"):
                obligation(nodes, [-3], row)

    def test_overflow_observers(self):
        body = """  bb.0:
    %5:_(s32) = G_CONSTANT i32 2
    %6:_(s32) = G_CONSTANT i32 1
    $vgpr0 = COPY %5(s32)
    $vgpr1 = COPY %6(s32)
    SI_RETURN implicit $vgpr0, implicit $vgpr1
"""
        nodes = next(d for name,_,d in cases() if name == "uaddo_overflow")
        roots = [dict(reg=f"%{i}",original=i,optimized=i) for i in (2,4)]
        row = dict(roots=roots, original=[
            dict(op="G_UADDO",res=0,type="s32",best=2,id=2,reg="%2"),
            dict(op="G_UADDO",res=1,type="s1",best=3,id=3,reg="%3"),
            dict(op="G_ZEXT",type="s32",best=4,id=4,reg="%4")],
            optimized=[dict(id=2,type="s32",value="0x2"),dict(id=3,type="s1",value="0x1"),
                       dict(id=4,type="s32",value="0x1")])
        values = constants(body, 2)
        self.assertEqual(values, [2,1])
        self.assertEqual(len(obligation(nodes, values, row)["outputs"]), 6)
        for wrong in [roots[::-1], roots[:1], [roots[0],roots[0]]]:
            with self.assertRaises(ValueError):
                obligation(nodes, values, dict(row,roots=wrong))
        with self.assertRaises(ValueError):
            obligation(nodes, values[::-1], row)
        for wrong in [body.replace("COPY %6", "COPY %5"), body.replace("vgpr1", "vgpr0"),
                      body.replace("%6:", "%5:")]:
            with self.assertRaises(ValueError):
                constants(wrong, 2)

    def test_carry_input(self):
        expected = {"uadde":("ffffffff","00000000"), "sadde":("7fffffff","80000000"),
                    "usube":("00000000","ffffffff"), "ssube":("80000000","7fffffff")}
        for op, pair in expected.items():
            for carry, value in enumerate(pair):
                name = f"{op}_{carry}"
                nodes = next(d for fn,_,d in cases() if fn == name)
                outputs = [[["n",0,0],["lit",32,value]], [["n",0,1],["lit",1,str(carry)]],
                           [["n",1,0],["lit",32,f"{carry:08x}"]]]
                dag = dict(inputs=[],nodes=nodes,guard=["true"],outputs=outputs)
                result, = call("evalBatch",[dict(dag=dag,samples=[[]])])
                self.assertTrue(result["rows"][0]["refines"], name)
                nodes[0][2][2] = ["lit",1,str(1-carry)]
                wrong, = call("evalBatch",[dict(dag=dag,samples=[[]])])
                self.assertFalse(wrong["rows"][0]["refines"], name)
