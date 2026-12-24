from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parents[1] / "integration"))
from siblings import schedules, verify
from replay import binding
from worker import issue, replay


X, Y = ("var",0), ("var",1)
SUB = ("G_SUB",32,X,Y)
ULT = ("G_ICMP:ult",1,X,Y)
PAIR = ("G_USUBO",32,X,Y)
BORROW = ("G_USUBO#1",1,X,Y)
ARGS = ([32,32],SUB,(ULT,),PAIR,(BORROW,))
MAPS = [[[1,1],[32,w]] for w in (8,16,32,64)]


class Siblings(unittest.TestCase):
    def test_borrow(self):
        result = verify(*ARGS,MAPS)
        for proof,w in zip(result["proofs"],(8,16,32,64),strict=True):
            dag = proof["dag"]
            self.assertEqual(dag["nodes"][1],["G_USUBO",[w,1],[["in",0,w],["in",1,w]]])
            self.assertEqual([b for a,b in dag["outputs"]],[["n",1,0],["n",1,1]])
        changed = deepcopy(result)
        changed["proofs"][1]["dag"]["outputs"].reverse()
        with self.assertRaisesRegex(ValueError,"changed sibling evidence"):
            verify(*ARGS,MAPS,changed)

    def test_retained(self):
        root = ("G_XOR",32,X,X)
        result = verify([32,32],root,(SUB,),("lit",32,"0"),(None,),[[[32,32]]])
        main, kept = result["proofs"][0]["dag"]["outputs"]
        self.assertEqual(main[1],["lit",32,"00000000"])
        self.assertEqual(kept,[["n",1,0]] * 2)

    def test_wrong_flag(self):
        args = ([32,32],SUB,(ULT,),("G_UADDO",32,X,Y),(("G_UADDO#1",1,X,Y),))
        _, (dag,) = schedules(*args,MAPS[:1])
        # At (0,128) the wrapped sum and difference are identical.
        jobs = [dict(dag=dag,witness=[binding(8,0),binding(8,128)])]
        cert, = replay(jobs,issue(jobs))
        self.assertEqual(cert["status"],"refuted")
        self.assertEqual(cert["observed"]["outputs"],[["80","80"],["1","0"]])

    def test_no_unused_inputs(self):
        with self.assertRaisesRegex(ValueError,"unbound"):
            schedules([32]*3,SUB,(ULT,),("var",2),(None,),MAPS)

    def test_domain(self):
        for maps in ([],[MAPS[0],MAPS[0][::-1]], [MAPS[0],[[32,16]],MAPS[2]],
                     [MAPS[0],[[1,1],[1,1],[32,16]]], [[[1,1],[32,True]]],
                     [MAPS[0],[[1,8],[32,16]],MAPS[2]]):
            with self.subTest(maps=maps), self.assertRaises(ValueError):
                schedules(*ARGS,maps)

    def test_malformed(self):
        for root, others in [(PAIR,()),(PAIR,(BORROW,BORROW)),(BORROW,(PAIR,)),
                             (PAIR,(("G_USUBO#2",1,X,Y),)),(SUB,(ULT,)),
                             (("G_SUB",32,X,("var",-1)),(BORROW,))]:
            with self.subTest(root=root,others=others), self.assertRaises(ValueError):
                schedules([32,32],SUB,(ULT,),root,others,MAPS)
