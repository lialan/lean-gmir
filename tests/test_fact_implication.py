from pathlib import Path
from unittest.mock import patch
import subprocess
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"integration"))
from fact_implication import catalog, check, precond, validate
if __package__:
    from .test_predicates import predicate
else:
    from test_predicates import predicate


def status_property(job, status):
    """Check the entire small mask domain in Lean, independently of Formula.seek."""
    widths, result, premise, conclusion = job
    w, v = widths
    domain = f"""∀ (z o : BitVec {w}) (a b : BitVec {v}) (defined : Bool),
      z &&& o = 0 → a &&& b = 0 →
      let e : Env := ⟨fun _ _ => if defined then .val 0 else .poison,
        fun n i => if i == 0 then ⟨z.setWidth n, o.setWidth n⟩ else ⟨a.setWidth n, b.setWidth n⟩⟩
      ({predicate(premise, widths, result)}) = true → """
    rhs = " || ".join(f"({predicate(q, widths, result)})" for q in conclusion) or "false"
    empty = f"({domain}False)"
    implies = f"({domain}({rhs}) = true)"
    if status == "vacuous":
        goal = empty
    elif status == "proved":
        goal = f"¬ {empty} ∧ {implies}"
    else:
        assert status == "refuted"
        goal = f"¬ {implies}"
    return f"example : {goal} := by decide +kernel"



class Facts(unittest.TestCase):
    def test_minimum(self):
        # All concrete values have a sign bit, but unknown facts imply neither sign.
        sign = [[("msb", ("Z", 0))], [("msb", ("O", 0))]]
        empty = []
        zero = [("all", ("Z", 0))]
        one = [("one", 0)]
        defined = [("def", 0)]
        high = [("hiones", ("Z", 0), 1)]
        masks = [empty, zero, one, defined, high, zero+one, high+defined,
                 [("lowones", ("O", 0), "r")]]
        targets = [[], [empty], sign, *[[p] for p in masks]]
        jobs = [([2,1], 1, p, d) for p in masks for d in targets]
        answers = check(jobs)
        self.check_models(jobs, answers)
        # An unknown sign falsifies both disjuncts. Contradictory known bits
        # make every implication vacuous.
        for (_, _, p, d), result in zip(jobs, answers, strict=True):
            if p == zero + one:
                self.assertEqual(result["status"], "vacuous")
            elif d in ([empty], [p]):
                self.assertEqual(result["status"], "proved")
            elif not d or (not p and d == sign):
                self.assertEqual(result["status"], "refuted")

    def check_models(self, jobs, answers):
        properties = ["import GMIR.Region", "open GMIR", "set_option maxHeartbeats 4000000"]
        properties.extend(status_property(job, answer["status"]) for job, answer in zip(jobs, answers, strict=True))
        subprocess.run(["lake", "env", "lean", "--stdin"], text=True, check=True,
                       input="\n".join(properties))
        for (vw,rw,p,d), result in zip(jobs, answers, strict=True):
            if result["status"] == "refuted":
                facts = result["facts"]
                self.assertTrue(precond.eval_pred(p,facts,vw,rw))
                self.assertFalse(precond.eval_dnf(d,facts,vw,rw))

    def test_relations(self):
        for vw in ([2, 2], [2, 1], [1, 2]):
            atoms = [(k,0,1) for k in ("ule","ult","abits","ltw","ugew")]
            atoms += [(k,(b,0),1) for k in ("lead","trail","leadc","trailc") for b in "ZO"]
            if vw[0] == vw[1]:
                atoms.append(("all2",("O",0),("Z",1)))
            masks = [[a] for a in atoms] + [[], [("all",("O",0)), ("ltw",0,1)]]
            jobs = [(vw,1,p,[q]) for p in masks for q in masks]
            answers = check(jobs)
            self.check_models(jobs, answers)
            # Implication is reflexive and transitive on the entire clause set.
            follows = {i: set() for i in range(len(masks))}
            for k, answer in enumerate(answers):
                i, j = divmod(k, len(masks))
                if answer["status"] != "refuted":
                    follows[i].add(j)
            for i, consequences in follows.items():
                self.assertIn(i, consequences)
                for j in consequences:
                    self.assertLessEqual(follows[j], consequences)

    def test_wide_union(self):
        # Once the shared first union holds, choosing the bits of the second
        # union cannot falsify it. Avoid enumerating 2^64 such assignments.
        left = ("all2", ("O", 1), ("Z", 2))
        right = ("all2", ("Z", 0), ("O", 3))
        cross = ("all2", ("O", 1), ("O", 3))
        jobs = [([64]*4, 64, [left,right], [q]) for q in [[left], [cross,left]]]
        # Either side of the union suffices, even when a second wide
        # condition has exponentially many minimal satisfying assignments.
        for i in (1,3):
            jobs.append(([64]*4, 64, [("all",("O",i)),left], [[cross,left]]))
        self.assertEqual([r["status"] for r in check(jobs)],
                         ["proved", "refuted", "proved", "proved"])

    def test_fp_analysis(self):
        # Concrete integral values are finite. Reporting integrality need not
        # narrow a separate class mask, even if the inferred facts are sound.
        integral = [("fpintegral", 0)]
        finite = [("fpclass", 0, 504)]
        normal = [("fpclass", 0, 264)]
        jobs = [([32],32,p,[q]) for p,q in [(integral,finite), (normal,finite),
                (normal,integral), (finite+integral,normal), ([],[("fpclass",0,1023)])]]
        results = check(jobs)
        self.assertEqual([r["status"] for r in results],
                         ["refuted","proved","refuted","refuted","proved"])
        self.assertEqual(results[0]["facts"][0][3:5], (1023,True))

    def test_fp_constants(self):
        jobs, expected = [], []
        for w, bias, shift in [(16,15,10), (32,127,23), (64,1023,52)]:
            for name, negative, exponent in [("f0",False,0), ("f-0",True,0),
                    ("f1",False,bias), ("f-1",True,bias), ("f2",False,bias+1),
                    ("f0.5",False,bias-1)]:
                literal = [("is_"+name,0)]
                bits = (negative << (w-1)) | (exponent << shift)
                jobs += [([w],w,literal,[]), ([w],w,literal,[[("finv",0)]]),
                         ([w],w,literal,[[("def",0)]]), ([w],w,[],[literal])]
                expected += [("refuted",bits), ("proved" if exponent else "refuted",bits),
                             ("refuted",bits), ("refuted",None)]
            jobs += [([w],w,[("is_f-0",0),("is_f0",0)],[]),
                     ([w],w,[("finv",0)],[[("msb",("Z",0))]]),
                     ([w],w,[("finv",0)],[[("msb",("Z",0))],[("msb",("O",0))]])]
            expected += [("vacuous",None), ("refuted",None), ("proved",None)]
        for job, result, (status,bits) in zip(jobs,check(jobs),expected,strict=True):
            self.assertEqual(result["status"],status,job)
            if status == "refuted" and bits is not None:
                self.assertEqual(result["facts"], [((1 << job[1])-1-bits,bits,False)])

    def test_inverse_boundaries(self):
        jobs = []
        for w, fraction in [(16,10),(32,23),(64,52)]:
            # All exponent bits above bit zero are one at the largest
            # finite exponent and at infinity. Neither admits a normal inverse.
            for k in [fraction+1, fraction+2]:
                jobs.append(([w,k],w,[("finv",0),("hiones",("O",0),1)],[]))
            jobs.append(([w,fraction],w,[("finv",0),("hiones",("Z",0),1)],[]))
            jobs.append(([w,fraction+1],w,[("finv",0),("hiones",("Z",0),1)],[]))
        expected = ["vacuous","refuted","vacuous","refuted"]*3
        self.assertEqual([r["status"] for r in check(jobs)],expected)

    def test_fp_environment(self):
        nofpe = [("nofpe",0)]
        msb = [("msb",("O",0))]
        jobs = [([4],4,p,[q]) for p,q in [(nofpe,msb),(msb,nofpe),([],nofpe)]]
        self.assertEqual([r["status"] for r in check(jobs)], ["proved","proved","refuted"])

    def test_ranges(self):
        # Unsigned i8 and signed i8 imply separate tighter endpoints.
        unsigned = ("fprange",0,False,8)
        signed = ("fprange",0,True,8)
        larger = ("fprange",0,True,16)
        wide = ("fprange",0,True,32)
        huge = ("fprange",0,True,64)
        finite = ("fpclass",0,504)
        cases = [([unsigned],[signed]), ([signed],[unsigned]), ([unsigned,signed],[larger]),
                 ([larger],[finite]), ([finite],[larger]), ([],[huge]), ([huge],[wide])]
        jobs = [([w],w,p,[q]) for w in [16,32,64] for p,q in cases]
        for (vw,_,p,q),r in zip(jobs,check(jobs),strict=True):
            ok = len(p) == 2 or (p == [huge] and vw == [16])
            self.assertEqual(r["status"], "proved" if ok else "refuted", (vw,p,q))

    def test_precision(self):
        jobs = []
        for w,fw,precision in [(16,16,11), (32,32,24), (64,64,53)]:
            for signed in (False,True):
                for p in ([("all",("Z",0))], [("all",("O",0))],
                          [("hiones",("Z",0),1)], [("hiones",("Z",0),2)],
                          [("lowones",("Z",0),3)]):
                    jobs.append(([w,precision,precision+1,w-precision],w,p,
                                 [[("fitsfp",0,signed,fw)]]))
        expected = ["proved","refuted","proved","refuted","proved",
                    "proved","proved","proved","refuted","proved"]
        self.assertEqual([r["status"] for r in check(jobs)], expected*3)

    def test_evidence(self):
        data = catalog()
        rows = data["queries"]
        self.assertEqual(len(rows), 1162)
        self.assertEqual(sum(r["selected"] for r in rows[:595]), 557)
        self.assertTrue(all("dropped" in r for r in rows[595:]))
        index = next(i for i,r in enumerate(rows) if "facts" in r["result"])
        with patch("fact_implication.catalog",return_value=data):
            validate(data)
            for bad in (rows[:-1], rows[::-1], [*rows[:index],dict(rows[index], result={"status":"proved"}),
                                              *rows[index+1:]]):
                with self.assertRaisesRegex(ValueError,"changed guard evidence"):
                    validate(dict(data, queries=bad))

    def test_invalid(self):
        for atom in [("is_f1",0), ("is_f3",0), ("finv",0), ("nofpe",0),
                     ("fpclass",0,1024), ("fpintegral",0), ("fitsfp",0,True,80),
                     ("fitsfp",0,1,16), ("def",True), ("all",("X",0)), ("one",-1), ("def",1),
                     ("ult",0,1), ("all2",("O",0),("Z",1)), ("lowones",("O",0),1)]:
            with self.assertRaises(ValueError):
                check([([8],8,[atom],[[]])])
