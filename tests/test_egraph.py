from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from unittest.mock import patch
from egraph import EXTENSIONS, extension_evidence
from egraph import PROJECTIONS, SCOPE, projection_evidence
from egraph import byte_casts, cast_evidence, integer_trips, trip_evidence
from egraph import ROUNDTRIP, roundtrip_jobs, check_roundtrip, LAWS, laws, annotation, cast_instances, cast_patterns, fold_patterns, validate, match, patterns, statements
from egraph import remainder_patterns, division_patterns, divrem_patterns, fact_patterns, range_patterns, computed_patterns, permutation_instances, permutation_patterns, piece_instances, piece_patterns
from worker import call, issue, replay
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


class EGraph(unittest.TestCase):
    def test_universal_laws(self):
        data = laws()
        self.assertEqual(len(data["theorems"]), 29)
        self.assertEqual(data["theorems"]["freeze-of-defined"]["axioms"], [])
        self.assertEqual(data["unreachable"].keys(), {"icmp-eq-range", "icmp-ne-range"})
        self.assertEqual({line.partition(": ")[0] for line in LAWS},
                         data["theorems"].keys() | data["unreachable"].keys())

    def test_projections(self):
        data = projection_evidence()
        rules = data["rules"]
        self.assertEqual(rules.keys(), {line.partition(": ")[0] for line in PROJECTIONS})
        self.assertEqual(rules["brcond-not"]["profile"], "i1 successor or UB")
        self.assertEqual({k for k,r in rules.items() if "requires" in r}, {"inttoptr-of-ptrtoint"})
        self.assertIn("provenance", rules["inttoptr-of-ptrtoint"]["requires"])
        with patch("egraph.subprocess.check_output", return_value=b'["ptradd-zero",["wrong",[]]]'):
            with self.assertRaisesRegex(ValueError, "projection theorem"):
                projection_evidence()

    def test_extensions(self):
        data = extension_evidence()
        rules = data["rules"]
        self.assertEqual(len(rules), 7)
        self.assertNotIn(ROUNDTRIP, rules)
        for name, row in rules.items():
            self.assertEqual(row["requires"], "GMIR.EGraph.ExactExtension")
            self.assertIn(row["lemma"], data["proofs"])
            self.assertTrue(row["lemma"].endswith("integerExact" if "fpto" in name else "resizeExact"))
        with patch("egraph.subprocess.check_output", return_value=b'["wrong",[]]'):
            with self.assertRaisesRegex(ValueError, "extension theorem"):
                extension_evidence()

    def test_extreme_comparisons(self):
        from candidates import prove
        from egraph import WIDTHS, range_statements
        rules = list(range_patterns())
        self.assertEqual(len(rules), 8)
        proofs, bad = [], []
        for name, lhs, _, _ in rules:
            for w in WIDTHS:
                forward, reverse = range_statements(lhs,w)
                proofs.extend((forward,reverse))
                self.assertEqual(forward["guard"], ["true"])
                self.assertEqual(reverse["guard"], ["defined",w,0])
            forward, reverse = range_statements(lhs,8)
            pred = name.split("-")[1]
            minimum, maximum = ("80","7f") if pred.startswith("s") else ("00","ff")
            expected = "1" if pred.endswith("e") else "0"
            bound = minimum if pred[1:] in ("lt","ge") else maximum
            self.assertEqual(forward["nodes"][0][2][1], ["lit",8,bound])
            def sample(v):
                return [[v,"00","00"]]
            samples = [sample(v) for v in (minimum,maximum,"poison")]
            result, = call("evalBatch",[dict(dag=forward,samples=samples)])
            self.assertEqual([row["outputs"][0] for row in result["rows"]],
                             [[expected]*2,[expected]*2,["poison",expected]])
            bad.append(dict(dag=dict(reverse,guard=["true"]),samples=samples[-1:]))
            forward["nodes"][0][2][1][2] = "01"
            bad.append(dict(dag=forward,samples=samples[:2]))
        self.assertEqual(len(prove(proofs)), 112)
        for cert in replay(bad,issue(bad)):
            self.assertEqual(cert["status"], "refuted")

    def test_known_bits_hooks(self):
        from candidates import prove
        from egraph import WIDTHS, fact_statements, witness_inputs
        jobs, good, blocked, bad = [], [], [], []
        for name, lhs, rhs, _ in fact_patterns():
            for w in WIDTHS if "#c" in lhs else WIDTHS[1:]:
                sample = witness_inputs(name,[w,w])
                for d in fact_statements(lhs,rhs,w):
                    jobs.append(d)
                    good.append(dict(dag=d,samples=[sample]))
            forward, reverse = fact_statements(lhs,rhs,8)
            x, zero = ["01","fe","01"], ["00","ff","00"]
            sample = [zero,x] if lhs.startswith("(G_OR") and "#c" in lhs else (
                [x,zero] if "#c" in lhs else [x,x])
            for d in (forward,reverse):
                blocked.append(dict(dag=d,samples=[sample]))
                bad.append(dict(dag=dict(d,guard=["true"]),samples=[sample]))
            if "#c" in lhs:
                # Dropping definedness admits a poison mask in the reverse rule.
                bad.append(dict(dag=dict(reverse,guard=reverse["guard"][1]),
                                samples=[[x,["poison","fe","01"]]]))
        self.assertEqual(len(prove(jobs)), 64)
        for expected, group in [(True,good), (False,blocked)]:
            for result in call("evalBatch",group):
                row, = result["rows"]
                self.assertIs(row["guard"], expected)
                self.assertIs(row["refines"], expected)
        self.assertEqual(len(bad),12)
        for cert in replay(bad,issue(bad)):
            self.assertEqual(cert["status"], "refuted")

    def test_bitwise_roundtrip(self):
        jobs = roundtrip_jobs()
        evidence = issue(jobs)
        checked = check_roundtrip(evidence)
        self.assertEqual([cert["observed"]["outputs"][0] for cert in checked],
                         [["7e01","7c01"],["7c01","7e01"]]*2 +
                         [["7fc00001","7f800001"],["7f800001","7fc00001"]])
        self.assertEqual([job["dag"]["nodes"][0][1] for job in jobs], [[32]]*2 + [[64]]*4)
        with self.assertRaisesRegex(ValueError, "stale or corrupt"):
            check_roundtrip(issue(jobs[::-1]))

    def test_byte_casts(self):
        from worker import canonical
        evidence = cast_evidence()
        dags = evidence["statements"]
        self.assertEqual(len(dags), 12)
        samples = [[[v,"00","00"]] for v in ("ff","80","7f","poison")]
        results = call("evalBatch", [dict(dag=dag, samples=samples) for dag in dags.values()])
        for result in results:
            self.assertTrue(all(r["outputs"][0][0] == r["outputs"][0][1] for r in result["rows"]))
            self.assertEqual(result["rows"][-1]["outputs"], [["poison","poison"]])
        self.assertEqual(results[5]["rows"][0]["outputs"], [["0","0"]])
        self.assertEqual(results[-1]["rows"][0]["outputs"], [["00ff","00ff"]])
        wrong = list(dags.values())
        wrong[-1]["nodes"][-1][0] = "G_SEXT"
        with patch("egraph.subprocess.check_output",
                   return_value=canonical([evidence["lemma"],[evidence["axioms"],wrong]])):
            with self.assertRaisesRegex(ValueError, "byte conversion theorem"):
                cast_evidence()

    def test_integer_trips(self):
        from worker import canonical
        data = trip_evidence()
        rules = data["rules"]
        self.assertEqual(len(rules), 12)
        self.assertEqual({name for name,row in rules.items() if row["reverse"] == "proved"},
                         {"fptosi-of-sitofp-same", "fptosi-of-sitofp-wide", "fptosi-of-uitofp-wide",
                          "fptoui-of-uitofp-same", "fptoui-of-uitofp-wide"})
        for row in rules.values():
            if row["reverse"] == "refuted":
                self.assertEqual(row["counterexample"], "80")
        cases = [[s,[t,[w,True]]] for s in (True,False) for t in (True,False) for w in (4,8,16)]
        with patch("egraph.subprocess.check_output", return_value=canonical([data["proofs"],cases])):
            with self.assertRaisesRegex(ValueError, "integer conversion theorem"):
                trip_evidence()

    def test_dump(self):
        lines = [f"{name}: {lhs} => {rhs}" + annotation(name,drops)
                 for name,lhs,rhs,drops in (*patterns(), *cast_patterns(), *fold_patterns(), *permutation_patterns(), *piece_patterns(), *computed_patterns(), *range_patterns(), *fact_patterns(), *remainder_patterns(), *division_patterns(), *divrem_patterns())]
        lines.extend(line for _,line,_ in byte_casts())
        lines.append("fptrunc-of-fpext-same: (G_FPTRUNC (G_FPEXT ?a)) => ?a")
        lines.extend(line for _,line,_ in integer_trips())
        with self.assertRaisesRegex(ValueError, "changed rule fptoui-of-sitofp-wide"):
            match([line.replace("G_ZEXT", "G_SEXT") if line.startswith("fptoui-of-sitofp-wide:")
                   else line for line in lines])
        with self.assertRaisesRegex(ValueError, "changed rule fptouisat-of-sitofp-narrow"):
            match([line.replace("G_TRUNC_SSAT_U", "G_TRUNC_SSAT_S")
                   if line.startswith("fptouisat-of-sitofp-narrow:") else line for line in lines])
        with self.assertRaisesRegex(ValueError, "changed rule fptrunc-of-fpext-same"):
            match([line.replace("G_FPTRUNC", "G_FPEXT") for line in lines] + list(LAWS))
        for before, after in [(" ; refine-defined: a", ""), ("G_ASHR", "G_LSHR"),
                              ("G_SMULFIX:0", "G_SMULFIX:1"), ("G_ICMP:eq ", "G_ICMP:ne "),
                              ("G_SDIV ", "G_UDIV "), ("G_CLMUL ", "G_MUL "), ("G_ANYEXT", "G_ZEXT"), ("$1", "$0")]:
            with self.assertRaisesRegex(ValueError, "changed rule"):
                match(lines + [line.replace(before, after) for line in LAWS])
        lines.extend(LAWS)
        for before, after in [("BRCOND:inverted", "BRCOND"), ("G_PTRMASK", "G_PTR_ADD"),
                              ("G_PTRTOINT", "G_INTTOPTR"), ("G_AND", "G_OR")]:
            with self.assertRaisesRegex(ValueError, "changed rule"):
                match(lines + [line.replace(before, after) for line in PROJECTIONS])
        lines.extend(PROJECTIONS)
        for before, after in [(" ; poison-exact",""), ("G_FPTRUNC","G_FPEXT"), ("G_FPTOUI","G_FPTOSI")]:
            with self.assertRaisesRegex(ValueError, "changed rule"):
                match(lines + [line.replace(before,after) for line in EXTENSIONS])
        lines.extend(EXTENSIONS)
        self.assertEqual(match(lines + ["other: ?a => ?a"]), ["other"])
        for marker in (" ; poison-exact", " ; exact-defined:"):
            altered = [line.partition(marker)[0] for line in lines]
            with self.assertRaises(ValueError):
                match(altered)
        for bad in [lines[:-1], lines + lines[:1]]:
            with self.assertRaises(ValueError):
                match(bad)

    def test_abs_and_carryless_products(self):
        from candidates import prove_chunk
        cases = {"abs-of-abs":"80", "abs-from-smax-neg":"80",
                 "abs-from-select-slt":"80", "abs-from-select-sgt":"80",
                 "abds-from-max-min":"ff", "abdu-from-max-min":"01",
                 "clmul-one":"80", "clmul-zero":"00", "clmulr-zero":"00", "clmulh-zero":"00"}
        proofs = []
        for name, lhs, rhs, drops in patterns():
            if name not in cases:
                continue
            want = cases.pop(name)
            for reverse, dag in enumerate(statements(lhs, rhs, drops, 8)):
                proofs.append(dag)
                values = [[v,"00","00"] for v in ["80","7f"][:len(dag["inputs"])]]
                poison = [["poison","00","00"], *values[1:]]
                job = dict(dag=dag, samples=[values,poison])
                good, bad = call("evalBatch",[job])[0]["rows"]
                self.assertEqual(good["outputs"], [[want,want]], name)
                self.assertEqual(bad["guard"], not (reverse and drops), name)
                pair = ["poison","00" if drops else "poison"]
                self.assertEqual(bad["outputs"], [pair[::-1] if reverse else pair], name)
        self.assertFalse(cases)
        self.assertEqual(len(prove_chunk(proofs)), 20)

    def test_funnel_shifts(self):
        from candidates import prove_chunk
        rules = [r for r in patterns() if r[0].startswith(("fshl-","fshr-"))]
        self.assertEqual(len(rules), 4)
        proofs = []
        from egraph import WIDTHS
        for name, lhs, rhs, drops in rules:
            for w in WIDTHS:
                proofs.extend(statements(lhs, rhs, drops, w))
            for reverse, dag in enumerate(statements(lhs, rhs, drops, 8)):
                # Nine modulo eight rotates by one. At zero the retained
                # operand is the high half for FSHL and the low half for FSHR.
                samples = [[["81","00","00"],["09","00","00"]]]
                if drops:
                    samples.append([["poison" if c == drops else "23","00","00"] for c in "ab"])
                else:
                    samples.append([["81","00","00"],["poison","00","00"]])
                result, = call("evalBatch", [dict(dag=dag,samples=samples)])
                good, bad = result["rows"]
                expected = {"fshl-zero":"81","fshr-zero":"09",
                            "fshl-self-to-rotl":"03","fshr-self-to-rotr":"c0"}[name]
                self.assertEqual(good["outputs"], [[expected,expected]])
                if drops:
                    self.assertEqual((bad["guard"],bad["refines"]), (not reverse,not reverse))
                else:
                    self.assertEqual(bad["outputs"], [["poison","poison"]])
        self.assertEqual(len(prove_chunk(proofs)), 56)

    def test_pieces(self):
        from candidates import prove_chunk
        proofs = []
        bad = []
        total = 0
        for name, _, _, drops in piece_patterns():
            cases = list(piece_instances(name,drops))
            total += len(cases)
            for src, dst, reverse, dag in cases:
                piece = src // int(name[-1]) if name.startswith("merge-of-") else min(src,dst)
                if piece != 8 or (name.endswith("-to-trunc") and src != 32):
                    continue
                proofs.append(dag)
                if not drops:
                    continue
                slot = int(name.split("-")[3])
                count = len(dag["inputs"])
                order = [slot] + [i for i in range(count) if i != slot]
                sample = [[v,"00","00"] for v in ("12","34","56","78")[:count]]
                samples = [sample]
                for i in order[1:]:
                    row = sample.copy()
                    row[i] = ["poison","00","00"]
                    samples.append(row)
                good, *poisons = call("evalBatch",[dict(dag=dag,samples=samples)])[0]["rows"]
                self.assertEqual(good["outputs"], [[sample[i][0]]*2 for i in order])
                for i, row in zip(order[1:],poisons,strict=True):
                    self.assertEqual((row["guard"],row["refines"]), (not reverse,not reverse))
                    self.assertEqual(row["outputs"][1:], [["poison"]*2]*(count-1))
                    if reverse:
                        # Keep every definedness assumption except the one under test.
                        guards = [["defined",8,k] for k in order[1:] if k != i]
                        guard = (["and",*guards] if len(guards) == 2 else
                                 guards[0] if guards else ["true"])
                        bad.append(dict(dag=dict(dag,guard=guard),samples=[samples[order.index(i)]]))
        self.assertEqual(total, 246)
        self.assertEqual(len(prove_chunk(proofs)), 30)
        self.assertEqual(len(bad), 20)
        for cert in replay(bad,issue(bad)):
            self.assertEqual(cert["status"], "refuted")

    def test_permutations(self):
        from catalog import Graph
        rules = list(permutation_patterns())
        self.assertEqual(len(rules), 24)
        total = 0
        for name, lhs, rhs, _ in rules:
            instances = list(permutation_instances(name, lhs, rhs))
            total += len(instances)
            if name.startswith("ctpop-"):
                from egraph import WIDTHS
                domain = (16,32,64) if "bswap" in name else WIDTHS
                self.assertCountEqual([(w,o) for _,w,o,_,_ in instances],
                                      [(w,o) for w in domain for o in WIDTHS if o >= w.bit_length()])
            elif "bswap" in name:
                self.assertEqual([row[1] for row in instances], [16,32,64])
            ws, _, _, src, dst = next(row for row in instances if row[1:3] == (16,16))
            values = [[v,"0000","0000"] for v in ["0123","4080","0013"][:len(ws)]]
            poison = [["poison","0000","0000"], *values[1:]]
            job = dict(dag=Graph().dag(ws,["true"],[(src,dst)]), samples=[values,poison])
            good, bad = call("evalBatch",[job])[0]["rows"]
            self.assertTrue(good["refines"], name)
            self.assertEqual(bad["outputs"], [["poison","poison"]])
            if name.endswith("-xor-const"):
                # Using the matched literal directly in place of its inverse is unsound.
                dst[2][0][2][1] = ["in",1,16]
                dag = Graph().dag(ws,["true"],[(src,dst)])
                result, = call("evalBatch",[dict(dag=dag,samples=[values])])
                self.assertFalse(result["rows"][0]["refines"], name)
        self.assertEqual(total, 229)

    def test_select_folds(self):
        from catalog import Graph
        from copy import deepcopy
        from egraph import fold_instances
        rules = list(fold_patterns())
        self.assertEqual(len(rules),60)
        for name, lhs, _, _ in rules:
            w = 16 if name.endswith("bswap") else 8
            out = 1 if "icmp" in name else 16 if name.endswith(("zext","sext")) else 3 if "trunc" in name else w
            ws, _, _, src, dst = next(row for row in fold_instances(name,lhs)
                                      if row[0][1] == w and row[2] == out)
            dag = Graph().dag(ws,["true"],[(src,dst)])
            d = "01" if name.endswith(("shl","lshr","ashr","shlsat")) else "0a"
            samples = [[[c,"0","0"]] + [
                [x.zfill(w//4), "0"*(w//4), "0"*(w//4)] for x in ["80","03",d][:len(ws)-1]]
                       for c in ("0","1","poison")]
            rows = call("evalBatch",[dict(dag=dag,samples=samples)])[0]["rows"]
            self.assertTrue(all(row["refines"] for row in rows), name)
            self.assertEqual(rows[-1]["outputs"], [["poison","poison"]])
            if name in ("select-fold-sub-l","select-fold-sub"):
                self.assertEqual(rows[0]["outputs"][0][0], "07" if name.endswith("-l") else "f9")
                for swap_branches in (True,False):
                    target = deepcopy(dst)
                    args = target[2] if swap_branches else target[2][2][2]
                    args[-2:] = reversed(args[-2:])
                    bad = Graph().dag(ws,["true"],[(src,target)])
                    cert, = issue([dict(dag=bad,samples=samples)])["body"]["certificates"]
                    self.assertEqual(cert["status"], "refuted")

    def test_computed_witnesses(self):
        from egraph import witness_inputs, WIDTHS
        for w in WIDTHS[1:]:
            for rule in ("add-negconst", "mul-negconst"):
                _, constant = witness_inputs(rule, [w,w])
                self.assertTrue(1 << (w-1) < int(constant[0],16) < 1 << w)

    def test_sext_low_bit(self):
        from candidates import prove_chunk
        from catalog import Graph
        from egraph import computed_instances
        proofs = [Graph().dag(ws, ["true"], [pair])
                  for ws,k,_,src,dst in computed_instances("sextinreg-to-shifts") if k == 1
                  for pair in ((src,dst),(dst,src))]
        self.assertEqual(len(prove_chunk(proofs)), 12)

    def test_computed_operands(self):
        from candidates import prove_chunk
        from catalog import Graph, literal
        from egraph import computed_instances, WIDTHS
        expected = {
            "add-negconst":"7c", "mul-negconst":"83", "factor-shl-add":"80",
            "udiv-pow2-to-lshr":"03", "urem-pow2-to-and":"1f",
            "mul-pow2-to-shl":"e0", "shl-to-mul":"e0",
            "sext-of-trunc-to-sextinreg":"ff", "sextinreg-to-shifts":"ff",
            "extract-to-trunc-lshr":"3",
        }
        proofs = []
        for name, *_ in computed_patterns():
            cases = list(computed_instances(name))
            if name.endswith("-negconst"):
                domain = [(w, None, w) for w in WIDTHS if w > 1]
                key = (8, None, 8)
            elif name == "extract-to-trunc-lshr":
                domain = [(w,i,k) for w in WIDTHS for k in WIDTHS for i in range(1,w-k+1)]
                key = (8,5,3)
            else:
                domain = [(w,k,w) for w in WIDTHS for k in range(int(name not in ("factor-shl-add","urem-pow2-to-and")),w)]
                key = (8,5,8)
            self.assertCountEqual([(ws[0],n,out) for ws,n,out,_,_ in cases],domain)
            ws, _, _, src, dst = next(row for row in cases if (row[0][0],*row[1:3]) == key)
            samples = [[["7f","00","00"],["fd","00","00"]][:len(ws)],
                       [["poison","00","00"],["fd","00","00"]][:len(ws)]]
            want = expected.pop(name)
            for pair in [(src,dst),(dst,src)]:
                dag = Graph().dag(ws,["true"],[pair])
                proofs.append(dag)
                good, bad = call("evalBatch",[dict(dag=dag,samples=samples)])[0]["rows"]
                self.assertEqual(good["outputs"], [[want,want]], name)
                self.assertEqual(bad["outputs"], [["poison","poison"]])
            if name == "extract-to-trunc-lshr":
                dst[2][0][2][1] = literal(8,4)
                wrong = Graph().dag(ws,["true"],[(src,dst)])
                cert, = issue([dict(dag=wrong,samples=samples)])["body"]["certificates"]
                self.assertEqual(cert["status"], "refuted")
        self.assertFalse(expected)
        self.assertEqual(len(prove_chunk(proofs)),20)

    def test_remainder_from_division(self):
        from copy import deepcopy
        from candidates import prove
        from egraph import remainder_instances
        proofs, bad = [], []
        for name, lhs, rhs, _ in remainder_patterns():
            for w, d, reverse, dag in remainder_instances(lhs,rhs):
                proofs.append(dag)
                if (w,d) != (8,3):
                    continue
                samples = [[[x,"00","00"]] for x in ("f6","poison")]
                row, poison = call("evalBatch",[dict(dag=dag,samples=samples)])[0]["rows"]
                expected = "ff" if name.startswith("s") else "00"
                self.assertEqual(row["outputs"], [[expected]*2])
                self.assertEqual(poison["outputs"], [["poison"]*2])
                wrong = deepcopy(dag)
                mul, = [n for n in wrong["nodes"] if n[0] == "G_MUL"]
                mul[2][1] = ["lit",8,"04"]
                bad.append(dict(dag=wrong,samples=samples))
        self.assertEqual(len(prove(proofs)),126)
        self.assertEqual(len(bad),4)
        for cert in replay(bad,issue(bad)):
            self.assertEqual(cert["status"],"refuted")

    def test_select_division(self):
        from copy import deepcopy
        from candidates import prove
        from egraph import division_instances
        proofs, bad = [], []
        for name, lhs, _, _ in division_patterns():
            op = name.split("-")[-1]
            for w, d, reverse, dag in division_instances(lhs):
                self.assertNotEqual(d,0)
                if op.startswith("s"):
                    self.assertNotEqual(d,2**w-1)
                proofs.append(dag)
                if (w,d) != (8,3):
                    continue
                samples = [[[c,"0","0"],["f6","00","00"],["05","00","00"]]
                           for c in ("1","0","poison")]
                result, = call("evalBatch",[dict(dag=dag,samples=samples)])
                first = {"sdiv":"fd","srem":"ff","udiv":"52","urem":"00"}[op]
                second = "01" if op.endswith("div") else "02"
                self.assertEqual([r["outputs"][0] for r in result["rows"]],
                                 [[first]*2,[second]*2,["poison"]*2])
                swapped = deepcopy(dag)
                division = swapped["outputs"][0][int(reverse)]
                select = swapped["nodes"][division[1]][2][0]
                args = swapped["nodes"][select[1]][2]
                args[1],args[2] = args[2],args[1]
                bad.append(dict(dag=swapped,samples=samples))
        self.assertEqual(len(prove(proofs)),252)
        self.assertEqual(len(bad),8)
        for cert in replay(bad,issue(bad)):
            self.assertEqual(cert["status"],"refuted")

    def test_divrem_projections(self):
        from copy import deepcopy
        from candidates import prove
        from egraph import WIDTHS, divrem_instances
        proofs, bad = [], []
        for name, lhs, rhs, _ in divrem_patterns():
            signed = name.startswith("s")
            slot = int(name.split("-")[1])
            cases = set()
            for w, divisor, reverse, dag in divrem_instances(lhs,rhs):
                cases.add((w,divisor,reverse))
                proofs.append(dag)
                if (w,divisor) != (8,3):
                    continue
                pair = dag["outputs"][0][int(reverse)]
                self.assertEqual(pair[2],slot)
                self.assertEqual(dag["outputs"][1], [["n",pair[1],1-slot]]*2)
                # 0xf6 is -10 signed and 246 unsigned.
                samples = [[[x,"00","00"]] for x in ("f6","poison")]
                row, poison = call("evalBatch",[dict(dag=dag,samples=samples)])[0]["rows"]
                expected = ["fd","ff"] if signed else ["52","00"]
                self.assertEqual(row["outputs"], [[v,v] for v in expected[::1-2*slot]])
                self.assertEqual(poison["outputs"], [["poison","poison"]]*2)
                for i in (0,1):
                    swapped = deepcopy(dag)
                    swapped["outputs"][i][int(reverse)] = ["n",pair[1],(slot+i+1)%2]
                    bad.append(dict(dag=swapped,samples=samples[:1]))
            for w in WIDTHS:
                ds = set(range(1,2**w)) if w <= 3 else {1,2,3,2**(w-1),2**w-2,2**w-1}
                if signed:
                    ds.remove(2**w-1)
                self.assertEqual({(d,r) for v,d,r in cases if v == w},
                                 {(d,r) for d in ds for r in (False,True)})
        self.assertEqual(len(prove(proofs)),252)
        self.assertEqual(len(bad),16)
        for cert in replay(bad,issue(bad)):
            self.assertEqual(cert["status"],"refuted")

    def test_division_by_one(self):
        from candidates import prove_chunk
        from egraph import WIDTHS, widths
        proofs, bad = [], []
        for name, lhs, rhs, drops in patterns():
            if name not in ("udiv-one","sdiv-one","urem-one","srem-one"):
                continue
            self.assertEqual(widths(name), WIDTHS[1:] if name.startswith("s") else WIDTHS)
            for w in widths(name):
                proofs.extend(statements(lhs,rhs,drops,w))
            if drops:
                _, reverse = statements(lhs,rhs,drops,8)
                self.assertEqual(reverse["guard"],["defined",8,0])
                bad.append(dict(dag=dict(reverse,guard=["true"]),samples=[[["poison","00","00"]]]))
        self.assertEqual(len(prove_chunk(proofs)),52)
        for cert in replay(bad,issue(bad)):
            self.assertEqual(cert["status"],"refuted")

    def test_cast_domains(self):
        from itertools import combinations
        from egraph import WIDTHS
        pairs = set(combinations(WIDTHS,2))
        triples = set(combinations(WIDTHS,3))
        rules = list(cast_patterns())
        self.assertEqual(len(rules),33)
        for name, lhs, rhs, _ in rules:
            rows = list(cast_instances(name,lhs,rhs))
            widths = [(ws[0],mid,out) for ws,mid,out,_,_ in rows]
            if name == "ctpop-of-zext":
                self.assertCountEqual(widths, [(w,m,o) for w,m in pairs for o in WIDTHS
                                              if o >= m.bit_length()])
                continue
            if name.startswith(("sitofp-","uitofp-")):
                self.assertCountEqual(widths, [(w,m,o) for w,m in pairs for o in (16,32,64)])
                continue
            if name.endswith("-same") or name == "zext-of-trunc-to-and":
                self.assertTrue(all(w == out for w,mid,out in widths))
            elif name.startswith("hoist-"):
                self.assertTrue(all(mid == out for w,mid,out in widths))
            elif name.endswith("-wide"):
                self.assertTrue(all(w < out < mid for w,mid,out in widths))
            elif name.endswith("-narrow"):
                self.assertTrue(all(out < w < mid for w,mid,out in widths))
            domain = [tuple(sorted(set(ws))) for ws in widths]
            two = name.startswith("hoist-") or name.endswith("-same") or name == "zext-of-trunc-to-and"
            self.assertCountEqual(domain, pairs if two else triples)

    def test_ctpop_sign_extension(self):
        from catalog import Graph
        name, lhs, rhs, _ = next(rule for rule in cast_patterns() if rule[0] == "ctpop-of-zext")
        (src,dst), = [(a,b) for v,m,o,a,b in cast_instances(name,lhs,rhs)
                      if (v,m,o) == ([8],32,8)]
        _, width, args = src[2][0]
        src[2][0] = ("G_SEXT",width,args)
        jobs = [dict(dag=Graph().dag([8],["true"],[pair]),samples=[[["ff","00","00"]]])
                for pair in ((src,dst),(dst,src))]
        for cert in replay(jobs,issue(jobs)):
            self.assertEqual(cert["status"], "refuted")

    def test_cast_values(self):
        from catalog import Graph
        cases = {"ctpop-of-zext": ([8],32,8,["ff"],"08"),
                 "sitofp-of-sext": ([8],32,16,["ff"],"bc00"),
                 "sitofp-of-zext": ([8],32,16,["ff"],"5bf8"),
                 "uitofp-of-zext": ([8],32,16,["ff"],"5bf8"),
                 "sext-of-zext": ([3],8,16,["7"],"0007"),
                 "trunc-of-sext-wide": ([3],16,8,["4"],"fc"),
                 "trunc-of-zext-narrow": ([8],16,3,["fc"],"4"),
                 "hoist-sext-xor": ([3,3],8,8,["4","1"],"fd"),
                 "hoist-trunc-or-const": ([8,3],3,3,["03","4"],"7"),
                 "hoist-zext-or-const": ([3,3],8,8,["3","4"],"07"),
                 "hoist-sext-or-const": ([3,3],8,8,["3","4"],"ff"),
                 "zext-of-trunc-to-and": ([8],3,8,["ff"],"07")}
        for name,lhs,rhs,_ in cast_patterns():
            if name not in cases:
                continue
            ws, mid, out, args, want = cases.pop(name)
            (src,dst), = [(a,b) for v,m,o,a,b in cast_instances(name,lhs,rhs)
                          if (v,m,o) == (ws,mid,out)]
            values = [[x,"0"*len(x),"0"*len(x)] for x in args]
            poison = [["poison",*v[1:]] for v in values]
            for pair in ((src,dst),(dst,src)):
                job = dict(dag=Graph().dag(ws,["true"],[pair]),samples=[values,poison])
                rows = call("evalBatch",[job])[0]["rows"]
                self.assertEqual([r["outputs"] for r in rows],[[[want,want]],[["poison","poison"]]])
        self.assertFalse(cases)

    @real_library_check
    def test_resume_requires_replay_before_publication(self):
        import sqlite3
        import subprocess
        from tempfile import TemporaryDirectory
        from egraph import report
        jobs = list(statements("(G_XOR ?a ?a)", "0", "a", 8))
        fresh = [dict(index=i, dag=d, tier="kernel", axioms=[]) for i,d in enumerate(jobs)]

        def inventory():
            rows = [dict(rule="xor-self", width=8, direction=d, canonicalization=False)
                    for d in ("forward","reverse")]
            return "dump", [], rows, jobs

        with TemporaryDirectory() as tmp, patch("egraph.OUT", Path(tmp)), \
                patch("egraph.inventory", side_effect=inventory), \
                patch("egraph.fold_evidence", return_value={"proofs":[], "witnesses":{}}), \
                patch("candidates.prove_chunk", return_value=fresh) as prove:
            path = Path(tmp)/"egraph.json"
            report()
            saved = path.read_bytes()
            self.assertEqual(prove.call_count, 2)
            report()
            self.assertEqual(prove.call_count, 3)
            self.assertEqual(path.read_bytes(), saved)
            prove.side_effect = subprocess.TimeoutExpired("lean", 180)
            with self.assertRaises(subprocess.TimeoutExpired):
                report()
            self.assertFalse(path.exists())
            prove.side_effect = None
            with sqlite3.connect(Path(tmp)/"history.sqlite3") as db:
                db.execute("UPDATE candidate_v1 SET payload=?", (b"{}",))
            db.close()
            with self.assertRaisesRegex(ValueError,"changed candidate checkpoint"):
                report()
            self.assertFalse(path.exists())

    def test_report_coverage(self):
        jobs = list(statements("(G_XOR ?a ?a)", "0", "a", 8))
        rows = [dict(rule="xor-self", width=8, direction=d, canonicalization=False)
                for d in ("forward","reverse")]
        checks = [dict(row, index=i, dag=jobs[i], tier="kernel", axioms=[])
                  for i,row in enumerate(rows)]
        with patch("egraph.inventory",return_value=("dump",[],rows,jobs)), \
                patch("egraph.fold_evidence", return_value={"proofs":[1]}), \
                patch("egraph.laws", return_value=laws()), \
                patch("egraph.extension_evidence", return_value=extension_evidence()), \
                patch("egraph.trip_evidence", return_value=trip_evidence()), \
                patch("egraph.cast_evidence", return_value=cast_evidence()):
            graph = dict(scope=SCOPE, dump="dump", unsupported=[], foldHooks={"proofs":[1]}, checks=checks, laws=laws(), byteCasts=cast_evidence(),
                         projections=projection_evidence(), extensions=extension_evidence(),
                         integerTrips=trip_evidence(), refuted={ROUNDTRIP: issue(roundtrip_jobs())})
            with self.assertRaisesRegex(ValueError, "wrong e-graph scope"):
                validate(dict(graph, scope="unrestricted"))
            with self.assertRaisesRegex(ValueError, "changed exact extensions"):
                validate(dict(graph, extensions={}))
            with self.assertRaisesRegex(ValueError, "changed projections"):
                validate(dict(graph, projections={}))
            with self.assertRaisesRegex(ValueError, "integer round trips"):
                validate(dict(graph, integerTrips={}))
            with self.assertRaisesRegex(ValueError, "byte casts"):
                validate(dict(graph, byteCasts={}))
            with self.assertRaisesRegex(ValueError, "changed fold evidence"):
                validate(dict(graph, foldHooks={"proofs":[]}))
            with self.assertRaisesRegex(ValueError, "refuted rules"):
                validate(dict(graph, refuted={}))
            with self.assertRaisesRegex(ValueError, "universal"):
                validate(dict(graph, laws={}))
            fresh = [dict(index=i, dag=d, tier="kernel", axioms=[]) for i,d in enumerate(jobs)]
            with patch("egraph.prove",return_value=fresh):
                self.assertEqual(validate(graph, recheck=True), 2)
                witness = dict(guard=True,refines=True,outputs=[["00","00"]])
                for bad in (dict(witness,guard=False),dict(witness,guard=1),
                            dict(witness,refines=False),dict(witness,outputs=[]),
                            dict(witness,outputs=[["poison","poison"]])):
                    with patch("egraph.call", return_value=[dict(rows=[witness]),dict(rows=[bad])]):
                        with self.subTest(bad=bad), self.assertRaisesRegex(ValueError,"defined witness"):
                            validate(graph, recheck=True)
                forged = [dict(checks[0], axioms=["propext"]), checks[1]]
                with self.assertRaisesRegex(ValueError,"changed e-graph proof"):
                    validate(dict(graph, checks=forged), recheck=True)
            for bad in (checks[:1], checks[::-1], checks[:1] + [dict(checks[1], dag=jobs[0])]):
                with self.assertRaises(ValueError):
                    validate(dict(graph, checks=bad))

    def test_direction(self):
        forward, reverse = statements("(G_XOR ?a ?a)", "0", "a", 8)
        jobs = [dict(dag=d, samples=[[["poison","00","00"]]])
                for d in [forward, reverse, dict(reverse,guard=["true"])]]
        rows = [r["rows"][0] for r in call("evalBatch",jobs)]
        self.assertEqual([(r["guard"],r["refines"]) for r in rows],
                         [(True,True),(False,False),(True,False)])
        bad = jobs[-1:]
        cert, = replay(bad, issue(bad))
        self.assertEqual(cert["status"], "refuted")

    def test_compare_and_select_widths(self):
        for name, lhs, rhs, drops in patterns():
            if name not in ("icmp-sge-self", "smin-from-select-slt", "umax-from-select-uge"):
                continue
            jobs = []
            for dag in statements(lhs, rhs, drops, 8):
                sample = [[v,"00","00"] for v in ("80","7f")[:len(dag["inputs"])]]
                jobs.append(dict(dag=dag, samples=[sample]))
            value = {"icmp-sge-self":"1", "smin-from-select-slt":"80", "umax-from-select-uge":"80"}[name]
            for result in call("evalBatch",jobs):
                self.assertEqual(result["rows"][0]["outputs"], [[value,value]])

    def test_select_condition_guard(self):
        for direction, dag in enumerate(statements("(G_SELECT ?c ?a ?a)", "?a", "c", 8)):
            self.assertEqual(dag["inputs"], [1,8])
            rows = [[[c,"0","0"],[a,"00","00"]] for c,a in
                    [("poison","ff"),("1","poison"),("0","01")]]
            result, = call("evalBatch",[dict(dag=dag,samples=rows)])
            self.assertEqual([(r["guard"],r["refines"]) for r in result["rows"]],
                             [(not direction,not direction),(True,True),(True,True)])

    def test_factor_select(self):
        group = [p for p in patterns() if p[0].startswith("select-factor-")]
        self.assertEqual(len(group), 32)
        for name, lhs, rhs, drops in group:
            for d in statements(lhs, rhs, drops, 8):
                self.assertEqual(d["inputs"], [1,8,8,8])
                rows = [[[c,"0","0"],["07","00","00"],[x,"00","00"],[y,"00","00"]]
                        for c,x,y in [("1","03","poison"),("0","poison","03"),
                                      ("poison","03","03"),("0","03","poison")]]
                result, = call("evalBatch",[dict(dag=d,samples=rows)])
                outputs = [r["outputs"][0] for r in result["rows"]]
                self.assertTrue(all(x == y for x,y in outputs))
                self.assertNotIn("poison",outputs[0]+outputs[1])
                self.assertEqual(outputs[2:], [["poison","poison"]]*2)
                if name in ("select-factor-sub","select-factor-sub-r"):
                    self.assertEqual(outputs[0][0], "fc" if name.endswith("-r") else "04")

    def test_factor_signed_bound(self):
        for name, lhs, rhs, drops in patterns():
            if name not in ("factor-smin-smax-id","factor-smax-smin-id"):
                continue
            for dag in statements(lhs,rhs,drops,8):
                rows = [[["80","00","00"],[b,"00","00"]] for b in ("7f","poison")]
                result, = call("evalBatch",[dict(dag=dag,samples=rows)])
                self.assertEqual([r["outputs"] for r in result["rows"]],
                                 [[["80","80"]],[["poison","poison"]]])

    def test_usubsat_left_zero(self):
        for i, dag in enumerate(statements("(G_USUBSAT 0 ?a)", "0", "a", 1)):
            rows = [[[x,"0","0"]] for x in ("0","1","poison")]
            result, = call("evalBatch",[dict(dag=dag,samples=rows)])
            a, b, poison = result["rows"]
            self.assertEqual(a["outputs"], [["0","0"]])
            self.assertEqual(b["outputs"], a["outputs"])
            self.assertEqual(poison["guard"], i == 0)
            self.assertEqual(poison["outputs"], [["poison","0"][::1-2*i]])

    def test_saturation_one_bit(self):
        for op in ("G_SADDSAT","G_UADDSAT","G_SSHLSAT","G_USHLSAT"):
            for dag in statements(f"({op} ?a 0)", "?a", False, 1):
                result, = call("evalBatch",[dict(dag=dag,samples=[[["1","0","0"]]])])
                self.assertEqual(result["rows"][0]["outputs"], [["1","1"]])

    def test_carry_saturation_and_high_product(self):
        from candidates import prove_chunk
        from egraph import WIDTHS
        cases = {"uaddo-carry-from-icmp": (["ff","01"], ["1","00"]),
                 "uaddsat-assoc": (["fe","01","01"], ["ff"]),
                 "umulh-one": (["ff"], ["00"])}
        proofs, bad = [], []
        for name, lhs, rhs, drops in patterns():
            if name not in cases:
                continue
            values, expected = cases.pop(name)
            for w in WIDTHS:
                proofs.extend(statements(lhs,rhs,drops,w))
            for reverse, dag in enumerate(statements(lhs,rhs,drops,8)):
                inputs = [[v,"00","00"] for v in values]
                poison = [["poison","00","00"], *inputs[1:]]
                job = dict(dag=dag,samples=[inputs,poison])
                good, blocked = call("evalBatch",[job])[0]["rows"]
                self.assertEqual(good["outputs"], [[x,x] for x in expected])
                if name == "umulh-one" and reverse:
                    self.assertFalse(blocked["guard"])
                    bad.append(dict(dag=dict(dag,guard=["true"]),samples=[poison]))
                elif not drops:
                    self.assertEqual(blocked["outputs"], [["poison","poison"]]*len(expected))
        self.assertFalse(cases)
        self.assertEqual(len(prove_chunk(proofs)), 42)
        cert, = replay(bad,issue(bad))
        self.assertEqual(cert["status"], "refuted")

    def test_overflow_flag_and_retained_word(self):
        lhs = "(G_USUBO:1 ?a ?b)"
        jobs = [dict(dag=d,samples=[[["00","00","00"],["01","00","00"]]])
                for d in statements(lhs,"(G_ICMP:ult ?a ?b)",False,8)]
        for result in call("evalBatch",jobs):
            self.assertEqual(result["rows"][0]["outputs"], [["1","1"],["ff","ff"]])
        for slot in (0,1):
            op = f"G_UADDO:{slot}"
            for d in statements(f"({op} ?a ?b)",f"({op} ?b ?a)",False,8):
                job = dict(dag=d,samples=[[["ff","00","00"],["01","00","00"]]])
                row, = call("evalBatch",[job])[0]["rows"]
                self.assertEqual(row["outputs"], [["00","00"],["1","1"]][::1-2*slot])

    def test_zero_carry(self):
        from copy import deepcopy
        from candidates import prove_chunk
        cases = {"UADD": ("ff","01","00"), "SADD": ("7f","01","80"),
                 "USUB": ("00","01","ff"), "SSUB": ("80","01","7f")}
        proofs = []
        for op, (x,y,word) in cases.items():
            for slot in (0,1):
                lhs = f"(G_{op}E:{slot} ?a ?b 0)"
                rhs = f"(G_{op}O:{slot} ?a ?b)"
                for dag in statements(lhs, rhs, None, 8):
                    proofs.append(dag)
                    samples = [[[a,"00","00"],[y,"00","00"]] for a in (x,"poison")]
                    row, poison = call("evalBatch",[dict(dag=dag,samples=samples)])[0]["rows"]
                    self.assertEqual(row["outputs"], [[word,word],["1","1"]][::1-2*slot])
                    self.assertEqual(poison["outputs"], [["poison","poison"]]*2)
                    retained = dag["outputs"][1]
                    self.assertEqual(retained[0], retained[1])
                    self.assertEqual(dag["nodes"][retained[0][1]][0], "G_"+op+"E")
                with self.assertRaisesRegex(ValueError,"result slots"):
                    list(statements(lhs, f"(G_{op}O:{1-slot} ?a ?b)", None, 8))
        self.assertEqual(len(prove_chunk(proofs)),16)
        # At i1 a slot swap type-checks. 1 + 1 gives word 0 and carry 1.
        dag, _ = statements("(G_UADDE:0 ?a ?b 0)", "(G_UADDO:0 ?a ?b)", None, 1)
        swapped = deepcopy(dag)
        swapped["outputs"][0][1][2] = 1
        dag["nodes"][0][2][2][2] = "1"
        jobs = [dict(dag=d,samples=[[["1","0","0"]]*2]) for d in (swapped,dag)]
        for cert in replay(jobs,issue(jobs)):
            self.assertEqual(cert["status"],"refuted")

    def test_signed_one_domain(self):
        from egraph import widths
        self.assertEqual(widths("smulo-overflow-one"), (2,3,8,16,32,64))
        self.assertIn(1,widths("umulo-overflow-one"))
        # The bit pattern for one at i1 means -1. Its square overflows.
        dag, _ = statements("(G_SMULO:1 ?a 1)", "0", "a", 1)
        job = dict(dag=dag,samples=[[["1","0","0"]]])
        self.assertEqual(issue([job])["body"]["certificates"][0]["status"], "refuted")

    def test_keep_overflow_slot(self):
        for dag in statements("(G_UADDO:0 ?a ?b)", "(G_ADD ?a ?b)", False, 8):
            sample = [["ff","00","00"],["01","00","00"]]
            result, = call("evalBatch",[dict(dag=dag,samples=[sample])])
            self.assertEqual(result["rows"][0]["outputs"], [["00","00"],["1","1"]])
            self.assertEqual([n[0] for n in dag["nodes"]].count("G_UADDO"), 1)


class Materialization(unittest.TestCase):
    def test_per_use_inputs(self):
        from materialize import couple_reads, Graph
        x, y = ["in",0,32], ["in",1,32]
        first = ("G_ADD",32,[x,y])
        second = ("G_ADD",32,[y,x])
        original = ("G_OR",32,[first,x])
        changed = ("G_OR",32,[x,second])
        bindings, (src, dst) = couple_reads(2, [original,changed])
        self.assertEqual(bindings, [(0,0),(1,0),(0,1)])
        # The same stable register on both reads conceals this difference.
        dag = Graph().dag([32]*3, ["true"], [(src,dst)])
        row = [[f"{v:08x}","00000000","00000000"] for v in (0,1,1)]
        result, = call("evalBatch", [dict(dag=dag,samples=[row])])
        self.assertEqual(result["rows"][0]["outputs"], [["00000001","00000002"]])
        for bad in (first, ("G_OR",32,[first,y])):
            with self.assertRaisesRegex(ValueError, "read count"):
                couple_reads(2, [original,bad])

        shared = ("G_OR",32,[first,first])
        bindings, (tree,) = couple_reads(2, [shared])
        self.assertEqual(bindings, [(0,0),(1,0)])
        self.assertIs(tree[2][0], tree[2][1])

    def test_actual_mir(self):
        from materialize import body, Graph
        before = ["bb.0:", "liveins: $vgpr0", "%a:_(s32) = COPY $vgpr0",
                  "%b:_(s32) = G_CONSTANT i32 16", "%c:_(s32) = G_ADD %a, %b",
                  "$vgpr0 = COPY %c(s32)", "SI_RETURN implicit $vgpr0"]
        _, src = body(before)
        for i, corrupt in [(2,"COPY $vgpr1"), (3,"G_CONSTANT i64 16"), (4,"G_ADD %a, %c"),
                           (4,"nsw G_ADD %a, %b"), (5,"$vgpr1 = COPY %c(s32)")]:
            bad = before.copy()
            bad[i] = bad[i].split(" = ")[0] + " = " + corrupt if i < 5 else corrupt
            with self.assertRaises(ValueError):
                body(bad)
        bad = before.copy()
        bad[3] = bad[3].replace("16","17")
        _, dst = body(bad)
        dag = Graph().dag([32],["true"],[(src,dst)])
        jobs = [dict(dag=dag,samples=[[["00000000","00000000","00000000"]]])]
        cert, = replay(jobs,issue(jobs))
        self.assertEqual(cert["status"], "refuted")
        self.assertEqual(cert["observed"]["outputs"], [["00000010","00000011"]])

    def test_original_bindings(self):
        from materialize import body
        lines = ["bb.0:", "liveins: $vgpr0", "%a:_(s32) = COPY $vgpr0",
                 "%k:_(s32) = G_CONSTANT i32 7", "%t:_(s32) = G_ADD %a, %k",
                 "%r:_(s32) = G_OR %t, %t", "$vgpr0 = COPY %r(s32)", "SI_RETURN implicit $vgpr0"]
        first = dict(id=5, reg="%2", instr=2, uses=1, op="G_ADD", args=[8,1])
        last = dict(id=6, reg="%3", instr=3, uses=1, op="G_OR", args=[5,5])
        row = dict(inputs=[dict(id=8,reg="%0")], constants=[dict(id=1,value="0x7")],
                   original=[first,last], roots=[dict(reg="%3")])
        self.assertEqual(body(lines, row), body(lines))
        for change in [dict(reg="%3"), dict(instr=1), dict(uses=2), dict(uses=True),
                       dict(args=[1,8]), dict(op="G_AND"), dict(flags=["nuw"])]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                body(lines, dict(row, original=[dict(first, **change),last]))
        for change in [dict(original=[last]), dict(original=[last,first]),
                       dict(roots=[dict(reg="%2")]), dict(constants=[dict(id=1,value="0x9")])]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                body(lines, dict(row, **change))

    def test_bad_export(self):
        from materialize import exported
        row = dict(version=3,bb=0,stage="pre-legalizer",triple="amdgpu11.00-amd-amdhsa",
                   profitable=True,refinement=False,blocker="",roots=[dict(original=1,optimized=1,reg="%1")],
                   inputs=[{"id":0,"in":0,"reg":"%0","type":"s32","def":"COPY"}],
                   constants=[],original=[dict(id=1,reg="%1",op="G_ADD",type="s32",args=[0,0])],
                   optimized=[{"id":0,"in":0}])
        for node in (dict(id=0,type="s32",value="0x0"),
                     dict(id=1,type="s32",op="G_ADD",args=[1,0]),
                     dict(id=1,type="s32",value="0x100000000")):
            with self.assertRaises(ValueError):
                list(exported(dict(row,optimized=row["optimized"]+[node]),["$vgpr0"]))

    def test_export_types(self):
        from materialize import exported
        item = {"id":0, "in":0}
        node = dict(id=1,type="s32",op="G_ADD",args=[0,0])
        row = dict(version=3,bb=0,stage="pre-legalizer",triple="amdgpu11.00-amd-amdhsa",
                   profitable=True,refinement=False,blocker="",roots=[dict(original=1,optimized=1,reg="%1")],
                   inputs=[{**item,"reg":"%0","type":"s32","def":"COPY"}],constants=[],
                   original=[dict(node,reg="%1")],optimized=[item,node])
        def decode(**updates):
            return list(exported(dict(row, **updates),["$vgpr0"]))
        src, dst = decode()
        self.assertEqual(src, dst)
        for bad in [dict(bb=False), dict(optimized=[{**node,**item},node]),
                    dict(optimized=[item,dict(node,value="0x0")]),
                    dict(optimized=[item,dict(node,args=[False,0])]),
                    dict(optimized=[{"id":0,"in":False},node]),
                    dict(roots=[dict(row["roots"][0],optimized=True)]),
                    dict(roots=[dict(row["roots"][0],reg="%0")])]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                decode(**bad)

    def test_frame(self):
        from materialize import frame
        before = "name: f\nregisters:       []\nliveins: []\nbody: |\n  OLD\n...\n"
        entry = "  - { id: 7, class: _, preferred-register: '', flags: [  ] }"
        after = before.replace("       []", "\n" + entry).replace("OLD","NEW")
        self.assertEqual(frame(before),frame(after))
        for bad in (after.replace("id: 7","id: 7, extra: true"),
                    after.replace("liveins: []","liveins: [$vgpr1]"),after+"more"):
            self.assertNotEqual(frame(before),frame(bad))

    @real_library_check
    def test_replay_captures(self):
        import tempfile
        from materialize import compare_captures
        with tempfile.TemporaryDirectory() as directory:
            src, dst = [Path(directory)/p for p in ("src","dst")]
            src.write_text("before")
            dst.write_text("before")
            compare_captures([src],[dst])
            with self.assertRaises(ValueError):
                compare_captures([src],[])
            dst.write_text("changed")
            with self.assertRaisesRegex(ValueError,"fresh"):
                compare_captures([src],[dst])

    def test_reject_before_publish(self):
        import tempfile
        import materialize as m

        def capture(paths):
            for p in paths:
                p.write_bytes(b"unverified")

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            files = [root/p.name for p in m.FILES]
            report = root/m.REPORT.name
            for p in [*files, report]:
                p.write_bytes(b"previous")
            with (patch.object(m,"OUT",root), patch.object(m,"FILES",files),
                  patch.object(m,"REPORT",report), patch.object(m,"capture",capture),
                  patch.object(m,"statements",return_value=[([], {})]),
                  patch.object(m,"identity",return_value={}), patch.object(m,"digest",return_value="h"),
                  patch.object(m,"prove",side_effect=[[{"index":0}],[]])):
                with self.assertRaisesRegex(ValueError,"materialization replay"):
                    m.run()
            for p in [*files, report]:
                self.assertEqual(p.read_bytes(), b"previous")
