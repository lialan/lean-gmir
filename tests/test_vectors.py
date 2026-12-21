from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from candidates import prove
from replay import sample
from vectors import feedback, lower, lower_pairs, synthesize, verify
from worker import call
from girs import ops
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


V2, V4 = ops.vec(2,8), ops.vec(4,8)
X, Y = ("var",0), ("var",1)
MIX = ("G_SHUFFLE_VECTOR:3.0.5.3",V4,X,Y)
BUILD = ("G_BUILD_VECTOR",V4,("G_EXTRACT_VECTOR_ELT:3",8,X),
         ("G_EXTRACT_VECTOR_ELT:0",8,X),("G_EXTRACT_VECTOR_ELT:1",8,Y),
         ("G_EXTRACT_VECTOR_ELT:3",8,X))


class Vectors(unittest.TestCase):
    @real_library_check
    def test_joint_replay(self):
        saved = verify([V4,V4], BUILD, MIX)
        self.assertEqual(saved["dag"]["outputs"],
                         [[["in",i,8]] * 2 for i in (3,0,5,3)])
        changed = deepcopy(saved)
        changed["origins"][5] = [1,0]
        with self.assertRaisesRegex(ValueError, "vector evidence"):
            verify([V4,V4], BUILD, MIX, changed)

    def test_permutation(self):
        wrong = ("G_SHUFFLE_VECTOR:3.0.3.5",V4,X,Y)
        dag, _ = lower([V4,V4], BUILD, wrong)
        xs = [sample(8,k) for k in range(8)]
        xs[5] = ["poison","00","00"]
        result, = call("evalBatch",[dict(dag=dag,samples=[xs])])
        row, = result["rows"]
        self.assertFalse(row["refines"])
        self.assertEqual(row["outputs"], [["03","03"],["00","00"],
                                          ["poison","03"],["03","poison"]])

    def test_checked_feedback(self):
        from girs import precond, vector
        src = ("G_INSERT_VECTOR_ELT:1",V2,X,Y)
        xs = [sample(8,3,252,1), ["poison","fc","01"], sample(8,9,240,1)]
        saved = feedback([V2,8],src,X,xs)
        self.assertEqual(saved["env"], ((3,None),9))
        vw, facts, rw = saved["counterexample"]
        self.assertEqual((vw,rw), ((8,8),8))
        self.assertEqual(facts, ((252,1),(240,1,True)))
        self.assertFalse(precond.eval_atom(("def",0),facts,vw,rw))
        self.assertTrue(precond.eval_atom(("def",1),facts,vw,rw))
        self.assertEqual(vector.evaluate(src,[V2,8],saved["env"]), (3,9))
        self.assertEqual(vector.evaluate(X,[V2,8],saved["env"]), (3,None))
        with self.assertRaisesRegex(ValueError,"register masks"):
            feedback([V2,8],src,X,[xs[0],["poison","00","00"],xs[2]])
        with self.assertRaisesRegex(ValueError,"inconclusive"):
            feedback([V2,8],X,src,xs)
        for key in ("counterexample","env","request"):
            with self.assertRaisesRegex(ValueError,"changed vector feedback"):
                feedback([V2,8],src,X,xs,dict(saved,**{key:None}))
        damaged = deepcopy(saved)
        damaged["evidence"]["body"]["certificates"][0]["witness"][0][0] = "01"
        with self.assertRaisesRegex(ValueError,"corrupt"):
            feedback([V2,8],src,X,xs,damaged)

    def test_synthesis(self):
        # The source reads Y only in the second lane. The target now
        # requires Y to be defined in the first lane as well.
        mix = ("G_SHUFFLE_VECTOR:0.3",V2,X,Y)
        src, dst = ("G_XOR",V2,mix,mix), ("G_XOR",V2,Y,Y)
        a = sample(8,1)
        xs = [a,a,["poison","00","00"],a]
        valid, stats, rejected = synthesize([V2,V2],src,dst,[(0,0,True)]*2,[xs])
        self.assertEqual(stats["counterexamples"], 1)
        self.assertEqual(stats["pruned_by_cex"], 1)
        self.assertEqual(rejected[0]["env"], ((1,1),(None,1)))
        (pred, saved), = valid
        self.assertEqual(pred, (("def",1),))
        self.assertEqual(saved["dag"]["guard"], ["and",["defined",8,2],["defined",8,3]])
        verify([V2,V2],src,dst,saved,defined=1)
        with self.assertRaisesRegex(ValueError,"inconclusive"):
            feedback([V2,V2],src,dst,xs,defined=1)

    def test_four_lane_guard(self):
        dag, _ = lower([V4,V4],BUILD,MIX,defined=0)
        samples = [[sample(8,1)] * 8 for _ in range(9)]
        for i in range(8):
            samples[i][i] = ["poison","00","00"]
        result, = call("evalBatch", [dict(dag=dag, samples=samples)])
        self.assertEqual([row["guard"] for row in result["rows"]], [False]*4 + [True]*5)

    def test_four_lane_synthesis(self):
        mix = ("G_SHUFFLE_VECTOR:0.5.6.7",V4,X,Y)
        src, dst = ("G_XOR",V4,mix,mix), ("G_XOR",V4,Y,Y)
        xs = [sample(8,1)] * 8
        xs[4] = ["poison","00","00"]
        valid, stats, rejected = synthesize([V4,V4],src,dst,[(0,0,True)]*2,[xs])
        self.assertEqual(len(rejected), 1)
        self.assertEqual(stats["unknown"], 0)
        (pred, saved), = valid
        self.assertEqual(pred, (("def",1),))
        verify([V4,V4],src,dst,saved,defined=1)

    def test_inconclusive_search(self):
        # Identical samples alone cannot prove that two registers agree.
        xs = [sample(8,0)] * 4
        valid, stats, rejected = synthesize([V2,V2],X,Y,[(0,0)]*2,[xs])
        self.assertEqual((valid,rejected), ([],[]))
        self.assertEqual((stats["unknown"],stats["pruned_by_cex"]), (1,0))

    def test_shared_scalar(self):
        src = ("G_INSERT_VECTOR_ELT:1",V2,("G_BUILD_VECTOR",V2,X,X),Y)
        dst = ("G_BUILD_VECTOR",V2,X,Y)
        self.assertEqual(verify([8,8],src,dst)["dag"]["inputs"], [8,8])

    def test_shared_arithmetic(self):
        a = ("G_ADD",V2,X,Y)
        src = ("G_CONCAT_VECTORS",V4,a,a)
        dst = ("G_SHUFFLE_VECTOR:0.1.0.1",V4,a,a)
        dag = verify([V2,V2],src,dst)["dag"]
        self.assertEqual(len(dag["nodes"]), 2)
        self.assertEqual(dag["outputs"][:2], dag["outputs"][2:])

    def test_integer_reductions(self):
        jobs = []
        for op in ("ADD","MUL","AND","OR","XOR","SMAX","SMIN","UMAX","UMIN"):
            reduction = ("G_VECREDUCE_"+op,8,X)
            lanes = [("G_EXTRACT_VECTOR_ELT:"+str(i),8,X) for i in range(4)]
            acc = lanes[0]
            for lane in lanes[1:]:
                acc = ("G_"+op,8,acc,lane)
            dag, _ = lower([V4],reduction,acc)
            self.assertEqual(dag["outputs"],[[["n",2,0]]*2])
            jobs.append(dag)
        self.assertEqual(len(prove(jobs)),9)
        for expr in [("G_VECREDUCE_ADD",16,X), ("G_VECREDUCE_FADD",8,X)]:
            with self.assertRaises(ValueError):
                lower([V4],expr,expr)

    def test_select_conditions(self):
        mask = ("var",2)
        src = ("G_SELECT",V2,mask,X,Y)
        poison = ["poison","00","00"]
        a, b = sample(8,10), sample(8,11)
        for ty, bits, expected in [(1,[1],["0a","poison"]),
                                   (ops.vec(2,1),[1,0],["0a","0b"])]:
            def lane(i):
                index = "G_EXTRACT_VECTOR_ELT:"+str(i)
                cond = mask if ty == 1 else (index,1,mask)
                return ("G_SELECT",8,cond,(index,8,X),(index,8,Y))
            dst = ("G_BUILD_VECTOR",V2,lane(0),lane(1))
            dag, _ = lower([V2,V2,ty],src,dst)
            values = [a,poison,poison,b] + [sample(1,i) for i in bits]
            result, = call("evalBatch",[dict(dag=dag,samples=[values])])
            self.assertEqual(result["rows"][0]["outputs"],[[x,x] for x in expected])
        for ty in [8,ops.vec(2,8),ops.vec(4,1)]:
            with self.assertRaises(ValueError):
                lower([V2,V2,ty],src,src)

    def test_dynamic_indices(self):
        poison = ["poison","00","00"]
        jobs = []
        for iw in (1,2,3):
            n = 1 << iw
            vec = ops.vec(n,8)
            xs = [sample(8,k+1) for k in range(n)]
            xs[1] = poison
            for insert in (False,True):
                e = (("G_INSERT_VECTOR_ELT",vec,X,("var",2),Y) if insert
                     else ("G_EXTRACT_VECTOR_ELT",8,X,Y))
                dag, _ = lower([vec,iw,8],e,e)
                jobs.append(dag)
                samples = [xs+[sample(iw,i),sample(8,42)] for i in range(n)]
                samples.append(xs+[["poison","0","0"],sample(8,42)])
                results, = call("evalBatch",[dict(dag=dag,samples=samples)])
                for i, row in enumerate(results["rows"]):
                    if i == n:
                        expected = [poison] * (n if insert else 1)
                    elif insert:
                        expected = xs[:i] + [sample(8,42)] + xs[i+1:]
                    else:
                        expected = [xs[i]]
                    self.assertEqual(row["outputs"],[[x[0],x[0]] for x in expected])
                for wrong in (iw+1,8):
                    with self.assertRaisesRegex(ValueError,"index domain"):
                        lower([vec,wrong,8],e,e)
        self.assertEqual(len(prove(jobs)),6)

    def test_narrow_indices(self):
        jobs = []
        for iw in (1,2):
            limit = 1 << iw
            for n in range(limit+1,9):
                v = ops.vec(n,8)
                prefix = ("G_EXTRACT_SUBVECTOR:0",ops.vec(limit,8),X)
                read = ("G_EXTRACT_VECTOR_ELT",8,X,Y)
                short = ("G_EXTRACT_VECTOR_ELT",8,prefix,Y)
                insert = ("G_INSERT_VECTOR_ELT",v,X,("var",2),Y)
                widths = [v,iw,8]
                jobs.append(lower(widths,read,short)[0])
                with self.assertRaisesRegex(ValueError,"index domain"):
                    lower(widths,insert,insert)
                with self.assertRaisesRegex(ValueError,"index domain"):
                    lower(widths,insert,insert,defined=2)
                changed = ("G_INSERT_SUBVECTOR:0",v,X,
                           ("G_INSERT_VECTOR_ELT",ops.vec(limit,8),prefix,("var",2),Y))
                dag, _ = lower(widths,insert,changed,defined=1)
                jobs.append(dag)
                xs = [sample(8,j) for j in range(n)]
                samples = [xs+[sample(iw,j),sample(8,42)] for j in range(limit)]
                samples.append(xs+[["poison","0","0"],sample(8,42)])
                a,b = call("evalBatch",[dict(dag=d,samples=samples) for d in jobs[-2:]])
                for j,(r,t) in enumerate(zip(a["rows"],b["rows"],strict=True)):
                    value = xs[j][0] if j < limit else "poison"
                    self.assertEqual(r["outputs"],[[value,value]])
                    self.assertEqual(t["guard"],j < limit)
                    if j < limit:
                        expected = xs[:j]+[sample(8,42)]+xs[j+1:]
                        self.assertEqual(t["outputs"],[[x[0]]*2 for x in expected])
        self.assertEqual(len(prove(jobs)),20)

    def test_remainder_indices(self):
        jobs = []
        for iw in (32,64):
            for n in (3,5,7):
                v = ops.vec(n,8)
                for d in (1,n-1,n,n+1):
                    idx = ("G_UREM",iw,Y,("const",iw,d))
                    for expr in (("G_EXTRACT_VECTOR_ELT",8,X,idx),
                                 ("G_INSERT_VECTOR_ELT",v,X,("var",2),idx)):
                        if d > n:
                            with self.assertRaisesRegex(ValueError,"index domain"):
                                lower([v,iw,8],expr,expr)
                            continue
                        dag, _ = lower([v,iw,8],expr,expr)
                        jobs.append(dag)
                        xs = [sample(8,j) for j in range(n)]
                        values = [0,n-1,n,(1 << iw)-1]
                        samples = [xs+[sample(iw,j),sample(8,42)] for j in values]
                        result, = call("evalBatch",[dict(dag=dag,samples=samples)])
                        for j,row in zip(values,result["rows"],strict=True):
                            i = j % d
                            expected = [xs[i]] if expr[1] == 8 else xs[:i]+[sample(8,42)]+xs[i+1:]
                            self.assertEqual(row["outputs"],[[x[0]]*2 for x in expected])
        self.assertEqual(len(prove(jobs)),36)

    def test_target_width_indices(self):
        jobs = []
        poison = ["poison","00","00"]
        for iw in (32,64):
            for k, n in ((1,2),(2,4),(3,8)):
                v = ops.vec(n,8)
                lanes = [sample(8,j) for j in range(n)]
                lanes[0] = poison
                for raw, idx in [(iw,("G_AND",iw,Y,("const",iw,n-1))),
                                 (k,("G_ZEXT",iw,Y))]:
                    src = ("G_INSERT_VECTOR_ELT",v,X,("var",2),idx)
                    read = ("G_EXTRACT_VECTOR_ELT",8,X,idx)
                    for expr in (src,read):
                        dag, _ = lower([v,raw,8],expr,expr)
                        jobs.append(dag)
                        indices = [sample(raw,(1<<raw)-n+j) for j in range(n)]
                        indices.append(["poison",*sample(raw,0)[1:]])
                        samples = [lanes+[value,sample(8,42)] for value in indices]
                        result, = call("evalBatch",[dict(dag=dag,samples=samples)])
                        for j,row in enumerate(result["rows"]):
                            if j == n:
                                expected = [poison] * (n if expr == src else 1)
                            elif expr == src:
                                expected = lanes[:j] + [sample(8,42)] + lanes[j+1:]
                            else:
                                expected = [lanes[j]]
                            self.assertEqual(row["outputs"],[[x[0]]*2 for x in expected])
        self.assertEqual(len(prove(jobs)),24)

    def test_wide_index_bounds(self):
        for raw, idx in [(32,Y), (32,("G_AND",32,Y,("const",32,4))),
                         (3,("G_ZEXT",32,Y))]:
            for expr in (("G_EXTRACT_VECTOR_ELT",8,X,idx),
                         ("G_INSERT_VECTOR_ELT",V4,X,("var",2),idx)):
                with self.assertRaisesRegex(ValueError,"index domain"):
                    lower([V4,raw,8],expr,expr)

    @real_library_check
    def test_damaged_scalarization(self):
        from unittest.mock import patch
        from girs import vector
        original = vector.Lanes._of
        def damaged(lanes, expr):
            result = original(lanes,expr)
            if expr != root:
                return result
            if expr[0] == "G_VECREDUCE_ADD":
                return (result[0][2],)
            if expr[0] == "const":
                return (("const",8,0),)
            return result[::-1]
        with patch.object(vector.Lanes,"_of",damaged):
            for root in (X, ("const",8,1), ("G_SUB",V4,X,Y),
                         ("G_SELECT",V4,("var",2),X,Y), ("G_VECREDUCE_ADD",8,X)):
                with self.subTest(root=root), self.assertRaisesRegex(ValueError,"lane expansion"):
                    lower([V4,V4,1],root,root)

    @real_library_check
    def test_damaged_inputs(self):
        from unittest.mock import patch
        from girs import vector
        original = vector.Lanes.__init__
        def damaged(lanes, widths):
            original(lanes,widths)
            getattr(lanes,field).reverse()
        with patch.object(vector.Lanes,"__init__",damaged):
            for field in ("var_lanes","origin","svw"):
                with self.subTest(field=field), self.assertRaisesRegex(ValueError,"lane bindings"):
                    lower([V2,ops.vec(2,16)],X,X)

    def test_compress(self):
        passthrough = ("var",2)
        jobs = []
        for n in range(2,6):
            ty = ops.vec(n,8)
            widths = [ty,ops.vec(n,1),ty]
            expr = ("G_VECTOR_COMPRESS",ty,X,Y,passthrough)
            dag, _ = lower(widths,expr,expr)
            jobs.append(dag)
            xs = [sample(8,j) for j in range(n)]
            ps = [sample(8,16+j) for j in range(n)]
            rows, expected = [], []
            for bits in range(1 << n):
                mask = [(bits >> j) & 1 for j in range(n)]
                rows.append(xs + [sample(1,m) for m in mask] + ps)
                kept = [x for x,m in zip(xs,mask) if m]
                expected.append([[x[0]]*2 for x in kept + ps[len(kept):]])
            reply, = call("evalBatch",[dict(dag=dag,samples=rows)])
            self.assertEqual([r["outputs"] for r in reply["rows"]],expected)
        self.assertEqual(len(prove(jobs)),4)
        expr = ("G_VECTOR_COMPRESS",V2,X,Y,passthrough)
        widths = [V2,ops.vec(2,1),V2]
        xs = [sample(8,3),sample(8,5),sample(1,1),["poison","0","0"],
              sample(8,7),sample(8,9)]
        saved = feedback(widths,X,expr,xs)
        self.assertEqual(saved["env"],((3,5),(1,None),(7,9)))
        for invalid in ([V2,1,V2],[V2,V2,V2],[V2,ops.vec(2,1),V4]):
            with self.assertRaisesRegex(ValueError,"signature"):
                lower(invalid,expr,expr)

    def test_compress_rewrites(self):
        jobs = []
        for n in range(2,6):
            ty = ops.vec(n,8)
            for bits in range(1 << n):
                mask = [(bits >> j) & 1 for j in range(n)]
                cond = ("G_BUILD_VECTOR",ops.vec(n,1),*(("const",1,m) for m in mask))
                src = ("G_VECTOR_COMPRESS",ty,X,cond,Y)
                selected = [j for j,m in enumerate(mask) if m]
                indices = selected + list(range(n+len(selected),2*n))
                dst = ("G_SHUFFLE_VECTOR:"+ops.mask_attr(indices),ty,X,Y)
                jobs.append(lower([ty,ty],src,dst)[0])
        self.assertEqual(len(prove(jobs)),60)

    @real_library_check
    def test_damaged_compress(self):
        from unittest.mock import patch
        from girs import vector
        def damaged(lanes, info, w, ws, attr, args):
            v, mask, fill = args
            return vector._v_compress(lanes,info,w,ws,attr,[v,mask,fill[::-1]])
        with patch.dict(vector._VECTOR,G_VECTOR_COMPRESS=damaged):
            expr = ("G_VECTOR_COMPRESS",V2,X,Y,("var",2))
            with self.assertRaisesRegex(ValueError,"compression"):
                lower([V2,ops.vec(2,1),V2],expr,expr)

    @real_library_check
    def test_damaged_extract(self):
        from unittest.mock import patch
        from girs import vector
        def damaged(lanes, info, w, ws, attr, args):
            chain, = vector._v_extract_elt(lanes,info,w,ws,attr,args)
            return (chain[-1],)
        expr = ("G_EXTRACT_VECTOR_ELT",8,X,Y)
        with patch.dict(vector._VECTOR, G_EXTRACT_VECTOR_ELT=damaged):
            with self.assertRaisesRegex(ValueError,"lane expansion"):
                lower([V2,1],expr,expr)

    @real_library_check
    def test_damaged_insert(self):
        from unittest.mock import patch
        from girs import vector
        def damaged(lanes, info, w, ws, attr, args):
            return vector._v_insert_elt(lanes,info,w,ws,attr,args)[::-1]
        with patch.dict(vector._VECTOR, G_INSERT_VECTOR_ELT=damaged):
            for iw, idx in [(1,Y), (32,("G_AND",32,Y,("const",32,1)))]:
                expr = ("G_INSERT_VECTOR_ELT",V2,X,("var",2),idx)
                with self.subTest(iw=iw), self.assertRaisesRegex(ValueError,"insert lane expansion"):
                    lower([V2,iw,8],expr,expr)

    def test_indexed_rewrite(self):
        # Inserting a lane and reading it back refines to the inserted value.
        index = ("var",2)
        indices = [(1,index)]
        for iw in (32,64):
            indices.extend([(iw,("G_AND",iw,index,("const",iw,1))),
                            (1,("G_ZEXT",iw,index))])
        jobs = []
        for raw, idx in indices:
            src = ("G_EXTRACT_VECTOR_ELT",8,("G_INSERT_VECTOR_ELT",V2,X,Y,idx),idx)
            jobs.append(lower([V2,8,raw],src,Y)[0])
        proofs = prove(jobs)
        self.assertEqual(len(proofs),5)
        self.assertEqual(prove(jobs),proofs)

    @real_library_check
    def test_damaged_routing(self):
        from unittest.mock import patch
        from girs import vector
        for expr in [MIX, BUILD, ("G_CONCAT_VECTORS",ops.vec(8,8),X,Y),
                     ("G_EXTRACT_VECTOR_ELT:1",8,X),
                     ("G_INSERT_VECTOR_ELT:1",V4,X,("const",8,2)),
                     ("G_EXTRACT_SUBVECTOR:2",V2,X),
                     ("G_INSERT_SUBVECTOR:0",V4,X,("G_EXTRACT_SUBVECTOR:2",V2,Y))]:
            op = expr[0].partition(":")[0]
            original = vector._VECTOR[op]
            def damaged(lanes, info, w, ws, attr, args):
                result = original(lanes, info, w, ws, attr, args)
                return result[::-1] if len(result) > 1 else args[0][:1]
            with self.subTest(op=op), patch.dict(vector._VECTOR,{op:damaged}):
                with self.assertRaisesRegex(ValueError,"lane routing"):
                    lower([V4,V4],expr,expr)

    def test_build_trunc(self):
        src = ("G_BUILD_VECTOR_TRUNC",V2,X,Y)
        dst = ("G_BUILD_VECTOR",V2,("G_TRUNC",8,X),("G_TRUNC",8,Y))
        dag, _ = lower([16,16],src,dst)
        self.assertEqual(len(prove([dag])),1)
        xs = [sample(16,0xabcd),["poison","0000","0000"]]
        result, = call("evalBatch",[dict(dag=dag,samples=[xs])])
        self.assertEqual(result["rows"][0]["outputs"],[["cd"]*2,["poison"]*2])
        for widths in [[8,8],[16,32]]:
            with self.assertRaises(ValueError):
                lower(widths,src,src)

    def test_unmerge_parts(self):
        def part(w,j):
            return (ops.make_key("G_UNMERGE_VALUES",None,j),w,X)
        jobs = []
        for w,n in [(4,8),(8,4),(16,2),(V2,2)]:
            for i in range(n):
                if w == V2:
                    expected = ("G_EXTRACT_SUBVECTOR:"+str(i*2),V2,X)
                else:
                    grouped = X if w == 8 else ("G_BITCAST:r",ops.vec(n,w),X)
                    expected = ("G_EXTRACT_VECTOR_ELT:"+str(i),w,grouped)
                dag, _ = lower([V4],part(w,i),expected)
                jobs.append(dag)
                self.assertTrue(all(a == b for a,b in dag["outputs"]))
            with self.assertRaises(ValueError):
                lower([V4],part(w,n),part(w,n))
        self.assertEqual(len(prove(jobs)),16)
        for key in ("G_UNMERGE_VALUES#-1","G_UNMERGE_VALUES#1#0","G_UNMERGE_VALUES:x"):
            with self.assertRaises(ValueError):
                lower([V4],(key,8,X),(key,8,X))
        for w in (3,12,32):
            with self.assertRaises(ValueError):
                lower([V4],part(w,0),part(w,0))

        with self.assertRaisesRegex(ValueError,"scalar result budget"):
            lower([ops.vec(2,128)],part(1,0),part(1,0))

    @real_library_check
    def test_damaged_unmerge(self):
        from unittest.mock import patch
        from girs import vector
        original = vector.Lanes._of
        def wrong_slot(lanes, expr):
            if expr[0] == "G_UNMERGE_VALUES#1":
                expr = ("G_UNMERGE_VALUES",*expr[1:])
            return original(lanes,expr)
        with patch.object(vector.Lanes,"_of",wrong_slot):
            for w in (4,8,16,V2):
                expr = ("G_UNMERGE_VALUES#1",w,X)
                with self.subTest(w=w), self.assertRaisesRegex(ValueError,"regroup"):
                    lower([V4],expr,expr)

    def test_regroup(self):
        halves = ops.vec(2,16)
        split = ("G_BITCAST:r",V4,X)
        packed = ("G_BITCAST:r",halves,split)
        dag, _ = lower([halves],split,split)
        self.assertEqual(dag["nodes"],[["G_UNMERGE_VALUES",[8,8],[["in",j,16]]] for j in range(2)])
        self.assertEqual(dag["outputs"],[[["n",j,k]]*2 for j in range(2) for k in range(2)])
        xs = [sample(16,0x1234),["poison","0000","0000"]]
        result, = call("evalBatch",[dict(dag=dag,samples=[xs])])
        self.assertEqual(result["rows"][0]["outputs"],[[x,x] for x in ("34","12","poison","poison")])
        jobs = [lower([halves],packed,X)[0]]
        # Packing makes the entire word poison if any of its lanes is poison.
        wide = ("G_BITCAST:r",halves,X)
        unpacked = ("G_BITCAST:r",V4,wide)
        jobs.append(lower([V4],unpacked,X)[0])
        self.assertEqual(len(prove(jobs)),2)
        bad = [sample(8,1),["poison","00","00"],sample(8,2),sample(8,3)]
        observed = feedback([V4],X,unpacked,bad)
        self.assertEqual(observed["env"], ((1,None,2,3),))
        feedback([V4],X,unpacked,bad,observed)

    def test_regroup_order(self):
        from unittest.mock import patch
        from girs import vector
        regroup = vector._regroup
        def damaged(src, wa, wb):
            return regroup(src[::-1],wa,wb)[::-1]
        with patch.object(vector,"_regroup",damaged):
            for source, target in [(32,V4),(V4,32)]:
                expr = ("G_BITCAST:r",target,X)
                with self.assertRaisesRegex(ValueError,"regroup"):
                    lower([source],expr,expr)
        for source, target in [(V4,16),(ops.vec(3,8),ops.vec(2,12)),(V4,V4)]:
            expr = ("G_BITCAST:r",target,X)
            with self.assertRaises(ValueError):
                lower([source],expr,expr)

    def test_unsupported(self):
        for expr in [("G_SHUFFLE_VECTOR:3.u.5.3",V4,X,Y),
                     ("G_SHUFFLE_VECTOR:3.0.5.8",V4,X,Y),
                     ("G_SHUFFLE_VECTOR:3.0.5.3#1",V4,X,Y),
                     ("G_SHUFFLE_VECTOR:3.0.5.3",V4,X,("var",False)),
                     ("G_SHUFFLE_VECTOR:3.0.5.3",V4,X,("var",-1)),
                     ("G_EXTRACT_SUBVECTOR:0",V2,X),
                     ("G_IMPLICIT_DEF",V4), ("G_BITCAST:r",V4,X),
                     ("G_INSERT_VECTOR_ELT",V4,X,("var",2),("var",3))]:
            with self.subTest(expr=expr), self.assertRaises(ValueError):
                lower([V4,V4,8,8], expr, MIX)

    def test_integer_lanes(self):
        from generic import probes, probe_literals
        from catalog import bits
        jobs, expected = [], []
        for op, ins, outs, xs, values in probes():
            if (len(outs) != 1 or probe_literals(op) or op.startswith("F") and not op.startswith("FSH")
                    or op in ("SITOFP","UITOFP","IS_FPCLASS:64","MERGE_VALUES","EXTRACT:4","INSERT:4")):
                continue
            w, = outs
            args = [("var",i) for i in range(len(ins))]
            src = ("G_"+op,ops.vec(2,w),*args)
            def lane(j):
                return ("G_"+op,w,*(("G_EXTRACT_VECTOR_ELT:"+str(j),width,a)
                                    for width,a in zip(ins,args,strict=True)))
            dst = ("G_BUILD_VECTOR",ops.vec(2,w),lane(0),lane(1))
            dag, _ = lower([ops.vec(2,width) for width in ins],src,dst)
            samples = [sample(width,x) for width,x in zip(ins,xs,strict=True) for _ in range(2)]
            samples[1][0] = "poison"
            jobs.append(dict(dag=dag,samples=[samples]))
            expected.append([[bits(w,values[0])]*2,["poison"]*2])
        self.assertEqual(len(jobs),54)
        for result, want in zip(call("evalBatch",jobs),expected,strict=True):
            self.assertEqual(result["rows"][0]["outputs"],want)
        self.assertEqual(len(prove([job["dag"] for job in jobs])),len(jobs))

    def test_compare_lanes(self):
        from unittest.mock import patch
        from girs import vector
        original = vector.Lanes._of
        def changed(lanes,expr):
            if expr[0] == "G_ICMP:slt":
                expr = ("G_ICMP:ult",*expr[1:])
            return original(lanes,expr)
        src = ("G_ICMP:slt",ops.vec(2,1),X,Y)
        dst = ("G_ICMP:ult",ops.vec(2,1),X,Y)
        with patch.object(vector.Lanes,"_of",changed), self.assertRaisesRegex(ValueError,"lane expansion"):
            lower([V2,V2],src,dst)
        xs = [sample(8,x) for x in (0,128,0,1)]
        evidence = feedback([V2,V2],src,dst,xs)
        self.assertEqual(evidence["env"], ((0,128),(0,1)))
        for key in ("G_ICMP:", "G_ICMP:bad", "G_SEXT_INREG:03", "G_SEXT_INREG:8", "G_SHL:1"):
            with self.subTest(key=key), self.assertRaises(ValueError):
                lower([V2,V2],(key,V2,X) if "SEXT" in key else (key,V2,X,Y),X)

    def test_overflow_lanes(self):
        jobs = []
        mask = ops.vec(2,1)
        for op, x, y, expected in [("UADDO",255,1,0),("SADDO",127,1,128),
                                   ("USUBO",0,1,255),("SSUBO",128,1,127),
                                   ("UMULO",128,2,0),("SMULO",64,2,128)]:
            name = "G_"+op
            value, flag = (name,V2,X,Y), (name+"#1",mask,X,Y)
            wrapped = ("G_"+op[1:4],V2,X,Y)
            if op == "UADDO":
                carry = ("G_ICMP:ult",mask,wrapped,X)
            elif op == "USUBO":
                carry = ("G_ICMP:ult",mask,X,Y)
            else:
                carry = flag
            dag, _ = lower_pairs([V2,V2],[(wrapped,value),(carry,flag)])
            jobs.append(dag)
            nodes = [i for i,n in enumerate(dag["nodes"]) if n[0] == name]
            self.assertEqual(len(nodes),2)
            self.assertEqual([b for _,b in dag["outputs"]],
                             [["n",i,j] for j in (0,1) for i in nodes])
            xs = [sample(8,x),["poison","00","00"],sample(8,y),sample(8,y)]
            result, = call("evalBatch",[dict(dag=dag,samples=[xs])])
            self.assertEqual(result["rows"][0]["outputs"],
                             [[x,x] for x in (f"{expected:02x}","poison","1","poison")])
        self.assertEqual(len(prove(jobs)),6)

    def test_bad_overflow_slots(self):
        mask = ops.vec(2,1)
        for key, t in [("G_SADDO#-1",mask),("G_SADDO#2",mask),("G_SADDO#1",V2),
                       ("G_SADDO",mask),("G_SADDO#1#1",mask),("G_SADDO#01",mask)]:
            expr = (key,t,X,Y)
            with self.subTest(key=key), self.assertRaises(ValueError):
                lower([V2,V2],expr,expr)
        for outputs in ([],[(X,X),(X,("G_UADDO#1",mask,X,Y))],[(X,X)]*33):
            with self.assertRaises(ValueError):
                lower_pairs([V2,V2],outputs)

    def test_swapped_overflow_flag(self):
        mask = ops.vec(2,1)
        total = ("G_UADDO",V2,X,Y)
        carry = ("G_UADDO#1",mask,X,Y)
        swapped = ("G_SHUFFLE_VECTOR:1.0",mask,carry,carry)
        dag, _ = lower_pairs([V2,V2],[(total,total),(carry,swapped)])
        xs = [sample(8,x) for x in (255,0,1,1)]
        from worker import issue, replay
        jobs = [dict(dag=dag,samples=[xs])]
        cert, = replay(jobs,issue(jobs))
        self.assertEqual(cert["status"],"refuted")
        self.assertEqual(cert["witness"],xs)

    def test_division_lanes(self):
        jobs = []
        for prefix, d, q, r in [("G_U",3,"53","00"),("G_S",253,"02","ff")]:
            divisor = ("G_BUILD_VECTOR",V2,("const",8,d),("const",8,2))
            div = (prefix+"DIV",V2,X,divisor)
            rem = (prefix+"REM",V2,X,divisor)
            together = (prefix+"DIVREM",V2,X,divisor)
            rest = (prefix+"DIVREM#1",V2,X,divisor)
            dag, _ = lower_pairs([V2],[(div,together),(rem,rest)])
            jobs.append(dag)
            nodes = [i for i,n in enumerate(dag["nodes"]) if n[0] == together[0]]
            self.assertEqual(len(nodes),2)
            self.assertEqual([b for _,b in dag["outputs"]],
                             [["n",i,j] for j in (0,1) for i in nodes])
            xs = [sample(8,249),["poison","00","00"]]
            row, = call("evalBatch",[dict(dag=dag,samples=[xs])])
            self.assertEqual(row["rows"][0]["outputs"],[[v,v] for v in (q,"poison",r,"poison")])
        self.assertEqual(len(prove(jobs)),2)

    def test_hidden_division_trap(self):
        def build(x):
            return ("G_BUILD_VECTOR",V2,("const",8,3),("const",8,x))

        for op in ("G_SDIV","G_SREM","G_UDIV","G_UREM","G_SDIVREM","G_UDIVREM","G_SDIVREM#1"):
            for x, y in [(X,build(0)), (X,Y)] + ([(X,build(255)),(build(128),build(255))]
                                                 if op.startswith("G_S") else []):
                first = ("G_EXTRACT_VECTOR_ELT:0",8,(op,V2,x,y))
                with self.subTest(op=op,x=x,y=y), self.assertRaisesRegex(ValueError,"divisor"):
                    lower([V2,V2],first,first)
        ok = ("G_SDIV",V2,build(129),build(255))
        lower([V2],ok,ok)
        for op in ("G_SDIV#1","G_UDIVREM#2","G_UDIVREM#01"):
            expr = (op,V2,X,build(2))
            with self.assertRaises(ValueError):
                lower([V2],expr,expr)
