"""Expand vectors, integral pointers and poison flags to scalar SSA."""
from mir import ASSERTIONS, COPIES, DIVFIX, GUARD_ARITY, MINMAX3, Unsupported, array, conjunction, expect


REDUCTIONS = {"G_VECREDUCE_"+op: "G_"+op for op in
              "ADD MUL AND OR XOR SMIN SMAX UMIN UMAX".split()}


def shape(t):
    return t if isinstance(t, tuple) else (1,t)


def count(n):
    # Scalable shapes use one symbolic lane. Horizontal operations must
    # never consume this projection.
    return 1 if isinstance(n, str) else n


def lanes(name, n):
    return [name] if count(n) == 1 else [f"{name}[{i}]" for i in range(n)]


def expand_guard(g, inputs):
    if g == ["true"]:
        return g
    atoms = []
    while True:
        term = g[1] if g[0] == "and" else g
        op, *args = term
        if op not in GUARD_ARITY:
            raise Unsupported("guard " + op)
        array(args, GUARD_ARITY[op])
        count = 2 if op in ("masks","ult","udivfits","sdivfits") else 1
        names = args[:count]
        expect(all(x in inputs for x in names), "unknown guard input")
        expect(all(inputs[x] == inputs[names[0]] for x in names), "guard type mismatch")
        n, _ = shape(inputs[names[0]])
        for refs in zip(*(lanes(x,n) for x in names), strict=True):
            atoms.append([op,*refs,*args[count:]])
        if g[0] != "and":
            break
        g = g[2]
    return conjunction(atoms)


def expand_side(statements, inputs, returns, pointers, objects, paired_ext=None):
    values = {x:(shape(t), lanes(x,shape(t)[0])) for x,t in inputs.items()}
    out = []
    bounds = {}
    # Lane permutations and splats retain scalar references, so they also
    # retain the originating object's identity across both rewrite sides.
    origins = {ref:ref for x in pointers for ref in values[x][1]}

    def read(a):
        if isinstance(a, list):
            return (1,a[1]), [a]
        return values[a]

    def emit(op, widths, args):
        if len(out) >= 64:
            raise Unsupported("too many scalar instructions")
        # Widen the private names until they cannot collide with an input.
        x = f"%node{len(out)}"
        while x in inputs:
            x += "_"
        out.append([x,op,widths,args])
        return [x if not i else f"{x}.{i}" for i in range(len(widths))]

    def indexed(insert, groups, index, iw, w, bound):
        # The width, AND mask, unsigned remainder or zero extension bounds
        # every defined index. A poison index poisons each select.
        v = groups[0]
        if insert and 1 << iw < len(v):
            raise Unsupported("index type cannot represent every lane")
        # Out-of-range indices poison the result, including every lane of
        # an insertion. Keep this local to the operation, not a rewrite guard.
        valid = None
        if bound > len(v):
            size = ["lit", iw, f"{len(v):0{(iw+3)//4}x}"]
            valid, = emit("G_ICMP:ult", [1], [index, size])
            bound = len(v)

        def checked(ref):
            return ref if valid is None else emit("require", [w], [valid, ref])[0]

        def select(j, x, y):
            literal = ["lit", iw, f"{j:0{(iw+3)//4}x}"]
            bit, = emit("G_ICMP:eq", [1], [index, literal])
            result, = emit("G_SELECT", [w], [bit, x, y])
            return result

        if insert:
            return [[checked(select(j,groups[1][0],old)) for j,old in enumerate(v)]]
        # One equality must hold for any defined index. Keep a select
        # even when the bound is one, to propagate poison.
        result = v[0]
        for j in reversed(range(bound)):
            result = select(j, v[j], result)
        return [[checked(result)]]

    def flagged(op, flags, w, iw, args):
        unary = op in ("G_TRUNC", "G_ZEXT", "G_UITOFP", "G_FNEG", "G_FABS", "G_FPEXT", "G_FPTRUNC")
        expect(len(args) == (1 if unary else 2), "flagged operand count")
        a, b = args[0], args[-1]
        zero = ["lit", iw, "0" * ((iw+3)//4)]

        def scalar(name, bits, *xs):
            return emit(name, [bits], list(xs))[0]

        if op in ("G_PTR_ADD", "G_PTRMASK"):
            value = scalar("G_ADD" if op == "G_PTR_ADD" else "G_AND", w, a, b)
        else:
            value = scalar(op, w, *args)
        result = value
        for flag in flags:
            if flag in ("nnan", "ninf"):
                # Check both sides of a conversion. A finite operand can overflow.
                allowed = 1023 ^ (3 if flag == "nnan" else 516)
                valid = f"G_IS_FPCLASS:{allowed}"
                ok = scalar(valid, 1, a)
                if op in ("G_FPEXT", "G_FPTRUNC"):
                    ok = scalar("G_AND", 1, ok, scalar(valid, 1, value))
            elif flag == "inbounds":
                if not isinstance(a, str) or a not in origins:
                    raise Unsupported("inbounds needs a tracked pointer live-in")
                base, _, lane = origins[a].partition("[")
                objects.add(base)
                suffix = "[" + lane if lane else ""
                ok = scalar("within", 1, a, value, base+".lo"+suffix, base+".hi"+suffix)
            elif op == "G_PTR_ADD":
                # For a negative signed offset, unsigned carry is required.
                _, carry = emit("G_UADDO", [w,1], args)
                sign = scalar("G_ICMP:slt", 1, b, zero) if flag == "nusw" else ["lit",1,"0"]
                ok = scalar("G_ICMP:eq", 1, carry, sign)
            elif op in ("G_ADD", "G_SUB", "G_MUL"):
                kind = "U" if flag == "nuw" else "S"
                _, overflow = emit("G_"+kind+op[2:]+"O", [w,1], args)
                ok = scalar("G_ICMP:eq", 1, overflow, ["lit",1,"0"])
            elif op in ("G_TRUNC", "G_ASHR", "G_LSHR", "G_SHL"):
                if op == "G_TRUNC":
                    back = scalar("G_SEXT" if flag == "nsw" else "G_ZEXT", iw, value)
                else:
                    inverse = "G_SHL" if flag == "exact" else (
                        "G_ASHR" if flag == "nsw" else "G_LSHR")
                    back = scalar(inverse, iw, value, b)
                ok = scalar("G_ICMP:eq", 1, a, back)
            elif op in ("G_SDIV", "G_UDIV"):
                rem = scalar(op[:3]+"REM", iw, a, b)
                ok = scalar("G_ICMP:eq", 1, rem, zero)
            elif flag == "nneg":
                ok = scalar("G_ICMP:sge", 1, a, zero)
            elif flag == "samesign":
                ok = scalar("G_ICMP:sge", 1, scalar("G_XOR", iw, a, b), zero)
            elif flag == "disjoint":
                ok = scalar("G_ICMP:eq", 1, scalar("G_AND", iw, a, b), zero)
            else:
                raise Unsupported(flag + " " + op)
            result = scalar("require", w, ok, result)
        if op in ("G_PTR_ADD", "G_PTRMASK") and isinstance(a, str) and a in origins:
            origins[result] = origins[a]
        return result

    def regroup(xs, src, dst):
        # Little-endian lane zero occupies the least significant bits. Keep
        # merges local so poison reaches exactly the overlapping output lanes.
        m, iw = src
        n, w = dst
        if isinstance(m, str) or isinstance(n, str):
            raise Unsupported("scalable bitcast with lane regrouping")
        expect(m * iw == n * w, "bitcast size")
        if iw == w:
            return xs
        if iw % w == 0:
            return [v for x in xs for v in emit("G_UNMERGE_VALUES", [w]*(iw//w), [x])]
        if w % iw or w//iw > 8:
            raise Unsupported("bitcast requires aligned groups of up to eight lanes")
        k = w//iw
        return [emit("G_MERGE_VALUES", [w], xs[i:i+k])[0] for i in range(0,m,k)]

    def instruction(op, results, args):
        *flags, op = op.split()
        types, groups = zip(*(read(a) for a in args), strict=True)
        n,w = results[0]
        if any(isinstance(m, str) for m,_ in (*types, *results)):
            if op.startswith(("G_VECREDUCE_", "G_SHUFFLE_VECTOR", "G_BUILD_VECTOR",
                              "G_INSERT", "G_EXTRACT", "G_CONCAT_VECTORS", "G_VECTOR_COMPRESS",
                              "G_UNMERGE_VALUES", "G_MERGE_VALUES", "G_STEP_VECTOR")):
                raise Unsupported("non-pointwise scalable operation " + op)
        kind, _, imm = op.partition(":")
        if kind in ASSERTIONS:
            expect(types == ((n,w),) and len(results) == 1, "assertion type mismatch")
            # Keep the condition local to the result, even for intermediate
            # definitions and target-side assertions. Never strengthen pre.
            k = int(imm)
            values = []
            for a in groups[0]:
                if kind == "G_ASSERT_SEXT":
                    back, = emit(f"G_SEXT_INREG:{k}", [w], [a])
                else:
                    mask = (1 << k)-1 if kind == "G_ASSERT_ZEXT" else (1 << w)-k
                    back, = emit("G_AND", [w], [a, ["lit", w, f"{mask:0{(w+3)//4}x}"]])
                ok, = emit("G_ICMP:eq", [1], [a, back])
                result, = emit("require", [w], [ok, a])
                if isinstance(a, str) and a in origins:
                    origins[result] = origins[a]
                values.append(result)
            return [values]
        if op in MINMAX3:
            expect(not flags and len(results) == 1 and types == ((n,w),)*3, "min/max3 signature")
            binary = MINMAX3[op]
            return [[emit(binary, [w], [emit(binary, [w], [a,b])[0], c])[0]
                     for a,b,c in zip(*groups, strict=True)]]
        if op in COPIES:
            expect(len(results) == len(args) == 1, "copy arity")
            if op == "G_BITCAST" and types[0] != (n,w):
                return [regroup(groups[0], types[0], (n,w))]
            expect(types[0] == (n,w), "copy type")
            return groups
        if op == "G_UNMERGE_VALUES" and types[0][0] != 1:
            expect(len(args) == 1 and len(results) >= 2 and
                   all(t == (n,w) for t in results), "vector unmerge results")
            expect(n == 1 or types[0][1] == w, "subvector element width")
            xs = regroup(groups[0], types[0], (n * len(results), w))
            return [xs[i:i+n] for i in range(0, len(xs), n)]
        if op in ("G_UMULL", "G_SMULL"):
            expect(len(results) == 1 and len(args) == 2 and types[0] == types[1]
                   and types[0][0] == n and w == 2 * types[0][1], "widening multiply shape")
            ext = "G_ZEXT" if op == "G_UMULL" else "G_SEXT"
            return [[emit("G_MUL", [w], [emit(ext,[w],[x])[0] for x in row])[0]
                     for row in zip(*groups, strict=True)]]
        if op.startswith(("G_EXTRACT_SUBVECTOR:", "G_INSERT_SUBVECTOR:")):
            insert = op.startswith("G_INSERT")
            index = op.split(":")[1]
            expect(index.isdecimal() and len(index) <= 3 and len(results) == 1 and
                   len(args) == 1 + insert, "subvector signature")
            start = int(index)
            size, elem = types[-1] if insert else (n,w)
            total = n if insert else types[0][0]
            expect(elem == w == types[0][1] and 1 < size and start + size <= total
                   and start % size == 0 and (not insert or types[0] == (n,w)), "subvector range")
            if not insert:
                return [groups[0][start:start+size]]
            return [groups[0][:start] + groups[1] + groups[0][start+size:]]
        if op in ("G_INTTOPTR", "G_PTRTOINT"):
            expect(len(results) == len(args) == 1 and types[0][0] == n, "pointer cast shape")
            if types[0][1] == w:
                return groups
            op = "G_TRUNC" if types[0][1] > w else "G_ZEXT"
        if op == "G_SPLAT_VECTOR":
            expect(len(results) == len(args) == 1 and n != 1 and
                   types[0][0] == 1 and types[0][1] >= w, "splat shape")
            x, = groups[0]
            if types[0][1] > w:
                x, = emit("G_TRUNC", [w], [x])
            return [[x]*count(n)]
        if op in ("G_BUILD_VECTOR","G_BUILD_VECTOR_TRUNC"):
            expect(len(results) == 1 and n > 1 and len(args) == n and
                   all(t == types[0] and t[0] == 1 for t in types), "build shape")
            if op == "G_BUILD_VECTOR_TRUNC":
                expect(types[0][1] > w, "expected narrowing build")
                return [[emit("G_TRUNC",[w],g)[0] for g in groups]]
            expect(types[0][1] == w, "build width")
            return [[g[0] for g in groups]]
        if op == "G_CONCAT_VECTORS":
            expect(len(results) == 1 and len(args) >= 2 and types[0][0] > 1 and
                   all(t == types[0] for t in types) and types[0][1] == w and
                   n == len(args)*types[0][0], "concat shape")
            return [[a for group in groups for a in group]]
        if op.startswith("G_SHUFFLE_VECTOR:"):
            mask = op.split(":")[1].split(".")
            expect(len(results) == 1 and len(args) == 2 and types[0] == types[1] and
                   types[0][0] > 1 and types[0][1] == w and n == len(mask) and n > 1 and
                   all(i == "undef" or (i.isdigit() and len(i) <= 3) for i in mask), "shuffle shape")
            pool = groups[0] + groups[1]
            expect(all(int(i) < len(pool) for i in mask if i != "undef"), "shuffle index")
            # Like region_vector, use poison for an undefined mask lane.
            # An independent G_IMPLICIT_DEF operand retains its own semantics.
            if "undef" in mask:
                zero = ["lit", w, "0" * ((w+3)//4)]
                poison, = emit("require", [w], [["lit", 1, "0"], zero])
            return [[poison if i == "undef" else pool[int(i)] for i in mask]]
        if op in ("G_EXTRACT_VECTOR_ELT","G_INSERT_VECTOR_ELT"):
            insert = op == "G_INSERT_VECTOR_ELT"
            expect(len(results) == 1 and len(args) == (3 if insert else 2) and
                   types[0][0] > 1 and types[-1][0] == 1 and types[0][1] == w and
                   (types[0] == (n,w) and types[1] == (1,w) if insert else n == 1),
                   "element shape")
            index = groups[-1][0]
            if not isinstance(index, list):
                iw = types[-1][1]
                return indexed(insert,groups,index,iw,w,bounds.get(args[-1],1 << iw))
            i = int(index[2],16)
            if i >= types[0][0]:
                raise Unsupported("out-of-range vector index")
            if not insert:
                return [[groups[0][i]]]
            result = groups[0].copy()
            result[i] = groups[1][0]
            return [result]
        if op in REDUCTIONS:
            expect(results == [(1,w)] and len(args) == 1 and types[0][0] > 1 and
                   types[0][1] == w, "reduction shape")
            acc, *rest = groups[0]
            for x in rest:
                acc, = emit(REDUCTIONS[op], [w], [acc,x])
            return [[acc]]

        if n != 1 and (op.startswith(("G_INTRINSIC","G_EXTRACT:","G_INSERT:")) or
                       op in ("G_UNMERGE_VALUES","G_MERGE_VALUES","G_EXTRACT","G_INSERT")):
            raise Unsupported("vector " + op)
        expect(all(m == n for m,_ in results), "result lane mismatch")
        for i,(m,_) in enumerate(types):
            scalar = (op == "G_SELECT" and i == 0) or (op in DIVFIX and i == 2)
            expect(m == n or (scalar and m == 1), "operand lane mismatch")
        if op == "G_PTRMASK" and types[1][1] < w:
            # Preserve descriptor bits outside the address space's index.
            pad = (1 << w) - (1 << types[1][1])
            mask, = emit("G_ZEXT", [w], groups[1])
            padded, = emit("G_OR", [w], [mask, ["lit", w, f"{pad:0{(w+3)//4}x}"]])
            return [emit("G_AND", [w], [groups[0][0], padded])]
        if flags or op in ("G_PTR_ADD", "G_PTRMASK"):
            expect(len(results) == 1, "flagged result count")
            return [[flagged(op, flags, w, types[0][1], list(row))
                     for row in zip(*groups, strict=True)]]
        rows = [emit(op,[v for _,v in results],[g[i] if len(g)>1 else g[0] for g in groups])
                for i in range(count(n))]
        return list(zip(*rows, strict=True))

    for x,op,ws,args in statements:
        if op == "G_IMPLICIT_DEF":
            expect(not args and len(ws) == 1, "implicit definition")
            n,w = shape(ws[0])
            values[x] = (n,w), [emit(op,[w],[])[0] for _ in range(count(n))]
            continue
        expect(args, "missing operands")
        results = [shape(t) for t in ws]
        if op == "G_ANYEXT":
            # GMIR.paddedMask, maskedAnyExt and rotateAnyExt allow arbitrary fills
            # only when every use ignores the high bits.
            expect(len(args) == len(ws) == 1, "anyext shape")
            (n, width), _ = read(args[0])
            expect(n == results[0][0] and width < results[0][1], "anyext width")

            def low_trunc(kind, sizes):
                return (kind == "G_TRUNC" and len(sizes) == 1 and n == 1
                        and isinstance(sizes[0], int) and sizes[0] <= width)

            def ignores_fill(dest, kind, widths, operands):
                if kind == "G_SEXT_INREG:1" and widths == ws and operands == [x]:
                    return True
                if low_trunc(kind, widths):
                    return True
                if kind in ("G_OR", "G_XOR", "G_AND") and dest not in returns:
                    uses = [(k, ws) for _, k, ws, refs in statements if dest in refs]
                    if uses and all(low_trunc(*use) for use in uses):
                        return True
                if kind == "G_AND" and n == 1 and len(operands) == 2:
                    mask = operands[1] if operands[0] == x else operands[0]
                    return (isinstance(mask, list) and mask[:2] == ["lit", results[0][1]]
                            and int(mask[2], 16) < 1 << width)
                if kind in ("G_ROTL", "G_ROTR") and len(widths) == 1:
                    lanes, bits = shape(widths[0])
                    return (lanes == n == 1 and bits.bit_count() == 1 and
                            bits.bit_length() - 1 <= width and len(operands) == 2 and
                            operands[0] != x and operands[1] == x)
                return (kind == "G_OR" and width == 48 and results == [(1,64)] and
                        operands == [x, ["lit",64,"ffff000000000000"]])

            users = [stmt for stmt in statements if x in stmt[3]]
            if x == paired_ext and not users:
                # Same single terminal extension on each side. For every target
                # fill the source can choose that fill. Compare the low payloads.
                expect(n == 1, "expected scalar extension")
            elif x in returns or not users or not all(ignores_fill(*user) for user in users):
                raise Unsupported("observable G_ANYEXT")
            op = "G_ZEXT"
        groups = instruction(op,results,args)
        # Only use bounds from scalar definitions checked by the DAG decoder.
        if results[0][0] == 1:
            if op == "G_ZEXT" and len(args) == 1:
                bounds[x] = 1 << read(args[0])[0][1]
            if op in ("G_AND","G_UREM") and len(args) == 2 and isinstance(args[1],list):
                value = int(args[1][2],16)
                if op == "G_AND" or value:
                    bounds[x] = value + (op == "G_AND")
        for i,(t,refs) in enumerate(zip(results,groups,strict=True)):
            values[x if not i else f"{x}.{i}"] = t,list(refs)
    outputs = [read(a) for a in returns]
    # A shuffle may select no lanes of an implicit vector. Only discard
    # choices with no scalar consumer or return, never assign them a value.
    if any(op == "G_IMPLICIT_DEF" for _, op, _, _ in out):
        used = {a for _, _, _, args in out for a in args if isinstance(a, str)}
        used.update(a for _, refs in outputs for a in refs if isinstance(a, str))
        out = [s for s in out if s[1] != "G_IMPLICIT_DEF" or s[0] in used]
    return out, outputs


def expand(obj, pointers, ptr_out):
    inputs = dict(obj["inputs"])
    expect(len(inputs) == len(obj["inputs"]), "duplicate input")
    shapes = {shape(t)[0] for t in inputs.values()}
    for side in ("source", "target"):
        shapes.update(shape(t)[0] for _,_,ws,_ in obj[side] for t in ws)
    vectors = shapes - {1}
    scalable = any(isinstance(n, str) for n in vectors)
    if scalable and len(vectors) != 1:
        raise Unsupported("expected one scalable vector shape")
    objects = set()
    def terminal(side, ref):
        types = dict(inputs)
        for x, op, ws, args in obj[side]:
            if x == ref and op == "G_ANYEXT" and len(args) == 1 and isinstance(args[0], str):
                return types.get(args[0])
            if len(ws) == 1:
                types[x] = ws[0]

    left = right = None
    if len(obj["outputs"]) == 1:
        a, b = obj["outputs"][0]
        width = terminal("source", a)
        if isinstance(width, int) and width == terminal("target", b):
            left, right = a, b
    source, src = expand_side(obj["source"], inputs, [a for a,_ in obj["outputs"]], pointers, objects, left)
    target, dst = expand_side(obj["target"], inputs, [b for _,b in obj["outputs"]], pointers, objects, right)
    for x in pointers:
        if x in objects:
            inputs[x+".lo"] = inputs[x+".hi"] = inputs[x]
    flat = []
    for x,t in inputs.items():
        n,w = shape(t)
        flat.extend([a,w] for a in lanes(x,n))
    if len(flat) > 16:
        raise Unsupported("more than 16 scalar inputs")
    types, outputs = [], []
    for ((n,w), a), (t,b) in zip(src,dst,strict=True):
        expect((n,w) == t, "live-out type mismatch")
        types.append([n,w])
        outputs.extend([s,d] for s,d in zip(a,b,strict=True))
    layout = dict(inputs=[[x,*shape(t)] for x,t in inputs.items()], outputs=types)
    if scalable:
        if any(n == 1 for n,_ in types):
            raise Unsupported("expected scalable live-outs")
        layout["scalable"] = int(next(iter(vectors)).split()[-1])
    if pointers or ptr_out:
        layout.update(pointer_inputs=pointers, pointer_outputs=ptr_out)
    return dict(inputs=flat, source=source, target=target, guard=expand_guard(obj["guard"], inputs),
                outputs=outputs), layout
