"""Portable evidence for a single rewrite. Replay never invokes search."""
import bisect
from functools import cache
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import bitwise
import float_proof
import indexed
import frozen
import library_cache
import models
import pairs
import region_convert
import special
import traps
import words
from dependencies import checker_files
from mir import INTRINSIC, Invalid, Unsupported, conditions, evaluate, group_inputs, is_partial, read_rewrite, parse, sample
from verdict import equivalence
from worker import HEADER, LIBRARIES, LIBRARY_LIMIT, ROOT, call, canonical, digest, run_tree, toolchain


def dependencies():
    """Read every file that decides whether a certificate is valid."""
    return dict(header=HEADER, lean=toolchain(), files=checker_files())


@cache
def checker():
    """One process reads the toolchain and the checker sources once."""
    return dependencies()


@cache
def checker_digest():
    return digest(checker())


@cache
def capabilities():
    return call("capabilities", [])["checked"]


def high_product(nodes, pair, single):
    op, widths, args = nodes[pair[1]]
    if (op != "G_UNMERGE_VALUES" or widths != [32,32] or pair[2] != 1 or args[0][0] != "n"):
        return False
    high, _, operands = nodes[single[1]]
    if high not in (INTRINSIC+"mulhi.i24", INTRINSIC+"mulhi.u24"):
        return False
    product, _, factors = nodes[args[0][1]]
    if product == high.replace("mulhi.", "mul."):
        return factors == operands
    if product != "G_MUL":
        return False
    extension = "G_SEXT" if high.endswith(".i24") else "G_ZEXT"
    for factor, original in zip(factors, operands, strict=True):
        if factor[0] != "n":
            return False
        cast, _, xs = nodes[factor[1]]
        if cast != extension or xs[0][0] != "n" or nodes[xs[0][1]] != ["G_TRUNC",[24],[original]]:
            return False
    return True


def local_step(nodes, src, dst):
    if src == dst:
        return "sameValue"
    if src[0] == dst[0] == "n":
        for pair, single in ((src,dst),(dst,src)):
            if high_product(nodes, pair, single):
                return "sameValue"
            op, ws, args = nodes[pair[1]]
            if op in ("G_SITOFP","G_UITOFP") and args[0][0] == "n":
                ext, _, xs = nodes[args[0][1]]
                direct = nodes[single[1]]
                if ext == "G_ZEXT" and direct == ["G_UITOFP",ws,xs]:
                    return "convertZeroExtended" if op == "G_SITOFP" else "convertExtended"
                if ext == "G_SEXT" and op == "G_SITOFP" and direct == [op,ws,xs]:
                    return "convertExtended"
            if op in ("G_UDIVREM","G_SDIVREM"):
                projected = op[:3] + ("REM" if pair[2] else "DIV")
                if nodes[single[1]] == [projected,ws[:1],args]:
                    return "sameValue"
    if src[0] != "n":
        return None
    op, widths, args = nodes[src[1]]
    if len(widths) != 1:
        return None
    w, = widths
    if op in ("G_FNEG","G_FABS") and args[0][0] == "n":
        inner, _, xs = nodes[args[0][1]]
        if inner == "G_FNEG":
            if op == "G_FNEG" and dst == xs[0]:
                return "doubleNeg"
            if op == "G_FABS" and dst[0] == "n" and nodes[dst[1]] == [op,widths,xs]:
                return "absNeg"
    neutral = {"G_ADD":0, "G_SUB":0, "G_OR":0, "G_XOR":0, "G_AND":(1 << w)-1, "G_MUL":1}
    if op in neutral:
        lit = ["lit", w, format(neutral[op], f"0{(w+3)//4}x")]
        if args == [dst, lit]:
            return "neutralRight"
        if op != "G_SUB" and args == [lit, dst]:
            return "neutralLeft"
    return None


AC_OPS = {"G_ADD": "add", "G_MUL": "mul", "G_AND": "and", "G_OR": "or", "G_XOR": "xor"}


def refine_expr(nodes, src, dst):
    """Prove refinement through strict binary operations and poison checks."""
    if src == dst:
        return "sameValue _"
    # A constant stride can fold inside a larger address expression.
    # Lean checks the product by definitional equality in either direction.
    for expr, lit in ((src, dst), (dst, src)):
        if expr[0] == "n" and lit[0] == "lit":
            op, widths, args = nodes[expr[1]]
            if op == "G_MUL" and all(a[0] == "lit" for a in args):
                product = int(args[0][2], 16) * int(args[1][2], 16)
                if product % (1 << widths[0]) == int(lit[2], 16):
                    return "sameValue _"
    if src[0] != "n":
        return None
    op, _, args = nodes[src[1]]
    if op == "require":
        if dst[0] == "n":
            target, _, other = nodes[dst[1]]
            if target == "require" and args[0] == other[0]:
                if inner := refine_expr(nodes, args[1], other[1]):
                    return f"refineCheck _ ({inner})"
        if inner := refine_expr(nodes, args[1], dst):
            return f"dropCheck _ ({inner})"
        if name := disjoint_sum(nodes, args, dst):
            return f"Flags.{name} _ _"
    if op in (*AC_OPS, "G_SUB") and dst[0] == "n" and nodes[dst[1]][0] == op:
        left, right = nodes[dst[1]][2]
        if op in AC_OPS and args == [right, left]:
            return f"refineEq ({AC_OPS[op]}Comm _ _)"
        a = refine_expr(nodes, args[0], left)
        b = refine_expr(nodes, args[1], right)
        if a and b:
            return f"refineBin .{op[2:].lower()} ({a}) ({b})"
    return None


def disjoint_sum(nodes, args, dst):
    """`disjoint G_OR a b` refines `G_ADD a b` and `G_XOR a b`. Return the theorem of GMIR/Flags.lean."""
    check, value = args
    if any(r[0] != "n" for r in (check, value, dst)):
        return None
    (test, _, sides), (op, _, pair), (target, _, other) = (nodes[r[1]] for r in (check, value, dst))
    if op != "G_OR" or other != pair or test != "G_ICMP:eq" or sides[0][0] != "n" or sides[1][0] != "lit":
        return None
    if int(sides[1][2], 16) or nodes[sides[0][1]][0] != "G_AND" or nodes[sides[0][1]][2] != pair:
        return None
    return {"G_ADD": "disjointAdd", "G_XOR": "disjointXor"}.get(target)


def bit_equality(nodes, src, dst):
    for a,b,reverse in ((src,dst,False), (dst,src,True)):
        if a[0] != "n":
            continue
        op, widths, args = nodes[a[1]]
        other = nodes[b[1]] if b[0] == "n" else None
        term = None
        if op == "G_MUL" and args[1][0] == "lit" and other and other[0] == "G_SHL":
            x,k = other[2]
            if (args[0] == x and k[0] == "lit" and int(k[2],16) < widths[0]
                    and int(args[1][2],16) == 1 << int(k[2],16)):
                term = "mulShift _ _ _ (by decide) (by decide)"
        if op == "G_UBFX" and args[1][0] == args[2][0] == "lit" and int(args[1][2],16) == 0:
            x, size = args[0], int(args[2][2],16)
            if b == x and size == widths[0]:
                term = "fullField _"
            elif other and other[0] == "G_AND" and other[2][1][0] == "lit":
                mask = int(other[2][1][2],16)
                if other[2][0] == x and mask == (1 << size)-1:
                    term = f"lowField _ {size} _ (by decide)"
                elif b == x and mask < 1 << size:
                    term = f"lowFieldMasked _ {size} _ (by decide)"
        if term:
            return f"Eq.symm ({term})" if reverse else term


def reverse_neutral(nodes, src, dst):
    step = local_step(nodes, dst, src)
    if step in ("neutralLeft", "neutralRight"):
        return "introduceN" + step[1:]


def congruence_steps(dag):
    # Intern typed applications bottom up, retaining result slots.
    # Different classes say nothing about whether the values can differ.
    classes, ids, factors = {}, [], []

    def key(ref):
        kind, i, slot = ref
        return (kind, ids[i], slot) if kind == "n" else tuple(ref)

    for op, widths, args in dag["nodes"]:
        # Flatten only the same single-result operation. Retain duplicates.
        parts = []
        for ref in args:
            if op in AC_OPS and ref[0] == "n" and dag["nodes"][ref[1]][0] == op:
                parts.extend(factors[ref[1]])
            else:
                parts.append(key(ref))
        if op in AC_OPS:
            parts.sort()
        operands = tuple(parts)
        factors.append(operands)
        ids.append(classes.setdefault((op, tuple(widths), operands), len(classes)))
    return [local_step(dag["nodes"], s, t) or ("commuteCongr" if key(s) == key(t) else None)
            or ("bitEquality" if bit_equality(dag["nodes"], s, t) else None)
            or reverse_neutral(dag["nodes"], s, t)
            or ("refineExpr" if refine_expr(dag["nodes"], s, t) else None)
            for s, t in dag["outputs"]]


def atoms(guard, h="hg"):
    if guard[0] != "and":
        yield guard, h
        return
    pair = f"(Bool.and_eq_true_iff.mp {h})"
    yield guard[1], pair + ".1"
    yield from atoms(guard[2], pair + ".2")


def trials(widths, guard):
    # These rows only propose witnesses. The kernel checks the exact assignment.
    def binding(w, n):
        mask = (1 << w)-1
        def hx(v):
            return format(v & mask, f"0{(w+3)//4}x")
        if n is None:
            return ["poison", hx(0), hx(0)]
        return [hx(n), hx(~n), hx(n)]

    for n in (0, 1, -1, 17, None):
        yield [binding(w, n) for w in widths]
    for delta in (0, -1):
        yield [binding(w, (1 << (w-1)) + delta) for w in widths]
    # All-ones is a quiet NaN. A signaling payload detects conversions
    # that preserve numerical values while changing observable bits.
    signaling = {16: 0x7c01, 32: 0x7f800001, 64: 0x7ff0000000000001}
    for i,w in enumerate(widths):
        values = [1, -1, 1 << (w-1), None]
        if w in signaling:
            values.append(signaling[w])
        for n in values:
            yield [binding(v, n if j == i else 0) for j,v in enumerate(widths)]

        # Twice the signed maximum overflows signed multiplication alone.
        if w >= 3 and len(widths) > 1:
            yield [binding(v, (1 << (w-1))-1 if j == i else 2) for j,v in enumerate(widths)]

    known = [a for a, _ in atoms(guard) if a[0] == "knownbits"]
    if known:
        # Try both extreme completions of all known bits together.
        for high in (False, True):
            row = [binding(w, 0) for w in widths]
            for _, w, i, z, o in known:
                row[i] = binding(w, ~int(z,16) if high else int(o,16))
            yield row

        # Known bits constrain a defined value but still admit poison.
        for _, w, i, z, o in known:
            row = [binding(v, 0) for v in widths]
            row[i] = ["poison", z, o]
            yield row

    # Satisfy a disjointness guard while allowing other pairs to overlap.
    for atom, _ in atoms(guard):
        if atom[0] == "masks" and not atom[4]:
            for i in atom[2:4]:
                yield [binding(w, 0 if j == i else 1) for j,w in enumerate(widths)]

    # Probe guard boundaries, including values absent from the generic rows.
    candidates = [set() for _ in widths]
    for a, _ in atoms(guard):
        op = a[0]
        if op in ("srange", "urange"):
            candidates[a[2]].update(int(v,16) for v in a[3:])
        elif op == "ranges":
            candidates[a[2]].update(int(v,16) - i%2 for i,v in enumerate(a[3]))
        elif op == "signbits":
            candidates[a[2]].update([-(1 << (a[1]-a[3])), (1 << (a[1]-a[3]))-1])
        elif op == "align":
            candidates[a[2]].add(int(a[3],16)+1)
        elif op == "fpclasses":
            w = a[1]
            f = {16:10,32:23,64:52}[w]
            sign = 1 << (w-1)
            inf = sign - (1 << f)
            examples = (inf+1, inf+(1 << (f-1)), sign+inf, sign+(1 << f), sign+1,
                        sign, 0, 1, 1 << f, inf)
            candidates[a[2]].update(v for i,v in enumerate(examples) if a[3] & (1 << i))
        elif op == "powerof2":
            candidates[a[2]].add(2)
    if any(candidates):
        ordered = [sorted(c) or [0] for c in candidates]
        for i in range(max(map(len, ordered))):
            yield [binding(w, ns[i % len(ns)]) for w, ns in zip(widths, ordered, strict=True)]

    # Ask Lean for a value allowed by the mask that need not be zero.
    # This only proposes a row. Evaluation still checks the entire guard.
    for atom, _ in atoms(guard):
        if atom[0] != "required":
            continue
        _, w, i, mask = atom
        zero = binding(w,0)
        query = dict(width=w, lhs=[mask,zero[0]], rhs=zero[1:])
        result, = call("implies", [query])
        if result == {"status":"proved"}:
            continue
        if result.get("status") != "refuted" or "value" not in result:
            raise RuntimeError("inconclusive mask query")
        row = [binding(v,0) for v in widths]
        row[i] = [result["value"], *query["lhs"]]
        yield row


def families(dag):
    # Generate only closed terms from validated widths. This list is separate
    # from the fixed consumer schedules and is never used for deployment.
    widths = set(dag["inputs"])
    for _, results, _ in dag["nodes"]:
        widths.update(results)
    terms = []
    for w in sorted(set(dag["inputs"])):
        terms.extend([f"logic {w}", f"[carryRule {w}]", f"countRules {w}",
                      f"disjointFolds {w}", f"moreFolds {w}",
                      f"[minMax {w} false, minMax {w} true, selectXor {w}, cmpXor {w}, "
                      f"productCmp {w} true, productCmp {w} false, "
                      f"selectCmp {w} true, selectCmp {w} false]"])
        if w > 1:
            terms.extend([f"booleanRules {w} (by decide)", f"[doubleAdd {w} (by decide)]"])
    if len(widths) == 2:
        k, w = sorted(widths)
        terms.extend([f"casts {k} {w} (by decide)", f"truncFolds {k} {w} (by decide)"])
        if w == 2*k:
            terms.append(f"fieldRules {k}")
    if len(widths) == 3:
        k, v, w = sorted(widths)
        terms.extend([f"[truncRule {w} {v} {k} (by decide), splitTrunc {w} {v} {k} (by decide)]",
                      f"narrowFolds {w} {v} {k} (by decide)"])
    return terms


def specialization_query(dag):
    terms = families(dag)
    return terms and statement(dag) + f"""
#eval do
  let groups : List (List Checked) := [{", ".join(terms)}]
  let matchesGoal := fun c : Checked => c.rule.json == rewrite.json
  let hit := groups.zipIdx.findSome? fun (group, i) =>
    (List.findIdx? matchesGoal group).map fun j => [i,j]
  IO.println (Lean.toJson hit).compress
"""


def specialize(queries, hits, traces):
    """Resolve registry queries in premise order, sharing one Lean invocation."""
    for (i, k, _), (lines, error) in zip(queries, bounded_cases([q[2] for q in queries]), strict=True):
        # Some instructions require a guard to decode. Only a derived
        # premise may be discarded here. Never hide an invalid original.
        if k and error and ("invalid GMIR DAG" in error or "invalid gfx1100 DAG" in error):
            event(traces[i], "specialization", "ineligible", "weaker guard cannot decode this DAG")
            continue
        if error:
            if not exhausted(error):
                raise RuntimeError("Lean specialization failed: " + error[:1200])
            event(traces[i], "specialization", "budget", "Lean budget exhausted")
        elif (match := json.loads(lines[-1])) is not None:
            hits.setdefault(i, dict(specialization=match, premise=k))
        else:
            event(traces[i], "specialization", "miss", "no matching registry theorem")


def consequences(guard):
    # Pair each candidate precondition with a term deriving it from hg.
    yield guard, "hg"
    for atom, h in atoms(guard):
        if guard[0] == "and":
            yield atom, h
        if atom[0] == "required":
            _, w, j, mask = atom
            if int(mask,16) == (1 << w)-1:
                yield ["zero",w,j], f"""by
      have h : ((e.facts {w} {j}).zero &&& BitVec.allOnes {w} == BitVec.allOnes {w}) = true := {h}
      rw [BitVec.and_allOnes] at h
      exact h"""
    if guard != ["true"]:
        yield ["true"], "rfl"


def guarded_xor(dag, src, dst):
    if src[0] != "n" or dst[0] != "in":
        return None
    op, _, args = dag["nodes"][src[1]]
    if op != "G_XOR":
        return None
    for i, (atom, _) in enumerate(atoms(dag["guard"])):
        if atom[0] == "zero" or (atom[0] == "knownbits" and int(atom[3],16) == (1 << atom[1])-1):
            _, w, j = atom[:3]
            other = ["in",j,w]
            if args == [dst,other] or args == [other,dst]:
                return ["xorZero",i,1 if args[0] == dst else 2]
    return None


def known_and(dag, src, dst):
    if src[0] != "n" or dst[0] != "lit":
        return None
    op, _, args = dag["nodes"][src[1]]
    if op != "G_AND":
        return None
    side = 0 if args[0][0] == "lit" else 1
    if args[side][0] != "lit":
        return None
    mask = int(args[side][2],16)
    for i, (atom, _) in enumerate(atoms(dag["guard"])):
        if atom[0] == "knownbits":
            _, w, j, z, o = atom
            if (args[1-side] == ["in",j,w] and mask & (int(z,16) | int(o,16)) == mask
                    and mask & int(o,16) == int(dst[2],16)):
                return ["knownAnd",i,side]
    return None


def masked_input(guard, ref, mask, result, *, orc=False):
    if ref[0] != "in":
        return None
    _, i, w = ref
    m = int(mask, 16)

    def spread(bits):
        return sum(255 << j for j in range(0,w,8) if (bits >> j) & 255)

    for atom, h in atoms(guard):
        if atom[:3] != ["knownbits",w,i]:
            continue
        z, o = atom[3:]
        zero, one = int(z,16), int(o,16)
        if orc:
            zero, one = ~spread(~zero), spread(one)
        if m & (zero | one) == m and m & one == int(result,16):
            args = f"e {w} {i} 0x{z} 0x{o} 0x{mask} 0x{result} (he {w} {i}) {h}"
            if orc:
                return f"Transfer.orcMask {args} (by decide)"
            return f"knownAnd {args} (by decide) (by decide)"


def field_test(nodes, output):
    if output[0] != "n":
        return
    pred, _, args = nodes[output[1]]
    if pred not in ("G_ICMP:eq", "G_ICMP:ne") or args[0][0] != "n":
        return
    op, widths, operands = nodes[args[0][1]]
    if op != "G_AND" or operands[1][0] != "lit" or args[1][0] != "lit" or int(args[1][2], 16):
        return
    mask = int(operands[1][2], 16)
    if mask.bit_count() == 1:
        return pred, widths, operands[0], mask.bit_length() - 1


def transfer_step(dag, src, dst):
    """Derive masked bits or a sign-extension round trip from the operands."""
    nodes = dag["nodes"]
    if src[0] != "n":
        return None
    op, widths, args = nodes[src[1]]
    w = widths[0]
    if (test := field_test(nodes, src)) and test[2][0] == "n":
        pred, ws, field, bit = test
        kind, _, operands = nodes[field[1]]
        if kind == "G_UBFX" and [a[0] for a in operands] == ["in", "lit", "lit"]:
            x, offset, size = operands
            off, n = int(offset[2], 16), int(size[2], 16)
            if bit < n and field_test(nodes, dst) == (pred, ws, x, off + bit):
                inv = str(pred == "G_ICMP:eq").lower()
                return f"testField (e.read {x[2]} {x[1]}) {off} {n} {bit} {inv} (by decide) (by decide)"
    if op in ("G_FPTOSI", "G_FPTOUI") and w == 8 and dst[0] == "n":
        trunc, _, operands = nodes[dst[1]]
        x, = args
        if (trunc == "G_TRUNC" and operands[0][0] == "n" and x[0] == "in"
                and x[2] == 16 and nodes[operands[0][1]] == [op, [16], args]):
            return f"FPBits.narrowHalf {str(op == 'G_FPTOSI').lower()} (e.read 16 {x[1]})"
    if op.startswith("G_IS_FPCLASS:") and dst[0] == "lit" and args[0][0] == "n":
        mask = int(op.split(":")[1])
        outer, width, ys = nodes[args[0][1]]
        if (outer == "G_OR" and width == [32] and ys[0][0] == "n"
                and ys[1] == ["lit", 32, "3f800000"] and int(dst[2], 16) == bool(mask & 256)):
            inner, _, xs = nodes[ys[0][1]]
            if inner == "G_AND" and xs[0][0] == "in" and xs[1] == ["lit", 32, "007fffff"]:
                return f"FPBits.normalBits (e.read 32 {xs[0][1]}) {mask}"
    if op == "G_AND" and args[1][0] == "lit" and dst[0] == "lit":
        root = args[0]
        mask, result = args[1][2], dst[2]
        prop = f"fun v : Value {w} => Refines (band v (.val 0x{mask})) (.val 0x{result})"
    elif op == "G_SEXT" and args[0][0] == "n":
        trunc, ks, values = nodes[args[0][1]]
        if trunc != "G_TRUNC" or values != [dst]:
            return None
        root = dst
        k, = ks
        prop = f"fun v : Value {w} => Refines (resizeVal true (resizeVal false v : Value {k})) v"
    else:
        return None
    if root[0] != "n":
        return None
    kind, _, refs = nodes[root[1]]
    if kind == "G_ORC_B" and op == "G_AND":
        return masked_input(dag["guard"], refs[0], mask, result, orc=True)
    if kind not in ("G_SMAX","G_SMIN","G_UMAX","G_UMIN") or refs[0][0] != "n":
        return None
    inner, _, pair = nodes[refs[0][1]]
    if inner != kind:
        return None
    terms, values = [], []
    for ref in pair + refs[1:]:
        if op == "G_AND":
            term = masked_input(dag["guard"], ref, mask, result)
            if not term:
                return None
            terms.append(f"({term})")
            values.append(f"(e.read {w} {ref[1]})")
        else:
            if ref[0] != "n":
                return None
            ext, _, xs = nodes[ref[1]]
            if ext != op or xs[0][0] != "in" or xs[0][2] != k:
                return None
            value = f"(e.read {k} {xs[0][1]})"
            terms.append(f"(Transfer.signRoundTrip (w := {w}) (by decide) {value})")
            values.append(f"(resizeVal true {value})")
    flags = f"{str(kind.startswith('G_S')).lower()} {str(kind.endswith('MAX')).lower()}"
    return f"Transfer.preserve {flags} {' '.join(values)} ({prop}) {' '.join(terms)}"


def field_step(nodes, src, dst):
    if src[0] != "n":
        return None
    op, widths, args = nodes[src[1]]
    if op not in ("G_UBFX", "G_SBFX", INTRINSIC+"ubfe", INTRINSIC+"sbfe"):
        return None
    w, = widths
    x, off, size = args
    if x[0] != "in" or size[0] != "lit":
        return None
    k = int(size[2],16)
    val = f"(e.read {w} {x[1]})"
    if op.startswith(INTRINSIC):
        if k % w or dst[0] != "lit" or int(dst[2],16) or off[0] == "n":
            return None
        offset = f"(e.read 32 {off[1]})" if off[0] == "in" else f"(.val 0x{off[2]})"
        signed = str(op.endswith("sbfe")).lower()
        return (f"zeroMaskedField {signed} {val} {offset} (.val {k}) "
                "(by intro v h; cases h; decide)")
    if off[0] != "lit" or int(off[2],16):
        return None
    if k == w and x == dst:
        return f"fullBitField {str(op == 'G_SBFX').lower()} {val}"
    if op != "G_UBFX" or dst[0] != "n":
        return None
    kind, _, operands = nodes[dst[1]]
    if kind != "G_AND" or operands[0] != x:
        return None
    mask = operands[1]
    if mask[0] == "n":
        shift, _, refs = nodes[mask[1]]
        if shift != "G_LSHR" or refs[0][0] != "lit" or refs[1][0] != "n":
            return None
        sub, _, amounts = nodes[refs[1][1]]
        if (int(refs[0][2],16) != (1 << w)-1 or sub != "G_SUB" or w >= 1 << size[1] or
                amounts[0][0] != "lit" or int(amounts[0][2],16) != w or amounts[1] != size):
            return None
    elif mask[0] != "lit" or int(mask[2],16) != (1 << k)-1:
        return None
    return f"refineEq (lowField {val} {k} {(1 << k)-1} (by decide))"


def buffer_mask(nodes, src, dst):
    def match(ref, op, widths, slot=0):
        if ref[0] == "n" and ref[2] == slot and nodes[ref[1]][:2] == [op,widths]:
            return nodes[ref[1]][2]

    lhs = match(src, "G_AND", [128])
    rhs = match(dst, "G_MERGE_VALUES", [128])
    if not lhs or not rhs or len(rhs) != 2 or lhs[0][0] != "in":
        return None
    p, padded = lhs
    low, high = rhs
    wide = match(padded, "G_OR", [128])
    masked = match(low, "G_AND", [64])
    if not wide or wide[1] != ["lit",128,"ffffffffffffffffffff000000000000"] or not masked:
        return None
    if match(high, "G_UNMERGE_VALUES", [64,64], 1) != [p] or masked[0] != ["n",high[1],0]:
        return None
    ext = match(wide[0], "G_ZEXT", [128])
    pad = match(masked[1], "G_OR", [64])
    if not ext or not pad or pad[1] != ["lit",64,"ffff000000000000"]:
        return None
    m = pad[0]
    if ext[0][0] == "in" and ext[0][2] == 48 and match(m, "G_ZEXT", [64]) == ext:
        return f"bufferIndexMask e (.input {p[1]}) (.input {ext[0][1]})"
    if m[0] == "in" and match(ext[0], "G_TRUNC", [48]) == [m]:
        mask = f"(.input {m[1]})"
    elif m[0] == "lit" and ext[0] == ["lit",48,m[2][-12:]]:
        mask = f"(.lit 0x{m[2]})"
    else:
        return None
    return f"bufferMask e (.input {p[1]}) {mask}"


def narrow_div(dag, src, dst):
    if src[0] != "n" or dst[0] != "n":
        return None
    nodes = dag["nodes"]
    op, _, args = nodes[src[1]]
    ext, _, refs = nodes[dst[1]]
    halves = ext == "G_MERGE_VALUES" and refs[1:] == [["lit",32,"00000000"]]
    if (not halves and ext not in ("G_SEXT", "G_ZEXT")) or refs[0][0] != "n":
        return None
    narrow, _, parts = nodes[refs[0][1]]
    signed = ext == "G_SEXT"
    prefix = "G_S" if signed else "G_U"
    pair = prefix + "DIVREM"
    rem = op == prefix + "REM" or src[2] == 1
    single = prefix + ("REM" if rem else "DIV")
    if op not in (single, pair) or narrow not in (single, pair):
        return None
    if narrow == pair and refs[0][2] != int(rem):
        return None
    for atom, h in atoms(dag["guard"]):
        if atom[0] != ("sdivfits" if signed else "udivfits"):
            continue
        _, w, i, j, k = atom
        if args != [["in",i,w],["in",j,w]]:
            continue
        split = ["G_UNMERGE_VALUES",[32,32]] if halves else ["G_TRUNC",[k]]
        if not all(p[0] == "n" and p[2] == 0 and nodes[p[1]] == [*split,[a]]
                   for p,a in zip(parts,args,strict=True)):
            continue
        flags = " ".join(str(b).lower() for b in (op == pair, narrow == pair, rem))
        if halves:
            if (w,k) == (64,32):
                return f"unsignedHalves e {i} {j} {flags} {h}"
        else:
            return f"narrowDiv e {w} {k} {i} {j} {str(signed).lower()} {flags} (by decide) {h}"


def specialized_step(dag, src, dst):
    for step, term in (("narrowDiv", narrow_div(dag,src,dst)),
                       ("bufferMask", buffer_mask(dag["nodes"],src,dst)),
                       ("bitField", field_step(dag["nodes"],src,dst)),
                       ("conversion", region_convert.rule(dag["nodes"],src,dst))):
        if term:
            return step, term
    return None, None


def binary_boolean(dag):
    return (dag["inputs"] == [1, 1] and dag["guard"] == ["true"]
            and len(dag["outputs"]) == 1
            and all(ws == [1] and (op in ("G_AND", "G_OR", "G_XOR") or op.startswith("G_ICMP:"))
                    for op, ws, _ in dag["nodes"]))


def event(trace, candidate, outcome, reason):
    trace.append(dict(stage="search", candidate=candidate, outcome=outcome, reason=reason))


def search(items, traces):
    hits, queries = {}, []
    for i, (_, names, dag, layout) in enumerate(items):
        try:
            proof = direct(names, dag)
        except subprocess.TimeoutExpired:
            event(traces[i], "direct", "budget", "worker time limit")
        else:
            if proof is not None:
                hits[i] = adapt(proof, layout)
                continue
            event(traces[i], "direct", "miss", "no fixed proof or distinguishing sample")
        if may_specialize(dag):
            for k, (guard, _) in enumerate(consequences(dag["guard"])):
                if source := specialization_query(dict(dag, guard=guard)):
                    queries.append((i, k, source))
        else:
            event(traces[i], "specialization", "ineligible", "guard outside registry scope")
    if queries:
        specialize(queries, hits, traces)
    return hits


def may_specialize(dag):
    # The registry predates the value predicates. Do not launch a separate
    # specialization process per lane for these new atoms.
    return not ("freeze" in dag or "model" in dag or has_value_facts(dag))


def direct(names, dag):
    """Search without a Lean process: fixed steps, registry and samples."""
    if "freeze" in dag:
        return frozen.search(dag["outputs"])
    if "model" in dag:
        return dict(model=dag["model"])
    registry = capabilities()
    if dag in registry:
        return dict(registry=registry.index(dag))
    steps = congruence_steps(dag)
    steps = [step or known_and(dag,s,t) or ("transfer" if transfer_step(dag,s,t) else None) or specialized_step(dag,s,t)[0]
             for step,(s,t) in zip(steps,dag["outputs"],strict=True)]
    if len(steps) > 1 or any(a[0] == "knownbits" for a,_ in atoms(dag["guard"])):
        steps = [step or guarded_xor(dag,s,t)
                 for step,(s,t) in zip(steps,dag["outputs"],strict=True)]
    if all(steps):
        return dict(steps=steps)
    boolean = binary_boolean(dag)
    if boolean:
        values = [["0","1","0"], ["1","0","1"], ["poison","0","0"]]
        rows = [[x, y] for x in values for y in values]
    else:
        rows = list(trials(dag["inputs"], dag["guard"])) if names else [[]]
    results = (result for start in range(0, len(rows), 64)
               for result in evaluate(dag, rows[start:start+64]))
    for row, result in zip(rows, results, strict=True):
        if result["guard"] and not result["refines"]:
            i = next(i for i,(s,t) in enumerate(result["outputs"]) if s != "poison" and s != t)
            return dict(witness=group_inputs(names, row), observed=result, output=i)
        if not names:
            # The evaluator suggests a proof step. Lean reduces each closed
            # expression again under the universally quantified environment.
            return dict(steps=["sourcePoison" if s == "poison" else "sameValue"
                               for s, _ in result["outputs"]])
    if boolean:
        return dict(steps=["binaryBoolean"])
    return None


WORDSYM_THEOREMS = {
    "eq-v1": "check_sound",
    "refine-v1": "checkRefine_sound",
    "guard-v1": "checkGuard_sound",
}


def wordsym_scope(dag, layout):
    # read_rewrite has already checked operand widths with the typed decoder.
    return (layout is None and "model" not in dag and "freeze" not in dag
            and all(op in (*AC_OPS, "G_SUB") and len(ws) == 1 and len(args) == 2
                    for op, ws, args in dag["nodes"]))


def candidates(names, dag, layout, *, resolved=None, index=0, trace=None):
    if trace is None:
        trace = []
    if resolved is None:
        resolved = search([(None, names, dag, layout)], [trace])
    if index in resolved:
        yield resolved[index]
        return
    yield from tactics(dag, layout, trace)


def adapt(proof, layout):
    if layout and "scalable" in layout and "witness" in proof:
        return splat_witness(layout, proof)
    return proof


def tactics(dag, layout, trace):
    """Proof attempts that Lean can still reject."""
    if wordsym_scope(dag, layout):
        try:
            kind, = call("wordSymKind", [dag])
        except subprocess.TimeoutExpired:
            event(trace, "wordSym", "budget", "worker time limit")
        else:
            if kind is None:
                event(trace, "wordSym", "miss", "no applicable symbolic identity")
            elif type(kind) is not str or kind not in WORDSYM_THEOREMS:
                raise RuntimeError("invalid WordSym response")
            else:
                yield dict(wordSym=kind)
    else:
        event(trace, "wordSym", "ineligible", "operations or layout outside WordSym")
    if small_operands(dag, layout):
        yield dict(enumerate=True)
    if division_candidate(dag, layout):
        yield dict(division=True)
    if pairs.candidate(dag, layout):
        yield dict(pairs=True)
    # A statement with premises gets the folds that use them first. Another flagged statement gets them last.
    premised = premise_candidate(dag, layout)
    if premised and guarded_form(dag):
        yield dict(premises=True)
    if range_candidate(dag, layout):
        yield dict(ranges=True)
    if float_proof.candidate(dag, layout):
        yield dict(float=True)
    if words.candidate(dag, layout):
        yield dict(words=True)
    if special.candidate(dag, layout):
        yield dict(special=True)
    if bitwise_candidate(dag, layout):
        yield dict(bitwise=True)
    else:
        event(trace, "bitwise", "ineligible", "guard or layout outside bitwise tactic")
    if fact_candidate(dag):
        yield dict(facts=True)
    else:
        event(trace, "facts", "ineligible", "no applicable value facts")
    if fields_candidate(dag, layout):
        yield dict(fields=True)
    if semantic_scope(dag):
        yield dict(semantics=True)
    else:
        event(trace, "semantics", "budget", "DAG exceeds node or poison case budget")
    if scalar_candidate(dag, layout):
        yield dict(scalar=True)
    if premised and not guarded_form(dag):
        yield dict(premises=True)
    if indexed.candidate(dag, layout):
        yield dict(indexed=True)


def semantic_scope(dag):
    return ("nodes" in dag and len(dag["nodes"]) <= 32 and
            len(dag["inputs"]) <= 4 and len(dag["outputs"]) * 2**len(dag["inputs"]) <= 64)


def semantic_theorem(dag):
    # Expr.eval selects the equations for the reachable constructors. Split each
    # shared read once per observation, including reads mentioned by the guard.
    cases = " <;> ".join(f"cases h{i} : e.read {w} {i}" for i, w in enumerate(dag["inputs"]))
    return f"""
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 400000 in
theorem verified : rewrite.Valid := by
  intro e he hg o ho
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [rewrite, Guard.holds, Expr.eval, Pieces.eval, Op.eval] at hg ⊢
    {cases} <;>
      simp [*, Refines, strict, add, sub, band, bor, bxor, resizeVal, shift, choose,
        extractBits, insertBits, requireBit, compareVal, FPBits.signOp, FPBits.copySign, FPBits.classify,
        FPBits.compare, FPBits.orderBit, BitVec.ult, BitVec.ule, BitVec.slt,
        BitVec.sle, BitVec.ofBool] at hg ⊢
  all_goals first | rfl | grind
"""


FIELD_OPS = {"G_MERGE_VALUES", "G_UNMERGE_VALUES", "G_EXTRACT", "G_INSERT"}
# The rewrite lemmas of GMIR/Fields.lean. None of them has a `match` on its right side, so `split` finds each `if`
# of a poison condition, also below a merge or an insertion.
FIELD_LEMMAS = """extractBits_val, extractBits_poison, insertBits_val, insertBits_left, insertBits_right,
        resizeVal_val, resizeVal_poison, mergeStep_val, mergeStep_left, mergeStep_right,
        refines_poison, refines_val, refines_val_poison, Bool.false_eq_true, ite_false, ite_true, true_implies"""


def fields_candidate(dag, layout):
    """Bit-level composition (M02): merges, parts, extractions and insertions in the budget of `semantic_scope`."""
    return (not (layout and "scalable" in layout) and semantic_scope(dag)
            and bool({op.partition(":")[0] for op, _, _ in dag["nodes"]} & FIELD_OPS))


def fields_theorem(dag):
    """Each poison case, then each bit (`getLsbD_insertWord`). The theorem does not use the guard or the facts."""
    cases = " <;> ".join(f"cases e.read {w} {i}" for i, w in enumerate(dag["inputs"]))
    return f"""
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
theorem verified : rewrite.Valid := by
  intro e he hg o ho
  clear he hg
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [Expr.eval, Pieces.eval_more, Pieces.eval_last, Op.eval]
    {cases} <;>
      simp only [{FIELD_LEMMAS}, band, bor, bxor, add, sub, strict, requireBit, choose, compareVal, Overflow.eval]
  all_goals repeat' (split <;> simp only [{FIELD_LEMMAS}])
  all_goals try trivial
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp [getLsbD_insertWord, getElem_insertWord, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_and, hk]
    try grind
"""


def has_value_facts(dag):
    return any(a[0] in {"signbits", "nonzero", "fpclasses", "signbit", "powerof2",
                        "align", "urange", "srange", "ranges"} for a, _ in atoms(dag["guard"]))


def fact_candidate(dag):
    return (1 <= len(dag["inputs"]) <= 4 and
            (has_value_facts(dag) or any(op == "require" for op, _, _ in dag["nodes"])))


def fact_theorem(dag):
    cases = " <;> ".join(f"cases h{i} : e.read {w} {i}" for i,w in enumerate(dag["inputs"]))
    sound = "\n    ".join(f"have hs{i} := he {w} {i}" for i,w in enumerate(dag["inputs"]))
    return f"""
set_option linter.unusedSimpArgs false in
theorem verified : rewrite.Valid := by
  intro e he hg o ho
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    {sound}
    simp only [rewrite, Guard.holds, Bool.and_eq_true, Expr.eval, Op.eval] at hg ⊢
    {cases} <;>
      simp [*, Facts.Contains, ValueFact.holds, ValueFact.test, resizeVal,
        band, bor, bxor, add, sub, strict, choose, shift, compareVal, requireBit,
        FPBits.signOp, FPBits.classify, Count.eval, Refines] at *
  all_goals repeat' (split <;> try simp [Refines, strict, compareVal, choose])
  all_goals try simp [BitVec.ofBool, BitVec.ult, BitVec.ule, BitVec.sle, BitVec.slt] at *
  all_goals try grind
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_intMin, BitVec.msb_eq_getLsbD_last] at *
    grind
"""


def bitwise_candidate(dag, layout):
    if bitwise.scalar_candidate(dag, layout):
        return True
    # Bound case splitting in the bitwise tactic. Each input adds a poison case.
    ops = {op for op, _, _ in dag["nodes"]}
    if "G_ORC_B" in ops:
        return (dag["guard"] == ["true"] and dag["inputs"] in ([32], [64])
                and ops <= {"G_ORC_B", "G_AND", "G_OR", "G_XOR"})
    return (dag["guard"] == ["true"] and 1 <= len(dag["inputs"]) <= 4
            and ({"G_SHL", "G_ZEXT"} <= ops or {"G_LSHR", "G_TRUNC"} <= ops
                 or {"G_MERGE_VALUES", "G_TRUNC"} <= ops)
            and ops <= {"G_MERGE_VALUES", "G_TRUNC", "G_SEXT", "G_ZEXT", "G_SHL", "G_ASHR", "G_LSHR",
                        "G_OR", "G_AND", "G_XOR", "G_ICMP:eq", "require"})


def division_candidate(dag, layout):
    """The folds of GMIR/DivisionFolds.lean. Each input adds a poison case."""
    return (not (layout and "scalable" in layout) and dag["guard"] == ["true"] and 1 <= len(dag["inputs"]) <= 4
            and any(op in traps.DIVISIONS for op, _, _ in dag["nodes"]))


def guarded_form(dag):
    """The last output of `guardRule` (GMIR/Traps.lean): one under the conditions of the source."""
    ref = dag["outputs"][-1][0]
    if ref[0] != "n" or dag["nodes"][ref[1]][0] != "require":
        return False
    while ref[0] == "n" and dag["nodes"][ref[1]][0] == "require":
        ref = dag["nodes"][ref[1]][2][1]
    return ref[:2] == ["lit", 1] and int(ref[2], 16) == 1


def premise_candidate(dag, layout):
    """The folds of GMIR/FactFolds.lean. Each input adds a poison case."""
    return (not (layout and "scalable" in layout) and dag["guard"] == ["true"] and 1 <= len(dag["inputs"]) <= 4
            and any(op == "require" for op, _, _ in dag["nodes"]))


SMALL = 10  # bits: the kernel evaluates at most 1024 rows.


def small_operands(dag, layout):
    """The operands of a statement that the kernel can enumerate, as `(input, width, narrow width)`.

    An input counts with its own width, or with the width of the one truncation that reads it.
    """
    if layout and "scalable" in layout or "nodes" not in dag or dag["guard"] != ["true"]:
        return None
    found = []
    for i, w in enumerate(dag["inputs"]):
        uses = [(op, widths) for op, widths, args in dag["nodes"] if ["in", i, w] in args]
        direct = any(["in", i, w] in pair for pair in dag["outputs"])
        if not uses and not direct:
            continue
        narrow = {widths[0] if op == "G_TRUNC" else w for op, widths in uses} | ({w} if direct else set())
        if len(narrow) != 1:
            return None
        found.append((i, w, narrow.pop()))
    return found if found and len(found) <= 3 and sum(n for *_, n in found) <= SMALL else None


def enumerate_theorem(dag, layout):
    """Each operand is poison or one of a few bit vectors. The kernel evaluates the statement on each of them.

    `first` reports the error of its last alternative. For a false statement, `decide` reports an open goal, and
    `prove_batch` tries the next strategy.
    """
    steps = []
    for i, w, n in small_operands(dag, layout):
        read = f"e.read {w} {i}" if n == w else f"resizeVal false (e.read {w} {i})"
        steps.append(f"""    obtain ⟨v{i}, h{i}⟩ : ∃ v : Value {n}, {read} = v := ⟨_, rfl⟩
    try simp only [h{i}]
    clear h{i}""")
    cases = " <;> ".join(f"cases v{i}" for i, *_ in small_operands(dag, layout))
    body = "\n".join(steps)
    return f"""
open GMIR.FactFolds in
set_option linter.all false in
theorem verified : rewrite.Valid := by
  intro e he hg o ho
  clear he hg
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [Expr.eval, Op.eval]
{body}
    clear e
    {cases}
  all_goals first
    | trivial
    | decide +kernel +revert
"""


def premise_theorem(dag):
    return division_theorem(dag).replace("open GMIR.DivisionFolds in", "open GMIR.DivisionFolds GMIR.FactFolds in").replace(
        "all_goals divisionFold", "all_goals factFold")


def division_theorem(dag):
    cases = " <;> ".join(f"cases e.read {w} {i}" for i, w in enumerate(dag["inputs"]))
    return f"""
set_option linter.all false in
open GMIR.DivisionFolds in
theorem verified : rewrite.Valid := by
  intro e he hg o ho
  clear he hg
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [Expr.eval, Op.eval]
    {cases}
  all_goals divisionCases
  all_goals divisionFold
"""


def range_candidate(dag, layout):
    """The folds of GMIR/RangeFolds.lean. Each input adds a poison case."""
    return (not (layout and "scalable" in layout) and dag["guard"] == ["true"] and 1 <= len(dag["inputs"]) <= 4
            and any(is_partial(op, args) or op in ("G_SMULFIXSAT:0", "G_UMULFIXSAT:0")
                    for op, _, args in dag["nodes"]))


def range_theorem(dag):
    cases = " <;> ".join(f"cases e.read {w} {i}" for i, w in enumerate(dag["inputs"]))
    return f"""
set_option linter.all false in
theorem verified : rewrite.Valid := by
  intro e he hg o ho
  clear he hg
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [Expr.eval, Op.eval, Pieces.eval]
    {cases}
  all_goals rangeFold
"""


SCALAR_OPS = {"G_" + op for op in """ADD SUB AND OR XOR ABS SMIN SMAX UMIN UMAX SELECT ZEXT SEXT TRUNC SHL LSHR ASHR
ROTL ROTR FSHL FSHR CTPOP CTLZ CTTZ BITREVERSE BSWAP MUL SMULH UADDSAT SADDSAT USUBSAT SSUBSAT MERGE_VALUES""".split()}


def scalar_candidate(dag, layout):
    """The folds of GMIR/ScalarFolds.lean, for small statements. Each input adds a poison case."""
    return (not (layout and "scalable" in layout) and dag["guard"] == ["true"] and 1 <= len(dag["inputs"]) <= 3
            and 1 <= len(dag["nodes"]) <= 8
            and all(op in SCALAR_OPS or op.startswith(("G_ICMP:", "G_EXTRACT:", "G_INSERT:")) for op, _, _ in dag["nodes"]))


def scalar_theorem(dag):
    ranges = any(op.startswith(("G_EXTRACT:", "G_INSERT:")) for op, _, _ in dag["nodes"])
    cases = " <;> ".join(f"cases e.read {w} {i}" for i, w in enumerate(dag["inputs"]))
    return f"""
set_option linter.all false in
set_option maxHeartbeats 1000000 in
theorem verified : rewrite.Valid := by
  intro e he hg o ho
  clear he hg
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [Expr.eval, Op.eval, Pieces.eval]
    {cases}
  all_goals {"insertFold" if ranges else "scalarFold"}
"""


def splat_witness(layout, proof):
    # Exhibit a concrete counterexample at vscale = 1, with identical lanes.
    factor = layout["scalable"]
    values = proof["witness"]
    witness = {x: values[x] if n == 1 else [values[x]]*factor for x,n,_ in layout["inputs"]}
    outputs = [pair for pair in proof["observed"]["outputs"] for _ in range(factor)]
    return dict(witness=witness, observed=dict(proof["observed"], outputs=outputs, vscale=1),
                output=factor*proof["output"])


def lane_witness(layout, proof):
    factor = layout["scalable"]
    values = proof["witness"]
    demand(type(values) is dict and type(proof["output"]) is int)
    witness = {}
    for x,n,_ in layout["inputs"]:
        if n != 1:
            demand(type(values[x]) is list and len(values[x]) == factor)
        witness[x] = values[x] if n == 1 else values[x][0]
    observed = proof["observed"]
    demand(type(observed) is dict and type(observed["outputs"]) is list)
    lane = dict(witness=witness, observed=dict(guard=True, refines=False,
                outputs=observed["outputs"][::factor]), output=proof["output"]//factor)
    demand(canonical(splat_witness(layout, lane)) == canonical(proof))
    return lane


def statement(dag, layout=None):
    if "freeze" in dag:
        return frozen.statement(dag)
    if "model" in dag:
        _, term = models.match(dag["mir"])
        return f"""import GMIR
open GMIR

def claim {{p : Prop}} (_ : p) : Prop := p
def proposition : Prop := claim ({term})
"""
    goal = f"rewrite.ScalableValid {layout['scalable']}" if layout and "scalable" in layout else "rewrite.Valid"
    gfx = any(op.startswith(INTRINSIC) for op, _, _ in dag["nodes"])
    imports = "import GMIR" + ("\nimport AMDGCN" if gfx else "")
    quote = "gfx1100%" if gfx else "gmir%"
    return f'''{imports}
open GMIR

set_option exponentiation.threshold 1074
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def rewrite : Rule := {quote} r#"
{json.dumps(dag, indent=2)}
"#

def proposition : Prop := {goal}
'''


class Rejected(Exception):
    pass


def demand(ok):
    if not ok:
        raise Rejected("inconsistent or stale evidence")


def proof_source(names, dag, proof, layout=None):
    # No Lean snippets from the input or certificate are ever executed.
    demand(type(proof) is dict)
    if "freeze" in dag:
        return frozen.proof_source(dag, proof, demand) + AUDIT
    if "model" in dag:
        kind, term = models.match(dag["mir"])
        demand(proof == dict(model=kind) and dag["model"] == kind)
        return statement(dag) + f"theorem verified : proposition := {term}\n" + AUDIT
    scalable = layout and "scalable" in layout
    if scalable and "witness" in proof:
        proof = lane_witness(layout, proof)
    source = statement(dag, layout)
    if proof.keys() == {"wordSym"}:
        kind = proof["wordSym"]
        demand(type(kind) is str and kind in WORDSYM_THEOREMS and wordsym_scope(dag, layout))
        source += f"""
theorem verified : rewrite.Valid :=
  WordSym.{WORDSYM_THEOREMS[kind]} rewrite (by decide)
"""
    elif proof.keys() == {"semantics"}:
        demand(proof["semantics"] is True and semantic_scope(dag))
        source += semantic_theorem(dag)
    elif proof.keys() == {"fields"}:
        demand(proof["fields"] is True and fields_candidate(dag, layout))
        source += fields_theorem(dag)
    elif proof.keys() == {"facts"}:
        demand(proof["facts"] is True and fact_candidate(dag))
        source += fact_theorem(dag)
    elif proof.keys() == {"division"}:
        demand(proof["division"] is True and division_candidate(dag, layout))
        source += division_theorem(dag)
    elif proof.keys() == {"pairs"}:
        demand(proof["pairs"] is True and pairs.candidate(dag, layout))
        source += pairs.theorem(dag)
    elif proof.keys() == {"enumerate"}:
        demand(proof["enumerate"] is True and small_operands(dag, layout))
        source += enumerate_theorem(dag, layout)
    elif proof.keys() == {"premises"}:
        demand(proof["premises"] is True and premise_candidate(dag, layout))
        source += premise_theorem(dag)
    elif proof.keys() == {"ranges"}:
        demand(proof["ranges"] is True and range_candidate(dag, layout))
        source += range_theorem(dag)
    elif proof.keys() == {"scalar"}:
        demand(proof["scalar"] is True and scalar_candidate(dag, layout))
        source += scalar_theorem(dag)
    elif proof.keys() == {"float"}:
        demand(proof["float"] is True and float_proof.candidate(dag, layout))
        source += float_proof.theorem(dag)
    elif proof.keys() == {"words"}:
        demand(proof["words"] is True and words.candidate(dag, layout))
        source += words.theorem(dag)
    elif proof.keys() == {"special"}:
        demand(proof["special"] is True and special.candidate(dag, layout))
        source += special.theorem(dag)
    elif proof.keys() == {"bitwise"}:
        demand(proof["bitwise"] is True and bitwise_candidate(dag, layout))
        source += bitwise.BIT_TACTICS + bitwise.theorem(dag)
    elif proof.keys() == {"indexed"}:
        demand(proof["indexed"] is True and indexed.candidate(dag, layout))
        source += indexed.theorem(dag)
    elif proof.keys() == {"registry"}:
        index = proof["registry"]
        demand(type(index) is int and 0 <= index < 100000)
        source += f"""
theorem verified : rewrite.Valid :=
  (checkedRules[{index}]'(by decide)).proof
"""
    elif proof.keys() == {"specialization", "premise"}:
        hit = proof["specialization"]
        demand(type(hit) is list and len(hit) == 2 and all(type(i) is int for i in hit))
        i, j = hit
        terms = families(dag)
        demand(0 <= i < len(terms) and 0 <= j < 256)
        k = proof["premise"]
        options = list(consequences(dag["guard"]))
        demand(type(k) is int and 0 <= k < len(options))
        source += f"""
theorem verified : rewrite.Valid := by
  intro e he hg
  exact (({terms[i]})[{j}]'(by decide)).proof e he ({options[k][1]})
"""
    elif proof.keys() == {"steps"}:
        steps = proof["steps"]
        demand(type(steps) is list and len(steps) == len(dag["outputs"]))
        ops = [name for key, name in AC_OPS.items()
               if any(op == key for op, _, _ in dag["nodes"])]
        if "commuteCongr" in steps or ("refineExpr" in steps and ops):
            demand(ops)
            for op in ops:
                source += f"""
set_option linter.unusedSimpArgs false in
theorem {op}Comm {{w : Nat}} (x y : Value w) :
    Op.{op}.eval x y = Op.{op}.eval y x := by
  cases x <;> cases y <;>
    simp only [Op.eval, add, band, bor, bxor, strict, BitVec.{op}_comm]

set_option linter.unusedSimpArgs false in
theorem {op}Assoc {{w : Nat}} (x y z : Value w) :
    Op.{op}.eval (Op.{op}.eval x y) z = Op.{op}.eval x (Op.{op}.eval y z) := by
  cases x <;> cases y <;> cases z <;>
    simp only [Op.eval, add, band, bor, bxor, strict, BitVec.{op}_assoc]

theorem {op}LeftComm {{w : Nat}} (x y z : Value w) :
    Op.{op}.eval x (Op.{op}.eval y z) = Op.{op}.eval y (Op.{op}.eval x z) := by
  rw [← {op}Assoc, {op}Comm x y, {op}Assoc]
"""
            laws = ", ".join(op+law for op in ops for law in ("Assoc","Comm","LeftComm"))
        if "commuteCongr" in steps or "binaryBoolean" in steps:
            source += "\nset_option linter.unusedSimpArgs false in\n"
        source += """
theorem verified : rewrite.Valid := by
  intro e he hg o h
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with """ + " | ".join(["rfl"] * len(steps)) + "\n"
        guards = list(atoms(dag["guard"]))
        for step, (src,dst) in zip(steps,dag["outputs"],strict=True):
            if type(step) is list:
                demand(len(step) == 3)
                rule, i, side = step
                demand(type(i) is int and 0 <= i < len(guards) and type(side) is int)
                atom, h = guards[i]
                demand(atom[0] in ("knownbits","zero"))
                _, w, j = atom[:3]
                if rule == "knownAnd":
                    demand(atom[0] == "knownbits" and side in (0,1) and
                           src[0] == "n" and dst[0] == "lit")
                    op, _, args = dag["nodes"][src[1]]
                    demand(op == "G_AND" and args[side][0] == "lit")
                    z, o = atom[3:]
                    mask = args[side][2]
                    lemma = "knownAndLeft" if side == 0 else "knownAnd"
                    source += (f"  · exact {lemma} e {w} {j} 0x{z} 0x{o} 0x{mask} 0x{dst[2]} "
                               f"(he {w} {j}) {h} (by decide) (by decide)\n")
                else:
                    demand(rule == "xorZero" and side in (1,2) and dst[0] == "in")
                    hz = f"eq_of_beq {h}" if atom[0] == "zero" else f"knownZero e {w} {j} {h}"
                    source += f"  · exact (xorZero (e.read {w} {dst[1]}) _ _ (he {w} {j}) ({hz})).{side}\n"
                continue
            if step == "binaryBoolean":
                demand(binary_boolean(dag))
                source += """  · simp only [Expr.eval, Op.eval, band, bxor, bor]
    cases e.read 1 0 <;> cases e.read 1 1 <;>
      simp [strict, compareVal, Refines] <;> decide +revert
"""
                continue
            if step == "transfer":
                term = transfer_step(dag, src, dst)
                demand(term)
                source += f"  · exact {term}\n"
                continue
            if step in ("narrowDiv", "bufferMask", "bitField", "conversion"):
                kind, term = specialized_step(dag, src, dst)
                demand(kind == step)
                source += f"  · exact {term}\n"
                continue
            if step == "bitEquality":
                term = bit_equality(dag["nodes"], src, dst)
                demand(term)
                source += f"  · simp only [Expr.eval]\n    exact refineEq ({term})\n"
                continue
            if step == "refineExpr":
                term = refine_expr(dag["nodes"], src, dst)
                demand(term)
                source += f"  · exact {term}\n"
                continue
            demand(step in ("sameValue","sourcePoison","neutralLeft","neutralRight","commuteCongr",
                            "introduceNeutralLeft","introduceNeutralRight",
                            "doubleNeg","absNeg","convertExtended","convertZeroExtended"))
            if step == "sameValue":
                source += "  · exact sameValue _\n"
            elif step in ("doubleNeg","absNeg"):
                source += f"  · simp only [Expr.eval, FPBits.{step}]\n    exact sameValue _\n"
            elif step in ("convertExtended","convertZeroExtended"):
                source += f"  · simp (disch := decide) only [Expr.eval, {step}]\n    exact sameValue _\n"
            elif step == "commuteCongr":
                source += f"  · simp only [Expr.eval, Pieces.eval, {laws}]\n    exact sameValue _\n"
            elif step == "sourcePoison":
                source += "  · exact True.intro\n"
            else:
                source += f"  · simp only [Expr.eval]\n    exact {step} _ _ _ (by decide)\n"
    else:
        demand(proof.keys() == {"witness", "observed", "output"})
        row = sample(names, dag, proof["witness"])
        observed, = evaluate(dag, [row])
        i = proof["output"]
        demand(type(i) is int and 0 <= i < len(dag["outputs"]))
        demand(canonical(proof["observed"]) == canonical(observed) and observed["guard"])
        s,t = observed["outputs"][i]
        demand(s != "poison" and s != t)
        source += "\ndef witness : Assignment := Id.run do\n  let a := Assignment.empty\n"
        for j,(w,(v,z,o)) in enumerate(zip(dag["inputs"], row, strict=True)):
            val = ".poison" if v == "poison" else f".val 0x{v}"
            source += f"""  let a := Assignment.bind a {w} {j}
    ⟨{val}, ⟨0x{z}, 0x{o}⟩, by unfold Facts.Contains; decide⟩
"""
        def bits(value):
            return "none" if value == "poison" else f"some 0x{value}"
        rows = ", ".join(f"({bits(x)}, {bits(y)})" for x, y in observed["outputs"])
        source += f"""  return a

theorem counterexample : ¬rewrite.Valid ∧
    rewrite.observations witness = [{rows}] :=
  ⟨witness.refute rewrite {i} (by decide) (by decide) (by decide), by decide⟩

theorem verified : ¬rewrite.Valid := counterexample.1
"""
    if scalable:
        source = source.replace("theorem verified :", "theorem verifiedLane :")
        if "witness" in proof:
            source += '''
theorem verified : ¬proposition :=
  fun h => verifiedLane ((scalableValid_iff (by decide)).mp h)
'''
        else:
            source += '''
theorem verified : proposition :=
  (scalableValid_iff (by decide)).mpr verifiedLane
'''
    return source + AUDIT


AUDIT = '''
open Lean
run_cmd do
  let axs ← collectAxioms ``verified
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (Json.mkObj [("checked", toJson (axs.map Name.toString))]).compress
'''


def kernel(source, *, replaying=False):
    return check_sources([source], replaying=replaying)[0]


# `library_reuse_*` counts the stored successes that replaced a library check. They are not checks.
# `library_replay_reuse_count` is the part of them in the replay of new certificates.
STATS = dict(lean_processes=0, library_check_count=0, library_check_ms=0, lean_elab_ms=0,
             library_reuse_count=0, library_reuse_ms=0, library_replay_reuse_count=0)


def count(field, start):
    STATS["lean_processes"] += 1
    STATS[field] += round(1000 * (time.monotonic() - start))


def check_library(source, *, replaying=False, reuse=False):
    """Recheck the compiled library in the kernel. Nothing that uses a library that fails is accepted.

    `leanchecker` rechecks only the declarations under the module prefixes that it gets. GMIR imports
    the behavior semantics and the divergence theorems from the separate library RegionCore, so both
    go to the same run. Tests can reuse a stored success (library_cache.py). Replay runs the
    check, unless `checked_results` asks for a reuse and both variables of the cache allow it.
    """
    modules = [*LIBRARIES, "AMDGCN"] if "import AMDGCN" in source else list(LIBRARIES)
    command, env = ["lake","env","leanchecker",*modules], {"LEAN_NUM_THREADS": "4", **os.environ}

    def recheck():
        start = time.monotonic()
        run = run_tree(command, cwd=ROOT, text=True, timeout=LIBRARY_LIMIT,
                       stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, env=env)
        if run.returncode:
            detail = " ".join(run.stderr.split())[-600:]
            raise (Rejected if replaying else RuntimeError)(
                f"library: the kernel recheck returned {run.returncode}: {detail}")
        STATS["library_check_count"] += 1
        count("library_check_ms", start)

    cached = (reuse and library_cache.replays()) if replaying else library_cache.directory() is not None
    if not cached:
        recheck()
        return
    start = time.monotonic()
    if library_cache.reuse(command, env, recheck):
        STATS["library_reuse_count"] += 1
        STATS["library_replay_reuse_count"] += replaying
        STATS["library_reuse_ms"] += round(1000 * (time.monotonic() - start))


def namespaced(i, body, extra):
    body = body.removeprefix("import GMIR\n").removeprefix(extra).replace(bitwise.BIT_TACTICS, "")
    return f"namespace Case{i}\n{body}\nend Case{i}\n"


def run_cases(sources, timeout=90):
    """Elaborate independent cases once. Return (printed lines, error) for each.

    An error in one case leaves the others intact. A caller that publishes a
    result still replays it in a fresh process that allows no error at all.
    """
    extra = "import AMDGCN\n" if any("import AMDGCN" in s for s in sources) else ""
    text = "import GMIR\n" + extra + "open GMIR\n" + bitwise.BIT_TACTICS
    ends = []
    for i, body in enumerate(sources):
        text += namespaced(i, body, extra)
        ends.append(text.count("\n"))
    first = len(("import GMIR\n" + extra + "open GMIR\n" + bitwise.BIT_TACTICS).splitlines())
    results = [([], None) for _ in sources]
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/"Cases.lean"
        path.write_text(text)
        start = time.monotonic()
        try:
            # Open goals can exhaust Lean's file-wide diagnostic limit before
            # later cases run. Keep the heartbeat and process limits instead.
            run = run_tree(["lake","env","lean","-DmaxErrors=0","--json",str(path)], cwd=ROOT, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
        finally:
            count("lean_elab_ms", start)
    if run.returncode not in (0, 1):
        raise RuntimeError(f"Lean returned {run.returncode}: {run.stderr[:1200]}")
    failed = False
    for line in run.stdout.splitlines():
        message = json.loads(line)
        at = message["pos"]["line"]
        if at <= first or at > ends[-1]:
            raise RuntimeError("Lean message outside every case: " + message["data"][:400])
        i = bisect.bisect_left(ends, at)
        if message["severity"] == "error":
            failed = True
            results[i] = (results[i][0], results[i][1] or message["data"])
        elif message["severity"] == "information":
            results[i][0].append(message["data"].strip())
    if failed != (run.returncode == 1):
        raise RuntimeError("Lean status disagrees with its messages")
    return results


def check_sources(sources, *, replaying, reuse=False):
    # Independent rewrites can share a Lean invocation. Keep a separate axiom
    # report for each theorem, in the same order as the input rewrites.
    for body in sources if len(sources) > 1 else ():
        demand(body.startswith("import GMIR\n") and body.endswith(AUDIT))
    check_library("".join(sources), replaying=replaying, reuse=reuse)
    return elaborate(sources, replaying=replaying)


def elaborate(sources, *, replaying):
    """Check complete proofs. A shared time limit splits the group and accepts nothing."""
    if len(sources) == 1:
        source = sources[0]
    else:
        extra = "import AMDGCN\n" if any("import AMDGCN" in s for s in sources) else ""
        source = "import GMIR\n" + extra + "open GMIR\n" + bitwise.BIT_TACTICS
        for i, body in enumerate(sources):
            source += namespaced(i, body, extra)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/"Replay.lean"
        path.write_text(source)
        start = time.monotonic()
        try:
            run = run_tree(["lake","env","lean",str(path)], cwd=ROOT, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90)
        except subprocess.TimeoutExpired:
            if len(sources) < 2:
                raise
            run = None
        finally:
            count("lean_elab_ms", start)
    if run is None:
        mid = len(sources) // 2
        return [report for part in (sources[:mid], sources[mid:])
                for report in elaborate(part, replaying=replaying)]
    if replaying and run.returncode == 1 and "error:" in run.stdout:
        raise Rejected("Lean rejected proof: " + run.stdout[:1200])
    if run.returncode:
        raise RuntimeError(f"Lean returned {run.returncode}: {run.stdout[:1200]}")
    reports = [json.loads(line) for line in run.stdout.splitlines()]
    if len(reports) != len(sources) or any(
            type(r) is not dict or r.keys() != {"checked"} or type(r["checked"]) is not list
            for r in reports):
        raise RuntimeError("missing kernel report")
    return [sorted(r["checked"]) for r in reports]


def replay_limit(count):
    """Seconds for one replay process: the library check, then 90 s per proof at worst."""
    return LIBRARY_LIMIT + 120 + 90 * count


def certify(text, names, dag, proof, layout=None):
    source = proof_source(names, dag, proof, layout)
    body = dict(format=1, dependencies=checker(), rewrite=text, inputs=names, dag=dag,
                status="REFUTED" if "witness" in proof else "PROVED", proof=proof,
                lean=digest(source))
    if layout:
        body["layout"] = layout
    return source, body


def assumptions(names, dag):
    guard = dag.get("guard", ["true"])
    if guard == ["true"]:
        return {}
    return dict(assumptions=dict(inputs=names, guard=guard,
                                 scope="Input facts are assumed. LLVM analysis is unchecked."))


def semantic_key(dag, layout, conclusion):
    """Identify one local obligation. Register names carry no meaning."""
    from region_core import contract, statement
    if layout and "inputs" in layout:
        names = [row[0] for row in layout["inputs"]]
        layout = dict(layout, inputs=[row[1:] for row in layout["inputs"]])
        if "pointer_inputs" in layout:
            layout["pointer_inputs"] = sorted(names.index(x) for x in layout["pointer_inputs"])
    return statement.statement_key(dict(dag=dag, layout=layout), contract.DIRECTION,
                                   conclusion, checker_digest())


def prove_many(items, traces=None):
    return prove_batch(items, traces)


def bounded_cases(sources):
    try:
        return run_cases(sources)
    except subprocess.TimeoutExpired:
        if len(sources) == 1:
            return [([], "time limit")]
        mid = len(sources) // 2
        return bounded_cases(sources[:mid]) + bounded_cases(sources[mid:])


def exhausted(error):
    return any(term in error for term in ("time limit", "heartbeats", "maximum recursion depth"))


def strategy(proof):
    return "witness" if "witness" in proof else next(key for key in proof if key != "premise")


def unknown(trace):
    reason = next((e["reason"] for e in reversed(trace) if e["outcome"] == "budget"),
                  "bounded search exhausted with an open Lean goal")
    return dict(status="UNKNOWN", reason=reason)


def audited(lines):
    """Read the single axiom report that a verified case prints."""
    reports = [json.loads(x) for x in lines]
    if len(reports) != 1 or type(reports[0]) is not dict or reports[0].keys() != {"checked"}:
        raise RuntimeError("missing kernel report")
    return sorted(reports[0]["checked"])


def prove_batch(items, traces=None):
    """Share elaboration rounds without sharing successful or exhausted choices."""
    results = [None] * len(items)
    if traces is None:
        traces = [[] for _ in items]
    hits = search(items, traces)
    choices = {i: candidates(names, dag, layout, resolved=hits, index=i, trace=traces[i])
               for i, (_, names, dag, layout) in enumerate(items)}
    checked = False
    while choices:
        jobs = {}
        for i, options in list(choices.items()):
            proof = next(options, None)
            if proof is None:
                del choices[i]
                results[i] = (statement(*items[i][2:]), None)
            else:
                text, names, dag, layout = items[i]
                jobs[i] = (proof, *certify(text, names, dag, proof, layout))
        if not jobs:
            break
        if not checked:
            check_library("".join(source for _, source, _ in jobs.values()))
            checked = True
        answers = bounded_cases([source for _, source, _ in jobs.values()])
        for i, (lines, error) in zip(jobs, answers, strict=True):
            proof, source, body = jobs[i]
            if error is None:
                body["axioms"] = audited(lines)
                event(traces[i], strategy(proof), "selected", "kernel checked")
                results[i] = (source, dict(body=body, sha256=digest(body)))
                del choices[i]
            elif exhausted(error):
                event(traces[i], strategy(proof), "budget", "Lean budget exhausted")
            elif not proof.keys() & {"division", "float", "pairs", "words", "special", "enumerate", "premises", "ranges", "scalar", "bitwise", "facts",
                                     "fields", "semantics", "indexed"}:
                raise RuntimeError("Lean returned 1 for a fixed proof: " + error[:1200])
            elif any(msg in error for msg in ("unsolved goals", "has failed", "tactic failed",
                                              "Tactic `", "made no progress", "could not prove",
                                              "No goals to be solved")):
                event(traces[i], strategy(proof), "open", "Lean left an open goal")
            else:
                raise RuntimeError("Lean rejected generated source: " + error[:1200])
    return results


# The option of the replay program for `checked_results`.
REUSE = "--reuse-library-check"


def checked_results(jobs, *, fresh=True):
    """Replay canonical certificates in a fresh process before publishing them.

    Only this replay can reuse a stored library check, and only in a test that sets both variables of
    library_cache.py. The results then say so. Strict replay starts the same program without the option.
    `fresh` says that this command made each certificate. A certificate of an earlier run gets a real check.
    """
    reuse = fresh and library_cache.replays()
    data = [canonical(package) + b"\n" for package, _, _ in jobs]
    paths = [path for _, path, _ in jobs]
    run = run_tree([sys.executable, "-E", "-s", "-S", __file__, *([REUSE] if reuse else []), *paths],
                   input=b"".join(data), stdout=subprocess.PIPE,
                   timeout=replay_limit(len(jobs)) + (library_cache.WAIT if reuse else 0))
    run.check_returncode()
    reply = json.loads(run.stdout)
    for k, v in reply["stats"].items():
        STATS[k] += v
    results = reply["results"]
    for (package, _, certificate), raw, result in zip(jobs, data, results, strict=True):
        demand(result["replay"] == "ACCEPTED" and result["status"] == package["body"]["status"])
        if reply["stats"]["library_replay_reuse_count"]:
            result["libraryCheck"] = "reused"
        if certificate:
            with certificate.open("xb") as out:
                out.write(raw)
        result["certificate"] = str(certificate) if certificate else package
    return results


DIRECTIONS = ("forward", "reverse")


def reverse_dag(dag, trapping=False):
    if "model" in dag:
        raise Unsupported("directional model has no reverse encoding")
    reverse = traps.reverse(dag) if trapping else dict(dag, outputs=[[b, a] for a, b in dag["outputs"]])
    dag = dict(dag, nodes=reverse["nodes"]) if trapping else dag
    if "low" in dag and "witness" in frozen.search(reverse["outputs"]):
        raise Unsupported("unmatched projected freeze choices")
    if "nodes" in dag:
        # The decoder requires first-use postorder, including multi-result nodes.
        nodes, indices = [], {}

        def visit(ref):
            kind, i, slot = ref
            if kind != "n":
                return ref
            if i not in indices:
                op, widths, args = dag["nodes"][i]
                operands = [visit(a) for a in args]
                indices[i] = len(nodes)
                nodes.append([op, widths, operands])
            return ["n", indices[i], slot]

        reverse["outputs"] = [[visit(a), visit(b)] for a, b in reverse["outputs"]]
        reverse["nodes"] = nodes
        if trapping and len(nodes) > 64:
            raise Unsupported("too many nodes")
    return reverse


def obligations(item):
    text, names, dag, layout = item
    yield item
    try:
        trapping, given = conditions(text)
        if trapping or given:
            # The conditions depend on the direction, so the text is decoded again (integration/traps.py) with all
            # limits of `read_rewrite`.
            back = read_rewrite(text, reverse=True)
            if not given:
                # The exchange of the decoded conditions has its own node limit.
                reverse_dag(dag, trapping)
            yield text, *back
        else:
            yield text, names, reverse_dag(dag), layout
    except Unsupported as exc:
        yield exc


def envelope(item, records):
    text, names, dag, layout = item
    body = dict(format=2, goal="equivalence", dependencies=checker(), rewrite=text,
                inputs=names, dag=dag, layout=layout, status=equivalence(**records), **records)
    return dict(body=body, sha256=digest(body))


def direction_record(direction, obligation, evidence):
    if isinstance(obligation, Unsupported):
        return dict(direction=direction, status="UNSUPPORTED")
    text, names, dag, layout = obligation
    statement = digest(dict(direction=direction, rewrite=text, inputs=names, dag=dag, layout=layout))
    record = dict(direction=direction, statementSHA256=statement, status="UNKNOWN")
    if evidence is not None:
        record.update((k, evidence[k]) for k in ("status", "proof", "lean", "axioms"))
    return record


def freeze_observations(names, dag, proof):
    """Display the environments from Freeze.wrongInput and Freeze.splitChoice."""
    if "freeze" not in dag or "witness" not in proof:
        return {}
    indices = proof["witness"]
    source = dag["outputs"][indices[0]][0]
    if len(indices) == 1:
        values = {name: int(i == source[0]) for i, name in enumerate(names)}
        outputs = [[1, 0]]
    else:
        values = dict.fromkeys(names, "poison")
        # No single source choice can equal both target values.
        outputs = [[dict(choice=source[1]), bit] for bit in (0, 1)]
    return dict(counterexample=dict(guard=True, inputs=values, indices=indices, outputs=outputs))


def describe(item, record):
    text, names, dag, layout = item
    model = "freeze" if "freeze" in dag else "Rule.Valid"
    if layout and "scalable" in layout:
        model = "Rule.ScalableValid"
    rule = dag.get("mir", dag)
    result = dict(record, rewriteSHA256=hashlib.sha256(text.encode()).hexdigest(),
                  scope=dict(outputs=rule.get("outputs"), layout=layout, model=dag.get("model", model)),
                  **assumptions(names, rule))
    result.setdefault("assumptions", dict(inputs=names, guard=["true"]))
    if "proof" in record:
        result.update(replay="ACCEPTED", strategy=strategy(record["proof"]),
                      **freeze_observations(names, dag, record["proof"]))
    return result


def equivalences(jobs, *, explain=False):
    """Search both directions together and replay only the available evidence."""
    split = [list(obligations(item)) for item, _, _ in jobs]
    items = [o for pair in split for o in pair if not isinstance(o, Unsupported)]
    traces = [[] for _ in items]
    attempts = iter(zip(prove_many(items, traces), traces, strict=True))
    answers, checks, indices = [], [], []
    for i, ((item, path, cert), pair) in enumerate(zip(jobs, split, strict=True)):
        records, details = {}, {}
        for direction, obligation in zip(DIRECTIONS, pair, strict=True):
            evidence, trace = None, []
            info = {}
            if isinstance(obligation, Unsupported):
                info["reason"] = str(obligation)
                event(trace, "encoding", "unavailable", str(obligation))
            else:
                (_, package), trace = next(attempts)
                if package:
                    evidence = package["body"]
                else:
                    info.update(unknown(trace))
            records[direction] = direction_record(direction, obligation, evidence)
            if explain:
                info["explain"] = trace
            details[direction] = info
        answers.append(details)
        if any("proof" in r for r in records.values()):
            checks.append((envelope(item, records), path, cert))
            indices.append(i)
        else:
            details.update(goal="equivalence", status=equivalence(**records))
            for direction, o in zip(DIRECTIONS, pair, strict=True):
                details[direction].update(describe(item if isinstance(o, Unsupported) else o, records[direction]))
    if checks:
        for i, result in zip(indices, checked_results(checks), strict=True):
            for direction in DIRECTIONS:
                result[direction].update(answers[i][direction])
            answers[i] = result
    for result in answers:
        if result["status"] in ("UNKNOWN", "UNSUPPORTED"):
            result["reason"] = next(result[d]["reason"] for d in DIRECTIONS
                                    if result[d]["status"] == result["status"])
    return answers


def reconstruct_pair(item, body):
    records, results, audits = {}, {}, []
    for direction, obligation in zip(DIRECTIONS, obligations(item), strict=True):
        record = body[direction]
        demand(type(record) is dict)
        evidence = None
        if "proof" in record:
            demand(not isinstance(obligation, Unsupported))
            text, names, dag, layout = obligation
            source, evidence = certify(text, names, dag, record["proof"], layout)
            evidence["axioms"] = record["axioms"]
            audits.append((source, evidence["axioms"]))
        records[direction] = direction_record(direction, obligation, evidence)
        result = describe(item if isinstance(obligation, Unsupported) else obligation, records[direction])
        if isinstance(obligation, Unsupported):
            result["reason"] = str(obligation)
        elif evidence is None:
            result["reason"] = "no checked evidence for this direction"
        results[direction] = result
    demand(audits and canonical(envelope(item, records)["body"]) == canonical(body))
    status = equivalence(**results)
    result = dict(goal="equivalence", status=status, replay="ACCEPTED", **results)
    if status in ("UNKNOWN", "UNSUPPORTED"):
        result["reason"] = next(r["reason"] for r in results.values() if r["status"] == status)
    return audits, result


def decode_certificate(data, original, *, allow_pair=False):
    try:
        package = parse(data.decode())
        demand(canonical(package) + b"\n" == data)
        demand(type(package) is dict and package.keys() == {"body","sha256"})
        body = package["body"]
        demand(type(body) is dict and digest(body) == package["sha256"])
        text = body["rewrite"]
        demand(type(text) is str)
        if original is not None and text.encode() != original:
            raise Rejected("certificate does not match the requested rewrite")
        names, dag, layout = read_rewrite(text)
        if allow_pair and body["format"] == 2:
            return reconstruct_pair((text, names, dag, layout), body)
        source, expected = certify(text, names, dag, body["proof"], layout)
        expected["axioms"] = body["axioms"]
        demand(canonical(expected) == canonical(body))
    except (KeyError, TypeError, IndexError, Invalid, Unsupported, UnicodeError, RecursionError) as e:
        raise Rejected("invalid evidence") from e
    return [(source, expected["axioms"])], dict(status=body["status"], replay="ACCEPTED", proof=body["proof"],
                strategy=strategy(body["proof"]),
                **freeze_observations(names, dag, body["proof"]),
                **assumptions(names, dag),
                rewriteSHA256=hashlib.sha256(text.encode()).hexdigest(),
                statementSHA256=digest(dict(dag=dag, scalable=layout["scalable"])
                                       if layout and "scalable" in layout else dag),
                axioms=expected["axioms"])


def reconstruct(data, original):
    [(source, _)], result = decode_certificate(data, original)
    return source, result


def replay_many(items, *, reuse=False):
    jobs = [decode_certificate(data, original, allow_pair=True) for data, original in items]
    checks = [check for audits, _ in jobs for check in audits]
    audits = check_sources([source for source, _ in checks], replaying=True, reuse=reuse)
    for (_, expected), axioms in zip(checks, audits, strict=True):
        demand(axioms == expected)
    return [result for _, result in jobs]


if __name__ == "__main__":
    # One canonical JSON line per original MIR path. Replay never calls search.
    allowed = sys.argv[1:2] == [REUSE]
    answers = replay_many(((data, Path(path).read_bytes())
                           for data, path in zip(sys.stdin.buffer, sys.argv[1 + allowed:], strict=True)), reuse=allowed)
    print(json.dumps(dict(results=answers, stats=STATS)))
