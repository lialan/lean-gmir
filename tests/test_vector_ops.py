"""Lane-wise operations, reductions and bit conversions: acceptance cases 27C10 to 27C16.

`run` interprets MIR text from LangRef and GenericOpcode.md with integers of Python. It uses nothing of the
pipeline. `Meaning` compares it with the typed operations of GMIR/VectorLanes.lean and GMIR/VectorCast.lean, and
the instructions of the importer with the proved ones. `Import` checks forms without a claim. `Production` runs
the pairs of vector_ops_cases.py through `gmir diff` and strict replay.
"""
from functools import reduce
import json
import re
import shutil
import unittest

import flag_cases
import region_fixtures as fx
import families
from families import compare
import region_graph
from pairs import CARRY, DIVREM, PAIRS
import region_program
from explicit_semantics import Semantics as Fixture
import region_vector
import region_vector_ops
import test_flags
import test_vector
import vector_cases
import vector_ops_cases
from mir import Invalid, Unsupported
from test_region_replay import edit, reseal
from test_vector import allowed, answers, entry_types, flat, function_of, graph, lanes_of, lean, machine_errors

TRAP = test_flags.TRAP
signed = test_flags.signed
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
COMPARE = dict(eq=lambda a, b: a == b, ne=lambda a, b: a != b, lt=lambda a, b: a < b, le=lambda a, b: a <= b,
               gt=lambda a, b: a > b, ge=lambda a, b: a >= b)
OTHERS = {f"G_{x}" for x in (
    "ABDS ABDU BITREVERSE BSWAP CLMUL CLMULH CLMULR CTLS CTLZ CTPOP CTTZ CTLZ_ZERO_POISON CTTZ_ZERO_POISON SAVGCEIL SAVGFLOOR "
    "UAVGCEIL UAVGFLOOR SCMP UCMP SMULH UMULH SSUBSAT USUBSAT UADDSAT USHLSAT SSHLSAT FSHL FSHR ROTL ROTR TRUNC_SSAT_S "
    "TRUNC_SSAT_U TRUNC_USAT_U").split()}
FOLDS = dict(ADD=lambda x, y: x + y, MUL=lambda x, y: x * y, AND=lambda x, y: x & y, OR=lambda x, y: x | y,
             XOR=lambda x, y: x ^ y, UMIN=min, UMAX=max)


def constructor(name):
    """The name of `Op` in the Lean text `.bin .NAME {0} {1}` of the family."""
    return families.OPERATIONS["G_" + name].lean.split()[1].removeprefix(".")


def clamp(x, low, high):
    return min(max(x, low), high)


def carryless(a, b):
    """The product of two polynomials over one bit."""
    return reduce(int.__xor__, (a << k for k in range(b.bit_length()) if b >> k & 1), 0)


def other(name, w, args, widths):
    """An operation of GenericOpcode.md on defined operands, from exact integers. None is poison."""
    v, a, b = widths[0], args[0], args[-1]
    s, t = signed(a, v), signed(b, widths[-1])
    bits = f"{a:0{v}b}"
    half, top = 1 << (w - 1), (1 << w) - 1
    zeros = v - a.bit_length()
    if name.endswith("_ZERO_POISON"):
        return None if a == 0 else other(name.removesuffix("_ZERO_POISON"), w, args, widths)
    if name in ("G_USHLSAT", "G_SSHLSAT"):  # An amount that is not less than the width is poison.
        return None if b >= w else min(a * 2 ** b, top) if name[2] == "U" else clamp(s * 2 ** b, -half, half - 1) % (1 << w)
    if name in ("G_FSHL", "G_FSHR", "G_ROTL", "G_ROTR"):  # The amount counts modulo the width.
        both, k = a << w | (args[1] if "FSH" in name else a), b % w
        return (both << k >> w if name[-1] == "L" else both >> k) % (1 << w)
    return dict(
        G_ABDS=lambda: abs(s - t), G_ABDU=lambda: abs(a - b), G_BITREVERSE=lambda: int(bits[::-1], 2),
        G_BSWAP=lambda: int.from_bytes(a.to_bytes(v // 8, "little"), "big"),
        G_CLMUL=lambda: carryless(a, b), G_CLMULH=lambda: carryless(a, b) >> w, G_CLMULR=lambda: carryless(a, b) >> (w - 1),
        # The copies of the sign bit below the sign bit.
        G_CTLS=lambda: len(bits) - len(bits.lstrip(bits[0])) - 1,
        G_CTLZ=lambda: zeros, G_CTPOP=lambda: bits.count("1"), G_CTTZ=lambda: len(bits) - len(bits.rstrip("0")),
        G_SAVGCEIL=lambda: (s + t + 1) // 2, G_SAVGFLOOR=lambda: (s + t) // 2, G_UAVGCEIL=lambda: (a + b + 1) // 2,
        G_UAVGFLOOR=lambda: (a + b) // 2, G_SCMP=lambda: (s > t) - (s < t), G_UCMP=lambda: (a > b) - (a < b),
        G_SMULH=lambda: s * t >> w, G_UMULH=lambda: a * b >> w, G_SSUBSAT=lambda: clamp(s - t, -half, half - 1),
        G_USUBSAT=lambda: max(a - b, 0), G_UADDSAT=lambda: min(a + b, top), G_TRUNC_SSAT_S=lambda: clamp(s, -half, half - 1),
        G_TRUNC_SSAT_U=lambda: clamp(s, 0, top), G_TRUNC_USAT_U=lambda: min(a, top))[name]() % (1 << w)


def scalar(op, flags, w, args, widths):
    """One lane. The answer is a number, None for poison, or TRAP."""
    name, _, extra = op.partition(":")
    if name == "G_ICMP" and None not in args:
        a, b = ((signed(x, widths[0]) for x in args) if extra[0] == "s" else args)
        return int(COMPARE[extra if extra in ("eq", "ne") else extra[1:]](a, b))
    if name == "G_SEXT_INREG":
        return None if args[0] is None else signed(args[0] % (1 << int(extra)), int(extra)) % (1 << w)
    if name in ("G_SMIN", "G_SMAX", "G_UMIN", "G_UMAX", "G_SADDSAT", "G_ABS"):
        if None in args:
            return None
        s = [signed(x, w) for x in args]
        if name == "G_ABS":
            return abs(s[0]) % (1 << w)
        if name == "G_SADDSAT":
            return clamp(sum(s), -(1 << (w - 1)), (1 << (w - 1)) - 1) % (1 << w)
        return (min if name[3:] == "MIN" else max)(s if name[2] == "S" else args) % (1 << w)
    if name in OTHERS:
        return None if None in args else other(name, w, args, widths)
    return test_flags.value(name, flags, w, args, widths)


def exact(op, w, a, b, c=0):
    """Both results of one lane from exact integers (GenericOpcode.md and LangRef.md). A carry input is 0 or 1."""
    if op in DIVREM:
        return tuple(test_flags.value(f"G_{op[2]}{x}", (), w, [a, b], [w, w]) for x in ("DIV", "REM")) if test_flags.value(
            f"G_{op[2]}DIV", (), w, [a, b], [w, w]) != TRAP else TRAP
    if None in (a, b, c):
        return None, None
    x, y = (signed(a, w), signed(b, w)) if op[2] == "S" else (a, b)
    r = x * y if "MUL" in op else x + y + c if "ADD" in op else x - y - c
    low, high = (-(1 << (w - 1)), 1 << (w - 1)) if op[2] == "S" else (0, 1 << w)
    return r % (1 << w), int(not low <= r < high)


def spread(rows, v):
    """The bits of a vector, lowest first. None is a bit of a poison lane."""
    return [None if x is None else x >> k & 1 for x in rows for k in range(v)]


def gather(bits, w):
    """LangRef, bitcast: a store and a load in a little-endian layout."""
    rows = [bits[k:k + w] for k in range(0, len(bits), w)]
    return [None if None in row else sum(b << k for k, b in enumerate(row)) for row in rows]


def operation(op, flags, to, args, types):
    """One vector operation. A vector is a list. `to` has one type for each result."""
    n, w = lanes_of(to[0])
    if op.startswith("G_VECREDUCE_"):
        v, name = lanes_of(types[0])[1], op[12:]
        if None in args[0]:
            return [None]
        if name in ("SMIN", "SMAX"):
            return [(min if name == "SMIN" else max)(signed(x, v) for x in args[0]) % (1 << v)]
        out = args[0][0]
        for x in args[0][1:]:
            out = FOLDS[name](out, x) % (1 << v)
        return [out]
    if op in ("G_BITCAST", "G_UNMERGE_VALUES"):
        rows = gather(spread(flat(args[0]), lanes_of(types[0])[1]), w)
        size = n or 1
        parts = [rows[k:k + size] for k in range(0, len(rows), size)]
        assert len(parts) == len(to)
        return [part if n else part[0] for part in parts]
    if op in PAIRS:
        if n is None:
            row = exact(op, w, *args)
            return [TRAP] * 2 if row == TRAP else [*row]
        rows = [exact(op, w, *x) for x in zip(*args)]
        return [TRAP] * 2 if TRAP in rows else [[r[j] for r in rows] for j in (0, 1)]
    count = n or next((lanes_of(t)[0] for t in types if lanes_of(t)[0]), None)
    widths = [lanes_of(t)[1] for t in types]
    if count is None:
        return [scalar(op, flags, w, args, widths)]
    out = [scalar(op, flags, w, [x[k] if type(x) is list else x for x in args], widths) for k in range(count)]
    return [TRAP if TRAP in out else out]


def run(lines, inputs, high=0):
    """Execute one block. Return the observed values by register, or TRAP. `high` has the bits that an extension does not say."""
    regs, types = {}, {}
    for s in lines:
        if s.startswith("S_ENDPGM"):
            return {x: regs[x] for x in re.findall(r"implicit ([$%]\w+)", s)}
        left, _, code = s.partition(" = ")
        names = re.findall(r"%\d+|\$\w+", code)
        *flags, op = re.match(r"(?:[a-z]+ )*(?:G_[A-Z_]+|COPY)", code)[0].split()
        if left[0] == "$":
            regs[left] = regs[names[0]]
            continue
        places, to = zip(*re.findall(r"(%\d+):\w+\(([^)]*)\)", left))
        args = [inputs[x] if x[0] == "$" else regs[x] for x in names]
        if op == "COPY":
            found = args
        elif op == "G_CONSTANT":
            found = [int(code.split()[-1]) % (1 << lanes_of(to[0])[1])]
        elif "_VECTOR" in op:
            numbers = [int(x) for x in re.findall(r", (-?\d+)(?=,|$)", code)]
            found = [test_vector.vector_op(op, to[0], args, numbers, test_vector.split_mask(code))]
        else:
            if op == "G_ICMP":
                op += ":" + re.search(r"intpred\((\w+)\)", code)[1]
            elif op == "G_SEXT_INREG":
                op += ":" + code.split()[-1]
            before = [types[x] for x in names]
            found = operation("G_ZEXT" if op == "G_ANYEXT" else op, flags, to, args, before)
            if op == "G_ANYEXT" or op.startswith("G_VECREDUCE_"):
                v, w = lanes_of(before[0])[1], lanes_of(to[0])[1]
                more = high % (1 << w) >> v << v
                found = [[x if x is None else x | more for x in y] if type(y) is list else y if y is None else y | more for y in found]
        if TRAP in found:
            return TRAP
        regs.update(zip(places, found, strict=True))
        types.update(zip(places, to))
    raise AssertionError("no return")


def rows_of(types):
    """The registers of each operand, from 0 on."""
    out, at = [], 0
    for t in types:
        n = lanes_of(t)[0] or 1
        out.append([*range(at, at + n)])
        at += n
    return out


def lane_forms():
    """Each lane-wise operation: operand types, the code of %r, its type, the operand types of one lane and the key."""
    out = []
    for n, w in ((2, 16), (3, 32), (4, 8), (5, 64), (16, 32)):
        v, b = f"<{n} x i{w}>", f"<{n} x i1>"
        up, down = f"<{n} x i{2 * w}>", f"<{n} x i{w // 2}>"
        for op in sorted(region_vector_ops.SAME - {"G_ABS", "G_BITREVERSE", "G_BSWAP", "G_SEXT_INREG"}):
            out.append(([v, v], f"{op} %o0, %o1", v))
        out += [([v], f"{op} %o0", v) for op in ("G_ABS", "G_BITREVERSE", *(["G_BSWAP"] if w % 16 == 0 else []))]
        out += [([v], f"{op} %o0", down) for op in ("G_TRUNC", "nuw nsw G_TRUNC", "G_TRUNC_SSAT_S", "G_TRUNC_SSAT_U", "G_TRUNC_USAT_U")]
        out += [([v], f"{op} %o0", up) for op in ("G_ZEXT", "G_SEXT", "nneg G_ZEXT")]
        out += [([v, v], f"G_ICMP intpred({p}), %o0, %o1", b) for p in compare.PREDICATES]
        out += [([v, v], f"{op} %o0, %o1", down) for op in ("G_SCMP", "G_UCMP")]
        out += [([v, a], f"{op} %o0, %o1", v) for op in ("G_SHL", "G_LSHR", "G_ASHR", "G_ROTL", "G_ROTR", "G_USHLSAT", "G_SSHLSAT",
                                                         "nuw nsw G_SHL", "exact G_LSHR") for a in (v, down)]
        out += [([v, v, v], f"{op} %o0, %o1, %o2", v) for op in ("G_FSHL", "G_FSHR")]
        out += [([v], f"{op} %o0", to) for op in sorted(region_vector_ops.COUNTS) for to in (v, up)]
        out += [([c, v, v], "G_SELECT %o0, %o1, %o2", v) for c in (b, "i1")]
        out += [([v, v], f"{op} %o0, %o1", v) for op in ("nuw G_ADD", "nsw G_SUB", "nuw nsw G_MUL", "disjoint G_OR")]
        out += [([v, v], f"{op} %o0, %o1", v) for op in ("G_UDIV", "G_SDIV", "G_UREM", "G_SREM", "exact G_UDIV")]
        out.append(([v], f"G_SEXT_INREG %o0, {w // 2}", v))
    return out


def pair_forms():
    """Each lane-wise operation with two results: operand types, the operation and the result types."""
    out = []
    for n, w in ((2, 16), (3, 32), (4, 8), (5, 64)):
        v, b = f"<{n} x i{w}>", f"<{n} x i1>"
        out += [([v, v, *[b] * (op in CARRY)], op, (v, v if op in DIVREM else b)) for op in sorted(PAIRS)]
    return out


def pair_code(types, op, to):
    """The function of one operation with two results. It returns both."""
    lines = [f"%o{k}:_({t}) = COPY $vgpr{40 * k}" for k, t in enumerate(types)]
    code = f"%r:_({to[0]}), %s:_({to[1]}) = {op} " + ", ".join(f"%o{k}" for k in range(len(types)))
    return fx.number([*lines, code, f"S_ENDPGM 0, implicit %r({to[0]}), implicit %s({to[1]})"])


# (type of the operand, types of the results). One result is G_BITCAST, and several are G_UNMERGE_VALUES.
CASTS = ((("<4 x i8>", "i32"), ("i32", "<4 x i8>"), ("<2 x i16>", "i32"), ("<4 x i8>", "<2 x i16>"), ("<2 x i16>", "<4 x i8>"),
          ("<3 x i32>", "i96"), ("i96", "<3 x i32>"), ("<3 x i32>", "<2 x i48>"), ("<2 x i48>", "<3 x i32>"), ("<4 x i1>", "i4"),
          ("i4", "<4 x i1>"), ("<16 x i8>", "<2 x i64>"), ("<2 x i64>", "<16 x i8>"), ("<16 x i8>", "i128"), ("<12 x i8>", "<3 x i32>"),
          ("<6 x i16>", "<4 x i24>"), ("<9 x i8>", "i72"), ("<32 x i1>", "i32"), ("<2 x i32>", "i64"), ("<8 x i32>", "<4 x i64>")),
         (("<4 x i32>", ["i32"] * 4), ("<4 x i32>", ["<2 x i32>"] * 2), ("<4 x i32>", ["i64"] * 2), ("<2 x i32>", ["i16"] * 4),
          ("<3 x i32>", ["i48"] * 2), ("<6 x i16>", ["<3 x i16>"] * 2), ("<2 x i64>", ["i32"] * 4), ("<4 x i8>", ["i16"] * 2)))


def cast_code(source, to):
    """The function of one conversion. It returns each result."""
    names = [f"%r{k}" for k in range(len(to))]
    op = "G_BITCAST" if len(to) == 1 else "G_UNMERGE_VALUES"
    left = ", ".join(f"{x}:_({t})" for x, t in zip(names, to))
    seen = ", ".join(f"implicit {x}({t})" for x, t in zip(names, to))
    return fx.number([f"%o:_({source}) = COPY $vgpr0", f"{left} = {op} %o({source})", f"S_ENDPGM 0, {seen}"])


def cast_forms():
    return [(s, [t] if type(t) is str else t) for part in CASTS for s, t in part]


def cast_term(source, to):
    """The `Cast` of GMIR/VectorCast.lean: the pieces and the levels that the importer selects."""
    from math import gcd
    (n, v), w = lanes_of(source), lanes_of(to[0])[1]
    g = gcd(v, w)
    return f"(Cast.mk {v} {v // g} {region_vector_ops.fans(w // g)} {[*range(n or 1)]})"


class Meaning(unittest.TestCase):
    BASE = 200

    def test_the_theorems(self):
        """The theorems use the standard axioms only, and the files have no unproved part."""
        names = []
        for file in ("VectorLanes", "VectorCast", "Endian", "VectorPairs", "VectorComposition"):
            source = (fx.ROOT / f"GMIR/{file}.lean").read_text()
            self.assertIsNone(re.search(r"\b(sorry|admit|native_decide|axiom)\b", source))
            space = []
            for m in re.finditer(r"^(namespace|section|end|theorem)\b ?([\w.]*)", source, re.M):
                if m[1] in ("namespace", "section"):
                    space.append(m[2] if m[1] == "namespace" else "")
                elif m[1] == "end":
                    space.pop()
                else:
                    names.append(".".join([*filter(None, space), m[2]]))
        for name in ("LaneOp.lower_sound", "LaneOp.lower_traps", "LaneOp.eval_local", "LanePair.lower_sound", "LanePair.lower_traps",
                     "Reduction.lower_sound", "Lanes.reduce_perm", "Lanes.reduce_poison", "Lanes.reduce_neutral", "Cast.lower_sound", "Cast.lower_sound_endian", "Lanes.regroupEndian_lane",
                     "Lanes.round_trip_endian", "Lanes.round_trip", "Lanes.round_trip_poison"):
            self.assertIn("GMIR." + name, names)
        text = lean("\n".join(f"#print axioms {n}" for n in names))
        for name in names:
            found = re.search(rf"'{re.escape(name)}' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", text)
            self.assertTrue(found, name)
            self.assertLessEqual({x.strip() for x in (found[2] or "").split(",") if x.strip()}, AXIOMS, name)

    def instructions(self, lines, results, big=False):
        """The new instructions of the last operation, and the registers of the results. The entry has the registers from 0."""
        doc = graph(lines)
        if big:
            module = fx.module({"f": lines}).replace('datalayout = "e-', 'datalayout = "E-')
            doc = region_graph.graph_of(module, "f", "old").doc
        order = [f"{i['id']}#{j}" for i in doc["instrs"] for j in range(len(i["defs"]))]
        first = sum(i["opKey"] == "COPY" and any("loc" in r for r in i["reads"]) for i in doc["instrs"])
        names = {i: k if k < first else self.BASE + k - first for k, i in enumerate(order)}
        p = region_program.Program(doc, names)
        insts = [i for i in p.blocks[0][0] if i[1] >= self.BASE]
        self.assertEqual([i[1] for i in insts], [*range(self.BASE, self.BASE + len(order) - first)], lines)
        seen = [names[o["read"]["def"]] for o in doc["exits"][0]["observes"]]
        self.assertEqual(len(seen), results, lines)
        return region_program.lean_list(map(region_program.lean_inst, insts)), seen

    def test_the_importer_writes_the_proved_lane_operations(self):
        """`rfl` between the instructions of each lane-wise operation and `LaneOp.lower`. The rule is the scalar instruction."""
        body = []
        for types, code, to in lane_forms():
            n, _ = lanes_of(to)
            one = [f"i{lanes_of(t)[1]}" for t in types]
            scalar_code = graph(function_of(one, code, f"i{lanes_of(to)[1]}"))
            p = region_program.Program(scalar_code, {i["id"] + "#0": k for k, i in enumerate(scalar_code["instrs"]) if i["defs"]})
            rule = region_program.lean_inst(p.blocks[0][0][-1])
            insts, seen = self.instructions(function_of(types, code, to), n)
            srcs = [row * (n if len(row) == 1 else 1) for row in rows_of(types)]
            term = f"(LaneOp.mk ({rule} : Inst).w ({rule} : Inst).e {srcs} {n})"
            body += [f"example : LaneOp.lower {self.BASE} {term} = {insts} := by rfl",
                     f"example : LaneOp.results {self.BASE} {term} = {seen} := by rfl"]
        self.assertGreater(len(body), 500)
        lean("\n".join(body))

    def test_the_importer_writes_the_proved_pairs(self):
        """The same for `LanePair.lower`. The two rules are the two instructions of the scalar operation."""
        body = []
        for types, op, to in pair_forms():
            n, w = lanes_of(to[0])
            one = [f"i{lanes_of(t)[1]}" for t in types]
            doc = graph(pair_code(one, op, [f"i{lanes_of(t)[1]}" for t in to]))
            names = [f"{i['id']}#{j}" for i in doc["instrs"] for j in range(len(i["defs"]))]
            p = region_program.Program(doc, {x: k for k, x in enumerate(names)})
            a, b = (f"({region_program.lean_inst(i)} : Inst)" for i in p.blocks[0][0][-2:])
            insts, seen = self.instructions(pair_code(types, op, to), 2 * n)
            term = f"(LanePair.mk {a}.w {b}.w {a}.e {b}.e {rows_of(types)} {n})"
            body += [f"example : LanePair.lower {self.BASE} {term} = {insts} := by rfl",
                     f"example : LanePair.firsts {self.BASE} {term} ++ LanePair.seconds {self.BASE} {term} = {seen} := by rfl"]
        self.assertEqual(len(body), 2 * 4 * 12)
        lean("\n".join(body))

    def test_the_importer_writes_the_proved_reductions(self):
        body = []
        for name in vector_ops_cases.REDUCTIONS:
            for n, w in ((2, 1), (2, 16), (3, 32), (4, 8), (7, 16), (16, 64)):
                insts, seen = self.instructions(function_of([f"<{n} x i{w}>"], f"G_VECREDUCE_{name} %o0", f"i{w}"), 1)
                key = constructor(name)
                term = f"(Reduction.mk {w} .{key} {[*range(n)]})"
                body += [f"example : Reduction.lower {self.BASE} {term} = {insts} := by rfl",
                         f"example : [Reduction.result {self.BASE} {term}] = {seen} := by rfl",
                         f"example : (Op.neutral {w} .{key}).isSome := by rfl"]
        lean("\n".join(body))

    def test_the_importer_writes_the_proved_conversions(self):
        body = []
        for source, to in cast_forms():
            if lanes_of(source)[1] == lanes_of(to[0])[1]:
                continue  # Only copies.
            term = cast_term(source, to)
            insts, seen = self.instructions(cast_code(source, to), (lanes_of(to[0])[0] or 1) * len(to))
            body += [f"example : Cast.lower {self.BASE} {term} = {insts} := by rfl",
                     f"example : Cast.results {self.BASE} {term} = {seen} := by rfl",
                     f"example : Cast.width {term} = {lanes_of(to[0])[1]} := by rfl",
                     f"example : Cast.Formed {term} := by simp [Cast.Formed, Cast.Levels] <;> decide"]
            if len(to) > 1:
                with self.assertRaisesRegex(Unsupported, "vector-layout"):
                    self.instructions(cast_code(source, to), len(to), big=True)
                continue
            big = f"(Cast.ordered true {term})"
            insts, seen = self.instructions(cast_code(source, to), (lanes_of(to[0])[0] or 1) * len(to), big=True)
            body += [f"example : Cast.lower {self.BASE} {big} = {insts} := by rfl",
                     f"example : Lanes.inOrder true (Cast.results {self.BASE} {big}) = {seen} := by rfl"]
        self.assertGreater(len(body), 120)
        lean("\n".join(body))

    def test_the_typed_operations_agree_with_langref(self):
        """`Lanes.regroup` and `Lanes.reduce` against the reference, on defined and poison lanes."""
        body, want = [
            "def shown {w : Nat} (xs : Lanes w) : String := \" \".intercalate (xs.map fun x =>",
            "  match x with | .poison => \"p\" | .val y => toString y.toNat)",
            "def lanes (w : Nat) (xs : List (Option Nat)) : Lanes w := xs.map fun x =>",
            "  match x with | none => .poison | some y => .val (BitVec.ofNat w y)"], []

        def text(row):
            return "[" + ", ".join("none" if x is None else f"some {x}" for x in row) + "]"

        def numbers(row):
            return " ".join("p" if x is None else str(x) for x in row)
        for poison in (False, True):
            for source, to in cast_forms():
                (n, v), (m, w) = lanes_of(source), lanes_of(to[0])
                row = [None if poison else 1 << (v - 1)] + [0] * ((n or 1) - 1)
                body.append(f"#eval IO.println (shown (Lanes.regroup {w} {(m or 1) * len(to)} (lanes {v} {text(row)})))")
                found = operation("G_UNMERGE_VALUES", [], to, [row if n else row[0]], [source])
                want.append(numbers([x for part in found for x in flat(part)]))
                # Independent MSB-first bit stream. A missing bit poisons its destination lane.
                stream = "".join("p" * v if x is None else format(x, f"0{v}b") for x in row)
                groups = [stream[i:i+w] for i in range(0, len(stream), w)]
                want.append(numbers([None if "p" in bits else int(bits, 2) for bits in groups]))
                body.append(f"#eval IO.println (shown (Lanes.regroupEndian true {w} {len(groups)} (lanes {v} {text(row)})))")
            for name in vector_ops_cases.REDUCTIONS:
                for n, v in ((2, 1), (3, 32), (4, 8), (5, 16)):
                    row = [None if poison else 1 << (v - 1)] + [1] * (n - 1)
                    body.append(f"#eval IO.println (shown [Lanes.reduce .{constructor(name)} (lanes {v} {text(row)})])")
                    want.append(numbers(operation("G_VECREDUCE_" + name, [], [f"i{v}"], [row], [f"<{n} x i{v}>"])))
        self.assertEqual(lean("\n".join(body)).splitlines(), want)


class Import(unittest.TestCase):
    V = "<4 x i32>"

    def program(self, types, code, to):
        return region_program.Program(graph(function_of(types, code, to)))

    def test_illegal_forms_are_rejected(self):
        """Forms that MachineVerifier.cpp rejects at the pin."""
        for name, lines in self.illegal().items():
            with self.subTest(name), self.assertRaises(Invalid):
                region_program.Program(graph(lines))

    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_the_machine_verifier(self):
        """The MachineVerifier of `LLC` accepts each pair and conversion of this stage, and it rejects each illegal form.

        `LLC` can be a later build than the model pin. The gate prints its revision.
        """
        pairs = {**vector_ops_cases.build(), **vector_ops_cases.unmodeled(), **vector_ops_cases.unstable()}
        for side in (0, 1):
            code, found, text = machine_errors({n: c[side] for n, c in pairs.items()})
            self.assertEqual((code, found), (0, []), text)

        def alone(lines):
            """Without the copies from registers, whose sizes are not those of the types."""
            return [re.sub(r"= COPY \$vgpr\d+$", "= G_IMPLICIT_DEF", s) for s in lines]
        code, found, text = machine_errors({f"cast{k}": alone(cast_code(*form)) for k, form in enumerate(cast_forms())})
        self.assertEqual((code, found), (0, []), text)
        for name, lines in self.illegal().items():
            with self.subTest(name):
                self.assertTrue(machine_errors({"f": alone(lines)})[1])

    def illegal(self):
        v, three = self.V, "<3 x i32>"
        rows = (
            ([v, three], "G_ADD %o0, %o1", v), ([v, v], "G_ADD %o0, %o1", "<4 x i16>"), ([v, "i32"], "G_ADD %o0, %o1", v),
            ([v, v], "G_ICMP intpred(eq), %o0, %o1", "i1"), ([v, v], "G_ICMP intpred(eq), %o0, %o1", "<3 x i1>"),
            (["i32", "i32"], "G_ICMP intpred(eq), %o0, %o1", "<2 x i1>"),
            (["<3 x i1>", v, v], "G_SELECT %o0, %o1, %o2", v), (["<4 x i1>", "i32", "i32"], "G_SELECT %o0, %o1, %o2", "i32"),
            ([v], "G_ZEXT %o0", "<4 x i16>"), ([v], "G_TRUNC %o0", "<2 x i16>"), ([v], "G_TRUNC %o0", "i16"),
            ([v], "G_ANYEXT %o0", "<4 x i16>"), ([v, "i32"], "G_SHL %o0, %o1", v), ([v], "G_SEXT_INREG %o0, 32", v),
            ([v, "i32", "i32"], "G_UBFX %o0, %o1, %o2", v), ([v, "i32"], "G_SBFX %o0, %o1, %o1", "i32"),
            ([v, v], "G_MERGE_VALUES %o0, %o1", "i256"),
            ([v], "G_VECREDUCE_ADD %o0", v), ([v], "G_BITCAST %o0", v), ([v], "G_BITCAST %o0", "i64"),
            ([v], "G_BITCAST %o0", "<4 x i16>"))
        casts = ((v, ["i32"] * 3), (v, ["<2 x i64>", "i64"]), (v, ["<4 x i16>"] * 2), ("i128", ["<2 x i32>"] * 2))
        return {**{f"{code} {types} {to}": function_of(types, code, to) for types, code, to in rows},
                **{f"{source} {to}": cast_code(source, to) for source, to in casts}}

    def test_other_forms_have_no_program(self):
        v = self.V
        for types, code, to in (
                (["<4 x f32>", "<4 x f32>"], "G_ADD %o0, %o1", "<4 x f32>"), ([v, v], "G_FADD %o0, %o1", v),
                (["<vscale x 4 x i32>"] * 2, "G_ADD %o0, %o1", "<vscale x 4 x i32>"), ([v, v], "exact G_ADD %o0, %o1", v),
                (["<4 x p1>"], "G_PTRTOINT %o0", "<4 x i64>"), ([v], "G_VECREDUCE_ADD %o0", "i64"),
                (["<4 x i64>"], "G_VECREDUCE_ADD %o0", "i32"), (["<4 x f32>"], "G_VECREDUCE_FADD %o0", "f32"),
                ([v], "G_ANYEXT %o0", "<4 x i64>"), (["<4 x i1>"], "G_BITCAST %o0", "<2 x i2>"), (["<2 x i12>"], "G_BITCAST %o0", "<3 x i8>"),
                ([v], "G_BITCAST %o0", "<2 x p1>"), ([v, "i32"], "G_FSHL %o0, %o0, %o1", v),
                # AMB.BFX_VECTOR_RANGE: the verifier accepts a vector range of a scalar field.
                (["i32", v], "G_UBFX %o0, %o1, %o1", "i32"), (["i32", v], "G_SBFX %o0, %o1, %o1", "i32"),
                # The reader gives an f32 register an integer type, but these operations have no rule for it.
                (["<2 x i16>"], "G_BITCAST %o0", "f32"), (["f32"], "G_BITCAST %o0", "<2 x i16>"),
                ([v], "G_VECREDUCE_ADD %o0", "f32"),
                # An unmerge with one result.
                (["<2 x i16>"], "G_UNMERGE_VALUES %o0", "<2 x i16>"), (["<2 x i16>"], "G_UNMERGE_VALUES %o0", "i32"),
                (["i32"], "G_UNMERGE_VALUES %o0", "<2 x i16>")):
            with self.subTest(code=code, types=types), self.assertRaises((Unsupported, region_program.Unsupported)):
                self.program(types, code, to)

    def test_a_wide_predicate_has_one_bit_in_the_program(self):
        """The rule of families/truths.py for each lane. test_truths.py has the verdicts."""
        v, wide = self.V, "<4 x i8>"
        for types, code, to, want in (([v, v], "G_ICMP intpred(ult), %o0, %o1", wide, ["G_ICMP:ult", "G_ZEXT"]),
                                      ([wide, v, v], "G_SELECT %o0, %o1, %o2", v, ["TRUTH", "G_SELECT"])):
            with self.subTest(code=code, to=to):
                self.program(types, code, to)
                keys = [i["opKey"] for i in graph(function_of(types, code, to))["instrs"] if ":" in i["id"]]
                self.assertEqual(keys, want * 4)

    def test_two_spellings_of_one_lane_type(self):
        """MachineVerifier.cpp compares the kinds of the two types, so `<2 x s16>` to `<2 x i16>` is a legal G_BITCAST."""
        for a, b in (("s", "i"), ("i", "s")):
            doc = graph(cast_code(f"<2 x {a}16>", [f"<2 x {b}16>"]))
            last = [i for i in doc["instrs"] if ":" in i["id"]]
            self.assertEqual([(i["opKey"], i["effects"]) for i in last], [("COPY", None)] * 2)
            region_program.Program(doc)

    def test_an_operation_without_a_result(self):
        for op in ("G_BITCAST", "G_VECREDUCE_ADD", "G_ADD", "G_UADDO", "G_UNMERGE_VALUES", "G_ANYEXT"):
            code = fx.number([f"%o:_({self.V}) = COPY $vgpr0", f"{op} %o({self.V})", "S_ENDPGM 0"])
            with self.subTest(op), self.assertRaises((Invalid, Unsupported, region_program.Unsupported)):
                region_program.Program(graph(code))

    def test_a_cycle_of_copies(self):
        """A block that never runs can define a register by itself."""
        rows = [dict(id=f"I{k}~0", opKey="COPY", defs=["i8"], reads=[{"def": f"I{1 - k}~0#0", "type": "i8"}], effects=None) for k in (0, 1)]
        before = [dict(r) for r in rows]
        region_vector_ops.settle(rows)
        self.assertEqual(rows, before)

    def test_each_vector_opcode_has_a_proof_and_a_refutation(self):
        """The exit of package C: an opcode counts only with a case from MIR to the function verdict."""
        found = {}
        for module in (vector_cases, vector_ops_cases):
            for source, target, expected in module.build().values():
                for side in (source, target):
                    types = {}
                    for line in side:
                        left, _, code = line.partition(" = ")
                        types.update(re.findall(r"(%\d+):\w+\(([^)]*)\)", left))
                        m = re.search(r"G_[A-Z_]+|\bIMPLICIT_DEF\b", code)
                        if m and any(region_vector.shape(types.get(x)) for x in re.findall(r"%\d+", line)):
                            found.setdefault(expected, set()).add(m[0])
        known = {*region_vector_ops.LANEWISE, *region_vector_ops.REDUCTIONS, *region_vector.STRUCTURE, *region_vector.CHOICES}
        known |= {"G_BITCAST", "G_UNMERGE_VALUES"}
        table = region_graph.opcode_table()
        stable = {x.partition(":")[0] for x in table["stable"]} | {*region_vector_ops.REDUCTIONS, *region_vector.STRUCTURE, *region_vector.CHOICES}
        # The policy of the scalar operation: these need a capture of the pinned compiler for a proof.
        unstable = {f"G_{x}" for x in vector_ops_cases.UNSTABLE}
        self.assertEqual(known - stable - {"G_ANYEXT"}, unstable)
        self.assertEqual(known - found[flag_cases.PROVED], unstable)
        self.assertEqual(known - found[flag_cases.REFUTED], set())

    def test_each_shape_of_a_reduction_and_an_unmerge_has_both_verdicts(self):
        """The F0 forms `V.REDUCE.same`, `V.REDUCE.wide`, `V.UNMERGE` and `V.UNMERGE.regroup`, and not only the opcodes."""
        found = {}
        for source, target, expected in vector_ops_cases.build().values():
            for line in source + target:
                if m := re.match(r".*?_\(([^)]*)\).* = (G_VECREDUCE_\w+|G_UNMERGE_VALUES) %\d+\(([^)]*)\)", line):
                    (n, w), (_, v) = lanes_of(m[1]), lanes_of(m[3])
                    kind = ("same" if w == v else "wide") if m[2] != "G_UNMERGE_VALUES" else "vectors" if n else "lanes" if w == v else "regroup"
                    found.setdefault((m[2], kind), set()).add(expected)
        want = {(op, kind) for op in region_vector_ops.REDUCTIONS for kind in ("same", "wide")}
        want |= {("G_UNMERGE_VALUES", kind) for kind in ("lanes", "vectors", "regroup")}
        self.assertEqual({k for k, v in found.items() if {flag_cases.PROVED, flag_cases.REFUTED} <= v}, want)

    def test_the_reference_of_a_wide_reduction(self):
        """Zero and sign-filled upper bytes preserve the reduction in the element type."""
        code = lambda name: fx.number(["%o:_(<2 x i8>) = COPY $vgpr0", f"%r:_(i16) = G_VECREDUCE_{name} %o(<2 x i8>)",
                                       "S_ENDPGM 0, implicit %r(i16)"])
        for name, low in (("SMIN", 255), ("SMAX", 1), ("UMIN", 1), ("ADD", 0)):
            with self.subTest(name):
                lanes = {"$vgpr0": [255, 1]}
                self.assertEqual([*run(code(name), lanes, 0).values()], [low])
                self.assertEqual([*run(code(name), lanes, -1).values()], [low | 0xff00])

    def test_the_reference_agrees_with_the_executor(self):
        """The interpreter of this file and region_semantics.py on the scalar rule of each opcode that only the interpreter has."""
        for op in sorted(OTHERS):
            for w in (8, 16, 32):
                v = 2 * w if "TRUNC" in op else w
                count = 3 if "FSH" in op else 1 if op in region_vector_ops.COUNTS or "TRUNC" in op or op in ("G_BSWAP", "G_BITREVERSE") else 2
                if op == "G_BSWAP" and w == 8:
                    continue
                execute = Fixture.function(op, (), (f"i{v}",) * count, (f"i{w}",))
                args = [1 << (v - 1)] + [1] * (count - 1)
                want = scalar(op, (), w, args, [v] * count)
                self.assertEqual(execute(*args), (test_flags.POISON if want is None else want,), (op, w, args))
                if op in region_vector_ops.COUNTS:
                    zero = scalar(op, (), w, [0], [v])
                    self.assertEqual(execute(0), (test_flags.POISON if zero is None else zero,))

    def test_the_shape_of_two_results(self):
        """GenericOpcodes.td: the values have one type and the carries have one type."""
        v, b, half = self.V, "<4 x i1>", "<2 x i32>"
        for types, op, to in (([v, half], "G_UADDO", (v, b)), ([v, v], "G_UADDO", (half, b)), ([v, v], "G_UDIVREM", (v, half)),
                              ([v, v], "G_UADDE", (v, b)), ([v, v, "<2 x i1>"], "G_SSUBE", (v, b)), ([v, v, b], "G_SMULO", (v, b))):
            with self.subTest(op=op, types=types, to=to), self.assertRaises(Invalid):
                region_program.Program(graph(pair_code(types, op, to)))
        # A carry of another shape has no meaning at the pin.
        for types, op, to in (([v, v], "G_UADDO", (v, "i1")), ([v, v], "G_UADDO", (v, "<2 x i1>")), ([v, v], "G_SMULO", (v, "<2 x i32>")),
                              (["i32", "i32"], "G_USUBO", ("i32", b)), ([v, v, "i1"], "G_UADDE", (v, "i1"))):
            with self.subTest(op=op, types=types, to=to), self.assertRaises((Unsupported, region_program.Unsupported)):
                region_program.Program(graph(pair_code(types, op, to)))

    @staticmethod
    def source(text):
        return region_graph.Source(text, "f", "old", None)

    def test_the_layout(self):
        """27C16: the byte order comes from the data layout of the module. Changing the order reverses the input lanes of the merge."""
        lines = cast_code("<4 x i8>", ["i32"])
        text = fx.module({"f": lines})
        self.assertIs(region_graph.little_endian(text), True)
        big = text.replace('datalayout = "e-', 'datalayout = "E-')
        self.assertIs(region_graph.little_endian(big), False)
        function = region_graph.read_functions(text)["f"]
        keys = [i["opKey"] for i in region_graph.build_graph(function, "old", source=self.source(text))["instrs"]]
        self.assertIn("G_MERGE_VALUES", keys)
        def operands(module):
            doc = region_graph.build_graph(function, "old", source=self.source(module))
            return next(i["reads"] for i in doc["instrs"] if i["opKey"] == "G_MERGE_VALUES")
        self.assertEqual(operands(big), operands(text)[::-1])
        with self.assertRaises(region_program.Unsupported):
            region_program.Program(region_graph.build_graph(function, "old"))
        # A lane-wise operation and a conversion without another lane width do not depend on it.
        for code in (function_of([self.V, self.V], "G_ADD %o0, %o1", self.V), cast_code(self.V, ["i32"] * 4)):
            text = fx.module({"f": code})
            big, function = text.replace('datalayout = "e-', 'datalayout = "E-'), region_graph.read_functions(text)["f"]
            graphs = [region_graph.build_graph(function, "old", source=x) for x in (self.source(text), self.source(big), None)]
            unknown = region_vector.lower(region_graph.build_graph(function, "old"), little=None)
            self.assertEqual(graphs, [unknown] * 3)

    def test_the_parts_of_an_unmerge_are_operands(self):
        """The output of the AMDGPU pre-legalizer combiner for a shuffle: each part is read without a copy."""
        code = ["%o:_(<2 x i32>) = COPY $vgpr0_vgpr1", "%x:_(i32), %y:_(i32) = G_UNMERGE_VALUES %o(<2 x i32>)",
                "%i:_(i32) = COPY $vgpr2", "%b:_(<2 x i32>) = G_BUILD_VECTOR %y(i32), %x(i32)",
                "%n:_(<2 x i32>) = G_INSERT_VECTOR_ELT %b, %y(i32), %i(i32)", "%s:_(<2 x i32>) = G_ADD %n, %b",
                "S_ENDPGM 0, implicit %s(<2 x i32>), implicit %y(i32)"]
        doc = graph(fx.number(code))
        made = {f"{i['id']}#{k}" for i in doc["instrs"] for k in range(len(i["defs"]))}
        self.assertLessEqual({r["def"] for i in doc["instrs"] for r in i["reads"] if "def" in r}, made)
        self.assertLessEqual({o["read"]["def"] for o in doc["exits"][0]["observes"]}, made)
        region_program.Program(doc)

    def test_the_shapes_of_returned_results(self):
        """`return-shape` counts the lanes of each result. The parts of an unmerge are not one vector."""
        half, bit = "<2 x i32>", "<4 x i1>"
        parts = f"%a:_({half}), %b:_({half}) = G_UNMERGE_VALUES %v({self.V})"
        single = f"%a:_(i32), %b:_(i32) = G_UNMERGE_VALUES %h({half})"
        both = f"%a:_({self.V}), %b:_({bit}) = G_UADDO %v, %v"
        rows = {}
        for name, code, types, want in (
                ("vector", None, {"%v": self.V}, (4,)), ("parts", parts, {"%a": half, "%b": half}, (2, 2)),
                ("part", parts, {"%b": half}, (2,)), ("scalars", single, {"%a": "i32", "%b": "i32"}, (1, 1)),
                ("whole", None, {"%h": half}, (2,)), ("pair", both, {"%a": self.V, "%b": bit}, (4, 4))):
            result = ", ".join(f"implicit {r}({t})" for r, t in types.items())
            rows[name] = graph(fx.number([f"%v:_({self.V}) = COPY $vgpr0_vgpr1_vgpr2_vgpr3", f"%h:_({half}) = COPY $vgpr4_vgpr5",
                                          *([code] if code else []), "S_ENDPGM 0, " + result]))
            with self.subTest(name):
                self.assertEqual(region_vector.returned(rows[name]), [want])
                region_vector.check_returns(rows[name], rows[name])
        for old, new in (("vector", "parts"), ("scalars", "whole"), ("whole", "scalars")):
            with self.subTest(old=old, new=new), self.assertRaisesRegex(Unsupported, "return-shape"):
                region_vector.check_returns(rows[old], rows[new])
        # Two exits: each one has its own shape, so an exchange of the shapes of the two exits is a change (F27-042).
        def exits(*names):
            return dict(instrs=[i for n in ("scalars", "whole") for i in rows[n]["instrs"]], exits=[x for n in names for x in rows[n]["exits"]])
        region_vector.check_returns(exits("scalars", "whole"), exits("scalars", "whole"))
        with self.assertRaisesRegex(Unsupported, "return-shape"):
            region_vector.check_returns(exits("scalars", "whole"), exits("whole", "scalars"))

    def test_a_large_vector_stays_opaque(self):
        many = region_vector.MAX_LANES
        self.program([f"<{many} x i8>"] * 2, "G_ADD %o0, %o1", f"<{many} x i8>")
        with self.assertRaises((Unsupported, region_program.Unsupported)):
            self.program([f"<{many + 1} x i8>"] * 2, "G_ADD %o0, %o1", f"<{many + 1} x i8>")

    def test_a_division_by_a_harmless_constant_has_no_effect(self):
        """The rule of region_graph.py for a scalar division, for each lane."""
        lines = vector_ops_cases.build()["division_by_constant"][0]
        self.assertFalse([i for i in graph(lines)["instrs"] if i["opKey"] == "G_UDIV" and i["effects"]])
        lines = [s.replace("G_CONSTANT i32 4", "G_CONSTANT i32 0") for s in lines]
        self.assertTrue(all(i["effects"]["mayTrap"] for i in graph(lines)["instrs"] if i["opKey"] == "G_UDIV"))


@fx.real_library_check
class Production(test_vector.Production):
    CASES = vector_ops_cases
    SHARDS = 8

    def test_context_precedes_joint_return(self):
        for name in ("c13_mask_lane_0", "c13_mask_lane_0_back"):
            with self.subTest(name):
                doc = json.loads((self.evidence(name) / "composition.json").read_bytes())
                self.assertEqual(sum("context" in step for b in doc["blocks"] for step in b["steps"]), 1)

    def test_the_verdicts_agree_with_langref(self):
        for name, (source, target, expected) in self.cases.items():
            types = entry_types(source, target)
            given = self.given(name, types) if expected == flag_cases.REFUTED else test_vector.marked_entry(types)
            if name in vector_ops_cases.POISON_ENTRY:
                with self.subTest(name, domain="defined entry"):
                    self.assertTrue(allowed(run(source, given, 0), run(target, given, 0)))
                for row in given.values():
                    if isinstance(row, list):
                        row[0] = None
            # The wrong extension can set all free high bits.
            high = -1 if expected == flag_cases.REFUTED and name in vector_ops_cases.unspecified() else 0
            with self.subTest(name):
                self.assertEqual(allowed(run(source, given, 0), run(target, given, high)),
                                 name not in vector_ops_cases.POISON_ENTRY and expected not in (flag_cases.OPEN, flag_cases.REFUTED), given)

    def test_the_counterexamples(self):
        """27C11: the wrong lane is lane 2, next to the poison lane 0."""
        case = "c11_wrong_defined_lane"
        given = self.given(case, entry_types(*self.cases[case][:2]))
        self.assertIsNotNone(given["$vgpr12"])
        self.assertNotEqual(given["$vgpr12"], given["$vgpr13"])
        # 27C13: lane 2 has no value because of its amount, and the wrong lane is lane 3.
        for name in ("shl", "lshr", "ashr"):
            with self.subTest(name):
                case = f"c13_{name}_one_bad_all_lanes_wrong"
                sides = self.cases[case][:2]
                given = self.given(case, entry_types(*sides))
                (old,), (new,) = (run(x, given).values() for x in sides)
                poison = {k for k, x in enumerate(given["$vgpr8"]) if x is None}
                self.assertEqual({k for k, x in enumerate(old) if x is None}, poison | {2})
                self.assertEqual([k for k, (x, y) in enumerate(zip(old, new, strict=True)) if x not in (None, y)], [3])

    def test_pairs_without_a_claim(self):
        found = self.unclaimed(vector_ops_cases.unmodeled())
        self.assertEqual(set(found), set(vector_ops_cases.unmodeled()))

    def test_big_endian_cast_claims(self):
        """27C16: the two conversion verdicts switch. A pair without one does not depend on the byte order."""
        names = ("c16_little_endian", "c16_big_endian", "c10_add")
        for which in ("before", "after"):
            text = self.MODULE({n: self.cases[n][which == "after"] for n in names})
            self.assertEqual(text.count('datalayout = "e-'), 1)
            (self.root / f"big-{which}.mir").write_text(text.replace('datalayout = "e-', 'datalayout = "E-'))
        done = test_flags.gmir("diff", self.root / "big-before.mir", self.root / "big-after.mir", "--forward",
                               "--output", self.root / "big", env=test_flags.environment({}))
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        rows = json.loads((self.root / "big/report.json").read_text())["functions"]
        self.assertEqual(rows[names[0]]["status"], "REFUTED")
        self.assertEqual(rows[names[1]]["status"], "PROVED")
        self.assertEqual(rows["c10_add"]["status"], "PROVED")

    def test_an_opcode_without_a_fixed_meaning_has_no_proof(self):
        """The rule of the scalar operation is also the rule of the lanes."""
        rows = self.unclaimed(vector_ops_cases.unstable())
        self.assertEqual({(r["status"], r["reason"]) for r in rows.values()}, {("UNSUPPORTED", "opcode-not-revision-stable")})
        self.assertEqual(len(rows), len(vector_ops_cases.UNSTABLE))

    # These need compositions of vector_cases.py.
    test_an_order_is_checked = None
    test_equal_outputs_are_checked = None

    def test_a_changed_lane_is_rejected(self):
        """A graph in which one lane reads another lane, with correct digests, is not a graph of the captured MIR."""
        path = self.evidence("c10_add_wrong_lane")

        def swap(doc):
            rows = [i for i in doc["instrs"] if i["opKey"] == "G_ADD"]
            rows[0]["reads"], rows[1]["reads"] = rows[1]["reads"], rows[0]["reads"]

        copied = path.parent / "forged-lane"
        self.addCleanup(shutil.rmtree, copied)
        shutil.copytree(path, copied)
        edit(copied, "graph.old.json", swap)
        reseal(copied)
        self.assertRegex(answers([copied])[0], "^REJECTED ")


if __name__ == "__main__":
    unittest.main()
