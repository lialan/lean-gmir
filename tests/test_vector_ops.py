"""Lane-wise operations, reductions and bit conversions: acceptance cases 27C10 to 27C16.

`run` interprets MIR text from LangRef and GenericOpcode.md with integers of Python. It uses nothing of the
pipeline. `Meaning` compares it with the typed operations of GMIR/VectorLanes.lean and GMIR/VectorCast.lean, and
the instructions of the importer with the proved ones. `Import` checks forms without a claim. `Production` runs
the pairs of vector_ops_cases.py through `gmir diff` and strict replay.
"""
import random
import re
import unittest

import flag_cases
import region_fixtures as fx
import region_graph
import region_program
import region_vector
import region_vector_ops
import test_flags
import test_vector
import vector_ops_cases
from mir import Invalid, Unsupported
from region_core.canon import RegionError
from test_vector import allowed, entry_types, flat, function_of, graph, lanes_of, lean
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

TRAP = test_flags.TRAP
signed = test_flags.signed
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
COMPARE = dict(eq=lambda a, b: a == b, ne=lambda a, b: a != b, lt=lambda a, b: a < b, le=lambda a, b: a <= b,
               gt=lambda a, b: a > b, ge=lambda a, b: a >= b)
FOLDS = dict(ADD=lambda x, y: x + y, MUL=lambda x, y: x * y, AND=lambda x, y: x & y, OR=lambda x, y: x | y,
             XOR=lambda x, y: x ^ y, UMIN=min, UMAX=max)


def clamp(x, low, high):
    return min(max(x, low), high)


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
    return test_flags.value(name, flags, w, args, widths)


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
            return [(min if name == "SMIN" else max)(signed(x, v) for x in args[0]) % (1 << w)]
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
    count = n or next((lanes_of(t)[0] for t in types if lanes_of(t)[0]), None)
    widths = [lanes_of(t)[1] for t in types]
    if count is None:
        return [scalar(op, flags, w, args, widths)]
    out = [scalar(op, flags, w, [x[k] if type(x) is list else x for x in args], widths) for k in range(count)]
    return [TRAP if TRAP in out else out]


def run(lines, inputs):
    """Execute one block. Return the observed values by register, or TRAP."""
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
            found = operation(op, flags, to, args, [types[x] for x in names])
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
        out += [([v, v], f"G_ICMP intpred({p}), %o0, %o1", b) for p in region_program.PREDICATES]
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
        for file in ("VectorLanes", "VectorCast"):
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
        for name in ("LaneOp.lower_sound", "LaneOp.lower_traps", "LaneOp.eval_local", "Reduction.lower_sound", "Lanes.reduce_perm",
                     "Lanes.reduce_poison", "Lanes.reduce_neutral", "Cast.lower_sound", "Lanes.round_trip", "Lanes.round_trip_poison"):
            self.assertIn("GMIR." + name, names)
        text = lean("\n".join(f"#print axioms {n}" for n in names))
        for name in names:
            found = re.search(rf"'{re.escape(name)}' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", text)
            self.assertTrue(found, name)
            self.assertLessEqual({x.strip() for x in (found[2] or "").split(",") if x.strip()}, AXIOMS, name)

    def instructions(self, lines, results):
        """The new instructions of the last operation, and the registers of the results. The entry has the registers from 0."""
        doc = graph(lines)
        order = [i["id"] for i in doc["instrs"] if i["defs"]]
        first = sum(i["opKey"] == "COPY" and any("loc" in r for r in i["reads"]) for i in doc["instrs"])
        names = {i + "#0": k if k < first else self.BASE + k - first for k, i in enumerate(order)}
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

    def test_the_importer_writes_the_proved_reductions(self):
        body = []
        for name in vector_ops_cases.REDUCTIONS:
            for n, w in ((2, 1), (2, 16), (3, 32), (4, 8), (7, 16), (16, 64)):
                insts, seen = self.instructions(function_of([f"<{n} x i{w}>"], f"G_VECREDUCE_{name} %o0", f"i{w}"), 1)
                key = region_program.BINARY["G_" + name]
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
        self.assertGreater(len(body), 80)
        lean("\n".join(body))

    def test_the_typed_operations_agree_with_langref(self):
        """`Lanes.regroup` and `Lanes.reduce` against the reference, on defined and poison lanes."""
        rng, body, want = random.Random(9), [
            "def shown {w : Nat} (xs : Lanes w) : String := \" \".intercalate (xs.map fun x =>",
            "  match x with | .poison => \"p\" | .val y => toString y.toNat)",
            "def lanes (w : Nat) (xs : List (Option Nat)) : Lanes w := xs.map fun x =>",
            "  match x with | none => .poison | some y => .val (BitVec.ofNat w y)"], []

        def text(row):
            return "[" + ", ".join("none" if x is None else f"some {x}" for x in row) + "]"

        def numbers(row):
            return " ".join("p" if x is None else str(x) for x in row)
        for _ in range(8):
            for source, to in cast_forms():
                (n, v), (m, w) = lanes_of(source), lanes_of(to[0])
                row = [None if rng.random() < .15 else rng.getrandbits(v) for _ in range(n or 1)]
                body.append(f"#eval IO.println (shown (Lanes.regroup {w} {(m or 1) * len(to)} (lanes {v} {text(row)})))")
                found = operation("G_UNMERGE_VALUES", [], to, [row if n else row[0]], [source])
                want.append(numbers([x for part in found for x in flat(part)]))
            for name in vector_ops_cases.REDUCTIONS:
                for n, v in ((2, 1), (3, 32), (4, 8), (5, 16)):
                    row = [None if rng.random() < .05 else rng.choice((0, 1, (1 << v) - 1, 1 << (v - 1), rng.getrandbits(v))) for _ in range(n)]
                    body.append(f"#eval IO.println (shown [Lanes.reduce .{region_program.BINARY['G_' + name]} (lanes {v} {text(row)})])")
                    want.append(numbers(operation("G_VECREDUCE_" + name, [], [f"i{v}"], [row], [f"<{n} x i{v}>"])))
        self.assertEqual(lean("\n".join(body)).splitlines(), want)


class Import(unittest.TestCase):
    V = "<4 x i32>"

    def program(self, types, code, to):
        return region_program.Program(graph(function_of(types, code, to)))

    def test_illegal_forms_are_rejected(self):
        """Forms that MachineVerifier.cpp rejects at the pin."""
        v, three = self.V, "<3 x i32>"
        for types, code, to in (
                ([v, three], "G_ADD %o0, %o1", v), ([v, v], "G_ADD %o0, %o1", "<4 x i16>"), ([v, "i32"], "G_ADD %o0, %o1", v),
                ([v, v], "G_ICMP intpred(eq), %o0, %o1", "i1"), ([v, v], "G_ICMP intpred(eq), %o0, %o1", "<3 x i1>"),
                (["i32", "i32"], "G_ICMP intpred(eq), %o0, %o1", "<2 x i1>"),
                (["<3 x i1>", v, v], "G_SELECT %o0, %o1, %o2", v), (["<4 x i1>", "i32", "i32"], "G_SELECT %o0, %o1, %o2", "i32"),
                ([v], "G_ZEXT %o0", "<4 x i16>"), ([v], "G_TRUNC %o0", "<2 x i16>"), ([v], "G_TRUNC %o0", "i16"),
                ([v], "G_ANYEXT %o0", "<4 x i16>"), ([v, "i32"], "G_SHL %o0, %o1", v), ([v], "G_SEXT_INREG %o0, 32", v),
                ([v, "i32", "i32"], "G_UBFX %o0, %o1, %o2", v), ([v, v], "G_MERGE_VALUES %o0, %o1", "i256"),
                ([v], "G_VECREDUCE_ADD %o0", v), ([v], "G_BITCAST %o0", v), ([v], "G_BITCAST %o0", "i64"),
                ([v], "G_BITCAST %o0", "<4 x i16>")):
            with self.subTest(code=code, types=types, to=to), self.assertRaises(Invalid):
                self.program(types, code, to)
        for source, to in ((v, ["i32"] * 3), (v, ["<2 x i64>"] * 1 + ["i64"]), (v, ["<4 x i16>"] * 2), ("i128", ["<2 x i32>"] * 2)):
            with self.subTest(source=source, to=to), self.assertRaises(Invalid):
                region_program.Program(graph(cast_code(source, to)))

    def test_other_forms_have_no_program(self):
        v = self.V
        for types, code, to in (
                (["<4 x f32>", "<4 x f32>"], "G_ADD %o0, %o1", "<4 x f32>"), ([v, v], "G_FADD %o0, %o1", v),
                (["<vscale x 4 x i32>"] * 2, "G_ADD %o0, %o1", "<vscale x 4 x i32>"), ([v, v], "exact G_ADD %o0, %o1", v),
                (["<4 x p1>"], "G_PTRTOINT %o0", "<4 x i64>"), ([v], "G_VECREDUCE_ADD %o0", "i64"),
                (["<4 x i64>"], "G_VECREDUCE_ADD %o0", "i32"), (["<4 x f32>"], "G_VECREDUCE_FADD %o0", "f32"),
                ([v], "G_ANYEXT %o0", "<4 x i64>"), (["<4 x i1>"], "G_BITCAST %o0", "<2 x i2>"), (["<2 x i12>"], "G_BITCAST %o0", "<3 x i8>"),
                ([v], "G_BITCAST %o0", "<2 x p1>"), ([v, "i32"], "G_FSHL %o0, %o0, %o1", v),
                # The reader gives an f32 register an integer type, but these operations have no rule for it.
                (["<2 x i16>"], "G_BITCAST %o0", "f32"), (["f32"], "G_BITCAST %o0", "<2 x i16>"),
                ([v], "G_VECREDUCE_ADD %o0", "f32"),
                # An unmerge with one result.
                (["<2 x i16>"], "G_UNMERGE_VALUES %o0", "<2 x i16>"), (["<2 x i16>"], "G_UNMERGE_VALUES %o0", "i32"),
                (["i32"], "G_UNMERGE_VALUES %o0", "<2 x i16>")):
            with self.subTest(code=code, types=types), self.assertRaises((Unsupported, region_program.Unsupported)):
                self.program(types, code, to)

    def test_the_layout(self):
        """27C16: the byte order comes from the data layout of the module. No other order has a program."""
        lines = cast_code("<4 x i8>", ["i32"])
        text = fx.module({"f": lines})
        self.assertIs(region_graph.little_endian(text), True)
        function = region_graph.read_functions(text)["f"]
        keys = [i["opKey"] for i in region_graph.build_graph(function, "old", little=True)["instrs"]]
        self.assertIn("G_MERGE_VALUES", keys)
        with self.assertRaisesRegex(Unsupported, "vector-layout"):
            region_graph.build_graph(function, "old", little=False)
        with self.assertRaises(region_program.Unsupported):
            region_program.Program(region_graph.build_graph(function, "old"))
        # A lane-wise operation and a conversion without another lane width do not depend on it.
        for code in (function_of([self.V, self.V], "G_ADD %o0, %o1", self.V), cast_code(self.V, ["i32"] * 4)):
            function = region_graph.read_functions(fx.module({"f": code}))["f"]
            graphs = [region_graph.build_graph(function, "old", little=x) for x in (True, False, None)]
            self.assertEqual(graphs[0], graphs[1])
            self.assertEqual(graphs[0], graphs[2])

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


@real_library_check
class Production(test_vector.Production):
    CASES = vector_ops_cases
    SHARDS = 8

    def points(self, types):
        """Values for the inputs of a pair. The lanes have the limits of their width."""
        rng = random.Random(11)
        for _ in range(600):
            def number(w):
                if rng.random() < .05:
                    return None
                return rng.choice((0, 1, 7, (1 << w) - 1, 1 << (w - 1), (1 << (w - 1)) - 1)) if rng.random() < .3 else rng.getrandbits(w)
            row = {name: number(w) if n is None else [number(w) for _ in range(n)]
                   for name, (n, w) in ((name, lanes_of(t)) for name, t in types.items())}
            yield row

    def test_the_verdicts_agree_with_langref(self):
        for name, (source, target, expected) in self.cases.items():
            types = entry_types(source, target)
            points = [*self.points(types)]
            bad = [p for p in points if not allowed(run(source, p), run(target, p))]
            with self.subTest(name):
                if expected == flag_cases.OPEN:
                    # Only a poison input shows the difference.
                    self.assertTrue(bad)
                    self.assertTrue(all(None in flat(x) for p in bad for x in [[y for z in p.values() for y in flat(z)]]))
                else:
                    self.assertEqual(bool(bad), expected == flag_cases.REFUTED, bad[:2])
                if expected == flag_cases.REFUTED:
                    given = self.given(name, types)
                    self.assertFalse(allowed(run(source, given), run(target, given)), given)

    def test_the_counterexamples(self):
        """27C11: the wrong lane is lane 2, next to the poison lane 0."""
        given = self.rows["c11_wrong_defined_lane"]["function"]["inputs"]
        self.assertNotEqual(given["$vgpr12"], given["$vgpr13"])

    def test_pairs_without_a_claim(self):
        found = self.unclaimed(vector_ops_cases.rejected())
        self.assertEqual(set(found), set(vector_ops_cases.rejected()))

    # These need compositions of vector_cases.py.
    test_an_order_is_checked = None
    test_equal_outputs_are_checked = None

    def test_a_changed_lane_is_rejected(self):
        """A graph in which one lane reads another lane, with correct digests, is not a graph of the captured MIR."""
        path = self.evidence("c10_add_wrong_lane")
        before = {p: p.read_bytes() for p in path.rglob("*") if p.is_file()}

        def swap(doc):
            rows = [i for i in doc["instrs"] if i["opKey"] == "G_ADD"]
            rows[0]["reads"], rows[1]["reads"] = rows[1]["reads"], rows[0]["reads"]
        try:
            test_vector.edit(path, "graph.old.json", swap)
            test_vector.reseal(path)
            with self.assertRaises((RegionError, test_vector.region_replay.proof.Rejected)):
                test_vector.region_replay.strict(path)
        finally:
            for p, data in before.items():
                p.write_bytes(data)


if __name__ == "__main__":
    unittest.main()
