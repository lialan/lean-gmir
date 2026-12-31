"""Lane-wise operations, reductions and bit conversions: acceptance cases 27C10 to 27C16.

`run` interprets MIR text from LangRef and GenericOpcode.md with integers of Python. It uses nothing of the
pipeline. `Meaning` compares it with the typed operations of GMIR/VectorLanes.lean and GMIR/VectorCast.lean. `Import` checks forms without a claim. `Production` runs
the pairs of vector_ops_cases.py through `gmir diff` and strict replay.
"""
from functools import reduce
import re
import unittest

import flag_cases
import native_report
import region_fixtures as fx
import families
import region_graph
from pairs import DIVREM, PAIRS
import region_program
import test_flags
import test_vector
import vector_ops_cases
from test_vector import allowed, entry_types, flat, function_of, graph, lanes_of, lean, machine_errors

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


class Meaning(unittest.TestCase):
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

    def test_the_reference_of_a_wide_reduction(self):
        """Zero and sign-filled upper bytes preserve the reduction in the element type."""
        code = lambda name: fx.number(["%o:_(<2 x i8>) = COPY $vgpr0", f"%r:_(i16) = G_VECREDUCE_{name} %o(<2 x i8>)",
                                       "S_ENDPGM 0, implicit %r(i16)"])
        for name, low in (("SMIN", 255), ("SMAX", 1), ("UMIN", 1), ("ADD", 0)):
            with self.subTest(name):
                lanes = {"$vgpr0": [255, 1]}
                self.assertEqual([*run(code(name), lanes, 0).values()], [low])
                self.assertEqual([*run(code(name), lanes, -1).values()], [low | 0xff00])

    @staticmethod
    def source(text):
        return region_graph.Source(text, "f", "old", None)


@fx.real_library_check
class Production(test_vector.Production):
    CASES = vector_ops_cases
    SHARDS = 8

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
        native_report.completed(done)
        rows = native_report.functions(self.root / "big")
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

if __name__ == "__main__":
    unittest.main()
