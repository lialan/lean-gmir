"""The mandatory scalar opcodes of Phase 2.7 section 8, and the forms that the function model accepts (27B01, 27B16).

The tests compare the lists below with the production reader and the program model, so a list cannot claim support
that the pipeline does not have. They do not start Lean and they prove nothing. docs/phase27/scalar-forms.md
gives the meaning of each state.
"""
import unittest

import region_fixtures as fx
import region_choice
import region_program
import region_replay
from mir import Invalid, Unsupported
from region_graph import opcode_table

FAMILIES = {family: ["G_" + op for op in ops.split()] for family, ops in {
    "Values and assertions": "CONSTANT IMPLICIT_DEF FREEZE ANYEXT ASSERT_SEXT ASSERT_ZEXT ASSERT_ALIGN CONSTANT_FOLD_BARRIER",
    "Integer and logic": "ADD SUB MUL ABS AND OR XOR ABDS ABDU SMIN SMAX UMIN UMAX SAVGCEIL SAVGFLOOR UAVGCEIL UAVGFLOOR",
    "Predicates": "ICMP SCMP UCMP SELECT",
    "Division": "SDIV UDIV SREM UREM SDIVREM UDIVREM",
    "Width changes": "TRUNC ZEXT SEXT SEXT_INREG TRUNC_SSAT_S TRUNC_SSAT_U TRUNC_USAT_U",
    "Shifts and fields": "SHL ASHR LSHR FSHL FSHR ROTL ROTR UBFX SBFX EXTRACT INSERT",
    "Counts and permutation": "CTPOP CTLS CTLZ CTTZ CTLZ_ZERO_POISON CTTZ_ZERO_POISON BITREVERSE BSWAP",
    "Overflow and wide results": "UADDO SADDO UADDE SADDE USUBO SSUBO USUBE SSUBE UMULO SMULO UMULH SMULH UMULL SMULL",
    "Saturation": "SADDSAT UADDSAT SSUBSAT USUBSAT SSHLSAT USHLSAT",
    "Carryless multiply": "CLMUL CLMULH CLMULR",
    "Fixed point": "SMULFIX UMULFIX SMULFIXSAT UMULFIXSAT SDIVFIX UDIVFIX SDIVFIXSAT UDIVFIXSAT",
    "Structure": "MERGE_VALUES UNMERGE_VALUES BITCAST"}.items()}
# The pinned revision does not have these opcodes (integration/opcodes.txt).
ABSENT = {"G_UMULL", "G_SMULL"}
# No function verdict. Each value is the stage or the work that is missing.
ROUNDING = "A function verdict for a rounding direction: it needs the two readings of `edge` (fixed-point-rounding)"
OPEN = {
    "G_CONSTANT_FOLD_BARRIER": "B5",
    **dict.fromkeys(["G_SDIVFIX", "G_UDIVFIX", "G_SDIVFIXSAT", "G_UDIVFIXSAT"], ROUNDING)}
# Only a part of the legal forms can get a function verdict.
PARTIAL = dict.fromkeys(["G_SMULFIX", "G_UMULFIX", "G_SMULFIXSAT", "G_UMULFIXSAT"], ROUNDING + ". The scale 0 is supported")
AMOUNT = {"G_SHL", "G_LSHR", "G_ASHR", "G_ROTL", "G_ROTR", "G_SSHLSAT", "G_USHLSAT"}
# A scalar G_BITCAST changes the type, so one side has a floating-point type of the same width.
FORMATS = {16: ("f16", "bf16"), 32: ("f32",), 64: ("f64",), 128: ("f128", "ppcf128")}


def two_results(op, w, a, b):
    """An instruction with two results. The second one has the type of the first one only for a division."""
    second = w if op in region_program.DIVISIONS else 1
    carry = ", %c(i1)" if region_program.RESULTS[op][0] == 3 else ""
    return value("c", 1) * bool(carry) + f"%r:_(i{w}), %o:_(i{second}) = {op} {a}, {b}{carry}"


def value(name, w):
    """A register of `w` bits that depends on both inputs."""
    if w == 32:
        return f"%{name} = G_XOR %x, %y\n"
    if w < 32:
        return f"%{name}t = G_XOR %x, %y\n%{name}:_(i{w}) = G_TRUNC %{name}t(i32)\n"
    return f"%{name}t = G_XOR %x, %y\n%{name}:_(i{w}) = G_ZEXT %{name}t(i32)\n"


def program(code, w):
    """The program that the function theorem uses for `code`, whose result %r has `w` bits."""
    last = "%s = G_XOR %r, %x" if w == 32 else f"%s = G_ZEXT %r(i{w})" if w < 32 else f"%s = G_TRUNC %r(i{w})"
    doc = region_replay.project(fx.module({"f": fx.block(code + "\n" + last, "%s")}), "f", "old")[2].doc
    choice = any(i["effects"] and region_choice.pure_choice(i) for i in doc["instrs"])
    return (region_choice.ChoiceProgram if choice else region_program.program)(doc)


def legal(op, w):
    """(code, result width) of legal forms of `op` with operands of `w` bits."""
    a, b, amount = value("a", w), value("b", w), value("n", 8)
    r = f"%r:_(i{w}) = {op} "
    if op in region_program.RESULTS:
        return [(a + b + two_results(op, w, f"%a(i{w})", "%b"), w)]
    if op == "G_CONSTANT":
        return [(f"{r}i{w} 1" if w > 1 else f"{r}i1 true", w)]
    if op == "G_IMPLICIT_DEF":
        return [(r.rstrip(), w)]
    if op == "G_ICMP":
        return [(a + b + f"%r:_(i1) = G_ICMP intpred({p}), %a(i{w}), %b", 1) for p in region_program.PREDICATES]
    if op in ("G_SCMP", "G_UCMP"):
        return [(a + b + f"%r:_(i{v}) = {op} %a(i{w}), %b", v) for v in (2, 32)]
    if op == "G_SELECT":
        return [(a + b + value("c", 1) + r + "%c(i1), %a, %b", w)]
    if op in ("G_ZEXT", "G_SEXT", "G_ANYEXT"):
        return [(a + f"%r:_(i{w + 5}) = {op} %a(i{w})", w + 5)]
    if op.startswith("G_TRUNC"):
        return [(a + f"%r:_(i{v}) = {op} %a(i{w})", v) for v in {1, w - 1} if 0 < v < w]
    if op in ("G_SEXT_INREG", "G_ASSERT_SEXT", "G_ASSERT_ZEXT"):
        return [(a + r + f"%a, {k}", w) for k in {1, w - 1} if 0 < k < w]
    if op == "G_ASSERT_ALIGN":
        return [(a + r + f"%a, {n}", w) for n in {1, 1 << min(w, 62)}]
    if op in ("G_FSHL", "G_FSHR"):
        return [(a + b + amount + r + "%a, %b, %n(i8)", w)]
    if op in ("G_UBFX", "G_SBFX"):
        dynamic = [(a + r + f"%a, {at}, {size}", w) for at, size in (("%y", "#1"), ("#0", "%y"), ("%x", "%y"))]
        return [(a + r + f"%a, #{at}, #{size}", w) for at, size in ((0, w), (w - 1, 1))] + dynamic
    if op in PARTIAL:
        return [(a + b + r + f"%a, %b, {scale}", w) for scale in {0, w // 2, w - 1, w - (op[2] == "S")}]
    if op == "G_EXTRACT":
        return [(a + f"%r:_(i{v}) = G_EXTRACT %a(i{w}), {w - v}", v) for v in {1, w - 1} if 0 < v < w]
    if op == "G_INSERT":
        return [(a + value("f", v) + r + f"%a, %f(i{v}), {w - v}", w) for v in {1, w - 1} if 0 < v < w]
    if op == "G_MERGE_VALUES":
        return [(a + b + f"%r:_(i{2 * w}) = G_MERGE_VALUES %a(i{w}), %b(i{w})", 2 * w)]
    if op == "G_UNMERGE_VALUES":
        return [(value("a", 2 * w) + f"%r:_(i{w}), %o:_(i{w}) = G_UNMERGE_VALUES %a(i{2 * w})", w)]
    if op == "G_BITCAST":
        return [(a + f"%f:_({t}) = G_BITCAST %a(i{w})\n{r}%f({t})", w) for t in FORMATS.get(w, ())]
    if op.startswith("G_CT"):
        return [(a + f"%r = {op} %a(i{w})", 32)]
    if op == "G_BSWAP" and w % 16:
        return []
    if op in ("G_ABS", "G_FREEZE", "G_BITREVERSE", "G_BSWAP"):
        return [(a + r + "%a", w)]
    if op in AMOUNT:
        return [(a + amount + r + "%a, %n(i8)", w)]
    return [(a + b + r + "%a, %b", w)]


def illegal(op):
    """A form with a wrong width, or None if the opcode has no operand whose width can be wrong."""
    a, b = value("a", 8), value("b", 16)
    if op in ("G_CONSTANT", "G_IMPLICIT_DEF") or op.startswith("G_CT"):
        return None
    if op in region_program.RESULTS:
        return a + b + two_results(op, 8, "%a(i8)", "%b(i16)"), 8
    if op == "G_ICMP":
        return a + b + "%r:_(i1) = G_ICMP intpred(eq), %a(i8), %b", 1
    if op == "G_SELECT":
        return a + b + value("c", 1) + "%r:_(i8) = G_SELECT %c(i1), %a, %b", 8
    if op in ("G_ZEXT", "G_SEXT", "G_ANYEXT", "G_TRUNC", "G_TRUNC_SSAT_S", "G_TRUNC_SSAT_U", "G_TRUNC_USAT_U"):
        return a + f"%r:_(i8) = {op} %a(i8)", 8
    if op in ("G_SEXT_INREG", "G_ASSERT_SEXT", "G_ASSERT_ZEXT"):
        return a + f"%r:_(i8) = {op} %a, 8", 8
    if op == "G_ASSERT_ALIGN":
        return a + "%r:_(i8) = G_ASSERT_ALIGN %a, 512", 8
    if op in ("G_FSHL", "G_FSHR"):
        return a + b + f"%r:_(i8) = {op} %a, %b, %a(i8)", 8
    if op in ("G_UBFX", "G_SBFX"):
        return a + f"%r:_(i16) = {op} %a(i8), #0, #1", 16
    if op == "G_EXTRACT":
        return b + "%r:_(i8) = G_EXTRACT %b(i16), 9", 8
    if op == "G_INSERT":
        return a + b + "%r:_(i16) = G_INSERT %b, %a(i8), 9", 16
    if op in ("G_ABS", "G_BITREVERSE", "G_BSWAP", "G_FREEZE"):
        return a + f"%r:_(i16) = {op} %a(i8)", 16
    if op == "G_MERGE_VALUES":
        return a + b + "%r:_(i24) = G_MERGE_VALUES %a(i8), %b(i16)", 24
    if op == "G_UNMERGE_VALUES":
        return b + "%r:_(i8), %o:_(i16) = G_UNMERGE_VALUES %b(i16)", 8
    if op == "G_BITCAST":
        return a + "%r:_(i16) = G_BITCAST %a(i8)", 16
    if op in AMOUNT:
        return a + b + f"%r:_(i16) = {op} %a(i8), %b(i16)", 16
    if op in PARTIAL:
        return a + b + f"%r:_(i8) = {op} %a, %b, 0", 8
    return a + b + f"%r:_(i8) = {op} %a, %b", 8


class Forms(unittest.TestCase):
    def supported(self):
        return [op for ops in FAMILIES.values() for op in ops if op not in ABSENT | OPEN.keys()]

    def test_each_opcode_is_listed_once_and_is_in_the_pin(self):
        pinned = set((fx.ROOT / "integration/opcodes.txt").read_text().split())
        ops = [op for family in FAMILIES.values() for op in family]
        self.assertEqual(len(ops), len(set(ops)))
        self.assertEqual(set(ops) - pinned, ABSENT)
        self.assertLessEqual(OPEN.keys() | PARTIAL.keys(), set(ops))

    def test_the_open_opcodes_are_outside_the_table(self):
        table = {k.partition(":")[0] for k in opcode_table()["operations"]}
        self.assertEqual({op for op in self.supported() if op not in table},
                         {"G_CONSTANT", *region_choice.SITES})
        self.assertFalse(OPEN.keys() & table)

    def test_the_model_accepts_each_legal_form(self):
        """Width one, a width that is no power of two, the ordinary widths, and widths above 64 bits."""
        for op in self.supported():
            count = 0
            for w in (1, 7, 8, 16, 24, 32, 64, 96, 128):
                for code, result in legal(op, w):
                    with self.subTest(op=op, w=w, code=code):
                        self.assertTrue(program(code, result).blocks)
                    count += 1
            self.assertGreaterEqual(count, 5, op)

    def test_a_wrong_width_is_an_error(self):
        for op in self.supported():
            if form := illegal(op):
                with self.subTest(op), self.assertRaises((Invalid, Unsupported, region_program.Unsupported)):
                    program(*form)


if __name__ == "__main__":
    unittest.main()
