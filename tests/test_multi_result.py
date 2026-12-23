"""Integer instructions with two results (Phase 2.6, M01): semantics, function theorems, refutations, replay."""
import itertools
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import region_fixtures as fx
from mir import Invalid
from region_core.canon import loads
from region_core.exec import POISON
from region_graph import CARRY, DIVREM, OVERFLOW, PAIRS, check_operands
import region_program
import region_semantics
from slots import each, slot
import test_flags
from test_region_report import environment, replay
from test_regions import gmir

# Each shard runs `gmir diff` and then strict replay on its own part of the pairs.
SHARDS = 6
AXIOMS = ["Classical.choice", "Quot.sound", "propext"]
FOUR = "%s:_(i32), %c:_(i1) = "


def halves(op):
    """A 64-bit operation on (y:x) and (w:z), then its two halves."""
    return (f"%p:_(i64) = G_MERGE_VALUES %x(i32), %y(i32)\n%q:_(i64) = G_MERGE_VALUES %z(i32), %w(i32)\n"
            f"%t:_(i64) = {op} %p, %q\n%n:_(i64) = G_CONSTANT i64 32\n%lo:_(i32) = G_TRUNC %t(i64)\n"
            "%u:_(i64) = G_LSHR %t, %n(i64)\n%hi:_(i32) = G_TRUNC %u(i64)")


def narrow(kind, carry="%c"):
    """The same operation as a chain of two 32-bit instructions."""
    zero = "" if carry == "%c" else f"{carry}:_(i1) = G_CONSTANT i1 0\n"
    return (f"{zero}%lo:_(i32), %c:_(i1) = G_U{kind}O %x, %z\n"
            f"%hi:_(i32), %d:_(i1) = G_U{kind}E %y, %w, {carry}")


def split(op, ty):
    """Read two narrow operands, run `op`, and widen both results."""
    return (f"%a:_({ty}) = G_TRUNC %x(i32)\n%b:_({ty}) = G_TRUNC %y(i32)\n{op}\n"
            f"%r = G_ZEXT %m({ty})\n%o = G_ZEXT %f(i1)")


def multiply(sign, ty):
    """Multiplication with overflow, and the form that reads the high half."""
    old = split(f"%m:_({ty}), %f:_(i1) = G_{sign}MULO %a, %b", ty)
    if sign == "U":
        want = f"%k:_({ty}) = G_CONSTANT {ty} 0"
    else:
        want = f"%j:_({ty}) = G_CONSTANT {ty} {int(ty[1:]) - 1}\n%k:_({ty}) = G_ASHR %m, %j({ty})"
    return old, split(f"%m:_({ty}) = G_MUL %a, %b\n%h:_({ty}) = G_{sign}MULH %a, %b\n{want}\n"
                      f"%f:_(i1) = G_ICMP intpred(ne), %h({ty}), %k", ty)


def cases():
    """Name to (old, new, outputs, entry registers)."""
    p = {}

    def add(name, old, new, outs="%s %r", entry=2):
        p[name] = fx.block(old, outs, entry), fx.block(new, outs, entry)
    flag = "\n%r = G_ZEXT %c(i1)"
    compare = "%s = G_ADD %x, %y\n%c:_(i1) = G_ICMP intpred({}), %s(i32), %x"
    # D01
    add("uaddo", FOUR + "G_UADDO %x, %y" + flag, compare.format("ult") + flag)
    # D02. The sign of the exact value and the sign of the result differ.
    signs = "%s = {} %x, %y\n%m = G_XOR %x, {}\n%n = G_XOR {}, %s\n%k = G_AND %m, %n\n%c:_(i1) = G_ICMP intpred(slt), %k(i32), #0"
    literal = "%zero = G_CONSTANT i32 0\n"
    add("saddo", FOUR + "G_SADDO %x, %y" + flag, literal + signs.format("G_ADD", "%s", "%y").replace("#0", "%zero") + flag)
    add("ssubo", FOUR + "G_SSUBO %x, %y" + flag, literal + signs.format("G_SUB", "%y", "%x").replace("#0", "%zero") + flag)
    add("signed_for_unsigned", FOUR + "G_SADDO %x, %y" + flag, FOUR + "G_UADDO %x, %y" + flag)
    add("signed_for_unsigned_sub", FOUR + "G_SSUBO %x, %y" + flag, FOUR + "G_USUBO %x, %y" + flag)
    # D03. The sum and the difference stay the same.
    add("usubo", FOUR + "G_USUBO %x, %y" + flag, "%s = G_SUB %x, %y\n%c:_(i1) = G_ICMP intpred(ult), %x(i32), %y" + flag)
    add("wrong_carry", FOUR + "G_UADDO %x, %y" + flag, compare.format("ule") + flag)
    add("wrong_borrow", FOUR + "G_USUBO %x, %y" + flag,
        "%s = G_SUB %x, %y\n%c:_(i1) = G_ICMP intpred(ule), %x(i32), %y" + flag)
    # D04 and D05
    for kind in ("ADD", "SUB"):
        add(f"wide_{kind.lower()}", halves("G_" + kind), narrow(kind), "%lo %hi", 4)
        add(f"broken_{kind.lower()}", halves("G_" + kind), narrow(kind, "%z1"), "%lo %hi", 4)
    # The chain of LLVM `narrowScalarAddSub`: the top part of a signed operation is G_SADDE or G_SSUBE.
    join = "%p:_(i64) = G_MERGE_VALUES %x(i32), %y(i32)\n%q:_(i64) = G_MERGE_VALUES %z(i32), %w(i32)\n"
    parts = ("\n%n:_(i64) = G_CONSTANT i64 32\n%lo:_(i32) = G_TRUNC %t(i64)\n%s:_(i64) = G_LSHR %t, %n(i64)\n"
             "%hi:_(i32) = G_TRUNC %s(i64)\n%o = G_ZEXT %f(i1)")
    for kind in ("ADD", "SUB"):
        old = join + f"%t:_(i64), %f:_(i1) = G_S{kind}O %p, %q" + parts
        chain = f"%lo:_(i32), %c:_(i1) = G_U{kind}O %x, %z\n%hi:_(i32), %f:_(i1) = G_{{}}{kind}E %y, %w, %c\n%o = G_ZEXT %f(i1)"
        add(f"wide_s{kind.lower()}o", old, chain.format("S"), "%lo %hi %o", 4)
        add(f"wide_s{kind.lower()}o_wrong", old, chain.format("U"), "%lo %hi %o", 4)
    # The carry input comes from another value.
    enter = "%i:_(i1) = G_TRUNC %u(i32)\n"
    add("carry_in", enter + join + "%t:_(i64), %f:_(i1) = G_UADDE %p, %q, %i" + parts,
        enter + "%lo:_(i32), %c:_(i1) = G_UADDE %x, %z, %i\n%hi:_(i32), %f:_(i1) = G_UADDE %y, %w, %c\n"
        "%o = G_ZEXT %f(i1)", "%lo %hi %o", 5)
    # A width that is not a power of two, and a width above 64.
    add("uaddo_i7", split("%m:_(i7), %f:_(i1) = G_UADDO %a, %b", "i7"),
        split("%m:_(i7) = G_ADD %a, %b\n%f:_(i1) = G_ICMP intpred(ult), %m(i7), %a", "i7"), "%r %o")
    big = join + "%a:_(i128) = G_MERGE_VALUES %p(i64), %q(i64)\n%b:_(i128) = G_MERGE_VALUES %q(i64), %p(i64)\n"
    add("uaddo_i128", big + "%m:_(i128), %f:_(i1) = G_UADDO %a, %b\n%r = G_TRUNC %m(i128)\n%o = G_ZEXT %f(i1)",
        big + "%m:_(i128) = G_ADD %a, %b\n%f:_(i1) = G_ICMP intpred(ult), %m(i128), %a\n%r = G_TRUNC %m(i128)\n"
        "%o = G_ZEXT %f(i1)", "%r %o", 4)
    # `LegalizerHelper::lower` and `lowerSADDO_SSUBO` at the model pin. AMDGPU lowers G_SADDO and G_SSUBO in this way.
    less, below = "%l:_(i1) = G_ICMP intpred(slt), ", "%n:_(i1) = G_ICMP intpred(slt), "
    add("lower_saddo", FOUR + "G_SADDO %x, %y" + flag,
        literal + f"%s = G_ADD %x, %y\n{less}%s(i32), %x\n{below}%y(i32), %zero\n%c:_(i1) = G_XOR %n, %l" + flag)
    add("lower_ssubo", FOUR + "G_SSUBO %x, %y" + flag,
        literal + f"%s = G_SUB %x, %y\n{less}%x(i32), %y\n{below}%s(i32), %zero\n%c:_(i1) = G_XOR %l, %n" + flag)
    enter = "%i:_(i1) = G_TRUNC %z(i32)\n"
    for kind, over, seen in (("ADD", "ult", "%s"), ("SUB", "ugt", "%t")):
        lowered = (f"%t = G_{kind} %x, %y\n%a:_(i1) = G_ICMP intpred({over}), %t(i32), %x\n%e = G_ZEXT %i(i1)\n"
                   f"%s = G_{kind} %t, %e\n%b:_(i1) = G_ICMP intpred(eq), {{}}(i32), %zero\n%d:_(i1) = G_AND %b, %i\n"
                   "%c:_(i1) = G_OR %a, %d") + flag
        old = enter + FOUR + f"G_U{kind}E %x, %y, %i" + flag
        add(f"lower_u{kind.lower()}e", old, enter + literal + lowered.format(seen), entry=3)
        # The other register in the second check loses the carry of an all-ones or zero first result.
        add(f"lower_u{kind.lower()}e_wrong", old, enter + literal + lowered.format("%t" if seen == "%s" else "%s"), entry=3)
    # D06
    for sign, ty in itertools.product("US", ("i8", "i16")):
        add(f"{sign.lower()}mulo_{ty}", *multiply(sign, ty), "%r %o")
    add("umulo_i32", FOUR + "G_UMULO %x, %y" + flag, "%s = G_MUL %x, %y\n%h = G_UMULH %x, %y\n%k = G_CONSTANT i32 0\n"
        "%c:_(i1) = G_ICMP intpred(ne), %h(i32), %k" + flag)
    add("smulo_i32", FOUR + "G_SMULO %x, %y" + flag, "%s = G_MUL %x, %y\n%h = G_SMULH %x, %y\n%j = G_CONSTANT i32 31\n"
        "%k = G_ASHR %s, %j(i32)\n%c:_(i1) = G_ICMP intpred(ne), %h(i32), %k" + flag)
    add("signed_for_unsigned_mul", FOUR + "G_SMULO %x, %y" + flag, FOUR + "G_UMULO %x, %y" + flag)
    # D07 and D08
    for sign in "US":
        both = f"%q:_(i32), %r:_(i32) = G_{sign}DIVREM %x, %y"
        apart = f"%q = G_{sign}DIV %x, %y\n%r = G_{sign}REM %x, %y"
        seven = "%y7 = G_CONSTANT i32 7\n"
        low = sign.lower()
        add(f"{low}divrem", apart, both, "%q %r")
        add(f"{low}divrem_split", both, apart, "%q %r")
        add(f"{low}divrem_literal", seven + apart.replace("%y", "%y7"), seven + both.replace("%y", "%y7"), "%q %r")
        add(f"{low}divrem_wrong", seven + both.replace("%y", "%y7"),
            seven + both.replace("%y", "%y7").replace("%r:", "%r0:") + "\n%one = G_CONSTANT i32 1\n%r = G_XOR %r0, %one", "%q %r")
        # The new side divides by a value that the old side never uses as a divisor.
        add(f"{low}divrem_new_trap", f"%q = G_{sign}DIV %x, %y",
            f"{both}\n%t:_(i32), %u:_(i32) = G_{sign}DIVREM %y, %x", "%q")
        # A dead combined division can go away, and it cannot appear.
        plain, dead = "%k = G_ADD %x, %y", f"%q:_(i32), %r:_(i32) = G_{sign}DIVREM %x, %y\n"
        add(f"{low}divrem_dead", dead + plain, plain, "%k")
        add(f"{low}divrem_dead_back", plain, dead + plain, "%k")
        # A poison divisor is undefined behavior: `nsw` makes it poison for some inputs.
        by = "%k = {}G_ADD %y, #1\n" + both.replace("%y", "%k")
        add(f"{low}divrem_poison_divisor", by.format(""), by.format("nsw "), "%q %r")
        # The remainder and the quotient in the wrong order.
        add(f"{low}divrem_swapped", both, both, "%q %r")
        p[f"{low}divrem_swapped"] = p[f"{low}divrem_swapped"][0], fx.block(both, "%r %q", 2)
    # D09. The overflow bit has no reader.
    add("dead_carry", FOUR + "G_UADDO %x, %y", "%s = G_ADD %x, %y", "%s")
    add("dead_overflow", FOUR + "G_SADDO %x, %y", FOUR + "G_UADDO %x, %y", "%s")
    # D10. The unchanged instruction stands between two changed regions, and both of its results cross.
    first = "%a = G_AND %x, #255\n%b = G_AND %a, #15\n"
    last = "%e = G_SELECT %c(i1), %y, %s\n%d = G_AND %e, #255\n%r = G_AND %d, #15"
    middle = FOUR + "G_UADDO %b, %y\n"
    # The changed code after it reads the sum and the carry.
    add("crossing", first + middle + last, "%b = G_AND %x, #15\n" + middle +
        "%d = G_AND %y, #15\n%f = G_AND %s, #15\n%r = G_SELECT %c(i1), %d, %f", "%r")
    # `postlegalizer-combiner-carry-into-uadde-usube.mir` in LLVM, before and after the AMDGPU combiner. Only the
    # register names and the spelling of the types differ. The changed code reads both results of the first operation.
    zero = "%zero = G_CONSTANT i32 0\n"
    for name, first, line, new in (
            ("add_carry", "G_UADDO %x, %y", "G_ADD %s, %e", "G_UADDE %s, %zero, %c"),
            ("add_carry_commuted", "G_UADDO %x, %y", "G_ADD %e, %s", "G_UADDE %s, %zero, %c"),
            ("sub_borrow", "G_USUBO %x, %y", "G_SUB %s, %e", "G_USUBE %s, %zero, %c"),
            ("add_borrow", "G_USUBO %x, %y", "G_ADD %z, %e", "G_UADDE %z, %zero, %c"),
            ("sub_carry", "G_UADDO %x, %y", "G_SUB %z, %e", "G_USUBE %z, %zero, %c")):
        start = FOUR + first + "\n"
        add("real_" + name, start + "%e = G_ZEXT %c(i1)\n%r = " + line,
            start + zero + f"%r:_(i32), %d:_(i1) = {new}", "%r", 3)
    for kind in ("ADD", "SUB"):
        start = FOUR + f"G_U{kind}O %x, %y\n%t:_(i32), %d:_(i1) = G_U{kind}E %z, %z, %c\n"
        old = start + f"%e = G_ZEXT %d(i1)\n%r = G_{kind} %t, %e"
        add(f"real_{kind.lower()}_chain", old, start + zero + f"%r:_(i32), %f:_(i1) = G_U{kind}E %t, %zero, %d", "%r", 3)
        # The carry of the other instruction, or a borrow that is added. The borrow of `z - z - c` is `c`, so the
        # other borrow is no error there.
        wrong = "G_UADDE %t, %zero, " + ("%c" if kind == "ADD" else "%d")
        add(f"real_{kind.lower()}_chain_wrong", old, start + zero + f"%r:_(i32), %f:_(i1) = {wrong}", "%r", 3)
    return p


PROVED = ["real_add_carry", "real_add_carry_commuted", "real_sub_borrow", "real_add_borrow", "real_sub_carry",
          "real_add_chain", "real_sub_chain", "lower_saddo", "lower_ssubo", "lower_uadde", "lower_usube",
          "uaddo", "saddo", "ssubo", "usubo", "wide_add", "wide_sub", "wide_saddo", "wide_ssubo", "carry_in",
          "uaddo_i7", "uaddo_i128", "umulo_i8", "smulo_i8", "umulo_i16", "smulo_i16", "umulo_i32", "smulo_i32",
          "udivrem", "sdivrem", "udivrem_split", "sdivrem_split", "udivrem_literal", "sdivrem_literal",
          "dead_carry", "dead_overflow", "crossing", "udivrem_dead", "sdivrem_dead"]
REFUTED = ["lower_uadde_wrong", "lower_usube_wrong", "real_add_chain_wrong", "real_sub_chain_wrong", "signed_for_unsigned", "signed_for_unsigned_sub",
           "wrong_carry", "wrong_borrow", "broken_add", "broken_sub", "wide_saddo_wrong", "wide_ssubo_wrong",
           "signed_for_unsigned_mul", "udivrem_wrong", "sdivrem_wrong", "udivrem_swapped", "sdivrem_swapped"]
# The target has undefined behavior for an input for which the source returns.
TRAPS = [f"{s}divrem_{kind}" for s in "us" for kind in ("new_trap", "dead_back", "poison_divisor")]


def reference(op, w, *xs):
    """The results by the range of the exact value. The executor compares the wrapped value instead.

    A division gives None when it has undefined behavior.
    """
    sign = op[2] == "S"
    low, high = (-(1 << w - 1), (1 << w - 1) - 1) if sign else (0, (1 << w) - 1)
    a, b = (x - (1 << w) if sign and x >> w - 1 else x for x in xs[:2])
    if op in DIVREM:
        # The quotient truncates to zero and the remainder has the sign of the dividend.
        # At most one quotient has this property. At a large width only the two candidates by size are examined.
        size = abs(a) // abs(b) if b else 0
        quotients = range(low, high + 1) if w <= 8 else [q for q in {size, -size} if low <= q <= high]
        found = [(q, a - q * b) for q in quotients if b and abs(a - q * b) < abs(b)
                 and (a - q * b == 0 or (a - q * b < 0) == (a < 0))]
        return tuple(x % (1 << w) for x in found[0]) if found else None
    c = xs[2] if len(xs) > 2 else 0
    exact = {"ADD": a + b + c, "SUB": a - b - c, "MUL": a * b}[op[3:6]]
    return exact % (1 << w), int(not low <= exact <= high)


class Semantics(unittest.TestCase):
    def types(self, op, w):
        ins = [f"i{w}"] * 2 + ["i1"] * (op in CARRY)
        return tuple(ins), (f"i{w}", f"i{w}" if op in DIVREM else "i1")

    def test_the_executor_agrees_with_the_exact_values(self):
        for op, w in itertools.product(sorted(PAIRS), (1, 2, 3, 4)):
            ins, outs = self.types(op, w)
            run = region_semantics.function(op, (), ins, outs)
            for xs in itertools.product(*(range(1 << int(t[1:])) for t in ins)):
                want = reference(op, w, *xs)
                with self.subTest(op=op, w=w, xs=xs):
                    self.assertEqual(region_semantics.traps(op, ins, xs), want is None)
                    if want is not None:
                        self.assertEqual(run(*xs), want)

    def test_a_poison_operand_makes_both_results_poison(self):
        """A poison dividend also does, unless the division has undefined behavior."""
        for op in sorted(PAIRS):
            ins, outs = self.types(op, 8)
            run = region_semantics.function(op, (), ins, outs)
            for k in range(1 if op in DIVREM else len(ins)):
                values = [POISON if i == k else 1 for i in range(len(ins))]
                self.assertFalse(region_semantics.traps(op, ins, values))
                self.assertEqual(run(*values), (POISON, POISON))

    def test_poison_in_a_division_can_be_undefined(self):
        """A poison divisor always, and a poison dividend by minus one if the operation is signed."""
        for op in sorted(DIVREM):
            ins, _ = self.types(op, 8)
            for values, trap in (((1, POISON), True), ((POISON, POISON), True), ((POISON, 0), True),
                                 ((POISON, 255), op == "G_SDIVREM"), ((128, 255), op == "G_SDIVREM"), ((POISON, 7), False)):
                with self.subTest(op=op, values=values):
                    self.assertEqual(region_semantics.traps(op, ins, values), trap)

    def test_the_shape_is_checked(self):
        self.assertEqual(PAIRS, OVERFLOW | CARRY | DIVREM)
        self.assertLessEqual(PAIRS, set(region_program.RESULTS))
        for op in sorted(PAIRS):
            ins, outs = self.types(op, 32)
            check_operands(op, list(outs), list(ins))
            for bad_outs, bad_ins in ((outs[:1], ins), ((outs[0], "i8"), ins), (outs, ins[:-1]), (outs, ("i16", *ins[1:]))):
                with self.subTest(op=op, outs=bad_outs, ins=bad_ins), self.assertRaises(Invalid):
                    check_operands(op, list(bad_outs), list(bad_ins))


def expected(op, w, xs):
    """Both results by `reference`, None for poison, or `trap`."""
    if op in DIVREM:
        x, y = xs
        if not y or x is None and op[2] == "S" and y == (1 << w) - 1:
            return "trap"  # A poison divisor can be zero, and a poison dividend can be the signed minimum.
    if None in xs:
        return None, None
    return reference(op, w, *xs) or "trap"


class Rendered(test_flags.Comparison, unittest.TestCase):
    """The Lean text that the function theorem has for each result."""

    def test_both_results_come_from_one_evaluation(self):
        """`rfl`, for each width and each environment: the two texts are the two parts of one value."""
        body = []
        for op, (count, texts) in ((op, region_program.RESULTS[op]) for op in sorted(PAIRS)):
            names = ("a", "b", "c")[:count]
            low, high = (t.format(*names) for t in texts)
            args = " ".join(f"({x}.eval e)" for x in names)
            kind = op[2].lower() + op[3:6].lower()
            second = "w" if op in DIVREM else "1"
            if op in DIVREM:
                sign = str(op[2] == "S").lower()
                want = (f"(strict (fun x y => (divRem {sign} x y).1) (a.eval e) (b.eval e), "
                        f"strict (fun x y => (divRem {sign} x y).2) (a.eval e) (b.eval e))")
            else:
                want = f"{'Carry' if op in CARRY else 'Overflow'}.eval .{kind} {args}"
            body.append(f"example {{w : Nat}} (a b : Expr w) (c : Expr 1) (e : Env) : "
                        f"(({low} : Expr w).eval e, ({high} : Expr {second}).eval e) = {want} := rfl")
        self.assertEqual(len(body), 12)
        self.lean("\n".join(body))

    def test_the_text_agrees_with_the_exact_values(self):
        """Each operand at the widths 1 to 3, and the limits at wider ones. Poison is an operand too."""
        body = ["def shown {w : Nat} (x : Expr w) (e : Env) : String :=",
                '  if x.traps e then "t" else match x.eval e with | .poison => "p" | .val y => toString y.toNat',
                "def values (w : Nat) (xs : List Nat) : List (Value w) := .poison :: xs.map (.val <| BitVec.ofNat w ·)",
                "def file {w : Nat} (x y : Value w) (z : Value 1) : Env :=",
                "  Regs.env (Regs.set (Regs.set (Regs.set (fun _ _ => .poison) w 0 x) w 1 y) 1 2 z)"]
        jobs = []
        for op in sorted(PAIRS):
            # `reference` looks for the quotient in the complete range, so a division has no wider sample.
            for w in (1, 2, 3, 8, *(() if op in DIVREM else (32, 64))):
                limits = {(x + d) % (1 << w) for x in (0, 1 << w - 1, 1 << w // 2) for d in (-1, 0, 1)}
                values = [None, *(range(1 << w) if w < 4 else sorted(limits))]
                carries = [None, 0, 1] if op in CARRY else [0]
                args = [("in", 0, w), ("in", 1, w)] + [("in", 2, 1)] * (op in CARRY)
                given = f"(values {w} {values[1:]})"
                last = "(values 1 [0, 1])" if op in CARRY else "[(.val 0#1 : Value 1)]"
                for slot in (0, 1):
                    out = w if op in DIVREM or not slot else 1
                    text = region_program.lean_expr(("op", f"{op}#{slot}", out, args))
                    body.append(f"run_cmd Lean.logInfo (\" \".intercalate ({given}.flatMap fun x => {given}.flatMap fun y => "
                                f"{last}.map fun z => shown ({text} : Expr {out}) (file x y z)))")
                    jobs.append((op, w, slot, list(itertools.product(values, values, carries))))
        rows = [x.partition("info: ")[2] or x for x in self.lean("\n".join(body)) if x.strip()]
        self.assertEqual(len(rows), len(jobs))
        for (op, w, slot, points), row in zip(jobs, rows, strict=True):
            for xs, seen in zip(points, row.split(), strict=True):
                want = expected(op, w, xs if op in CARRY else xs[:2])
                value = "t" if want == "trap" else "p" if want[slot] is None else str(want[slot])
                self.assertEqual(seen, value, (op, w, slot, xs))


def snapshot(functions):
    """The pairs come from before the legalizer: AMDGPU lowers most of these operations and narrow types."""
    return fx.module(functions, legalized=False)


class Verifier(unittest.TestCase):
    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_the_snapshots_are_valid_mir(self):
        """The machine verifier of LLVM accepts both sides of each pair of `cases`."""
        def verify(text):
            return subprocess.run([fx.LLC, "-run-pass=none", "-verify-machineinstrs", "-x", "mir", "-o", os.devnull, "-"],
                                  input=text, capture_output=True, text=True)
        for side in (0, 1):
            run = verify(snapshot({n: p[side] for n, p in cases().items()}))
            self.assertEqual(run.returncode, 0, run.stderr[:3000])
        bad = fx.block("%s:_(i32), %c:_(i1) = G_UADDO %x, %y", "%s")
        run = verify(snapshot(dict(f=[x.replace("_(i1)", "_(i32), %77:_(i1)") for x in bad])))
        self.assertNotEqual(run.returncode, 0)


@fx.real_library_check
class Functions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        pairs = cases()

        def shard(k):
            here = cls.root / str(k)
            here.mkdir()
            for side, which in enumerate(("before", "after")):
                (here / (which + ".mir")).write_text(snapshot({n: p[side] for n, p in list(pairs.items())[k::SHARDS]}))
            run = gmir("diff", here / "before.mir", here / "after.mir", "--forward", "--output", here / "out",
                       env=environment({}))
            if run.returncode:
                raise AssertionError(run.stdout + run.stderr)
            code, answer, err = replay(here / "out")
            if code:
                raise AssertionError(err)
            return json.loads((here / "out/report.json").read_bytes())["functions"], answer["manifests"]
        parts = each(shard, range(SHARDS))
        cls.enterClassContext(slot())  # The tests of this class are one more job.
        cls.rows = {n: row for rows, _ in parts for n, row in rows.items()}
        cls.replays = {x["evidence"].split("/")[-1].split("-", 1)[1]: x for _, found in parts for x in found}

    def evidence(self, name):
        path, = self.root.glob(f"*/out/evidence/*-{name}")
        return path

    def test_each_pair_has_an_expectation(self):
        self.assertEqual(sorted(self.rows), sorted([*PROVED, *REFUTED, *TRAPS]))

    def test_the_kernel_proves_each_correct_function(self):
        for name in PROVED:
            with self.subTest(name):
                row = self.rows[name]
                self.assertEqual((row["status"], row["scope"]), ("PROVED", "Function"),
                                 (row.get("reason"), row["function"], row["regions"]))
                self.assertEqual(row["function"]["axioms"], AXIOMS)

    def test_the_kernel_refutes_each_wrong_function(self):
        for name in REFUTED:
            with self.subTest(name):
                row = self.rows[name]
                self.assertEqual((row["status"], row["function"] and row["function"]["status"]), ("REFUTED", "REFUTED"),
                                 (row.get("reason"), row["regions"]))
                self.assertTrue(row["function"]["theorem"].startswith("¬ "))

    def test_new_undefined_behavior_is_refuted(self):
        """The input of the kernel theorem makes the new division undefined."""
        for name in TRAPS:
            with self.subTest(name):
                row = self.rows[name]
                self.assertEqual((row["status"], row["function"] and row["function"]["status"]), ("REFUTED", "REFUTED"),
                                 (row.get("reason"), row["regions"]))
                x, y = (row["function"]["inputs"][f"$vgpr{k}"] for k in (0, 1))
                low, top = 1 << 31, (1 << 32) - 1
                a, b = (y, x) if name.endswith("new_trap") else (x, y)
                bad = y == low - 1 if name.endswith("poison_divisor") else b == 0 or name[0] == "s" and (a, b) == (low, top)
                self.assertTrue(bad, (x, y))

    def test_both_results_cross_a_region_boundary(self):
        """The region before the instruction gives its operand. The region after it reads both of its results."""
        self.assertEqual(len(self.rows["crossing"]["regions"]), 2)
        path = self.evidence("crossing")
        graph = loads((path / "graph.old.json").read_bytes())
        here, = [x for x in graph["instrs"] if x["opKey"] == "G_UADDO"]
        self.assertEqual(here["defs"], ["i32", "i1"])
        numbers = region_program.program(graph).names
        results = {(32, numbers[here["id"] + "#0"]), (1, numbers[here["id"] + "#1"])}
        steps = [s for b in loads((path / "composition.json").read_bytes())["blocks"] for s in b["steps"]]
        regions = [s for s in steps if s["kind"] == "region"]
        self.assertGreaterEqual(len(regions), 2)
        self.assertTrue(any(results <= {(w, old) for w, old, _ in s["ins"]} for s in regions), [s["ins"] for s in regions])

    def test_strict_replay_decides_again(self):
        for status, names in (("PROVED", PROVED), ("REFUTED", [*REFUTED, *TRAPS])):
            for name in names:
                with self.subTest(name):
                    answer = self.replays[name]
                    self.assertEqual((answer["status"], (answer["function"] or {}).get("status")), ("ACCEPTED", status))


if __name__ == "__main__":
    unittest.main()
