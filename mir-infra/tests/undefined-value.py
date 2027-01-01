"""Check the two readings of an undefined value.

LangRef, "Undefined Values": 'an `undef` "variable" can arbitrarily change its value over its "live range"'. So each use of a
G_IMPLICIT_DEF reads its own value. For the result of an instruction with an undefined operand, LLVM has two readings: one value
for all uses (the combine same_val_zero), or an undefined result ("%A = add %X, undef ... Safe: %A = undef", and
propagate_undef_any_op). A proof and a counterexample must be right in both. G_FREEZE makes one value for all its uses."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
generic, selected, rewrites = Path("undefined-generic"), Path("undefined-selected"), Path("undefined-rewrites")
interface, waves = Path("undefined-interface"), Path("undefined-waves")
aarch64, amdgpu = Path("undefined-aarch64"), Path("undefined-amdgpu")
P, R, N, S = "PROVED", "REFUTED", "UNKNOWN", "UNSUPPORTED"
HEAD = """--- |
  target triple = "amdgcn-amd-amdhsa"
"""
TAIL = """  attributes #0 = { "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }
...
"""
X, PTR = "%x:_(i32) = COPY $vgpr0", "%p:_(p1) = COPY $vgpr6_vgpr7"
ZERO, ONE = "%z:_(i32) = G_CONSTANT i32 0", "%k1:_(i32) = G_CONSTANT i32 1"
UNDEF = "%u:_(i32) = G_IMPLICIT_DEF"
FREEZE = "%f:_(i32) = G_FREEZE %u"
XOR = "%r:_(i32) = G_XOR %u, %u"


def ret(*values):
    names = [f"$vgpr{k}" for k in range(len(values))]
    copies = [f"{name} = COPY {value}(i32)" for name, value in zip(names, values)]
    return [*copies, "S_ENDPGM 0, implicit " + ", implicit ".join(names)]


def one(*body):
    return ["bb.0:", *body]


def store(value):
    return f"G_STORE {value}(i32), %p(p1) :: (store (s32), addrspace 1)"


def load(name):
    return f"{name}:_(i32) = G_LOAD %p(p1) :: (load (s32), addrspace 1)"


BYTE = "%a:_(i32) = G_LOAD %p(p1) :: (load (s8), addrspace 1)"
INDEXED = ("%o:_(i64) = G_CONSTANT i64 4",
           "%a:_(i32), %s:_(p1) = G_INDEXED_LOAD %p, %o(i64), 1 :: (load (s8), addrspace 1)")


def flow(body):
    """The same body with one floating-point result. Only the model for such functions has choices with blocks or memory."""
    lines = []
    for line in body:
        if line == "bb.0:" or line.startswith("successors") and len(lines) == 1:
            lines.append(line)
        elif "%fx" not in "".join(lines):
            lines += ["%fx:_(f32) = COPY $vgpr1", "%fs:_(f32) = G_FADD %fx, %fx", line]
        elif line.startswith("S_ENDPGM"):
            lines += ["$vgpr3 = COPY %fs(f32)", line + ", implicit $vgpr3"]
        else:
            lines.append(line)
    return lines


def diamond(entry, join, value):
    return flow(["bb.0:", "successors: %bb.1, %bb.2", X, ZERO, *entry, "%c:_(i1) = G_ICMP intpred(eq), %x(i32), %z",
                 "G_BRCOND %c(i1), %bb.1", "G_BR %bb.2", "bb.1:", "successors: %bb.3", "G_BR %bb.3", "bb.2:",
                 "successors: %bb.3", "G_BR %bb.3", "bb.3:", *join, *ret(value)])


def flag(name):
    """A G_PHI with an undefined value on one edge and two uses."""
    lines = diamond(["%u:_(f32) = G_IMPLICIT_DEF"], [f"%q:_(f32) = {name}G_PHI %u(f32), %bb.1, %fx(f32), %bb.2"], "%x")
    return [*lines[:-3], "$vgpr0 = COPY %q(f32)", "$vgpr3 = COPY %q(f32)", lines[-1]]


def loop(entry, phis, body, value):
    """The loop ends after its first iteration if %x is 0 or 1."""
    return flow(["bb.0:", "successors: %bb.1", X, ZERO, ONE, *entry, "G_BR %bb.1", "bb.1:", "successors: %bb.1, %bb.2",
                 "%n:_(i32) = G_PHI %z(i32), %bb.0, %n1(i32), %bb.1", *phis, *body, "%n1:_(i32) = G_ADD %n, %k1",
                 "%c:_(i1) = G_ICMP intpred(ult), %n1(i32), %x", "G_BRCOND %c(i1), %bb.1", "G_BR %bb.2", "bb.2:", *ret(value)])


def twice(entry, body):
    """The loop has two iterations. The search has one step for each block, so two blocks after the loop make it long enough."""
    return flow(["bb.0:", "successors: %bb.1", X, ZERO, ONE, "%k2:_(i32) = G_CONSTANT i32 2", *entry, "G_BR %bb.1", "bb.1:",
                 "successors: %bb.1, %bb.2", "%n:_(i32) = G_PHI %z(i32), %bb.0, %n1(i32), %bb.1",
                 "%s:_(i32) = G_PHI %z(i32), %bb.0, %t(i32), %bb.1", *body, "%n1:_(i32) = G_ADD %n, %k1",
                 "%c:_(i1) = G_ICMP intpred(ult), %n1(i32), %k2", "G_BRCOND %c(i1), %bb.1", "G_BR %bb.2", "bb.2:",
                 "successors: %bb.3, %bb.4", "%d:_(i1) = G_ICMP intpred(eq), %x(i32), %z", "G_BRCOND %d(i1), %bb.3", "G_BR %bb.4",
                 "bb.3:", "successors: %bb.4", "G_BR %bb.4", "bb.4:", *ret("%t")])


V = "<2 x i32>"
PAIR = ["%x:_(i32) = COPY $vgpr0", "%y:_(i32) = COPY $vgpr1", f"%n:_({V}) = G_BUILD_VECTOR %x(i32), %y(i32)",
        "%k1:_(i32) = G_CONSTANT i32 1", f"%k:_({V}) = G_BUILD_VECTOR %k1(i32), %k1(i32)"]


RESULT = [f"$vgpr0_vgpr1 = COPY %r({V})", "S_ENDPGM 0, implicit $vgpr0_vgpr1"]
# Copy each lane of %a, and add the two copies.
PARTS = [f"%s:_(<4 x i32>) = G_SHUFFLE_VECTOR %a({V}), %n, shufflemask(0, 0, 1, 1)",
         "%b0:_(i32), %b1:_(i32), %b2:_(i32), %b3:_(i32) = G_UNMERGE_VALUES %s(<4 x i32>)", "%r0:_(i32) = G_ADD %b0, %b1",
         "%r1:_(i32) = G_ADD %b2, %b3", f"%r:_({V}) = G_BUILD_VECTOR %r0(i32), %r1(i32)", *RESULT]


def doubled(*body, ops=("G_SHL %a, %k", "G_ADD %a, %a")):
    """2 * %a as a shift and as a sum of two uses of %a. The sum is odd for two different values of %a."""
    return [one(*PAIR, *body, f"%r:_({V}) = {last}", *RESULT) for last in ops]


def copied(*body):
    """2 * %a as a shift and as a sum of two lanes that one shuffle copies from %a. Each register has one use."""
    return doubled(*body)[0], one(*PAIR, *body, *PARTS)


def undefined(kind, name="%u"):
    return f"{name}:_({kind}) = G_IMPLICIT_DEF"


def folded(kind, op, back=P):
    """An operation that the combiner replaces by G_IMPLICIT_DEF, because its operands are undefined."""
    return (*doubled(undefined(kind), f"%a:_({V}) = {op}"), N, back)


def branch(value, result="%z"):
    """The branch reads %u + %x or %x, and each way gives the same result."""
    return flow(["bb.0:", "successors: %bb.1, %bb.2", X, ZERO, ONE, UNDEF, "%a:_(i32) = G_ADD %x, %u",
                 f"%c:_(i1) = G_ICMP intpred(eq), {value}(i32), %z", "G_BRCOND %c(i1), %bb.1", "G_BR %bb.2", "bb.1:",
                 "successors: %bb.2", "G_BR %bb.2", "bb.2:", *ret(result)])


def inverted(lines):
    """The same function with the opposite condition and the two destinations exchanged."""
    swap = {"G_BRCOND %c(i1), %bb.1": "G_BRCOND %c(i1), %bb.2", "G_BR %bb.2": "G_BR %bb.1"}
    return [swap.get(line, line).replace("intpred(eq)", "intpred(ne)") for line in lines]


# G_ANYEXT, "leaving the high bits unspecified" (GenericOpcode). The low 16 bits have a value.
MASK = "%m:_(i32) = G_CONSTANT i32 65535"
HALF, EXTEND = "%h:_(i16) = G_TRUNC %x(i32)", "%e:_(i32) = G_ANYEXT %h(i16)"


def extended(*body, value="%e"):
    """0, and a value of the extended register that is 0 if its two uses are equal."""
    return one(X, ZERO, *ret("%z")), one(X, HALF, EXTEND, *body, f"%r:_(i32) = G_XOR {value}, {value}", *ret("%r"))


def low(last):
    """The low 16 bits of an operation on the extended register."""
    return flow(one(X, ONE, MASK, HALF, EXTEND, f"%a:_(i32) = {last}", "%r:_(i32) = G_AND %a, %m", *ret("%r")))


SUM_TWICE = doubled(undefined(V), f"%a:_({V}) = G_ADD %n, %u")[1]
NOTHING = one(ZERO, *ret("%z"))
SAME = "%t:_(i32) = COPY %s(i32)"
SUM = "%s:_(i32) = G_PHI %z(i32), %bb.0, %t(i32), %bb.1"
PART = "%q:_(i32) = G_PHI %u(i32), %bb.1, %x(i32), %bb.2"
# The old side, the new side, the answer and the answer of the other direction.
CASES = {
    # The two operands are different, so the result can be each value.
    "xor": (NOTHING, one(UNDEF, XOR, *ret("%r")), R, P),
    "copy": (NOTHING, one(UNDEF, "%v:_(i32) = COPY %u(i32)", "%r:_(i32) = G_XOR %v, %v", *ret("%r")), R, P),
    # LangRef: %E and %F of the example are not opposite.
    "compare": (NOTHING, one("%k:_(i32) = G_CONSTANT i32 4", UNDEF, "%a:_(i1) = G_ICMP intpred(ult), %u(i32), %k",
                             "%b:_(i1) = G_ICMP intpred(uge), %u(i32), %k", "%o:_(i1) = G_AND %a, %b",
                             "%r:_(i32) = G_ZEXT %o(i1)", *ret("%r")), R, P),
    # The combiner makes the G_ADD a G_IMPLICIT_DEF (propagate_undef_any_op). With two uses, this change is right only if the
    # result of the G_ADD is undefined. With one use it is right in both readings, but the tool has no proof.
    "propagate": (flow(one(X, UNDEF, "%a:_(i32) = G_ADD %u, %x", *ret("%a"))),
                  flow(one(X, "%a:_(i32) = G_IMPLICIT_DEF", *ret("%a"))), N, N),
    "propagate_twice": (flow(one(X, UNDEF, "%a:_(i32) = G_ADD %u, %x", "%r:_(i32) = G_XOR %a, %a", *ret("%r"))),
                        flow(one(X, "%a:_(i32) = G_IMPLICIT_DEF", "%r:_(i32) = G_XOR %a, %a", *ret("%r"))), N, N),
    # All uses of a G_FREEZE read one value.
    "frozen": (NOTHING, one(UNDEF, FREEZE, "%r:_(i32) = G_XOR %f, %f", *ret("%r")), P, N),
    # A store is a use, and the result is another use. A load after the store does not give one value.
    "store_result": (flow(one(PTR, X, UNDEF, store("%u"), *ret("%u"))),
                     flow(one(PTR, X, UNDEF, store("%u"), "%v:_(i32) = G_IMPLICIT_DEF", *ret("%v"))), P, P),
    "store_inputs": (flow(one(PTR, X, UNDEF, store("%u"), *ret("%u"))),
                     flow(one(PTR, X, "%y:_(i32) = COPY $vgpr2", store("%x"), *ret("%y"))), N, R),
    "store_read": (flow(one(PTR, X, ZERO, store("%x"), *ret("%z"))),
                   flow(one(PTR, X, UNDEF, store("%u"), load("%a"), load("%b"), "%r:_(i32) = G_XOR %a, %b", store("%x"),
                            *ret("%r"))), N, N),
    # Only one edge has no value. On the other edge the two operands are equal.
    "store_forward": (flow(one(PTR, X, UNDEF, store("%u"), load("%a"), *ret("%a"))),
                      flow(one(PTR, X, UNDEF, "%w:_(i32) = G_IMPLICIT_DEF", store("%u"), *ret("%w"))), N, N),
    "phi": (diamond([], ["%q:_(i32) = G_PHI %z(i32), %bb.1, %z(i32), %bb.2"], "%q"),
            diamond([UNDEF], [PART, "%r:_(i32) = G_XOR %q, %q"], "%r"), R, N),
    # The new side inverts the branch, and one way brings a register without a value. The two readings differ only in
    # "inverted_twice". The model for it, with a floating-point operation, needs the same branch on both sides.
    "inverted": (diamond([UNDEF], [PART], "%q"), inverted(diamond([UNDEF], [PART], "%q")), P, P),
    "inverted_wrong": (diamond([UNDEF], [PART], "%q"),
                       [line.replace("(eq)", "(ne)") for line in diamond([UNDEF], [PART], "%q")], R, R),
    "inverted_twice": (diamond([], [], "%z"), inverted(diamond([UNDEF, "%a:_(i32) = G_ADD %x, %u"],
                                                               ["%r:_(i32) = G_XOR %a, %a"], "%r")), S, None),
    # A flag can make the value of one use poison and not the value of the other use. The model has no such value.
    "phi_flag": (flag(""), flag("nnan "), S, None),
    # Two uses in one iteration, and a G_PHI that has no value in all iterations, or in the first one only.
    "loop": (loop([], [], [], "%z"),
             loop([UNDEF], [], ["%a:_(i32) = G_XOR %n, %u", "%b:_(i32) = G_XOR %a, %u", "%t:_(i32) = G_XOR %b, %n"], "%t"), R, N),
    "loop_phi": (loop([], [], [], "%z"),
                 loop([UNDEF], ["%s:_(i32) = G_PHI %u(i32), %bb.0, %s(i32), %bb.1"], ["%r:_(i32) = G_XOR %s, %s"], "%r"), R, N),
    "loop_first": (loop([], [], [], "%z"),
                   loop([UNDEF], ["%s:_(i32) = G_PHI %u(i32), %bb.0, %n1(i32), %bb.1"], ["%r:_(i32) = G_XOR %s, %s"], "%r"), R, N),
    # One use that each iteration executes: the same as a definition in the loop, so there is no counterexample. The proof
    # method for loops does not show it. A G_FREEZE before the loop is one value.
    "loop_moved": (loop([UNDEF], [SUM], ["%t:_(i32) = G_XOR %s, %u"], "%t"),
                   loop([], [SUM], [UNDEF, "%t:_(i32) = G_XOR %s, %u"], "%t"), N, N),
    "loop_twice": (twice([], [SAME]), twice([UNDEF], ["%t:_(i32) = G_XOR %s, %u"]), R, N),
    "loop_frozen": (twice([], [SAME]), twice([UNDEF, FREEZE], ["%t:_(i32) = G_XOR %s, %f"]), N, N),
    # Only the proof with one value for all uses of %a exists. The other direction is right in both readings.
    "sum": (*doubled(undefined(V), f"%a:_({V}) = G_ADD %n, %u"), N, P),
    "sum_copy": (*doubled(undefined(V), f"%b:_({V}) = G_ADD %n, %u", f"%a:_({V}) = COPY %b({V})"), N, P),
    # nuw can make the sum poison, and a poison value stays poison for each use.
    "sum_poison": (*doubled(undefined(V), f"%a:_({V}) = nuw G_ADD %n, %u"), N, P),
    # The combiner can make each of these a G_IMPLICIT_DEF.
    "trunc": folded("<2 x i64>", "G_TRUNC %u"),
    "bitcast": folded("i64", "G_BITCAST %u"),
    "anyext": (*doubled(undefined("<2 x i16>"), f"%a:_({V}) = G_ANYEXT %u"), S, None),
    "fptosi": folded("<2 x f32>", "G_FPTOSI %u", N),
    "fptoui": folded("<2 x f32>", "G_FPTOUI %u", N),
    "ptrtoint": folded("<2 x p3>", "G_PTRTOINT %u"),
    "inttoptr": (*doubled(undefined(V), "%p:_(<2 x p3>) = G_INTTOPTR %u", f"%a:_({V}) = G_PTRTOINT %p"), N, P),
    "unmerge": (*doubled(undefined("<4 x i32>"), f"%a:_({V}), %o:_({V}) = G_UNMERGE_VALUES %u"), N, P),
    "build": (*doubled(UNDEF, f"%a:_({V}) = G_BUILD_VECTOR %u(i32), %u(i32)"), N, P),
    "shuffle": (*doubled(undefined(V), f"%a:_({V}) = G_SHUFFLE_VECTOR %u, %u, shufflemask(0, 3)"), N, P),
    # One lane is undefined and has two uses, or only the other lane has two uses.
    "lane": (*doubled(UNDEF, f"%a:_({V}) = G_BUILD_VECTOR %u(i32), %x(i32)"), N, P),
    "other_lane": (*doubled(UNDEF, f"%b:_({V}) = G_BUILD_VECTOR %u(i32), %x(i32)",
                            f"%a:_({V}) = G_SHUFFLE_VECTOR %b, %n, shufflemask(1, 3)"), P, P),
    # The combiner makes the shuffle a G_IMPLICIT_DEF (propagate_undef_all_ops_shuffle_vector), so two copies of one undefined
    # lane can be different.
    "copied": (*copied(undefined(V), f"%a:_({V}) = G_ADD %n, %u"), N, P),
    "copied_direct": (*copied(undefined(V, "%a")), N, P),
    "copied_unmerge": (one(*PAIR, undefined(V), f"%a:_({V}) = G_ADD %n, %u", f"%a0:_(i32), %a1:_(i32) = G_UNMERGE_VALUES %a({V})",
                           "%r0:_(i32) = G_SHL %a0, %k1", "%r1:_(i32) = G_SHL %a1, %k1",
                           f"%r:_({V}) = G_BUILD_VECTOR %r0(i32), %r1(i32)", *RESULT),
                       copied(undefined(V), f"%a:_({V}) = G_ADD %n, %u")[1], N, P),
    # The real change of that combine. The old side has each pair of values in one reading only. The other direction is right in
    # both readings, but the tool has no proof.
    "copied_combine": (one(undefined(V), f"%r:_({V}) = G_SHUFFLE_VECTOR %u, %u, shufflemask(0, 0)", *RESULT),
                       one(undefined(V, "%r"), *RESULT), N, N),
    # The shuffle copies the lane that has a value.
    "copied_defined": (one(*PAIR, f"%r:_({V}) = G_BUILD_VECTOR %x(i32), %x(i32)", *RESULT),
                       one(*PAIR, UNDEF, f"%w:_({V}) = G_BUILD_VECTOR %x(i32), %u(i32)",
                           f"%r:_({V}) = G_SHUFFLE_VECTOR %w({V}), %n, shufflemask(0, 0)", *RESULT), P, P),
    # unary_undef_to_undef: LLVM can give an integer that no f32 has. In the other direction, an f32 that is out of the range gives
    # poison.
    "limited": (one(X, "%u:_(f32) = G_IMPLICIT_DEF", "%r:_(i32) = G_FPTOSI %u(f32)", *ret("%r")),
                one(X, "%r:_(i32) = G_IMPLICIT_DEF", *ret("%r")), N, R),
    # The same pairs without an undefined value.
    "defined": (*doubled(f"%a:_({V}) = G_ADD %n, %k"), P, P),
    "wrong": (*doubled(f"%a:_({V}) = G_ADD %n, %k", ops=("G_SHL %a, %k", "G_SUB %a, %n")), R, R),
    # Two uses of the undefined register itself, and one use of each result.
    "wrong_direct": (*doubled(undefined(V), f"%a:_({V}) = G_ADD %n, %u", ops=("G_SHL %n, %k", "G_XOR %a, %u")), R, N),
    "return_twice": (one(X, "%y:_(i32) = COPY $vgpr2", *ret("%x", "%y")), one(X, "%y:_(i32) = COPY $vgpr2", UNDEF, *ret("%u", "%u")), R, N),
    # Two uses of the high bits can read other values.
    "extend_twice": (*extended(), N, P),
    "extend_shifted": (*extended("%t:_(i32) = G_CONSTANT i32 3", "%a:_(i32) = G_SHL %e, %t", value="%a"), N, P),
    # AMDGPU extends the constant amount of a 16-bit shift. This shift moves high bits into the low half. widen-sat.py has the
    # right pairs.
    "extend_amount": (*extended("%k:_(i16) = G_CONSTANT i16 9", "%t:_(i32) = G_ZEXT %k(i16)", "%a:_(i32) = G_LSHR %e, %t(i32)", MASK,
                                "%v:_(i32) = G_AND %a, %m", value="%v"), N, P),
    "extend_vector": (*doubled("%b:_(<2 x i16>) = G_TRUNC %n", f"%a:_({V}) = G_ANYEXT %b"), N, N),
    # One value for both results is one of the results of two values. LLVM can give two uses of the old side two values, so
    # the reverse direction has no counterexample.
    "extend_apart": (one(X, HALF, EXTEND, "%e1:_(i32) = G_ANYEXT %h(i16)", *ret("%e", "%e1")),
                     one(X, HALF, EXTEND, *ret("%e", "%e")), P, N),
    "extend_apart_flow": (flow(one(X, HALF, EXTEND, "%e1:_(i32) = G_ANYEXT %h(i16)", *ret("%e", "%e1"))),
                          flow(one(X, HALF, EXTEND, *ret("%e", "%e"))), P, N),
    "extend_load": (one(PTR, X, ZERO, BYTE, *ret("%z")), one(PTR, X, BYTE, "%r:_(i32) = G_XOR %a, %a", *ret("%r")), N, N),
    # The model of an indexed access has no load that leaves high bits undefined.
    "extend_indexed": (one(PTR, X, ZERO, *INDEXED, *ret("%z")),
                       one(PTR, X, *INDEXED, "%r:_(i32) = G_XOR %a, %a", *ret("%r")), S, None),
    # No use reads the high bits.
    "extend_low": (one(X, MASK, "%a:_(i32) = G_AND %x, %m", *ret("%a", "%a")),
                   one(X, MASK, HALF, EXTEND, "%a:_(i32) = G_AND %e, %m", "%b:_(i32) = G_AND %e, %m", *ret("%a", "%b")), P, P),
    "extend_wrong": (low("G_SHL %e, %k1"), low("G_SUB %e, %e"), R, N),
    # LangRef: "Branching on an undefined value is undefined behavior."
    "branch_new": (branch("%x"), branch("%a"), N, N),
    "branch_old": (branch("%a"), branch("%x", "%k1"), N, R),
    # An access through an undefined address is also undefined behavior.
    "address_old": (flow(one(PTR, X, "%w:_(i64) = G_IMPLICIT_DEF", "%o:_(i64) = G_SHL %w, %w", "%q:_(p1) = G_PTR_ADD %p, %o(i64)",
                             load("%a").replace("%p", "%q"), *ret("%a"))),
                    flow(one(PTR, X, ONE, load("%a"), *ret("%k1"))), N, R),
    # Each reading gives two equal functions the same results.
    "renamed": (SUM_TWICE, [line.replace("%a", "%e") for line in SUM_TWICE], P, P),
}


def module(side):
    text = HEAD + "".join(f"  define void @{name}() #0 {{\n    unreachable\n  }}\n" for name in CASES) + TAIL
    for name, case in CASES.items():
        lines = list(case[side])
        live = [line.split("COPY ")[1] for line in lines if "= COPY $" in line]
        if live:
            lines.insert(2 if lines[1].startswith("successors") else 1, "liveins: " + ", ".join(live))
        body = "".join(("  " if line.startswith("bb.") else "    ") + line + "\n" for line in lines)
        text += f"---\nname: {name}\ntracksRegLiveness: true\nbody: |\n{body}...\n"
    return text


# The old side returns one G_ANYEXT two times. TargetOpcodes.def: each use of an IMPLICIT_DEF register "may
# observe a different value".
PAD = ["%pad:fpr128 = IMPLICIT_DEF"]
INSERT = "%{}:fpr128 = INSERT_SUBREG %{}, %a, %subreg.bsub"
BYTES = {
    "two_uses": ([*PAD, INSERT.format("q", "pad"), INSERT.format("r", "pad")], "q", "r", "%1 has undefined bytes, and they have more than one use"),
    "result_twice": ([*PAD, INSERT.format("q", "pad")], "q", "q", "%2 has undefined bytes, and they have more than one use"),
    # LLVM can give the two uses of the G_ANYEXT other high bits, so two different high bytes are not a counterexample.
    "two_definitions": ([*PAD, "%pad2:fpr128 = IMPLICIT_DEF", INSERT.format("q", "pad"), INSERT.format("r", "pad2")], "q", "r", (N, None)),
    # The low byte has a value.
    "low_undefined": ([*PAD, "%pad2:fpr128 = IMPLICIT_DEF", INSERT.format("q", "pad")], "q", "pad2", R),
}


def selection(new):
    text = '--- |\n  target triple = "aarch64"\n' + "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in BYTES)
    text += '  attributes #0 = { "target-features"="-fullfp16" }\n...\n'
    for name, (lines, low, high, _) in BYTES.items():
        if new:
            body = ["%a:fpr8 = COPY $b0", *lines, f"%c:fpr16 = COPY %{low}.hsub", f"%d:fpr16 = COPY %{high}.hsub"]
        else:
            body = ["%a:fpr(i8) = COPY $b0", "%c:fpr(i16) = G_ANYEXT %a(i8)", "%d:fpr(i16) = COPY %c(i16)"]
        body += ["$h0 = COPY %c", "$h1 = COPY %d", "RET_ReallyLR implicit $h0, implicit $h1"]
        text += (f"---\nname: {name}\nlegalized: true\nregBankSelected: true\n{'selected: true' + chr(10) if new else ''}"
                 "tracksRegLiveness: true\nbody: |\n  bb.0:\n    liveins: $b0\n" + "".join(f"    {line}\n" for line in body) + "...\n")
    return text


# Selected functions. A register that has only a class has no type, and its parts are not known. The models of these pairs
# accept no undefined value, so this analysis changes no answer.
BOUNDARY = "unsupported AArch64 selection or physical register boundary"
TYPES, FRAME = "requires integer LLT and modeled bank", "missing or nonempty frame"
SLICE = "NEON status and exceptional state outside value slice"
ADDR = ["%x:gpr(i32) = COPY $w0", "%y:gpr(i32) = COPY $w1"], ["%x:gpr32 = COPY $w0", "%y:gpr32 = COPY $w1"]
SUMS = "%r:gpr(i32) = G_ADD %x, %y", "%r:gpr32 = ADDWrr %x, %y"
RETURN = ["$w0 = COPY %r", "RET_ReallyLR implicit $w0"]
UNO = ["%0:fpr(f32) = COPY $s0", "%1:fpr(f32) = G_FCONSTANT float 0.000000e+00",
       "%2:gpr(i32) = G_FCMP floatpred(uno), %0(f32), %1", "$w1 = COPY %2", "$s0 = COPY %0", "RET_ReallyLR implicit $s0"]


def flags(condition, *before, source="$wzr"):
    return ["%0:fpr32 = COPY $s0", *before, "nofpexcept FCMPSri %0, implicit-def $nzcv, implicit $fpcr",
            f"%2:gpr32 = CSINCWr {source}, {source}, {condition}, implicit $nzcv", *UNO[3:]]


def summed(*between, new=True):
    return [*ADDR[new], SUMS[new], *between, *RETURN]


CALL = "BL &callee, csr_aarch64_aapcs, implicit-def $lr, implicit $sp"
GENERIC = [*ADDR[0], "%r:gpr(i32) = G_INTRINSIC intrinsic(@llvm.aarch64.neon.uqadd), %x(i32), %y(i32)", *RETURN]
UQADD = [line.replace("gpr32", "gpr32all") for line in ADDR[1]] + [
    "%a:fpr32 = COPY %x", "%b:fpr32 = COPY %y", "%s:fpr32 = UQADDv1i32 %a, %b", "%r:gpr32all = COPY %s", *RETURN]
AARCH64 = {
    "condition": (UNO, flags(7), P),
    "condition_wrong": (UNO, flags(14), R),
    "condition_undefined": (UNO, flags(7, "%u:gpr32 = IMPLICIT_DEF", source="%u"), BOUNDARY),
    "condition_dead": (UNO, flags(7, "%u:gpr32 = IMPLICIT_DEF"), BOUNDARY),
    # The value of the operation is PROVED.
    "transfer": (GENERIC, UQADD, SLICE),
    "selected": (summed(new=False), summed(), BOUNDARY),
    # One side still has a generic instruction.
    "partly": (summed(new=False), [*ADDR[1], "%s:gpr(i32) = COPY %x", "%t:gpr(i32) = COPY %y", "%q:gpr(i32) = G_ADD %s, %t",
                                   "%r:gpr32 = COPY %q", *RETURN], TYPES),
    "physical": (summed("$w5 = COPY %r", new=False), summed("$w5 = COPY %r"), BOUNDARY),
    "frame": (summed("%f:gpr(p0) = G_FRAME_INDEX %stack.0", new=False), summed("%f:gpr64sp = ADDXri %stack.0, 0, 0"), FRAME),
    "call": (summed(CALL, new=False), summed(CALL), BOUNDARY),
}
WORDS = ["%x:{} = COPY $vgpr0", "%y:{} = COPY $vgpr1"]
OUT = ["$vgpr0 = COPY %r", "SI_RETURN implicit $vgpr0"]
PLUS = [*[line.format("_(i32)") for line in WORDS], "%r:_(i32) = G_ADD %x, %y", *OUT]


def added(*args, before=()):
    return [*[line.format("vgpr_32") for line in WORDS], *before,
            f"%r:vgpr_32 = V_ADD_U32_e64 {', '.join(args)}, 0, implicit $exec", *OUT]


AMDGPU = {
    "selected": (PLUS, added("%x", "%y"), P),
    "selected_swap": (added("%x", "%y"), added("%y", "%x"), P),
    "selected_wrong": (PLUS, added("%x", "%x"), R),
    "selected_undefined": (PLUS, added("%x", "%u", before=["%u:vgpr_32 = IMPLICIT_DEF"]),
                           "unsupported selected block at IMPLICIT_DEF"),
    "selected_flag": (PLUS, added("%x", "undef %u:vgpr_32"), "unsupported selected block at V_ADD_U32_e64"),
    "partly": (PLUS, [*[line.format("vgpr_32") for line in WORDS], "%s:_(i32) = COPY %x", "%t:_(i32) = COPY %y",
                     "%q:_(i32) = G_ADD %s, %t", "%r:vgpr_32 = COPY %q", *OUT], TYPES),
    "frame": (PLUS, added("%x", "%y", before=["%f:vgpr_32 = V_MOV_B32_e32 %stack.0, implicit $exec"]), FRAME),
    "call": (PLUS, added("%x", "%y", before=["%g:sreg_64_xexec = IMPLICIT_DEF",
                                                 "$sgpr30_sgpr31 = SI_CALL %g, 0, csr_amdgpu"]), "unsupported selected block context"),
}


def untyped(cases, new):
    gpu = cases is AMDGPU
    text = '--- |\n  target triple = "' + ("amdgcn-amd-amdhsa" if gpu else "aarch64") + '"\n'
    text += "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in cases)
    text += '  attributes #0 = { ' + ('"target-cpu"="gfx1250" "target-features"="+wavefrontsize32" ' if gpu else "nounwind ") + "}\n...\n"
    for name, case in cases.items():
        lines = case[new]
        machine = not any("(i32) = G_" in line or "(f32) = G_" in line for line in lines)
        live = [line.split("COPY ")[1] for line in lines[:2] if "= COPY $" in line]
        text += (f"---\nname: {name}\nlegalized: true\nregBankSelected: {'true' if machine or not gpu else 'false'}\n"
                 f"selected: {'true' if machine else 'false'}\ntracksRegLiveness: true\n"
                 + ("stack:\n  - { id: 0, size: 4, alignment: 4 }\n" if name == "frame" else "")
                 + f"body: |\n  bb.0:\n    liveins: {', '.join(live)}\n" + "".join(f"    {line}\n" for line in lines) + "...\n")
    return text


# A lane read moves each bit one time, so only the other instructions decide: two uses of its result, or the old value of the
# high bits. wave-copy.py has the pairs with one use.
READ = "%{}:sgpr(i32) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.{}), {}"
WIDE = ["%x:vgpr(i32) = COPY $vgpr0", "%h:vgpr(i16) = G_TRUNC %x(i32)", "%e:vgpr(i32) = G_ANYEXT %h(i16)"]
LANE = "%i:sgpr(i32) = COPY $sgpr1"
WAVES = {
    "read_twice": (["%z:vgpr(i32) = G_CONSTANT i32 0", READ.format("r", "readfirstlane", "%z(i32)")],
                   [*WIDE, READ.format("s", "readfirstlane", "%e(i32)"), "%r:sgpr(i32) = G_XOR %s, %s"], (N, None)),
    "read_first": ([WIDE[0], READ.format("r", "readfirstlane", "%x(i32)")], [*WIDE, READ.format("r", "readfirstlane", "%e(i32)")], R),
    "read_indexed": ([WIDE[0], LANE, READ.format("r", "readlane", "%x(i32), %i(i32)")],
                     [WIDE[0], LANE, *WIDE[1:], READ.format("r", "readlane", "%e(i32), %i(i32)")], R),
}


def wave(side):
    text = HEAD + "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in WAVES)
    text += '  attributes #0 = { "target-cpu"="gfx1100" }\n...\n'
    for name, case in WAVES.items():
        body = ["liveins: $vgpr0, $sgpr1", *case[side], "$sgpr0 = COPY %r(i32)", "SI_RETURN_TO_EPILOG implicit $sgpr0"]
        text += (f"---\nname: {name}\nlegalized: true\nregBankSelected: true\nbody: |\n  bb.0:\n"
                 + "".join(f"    {line}\n" for line in body) + "...\n")
    return text


def run(*args, code):
    result = subprocess.run([gm, *args], capture_output=True, text=True)
    assert result.returncode == code, (args, result.returncode, result.stdout[:3000], result.stderr[:3000])
    return json.loads(result.stdout)


# The same rule in a rewrite. An operation that moves lanes has a result that depends on the undefined value.
LANES = """%x:_(<2 x i32>) = G_IMPLICIT_DEF
%v:_(<2 x i32>) = G_FREEZE %x
%a:_(i32), %b:_(i32) = G_UNMERGE_VALUES %v
ret %a, %b
"""
TWICE = """%x:_(i32) = G_IMPLICIT_DEF
%c:_(i32) = COPY %x
%a:_(i32) = G_FREEZE %x
%b:_(i32) = G_FREEZE %c
ret %a, %b
"""
SPLAT = """%x:_(i32) = G_IMPLICIT_DEF
%s:_(<2 x i32>) = G_BUILD_VECTOR %x, %x
%v:_(<2 x i32>) = G_FREEZE %s
%a:_(i32), %b:_(i32) = G_UNMERGE_VALUES %v
ret %a, %b
"""
ONCE = """%x:_(i32) = G_IMPLICIT_DEF
%a:_(i32) = G_FREEZE %x
ret %a, %a
"""
MOVED = """%x:_(<2 x i32>) = G_IMPLICIT_DEF
%s:_(i32), %t:_(i32) = G_UNMERGE_VALUES %x
%a:_(i32) = G_FREEZE %s
%b:_(i32) = G_FREEZE %s
ret %a, %b
"""
# A value that is not in a freeze region has one model, so two uses have no answer.
SUM = """%u:_(i32) = G_IMPLICIT_DEF
%a:_(i32) = G_ADD %x, %u
%r:_(i32) = G_ADD %a, %a
ret %r
"""
SHIFT = SUM.replace("%r:_", "%k:_(i32) = G_CONSTANT i32 1\n%r:_").replace("%a, %a", "%a, %k").replace("= G_ADD %a", "= G_SHL %a")
# The rewrite and its answers with --equiv. One value for both results is one of the results of two values. The two G_FREEZE of
# MOVED read %s, and LLVM can give them one value or two.
REWRITES = {"twice": (LANES, TWICE, P, P), "splat": (LANES, SPLAT, P, P), "once": (TWICE, ONCE, P, R),
            "moved": (LANES, MOVED, P, N), "moved_once": (MOVED, ONCE, P, N), "sum": ("inputs %x:_(i32)\n" + SHIFT, SUM, S, None)}


def check(out, sides, wants, *options):
    files = [Path(f"{out}-{side}.mir") for side in (0, 1)]
    for path, text in zip(files, sides):
        path.write_text(text)
    rows = run("diff", *files, "--strict-ci", *options, "--output", out, code=4)["runs"][0]["functions"]
    assert set(rows) == set(wants)
    for name, want in wants.items():
        row = rows[name]
        found = row.get("forwardStatus", row["status"]), row.get("reverse", {}).get("status")
        if isinstance(want, tuple):
            assert found == want, (name, row)
        elif want in (P, R):
            assert found[0] == want, (name, row)
        else:
            assert found[0] == S and "claim" not in row and row["reason"].endswith(want), (name, row)
        if found[0] == R:
            assert row["scope"] == "Function" and row["witness"], row
    return rows


# The case "copied" with a virtual interface, and the same functions without an undefined value. The G_IMPLICIT_DEF of an input
# is a register with a value.
INPUTS = [f"%{name}:_(i32) = G_IMPLICIT_DEF" for name in "xyz"] + PAIR[2:]
ENDS = [[f"%r:_({V}) = G_SHL %a, %k"], PARTS[:-len(RESULT)]]
ADDED = {"copied": ([undefined(V), f"%a:_({V}) = G_ADD %n, %u"], N), "defined": ([f"%a:_({V}) = G_ADD %n, %k"], P)}


def check_interface():
    files = [Path(f"{interface}-{side}.mir") for side in (0, 1)]
    for path, end in zip(files, ENDS):
        path.write_text("".join(f"---\nname: {name}\nbody: |\n" + "".join(f"  {line}\n" for line in one(
            *INPUTS, *body, *end, "%e0:_(i32), %e1:_(i32) = G_UNMERGE_VALUES %r", "FAKE_USE %e0")) + "...\n"
            for name, (body, _) in ADDED.items()))
    header = Path(f"{interface}.txt")
    header.write_text("inputs %x:_(i32), %y:_(i32), %z:_(i32)\nret i32\n")
    report = run("diff", *files, "--interface", header, "--strict-ci", "--output", interface, code=6)
    for name, (_, want) in ADDED.items():
        row = report["runs"][0]["functions"][name]
        assert (row.get("forwardStatus", row["status"]), row["reverse"]["status"]) == (want, P), (name, row)


if __name__ == "__main__" and sys.argv[1] == "prove":
    check_interface()
    check(generic, [module(side) for side in (0, 1)], {name: case[2:] for name, case in CASES.items()})
    check(selected, [selection(new) for new in (False, True)], {name: case[3] for name, case in BYTES.items()}, "--forward")
    check(waves, [wave(side) for side in (0, 1)], {name: case[2] for name, case in WAVES.items()}, "--forward")
    for out, cases in ((aarch64, AARCH64), (amdgpu, AMDGPU)):
        rows = check(out, [untyped(cases, new) for new in (False, True)], {name: case[2] for name, case in cases.items()}, "--forward")
        assert cases is AMDGPU or rows["transfer"]["valueSlice"]["status"] == P, rows["transfer"]
    paths = []
    for name, (old, new, _, _) in REWRITES.items():
        paths.append(Path(f"undefined-{name}.mir"))
        paths[-1].write_text(old + "=>\n" + new)
    rows = run("verify", *paths, "--equiv", "--output", rewrites, code=0)["results"]
    for (name, case), row in zip(REWRITES.items(), rows, strict=True):
        found = row.get("forward", row)["status"], row.get("reverse", {}).get("status")
        assert found == case[2:], (name, row)
if __name__ == "__main__" and sys.argv[1] == "replay":
    for evidence in (generic, selected, waves, aarch64, amdgpu, interface, rewrites):
        assert run("replay", "--strict", "--evidence", evidence, code=0)["status"] == "ACCEPTED", evidence
