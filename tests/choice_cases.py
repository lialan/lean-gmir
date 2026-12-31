"""MIR pairs for the acceptance cases C01 to C16 of nondeterministic values, and with instructions of two results.

Each entry is (source, target, expected). `expected` is the result of the contract over
every entry state. The widths are small, so a test can examine every choice. The text
form is the form of llc. C17 to C19 need the function pipeline: see choice_flows.py.
"""
import re

import region_fixtures as fx

W, V = 2, 1     # The result width and the width before an extension.

LOOP = """bb.0:
successors: %bb.1
%x:_(i2) = COPY $vgpr0
%zero:_(i2) = G_CONSTANT i2 0
%two:_(i2) = G_CONSTANT i2 2
%one:_(i2) = G_CONSTANT i2 1
{before}G_BR %bb.1
bb.1:
successors: %bb.2, %bb.1
%n:_(i2) = G_PHI %two(i2), %bb.0, %m(i2), %bb.1
%acc:_(i2) = G_PHI %zero(i2), %bb.0, %sum(i2), %bb.1
{inside}%sum:_(i2) = G_XOR %acc, %f
%m:_(i2) = G_SUB %n, %one
%c:_(i1) = G_ICMP intpred(eq), %m(i2), %zero
G_BRCOND %c(i1), %bb.2
G_BR %bb.1
bb.2:
S_ENDPGM 0, implicit %sum(i2)"""
FREEZE = "%f:_(i2) = G_FREEZE %x\n"

# The frozen value is defined before the branch, and both successors read it.
BRANCH = """bb.0:
successors: %bb.1, %bb.2
%x:_(i2) = COPY $vgpr0
%c:_(i1) = G_CONSTANT i1 {taken}
%f:_(i2) = G_FREEZE %x
{second}G_BRCOND %c(i1), %bb.1
G_BR %bb.2
bb.1:
successors: %bb.3
%a:_(i2) = G_XOR %f, %{other}
G_BR %bb.3
bb.2:
successors: %bb.3
%b:_(i2) = G_SUB %f, %{other}
G_BR %bb.3
bb.3:
%r:_(i2) = G_PHI %a(i2), %bb.1, %b(i2), %bb.2
S_ENDPGM 0, implicit %r(i2)"""

# The two arms give one PHI a value, or no value if `undefined` is IMPLICIT_DEF. Two instructions use the PHI.
MERGE = """bb.0:
successors: %bb.1, %bb.2
%x:_(i2) = COPY $vgpr0
%c:_(i1) = COPY $vgpr1
%zero:_(i2) = G_CONSTANT i2 0
{undefined}G_BRCOND %c(i1), %bb.1
G_BR %bb.2
bb.1:
successors: %bb.3
G_BR %bb.3
bb.2:
successors: %bb.3
G_BR %bb.3
bb.3:
%p:_(i2) = G_PHI %u(i2), %bb.1, %x(i2), %bb.2
%a:_(i2) = G_SUB %p, %zero
%b:_(i2) = G_SUB %p, %zero
%r:_(i2) = G_XOR %a, %b
S_ENDPGM 0, implicit %r(i2)"""
# IMPLICIT_DEF gives each use a new value. The Lean model of G_IMPLICIT_DEF gives the definition one value, and the
# import makes one definition for each use (splitUndefined in mir-infra/gmir/Expand.cpp).
EACH_USE = "%u:vgpr_32(i2) = IMPLICIT_DEF\n"
ONE_VALUE = "%u:_(i2) = G_IMPLICIT_DEF\n"
FREEZE_UNDEFINED = "%f:_(i2) = G_FREEZE %u\n"
# The PHI has no value in the first iteration only, and two instructions use it.
CARRIED = ("%p:_(i2) = G_PHI %u(i2), %bb.0, %n(i2), %bb.1\n%j:_(i2) = G_SUB %p, %zero\n"
           "%k:_(i2) = G_SUB %p, %zero\n%f:_(i2) = G_XOR %j, %k\n")


def block(code, *outputs, entry=(f"%x:_(i{W}) = COPY $vgpr0", f"%n:_(i{V}) = COPY $vgpr1")):
    lines = ["bb.0:", *entry, *code.strip().splitlines()]
    return fx.number([*lines, "S_ENDPGM 0" + "".join(
        f", implicit {o}" + (f"(i{w})" if "%" in o else "") for o, w in outputs)])


def loop(before="", inside=""):
    return fx.number(LOOP.format(before=before, inside=inside).splitlines())


def branch(taken, shared):
    second = "" if shared else "%g:_(i2) = G_FREEZE %x\n"
    return fx.number(BRANCH.format(taken=taken, second=second, other="f" if shared else "g").splitlines())


def merge(undefined, arm="%u"):
    return fx.number(MERGE.format(undefined=undefined).replace("G_PHI %u", "G_PHI " + arm).splitlines())


def legal(lines):
    """The same function with inputs that the MachineVerifier accepts, or None.

    A COPY between a physical and a virtual register needs equal widths. Each input is thus a COPY of 32 bits
    and a G_TRUNC. A write of a narrow value to a physical register has no such form with the same behavior.
    """
    if any(re.match(r"\$\w+ = COPY ", s) for s in lines):
        return None
    result = []
    for s in lines:
        m = re.fullmatch(r"(%\w+)(:\w+\(i\d+\)) = COPY (\$\w+)", s)
        wide = f"%{100 + len(result)}"
        result += [f"{wide}:_(i32) = COPY {m[3]}", f"{m[1]}{m[2]} = G_TRUNC {wide}(i32)"] if m else [s]
    return result


# One side has a G_IMPLICIT_DEF that more than one use reads. The pin does not say if the uses read one
# value. The expected result of these pairs is a result of the
# model and not a fact about LLVM, and `ChoiceProgram.require_unambiguous` rejects each of them.
AMBIGUOUS = ("c06_use_carried", "c06_use_carried_back", "c15_def_to_use", "c15_use_outputs", "c15_use_outputs_back",
             "c15_use_phi", "c15_use_phi_back", "c15_use_place", "c15_use_place_back", "c15_use_to_def",
             "d03_undef_outputs", "d03_implicit_outputs")


def build():
    """Name to (source, target, expected)."""
    r, zero = ("%r", W), block(f"%r:_(i{W}) = G_CONSTANT i{W} 0", ("%r", W))
    one = f"%k:_(i{W}) = G_CONSTANT i{W} 1\n"
    freeze = block(f"%r:_(i{W}) = G_FREEZE %x", r)
    constant = block(one + f"%r:_(i{W}) = G_FREEZE %k", r)
    undefined = block(f"%r:_(i{W}) = G_IMPLICIT_DEF", r)
    copy = block(f"%r:_(i{W}) = COPY %x(i{W})", r)
    same = block(f"%a:_(i{W}) = G_FREEZE %x\n%r:_(i{W}) = G_XOR %a, %a", r)
    apart = block(f"%a:_(i{W}) = G_FREEZE %x\n%b:_(i{W}) = G_FREEZE %x\n%r:_(i{W}) = G_XOR %a, %b", r)
    anyext, zext, sext = (block(f"%r:_(i{W}) = {op} %n(i{V})", r) for op in ("G_ANYEXT", "G_ZEXT", "G_SEXT"))
    back = block(f"%a:_(i{W}) = G_ANYEXT %n(i{V})\n%r:_(i{V}) = G_TRUNC %a(i{W})", ("%r", V))
    narrow = block("", ("%n", V))
    masked = block(f"%a:_(i{W}) = G_ANYEXT %n(i{V})\n" + one + f"%r:_(i{W}) = G_AND %a, %k", r)
    masked_zext = block(f"%a:_(i{W}) = G_ZEXT %n(i{V})\n" + one + f"%r:_(i{W}) = G_AND %a, %k", r)
    exts = f"%a:_(i{W}) = G_ANYEXT %n(i{V})\n%b:_(i{W}) = G_ANYEXT %n(i{V})\n"
    # One definition with two outputs, and two definitions with one output each.
    pair_same = block(f"%a:_(i{W}) = G_FREEZE %x", ("%a", W), ("%a", W))
    pair_apart = block(f"%a:_(i{W}) = G_FREEZE %x\n%b:_(i{W}) = G_FREEZE %x", ("%a", W), ("%b", W))
    poison = block(f"%s:_(i{W}) = G_CONSTANT i{W} {W}\n%r:_(i{W}) = G_SHL %x, %s(i{W})", r)
    # The MachineVerifier permits an undef use only for a register with a class.
    one_undef = f"%u:vgpr_32(i{W}) = IMPLICIT_DEF\n"
    undef_same = block(one_undef + f"%r:_(i{W}) = G_XOR undef %u, undef %u", r)
    undef_apart = block(one_undef + f"%q:vgpr_32(i{W}) = IMPLICIT_DEF\n%r:_(i{W}) = G_XOR undef %u, undef %q", r)
    undef_copy = block(one_undef + f"%r:_(i{W}) = COPY undef %u(i{W})", r)
    undef_add, undef_nuw = (block(one_undef + f"%r:_(i{W}) = {flag}G_ADD %x, undef %u", r) for flag in ("", "nuw "))
    undef_inreg = block(one_undef + f"%r:_(i{W}) = G_SEXT_INREG undef %u, 1", r)
    by_one, by_undef = (block(one + one_undef + f"%r:_(i{W}) = G_UDIV %x, {d}", r) for d in ("%k", "undef %u"))
    twice = "%a:_(i2) = G_FREEZE %u\n%b:_(i2) = G_FREEZE %u\n%r:_(i2) = G_XOR %a, %b"
    copied = "%a:_(i2) = COPY %u(i2)"
    placed = "$vgpr2 = COPY %u(i2)\n%a:_(i2) = COPY $vgpr2\n%b:_(i2) = COPY $vgpr2\n"
    each, single = block(EACH_USE + twice, r), block(ONE_VALUE + twice, r)
    # Both results of one instruction (M01) read one choice.
    pair, both = "%s:_(i2), %c:_(i1) = ", (("%s", W), ("%c", 1))
    null = "%z:_(i2) = G_CONSTANT i2 0\n"
    frozen = one + "%f:_(i2) = G_FREEZE %x\n"
    single_add = block(frozen + pair + "G_UADDO %f, %k", *both)
    compared = block(null + frozen + "%s:_(i2) = G_ADD %f, %k\n%c:_(i1) = G_ICMP intpred(eq), %s(i2), %z", *both)
    # The sum has the value 0 only together with the carry 1.
    other_carry = block(frozen + "%g:_(i2) = G_FREEZE %x\n%s:_(i2), %d:_(i1) = G_UADDO %f, %k\n"
                        "%t:_(i2), %c:_(i1) = G_UADDO %g, %k", *both)
    extended = [block(f"%a:_(i2) = {op} %n(i1)\n" + pair + "G_USUBO %a, %x", *both) for op in ("G_ANYEXT", "G_ZEXT")]
    add_undef, add_zero = ([block(head + pair + f"G_UADDO %x, {y}", *outs) for outs in (both[:1], both)]
                           for head, y in ((one_undef, "undef %u"), (null, "%z")))
    results = "%q:_(i2), %r:_(i2) = "
    divide_one, divide_undef = (block(one + one_undef + results + f"G_UDIVREM %x, {d}", r)
                                for d in ("%k", "undef %u"))
    add_use = [block(EACH_USE + pair + "G_UADDO %u, %u", *outs) for outs in (both[:1], both)]
    pair_each, pair_single = (block(u + copied, ("%u", W), ("%a", W)) for u in (EACH_USE, ONE_VALUE))
    placed_each, placed_single = (block(u + placed, ("%a", W), ("%b", W), ("$vgpr2", W)) for u in (EACH_USE, ONE_VALUE))
    # One instruction reads the register in an ordinary use and in an undef use.
    mixed, mixed_back = (block(EACH_USE + f"%r:_(i2) = G_XOR {x}", r) for x in ("%u, undef %u", "undef %u, %u"))
    mixed_value = block("%r:_(i2) = G_XOR undef %x, %x", r)
    undef_phi = merge(EACH_USE, "undef %u")
    undef_return, undef_returns = (block(EACH_USE, *outputs) for outputs in (
        [("undef %u", W)], [("undef %u", W), ("undef %u", W)]))
    return dict(
        c01_defined=(constant, block(one, ("%k", W)), True),
        c01_defined_back=(block(one, ("%k", W)), constant, True),
        c02_poison=(freeze, freeze, True),
        c02_no_poison=(freeze, copy, False),
        c02_copy_to_freeze=(copy, freeze, True),
        c03_shared=(same, zero, True),
        c03_shared_back=(zero, same, True),
        c04_independent=(zero, apart, False),
        c04_independent_back=(apart, zero, True),
        c05_taken=(branch("true", True), zero, True),
        c05_other=(branch("false", True), zero, True),
        c05_split=(branch("true", True), branch("true", False), False),
        c06_inside=(loop(inside=FREEZE), loop(inside=FREEZE), True),
        c06_hoisted=(loop(inside=FREEZE), loop(before=FREEZE), True),
        c06_sunk=(loop(before=FREEZE), loop(inside=FREEZE), False),
        c07_low_bits=(anyext, sext, True),
        c08_truncated=(narrow, back, True),
        c08_truncated_back=(back, narrow, True),
        c09_zext=(anyext, zext, True),
        c10_zext_to_anyext=(zext, anyext, False),
        c11_masked=(masked_zext, masked, True),
        c11_masked_back=(masked, masked_zext, True),
        c12_low_bits=(block(exts, ("%a", W), ("%b", W)), block(exts, ("%a", W), ("%b", W)), True),
        c12_uses=(block(exts, ("%a", W), ("%a", W)), block(exts, ("%a", W), ("%b", W)), False),
        c12_uses_back=(block(exts, ("%a", W), ("%b", W)), block(exts, ("%a", W), ("%a", W)), True),
        c13_not_zero=(zero, undefined, False),
        c13_narrow=(undefined, zero, True),
        c14_not_poison=(undefined, poison, False),
        c14_from_poison=(poison, undefined, True),
        c14_freeze=(undefined, freeze, True),
        c15_operand_shared=(undef_same, zero, True),
        c15_operand_apart=(zero, undef_apart, False),
        c15_operand_copy=(undefined, undef_copy, True),
        c15_operand_mixed=(zero, mixed, True),
        c15_operand_mixed_back=(zero, mixed_back, True),
        c15_operand_mixed_value=(zero, mixed_value, False),
        c15_undef_phi=(merge(EACH_USE), undef_phi, True),
        c15_undef_phi_back=(undef_phi, merge(EACH_USE), True),
        c15_undef_phi_value=(merge("%u:_(i2) = G_CONSTANT i2 0\n"), undef_phi, False),
        c15_undef_return=(undefined, undef_return, True),
        c15_undef_return_back=(undef_return, undefined, True),
        c15_undef_return_value=(zero, undef_return, False),
        c15_undef_returns=(undef_returns, block(EACH_USE, ("%u", W), ("%u", W)), True),
        c15_undef_returns_back=(block(EACH_USE, ("%u", W), ("%u", W)), undef_returns, True),
        c15_undef_returns_apart=(undef_returns, pair_apart, False),
        # A flag on an undef operand: the result can be poison, so the flag can go but not come.
        c14_flag_dropped=(undef_nuw, undef_add, True),
        c14_flag_added=(undef_add, undef_nuw, False),
        c13_sign_extension=(undef_inreg, zero, True),
        c13_sign_extension_back=(zero, undef_inreg, False),
        # An undef divisor can be zero, so the division can be undefined behavior.
        c14_divisor=(by_one, by_undef, False),
        c14_divisor_back=(by_undef, by_one, True),
        c15_split=(pair_same, pair_apart, False),
        c15_merge=(pair_apart, pair_same, True),
        c15_use_twice=(zero, each, False),
        c15_use_twice_back=(each, zero, True),
        c15_use_to_def=(each, single, True),
        c15_def_to_use=(single, each, False),
        c15_use_frozen=(block(EACH_USE + FREEZE_UNDEFINED + "%r:_(i2) = G_XOR %f, %f", r), zero, True),
        c15_use_frozen_back=(zero, block(EACH_USE + FREEZE_UNDEFINED + "%r:_(i2) = G_XOR %f, %f", r), True),
        c15_use_one_instruction=(zero, block(EACH_USE + "%r:_(i2) = G_XOR %u, %u", r), True),
        c15_use_outputs=(pair_each, pair_single, True),
        c15_use_outputs_back=(pair_single, pair_each, False),
        c15_use_place=(placed_each, placed_single, True),
        c15_use_place_back=(placed_single, placed_each, False),
        c15_use_phi=(merge(EACH_USE), merge(ONE_VALUE), True),
        c15_use_phi_back=(merge(ONE_VALUE), merge(EACH_USE), False),
        c06_use_hoisted=(loop(EACH_USE, FREEZE_UNDEFINED), loop(EACH_USE + FREEZE_UNDEFINED), True),
        c06_use_sunk=(loop(EACH_USE + FREEZE_UNDEFINED), loop(EACH_USE, FREEZE_UNDEFINED), False),
        c06_use_carried=(loop(EACH_USE, CARRIED), loop(ONE_VALUE, CARRIED), True),
        c06_use_carried_back=(loop(ONE_VALUE, CARRIED), loop(EACH_USE, CARRIED), False),
        d03_shared=(single_add, compared, True),
        d03_shared_back=(compared, single_add, True),
        d03_other_carry=(single_add, other_carry, False),
        d03_other_carry_back=(other_carry, single_add, True),
        d03_extended=(*extended, True),
        d03_extended_back=(*extended[::-1], False),
        d03_undef_sum=(add_undef[0], add_zero[0], True),
        d03_undef_sum_back=(add_zero[0], add_undef[0], False),
        # With a value for each use, the sum and the carry can come from different values.
        d03_undef_outputs=(add_undef[1], add_zero[1], True),
        d03_implicit_sum=(add_use[0], zero, True),
        d03_implicit_outputs=(add_use[1], block(null + "%c:_(i1) = G_CONSTANT i1 0", ("%z", W), ("%c", 1)), True),
        d07_undef_divisor=(divide_one, divide_undef, False),
        d07_undef_divisor_back=(divide_undef, divide_one, True),
        c16_joint=(block(f"%a:_(i{W}) = G_FREEZE %x\n" + one + f"%b:_(i{W}) = G_XOR %a, %k", ("%a", W), ("%b", W)),
                   pair_same, False),
    )


def production(cases):
    """Preserve the all-state model tests. In full functions an oversized shift supplies the poison operand."""
    out = cases.copy()

    def shifted(lines):
        result = []
        for line in lines:
            m = re.fullmatch(r"(%\w+):_\(i(\d+)\) = COPY \$vgpr0", line)
            if m:
                w = m[2]
                result += [f"%raw:_(i{w}) = COPY $vgpr0", f"%width:_(i{w}) = G_CONSTANT i{w} {w}",
                           f"{m[1]}:_(i{w}) = G_SHL %raw, %width(i{w})"]
            else:
                result.append(line)
        return fx.number(result)

    dependent = {"c02_no_poison", "c04_independent", "c04_two_choices", "c05_split", "c06_sunk", "c15_split",
                 "c15_undef_returns_apart", "c16_joint", "d03_other_carry", "c18_split", "c19_branch"}
    for name in dependent & cases.keys():
        old, new, verdict = cases[name]
        out[name] = shifted(old), shifted(new), verdict
    return out
