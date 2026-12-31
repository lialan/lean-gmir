"""MIR pairs for control flow, observations and poison (B01, acceptance cases B21 to B28).

The format and the four expectations are those of flag_cases.py. `BIG` is a shift by the width of the
value, so it is poison for each input.
"""
import region_fixtures as fx
from flag_cases import OPEN, PROVED, REFUTED, TAIL, VALID, add

BIG = "%k = G_SHL %x, #32\n"
SAME = "%r = G_XOR %x, #0" + TAIL
HEAD = """bb.0:
%x:_(i32) = COPY $vgpr0
%y:_(i32) = COPY $vgpr1
%zero:_(i32) = G_CONSTANT i32 0
%one:_(i32) = G_CONSTANT i32 1
%wide:_(i32) = G_CONSTANT i32 32
%true:_(i1) = G_CONSTANT i1 true
"""
END = "$vgpr0 = COPY %r(i32)\nS_ENDPGM 0, implicit $vgpr0"
LESS = "%c:_(i1) = G_ICMP intpred({}), %x(i32), %y\n"


def graph(text):
    return fx.number([s.strip() for s in text.strip("\n").splitlines() if s.strip()])


def both(out, name, source, target, there, back):
    out[name] = source, target, there
    out[name + "_back"] = target, source, back


def straight(out, name, source, target, there, back, outputs="%s"):
    both(out, name, fx.block(source, outputs), fx.block(target, outputs), there, back)


def branch(cond="%c", taken=2, other=1):
    return f"G_BRCOND {cond}(i1), %bb.{taken}\nG_BR %bb.{other}\n"


def diamond(one="", two="", phi="%r:_(i32) = G_PHI %a(i32), %bb.1, %b(i32), %bb.2\n", cond=LESS.format("ult"),
            jump=None, end=END):
    """A condition that is true goes to block 2. Block 1 gives %a and block 2 gives %b."""
    return graph(f"{HEAD}{cond}{jump or branch()}bb.1:\n{one}G_BR %bb.3\nbb.2:\n{two}G_BR %bb.3\nbb.3:\n{phi}{end}")


def loop(phis, body, *, head="", exit="%r:_(i32) = COPY %s(i32)\n", cond="%i(i32), %zero", jump=None, pred="eq"):
    """Block 1 is the header, block 2 is the body and block 3 is the exit."""
    return graph(f"{HEAD}{head}G_BR %bb.1\nbb.1:\n{phis}%c:_(i1) = G_ICMP intpred({pred}), {cond}\n"
                 f"{jump or branch('%c', 3, 2)}bb.2:\n{body}G_BR %bb.1\nbb.3:\n{exit}{END}")


def selects(out):
    """B21 and B22."""
    pick = "%t:_(i1) = G_CONSTANT i1 {}\n" + BIG + "%r = G_SELECT %t(i1), {}, {}" + TAIL
    for value, arms, name in (("true", ("%x", "%k"), "second"), ("false", ("%k", "%x"), "first")):
        # The selected operand has a value. The other operand is poison and has no effect.
        straight(out, f"select_{name}_arm_poison", pick.format(value, *arms), SAME, PROVED, PROVED)
        # The selected operand is poison.
        straight(out, f"select_{name}_arm_value", pick.format(value, *reversed(arms)), SAME, PROVED, REFUTED)
    # A select guards a shift: the shift is poison exactly when the select skips it.
    guard = "%c:_(i1) = G_ICMP intpred(ult), %y(i32), #32\n%z = G_XOR %y, %y\n{}%v = G_SHL %x, {}\n%r = G_SELECT %c(i1), %v, %z" + TAIL
    straight(out, "select_guards_shift", guard.format("", "%y"), guard.format("%m = G_AND %y, #31\n", "%m"), PROVED, PROVED)
    swapped = guard.replace("%v, %z", "%z, %v")
    straight(out, "select_guards_wrong_arm", guard.format("", "%y"), swapped.format("", "%y"), REFUTED, REFUTED)
    # A poison condition gives a poison result, also if the two arms are equal.
    late = BIG + "%c:_(i1) = G_ICMP intpred(ult), %k(i32), %y\n%r = G_SELECT %c(i1), %x, %x" + TAIL
    straight(out, "select_poison_condition", late, SAME, PROVED, REFUTED)
    # A flag makes only one arm poison.
    arm = LESS.format("ult") + "%v = {}G_ADD %x, #1\n%r = G_SELECT %c(i1), %v, %x" + TAIL
    # `x < y` holds in this arm, so `x + 1` never wraps as an unsigned number.
    straight(out, "select_arm_nuw", arm.format("nuw "), arm.format(""), PROVED, VALID)
    straight(out, "select_arm_nsw", arm.format("nsw "), arm.format(""), PROVED, REFUTED)
    straight(out, "select_inverted", LESS.format("ult") + "%r = G_SELECT %c(i1), %x, %y" + TAIL,
             LESS.format("uge") + "%r = G_SELECT %c(i1), %y, %x" + TAIL, PROVED, PROVED)
    # In the `defined` cases, the reverse is valid only because %y also gives %c. The search does not find this fact.
    # B22: `d` can be poison. The strict operation reads it always, and the select reads it only if `c` asks for it.
    for op, arms, name in (("G_AND", "%d, %f", "and"), ("G_OR", "%f, %d", "or")):
        value = "false" if op == "G_AND" else "true"
        for first, back in (("%v = nuw G_ADD %y, #1\n", REFUTED), ("%v = G_XOR %y, #0\n", VALID)):
            text = (LESS.format("ult") + first + "%d:_(i1) = G_ICMP intpred(ne), %v(i32), #7\n"
                    f"%f:_(i1) = G_CONSTANT i1 {value}\n%o:_(i1) = {{}}\n%r = G_ZEXT %o(i1)" + TAIL)
            key = "poison" if back == REFUTED else "defined"
            straight(out, f"strict_{name}_{key}", text.format(f"{op} %c, %d"), text.format(f"G_SELECT %c(i1), {arms}"),
                     PROVED, back)


def merges(out):
    """B23: the PHI reads the operand of the edge that the execution takes."""
    poison, mask = "%a:_(i32) = G_SHL %x, %wide(i32)\n", "%b:_(i32) = G_XOR %y, %zero\n"
    # The poison comes from block 1. A change in block 2 is visible.
    both(out, "phi_other_arm_poison", diamond(poison, mask), diamond(poison, "%b:_(i32) = COPY %y(i32)\n"), PROVED, PROVED)
    both(out, "phi_other_arm_wrong", diamond(poison, mask), diamond(poison, "%b:_(i32) = G_XOR %y, %one\n"),
         REFUTED, REFUTED)
    # Poison in the arm itself refines to each value, and a value does not refine to poison.
    both(out, "phi_arm_poison", diamond(poison, mask), diamond("%a:_(i32) = G_ADD %x, %one\n", mask), PROVED, REFUTED)
    add_ = "%a:_(i32) = {}G_ADD %x, %one\n"
    both(out, "phi_arm_nsw", diamond(add_.format("nsw "), mask), diamond(add_.format(""), mask), PROVED, REFUTED)
    # The poison value is dead on the path that does not read it, also if the entry block computes it.
    early = LESS.format("ult") + "%b:_(i32) = {}G_ADD %y, %one\n"
    phi = "%r:_(i32) = G_PHI %x(i32), %bb.1, %b(i32), %bb.2\n"
    both(out, "phi_early_nsw", diamond(cond=early.format("nsw "), phi=phi), diamond(cond=early.format(""), phi=phi),
         PROVED, REFUTED)
    both(out, "phi_operands", diamond(phi="%r:_(i32) = G_PHI %x(i32), %bb.1, %y(i32), %bb.2\n"),
         diamond(phi="%r:_(i32) = G_PHI %y(i32), %bb.1, %x(i32), %bb.2\n"), REFUTED, REFUTED)
    # Correlation: each output is one of the two values, and the pair is not a pair of the source.
    pair = ("%r:_(i32) = G_PHI %x(i32), %bb.1, %y(i32), %bb.2\n%s:_(i32) = G_PHI {}(i32), %bb.1, {}(i32), %bb.2\n")
    last = "$vgpr0 = COPY %r(i32)\n$vgpr1 = COPY %s(i32)\nS_ENDPGM 0, implicit $vgpr0, implicit $vgpr1"
    both(out, "phi_correlated", diamond(phi=pair.format("%x", "%y"), end=last), diamond(phi=pair.format("%y", "%x"), end=last),
         REFUTED, REFUTED)
    order = pair.format("%y", "%x").splitlines()
    both(out, "phi_order", diamond(phi=pair.format("%y", "%x"), end=last),
         diamond(phi="\n".join(reversed(order)) + "\n", end=last), PROVED, PROVED)
    # The poison is in a block that no execution enters.
    always = "%c:_(i1) = G_CONSTANT i1 true\n"
    both(out, "phi_never_taken", diamond(poison, mask, cond=always),
         diamond("%a:_(i32) = G_ADD %x, %one\n", mask, cond=always), PROVED, VALID)


def branches(out):
    """B24 and B25, and the effect of a poison condition."""
    one, two = "%a:_(i32) = G_ADD %x, %one\n", "%b:_(i32) = G_SUB %y, %one\n"
    exchange = branch(taken=1, other=2)
    source = diamond(one, two)
    for old, new in (("ult", "uge"), ("slt", "sge"), ("eq", "ne"), ("ugt", "ule"), ("sgt", "sle")):
        both(out, f"invert_{old}", diamond(one, two, cond=LESS.format(old)),
             diamond(one, two, cond=LESS.format(new), jump=exchange), PROVED, PROVED)
    flip = "%n:_(i1) = G_XOR %c, %true\n"
    both(out, "invert_xor", source, diamond(one, two, cond=LESS.format("ult") + flip,
                                            jump=branch("%n", 1, 2)), PROVED, PROVED)
    # The output of `applyOptBrCondByInvertingCond` in CombinerHelper.cpp: a new constant and G_XOR, and the block that
    # follows is now the target of G_BR.
    both(out, "invert_combine", diamond(one, two, jump=branch(taken=1, other=2)),
         diamond(one, two, cond=LESS.format("ult") + "%t:_(i1) = G_CONSTANT i1 true\n%n:_(i1) = G_XOR %c, %t\n",
                 jump=branch("%n", 2, 1)), PROVED, PROVED)
    # Each side has one more load of a constant, and a context instruction reads it.
    again = "%t:_(i32) = G_CONSTANT i32 1\n%a:_(i32) = G_ADD %x, {}\n%n:_(i32) = G_XOR %a, %t\n"
    merge = "%r:_(i32) = G_PHI %n(i32), %bb.1, %b(i32), %bb.2\n"
    both(out, "constant_loaded_twice", diamond(again.format("%one"), two, merge), diamond(again.format("%t"), two, merge),
         PROVED, PROVED)
    plain = "%a:_(i32) = G_ADD %x, %one\n%n:_(i32) = G_XOR %a, %one\n"
    both(out, "constant_one_more_load", diamond(plain, two, merge), diamond(again.format("%one"), two, merge), PROVED, PROVED)
    both(out, "constant_one_more_load_wrong", diamond(plain, two, merge),
         diamond(again.format("%one").replace("i32 1", "i32 2"), two, merge), REFUTED, REFUTED)
    # A second change in one arm and in the merge.
    both(out, "invert_and_change", source, diamond("%a:_(i32) = G_SUB %x, %m\n", two,
                                                   cond="%m:_(i32) = G_CONSTANT i32 -1\n" + LESS.format("uge"),
                                                   jump=exchange), PROVED, PROVED)
    # Two diamonds. The blocks do not say which edges belong together, because all arms have equal instructions.
    def twice(first, second, jumps):
        arms = "".join(f"bb.{k}:\n%{n}:_(i32) = G_XOR %{r}, %{m}\nG_BR %bb.{t}\n" for k, n, r, m, t in
                       ((1, "a", "x", "one", 3), (2, "b", "x", "wide", 3), (4, "d", "p", "one", 6), (5, "e", "p", "wide", 6)))
        one_, two_ = arms.split("bb.4:")
        return graph(f"{HEAD}{LESS.format(first)}{branch('%c', *jumps[0])}{one_}bb.3:\n"
                     f"%p:_(i32) = G_PHI %a(i32), %bb.1, %b(i32), %bb.2\n%u:_(i1) = G_ICMP intpred({second}), %p(i32), %y\n"
                     f"{branch('%u', *jumps[1])}bb.4:{two_}bb.6:\n%r:_(i32) = G_PHI %d(i32), %bb.4, %e(i32), %bb.5\n{END}")
    here, there = ((1, 2), (4, 5)), ((2, 1), (5, 4))
    both(out, "invert_two_branches", twice("ult", "slt", here), twice("uge", "sge", there), PROVED, PROVED)
    both(out, "invert_one_of_two_branches", twice("ult", "slt", here), twice("uge", "slt", (there[0], here[1])), PROVED, PROVED)
    both(out, "invert_two_branches_wrong", twice("ult", "slt", here), twice("uge", "sge", (there[0], here[1])), REFUTED, REFUTED)
    # The condition comes from a changed division, so one region can trap and gives the complement.
    quotient = "%v:_(i32) = G_UREM %x, %y\n%c:_(i1) = G_ICMP intpred(eq), %v(i32), %zero\n"
    parts = ("%q:_(i32) = G_UDIV %x, %y\n%m:_(i32) = G_MUL %q, %y\n%v:_(i32) = G_SUB %x, %m\n"
             "%c:_(i1) = G_ICMP intpred(ne), %v(i32), %zero\n")
    both(out, "invert_remainder", diamond(one, two, cond=quotient), diamond(one, two, cond=parts, jump=exchange), PROVED, PROVED)
    both(out, "invert_remainder_wrong", diamond(one, two, cond=quotient), diamond(one, two, cond=parts), REFUTED, REFUTED)
    # B25: only one of the two changes, or a predicate that is not the inverse.
    both(out, "invert_condition_only", source, diamond(one, two, cond=LESS.format("uge")), REFUTED, REFUTED)
    both(out, "invert_xor_only", source, diamond(one, two, cond=LESS.format("ult") + flip, jump=branch("%n")),
         REFUTED, REFUTED)
    both(out, "invert_successors_only", source, diamond(one, two, jump=exchange), REFUTED, REFUTED)
    both(out, "invert_at_equality", source, diamond(one, two, cond=LESS.format("ugt"), jump=exchange), REFUTED, REFUTED)
    both(out, "invert_signedness", source, diamond(one, two, cond=LESS.format("sge"), jump=exchange), REFUTED, REFUTED)
    # A branch on poison is undefined behavior. A flag on the condition can introduce it.
    late = "%v:_(i32) = {}G_ADD %x, %wide\n%c:_(i1) = G_ICMP intpred(ult), %v(i32), %y\n"
    both(out, "branch_condition_nsw", diamond(one, two, cond=late.format("nsw ")), diamond(one, two, cond=late.format("")),
         PROVED, REFUTED)
    # Undefined behavior also if the two edges carry equal values, so the branch has an effect.
    equal = "%r:_(i32) = G_PHI %x(i32), %bb.1, %x(i32), %bb.2\n"
    both(out, "branch_equal_arms_nsw", diamond(cond=late.format("nsw "), phi=equal),
         diamond(cond=late.format(""), phi=equal), PROVED, REFUTED)
    # An inverted poison condition is still poison.
    both(out, "invert_nsw", diamond(one, two, cond=late.format("nsw ")),
         diamond(one, two, cond=late.format("nsw ").replace("ult", "uge"), jump=exchange), PROVED, PROVED)
    both(out, "invert_add_nsw", diamond(one, two, cond=late.format("")),
         diamond(one, two, cond=late.format("nsw ").replace("ult", "uge"), jump=exchange), REFUTED, PROVED)


def conditions(out):
    """Conditions of a later branch that the entry block computes. An inverted one stays the complement on each path."""
    def twice(entry, jumps, first="%c", second="%d", arms=("one", "wide"), divide=(None, None)):
        """Two diamonds in sequence. `arms` are the second operands of blocks 4 and 5, `divide` has a division there."""
        trap = [f"%{n}:_(i32) = G_UDIV %x, %y\n" if v else "" for n, v in zip("vw", divide)]
        return graph(f"{HEAD}{entry}{branch(first, *jumps[0])}bb.1:\n%a:_(i32) = G_ADD %x, %one\nG_BR %bb.3\n"
                     f"bb.2:\n%b:_(i32) = G_SUB %x, %one\nG_BR %bb.3\nbb.3:\n%p:_(i32) = G_PHI %a(i32), %bb.1, %b(i32), %bb.2\n"
                     f"{branch(second, *jumps[1])}bb.4:\n{trap[0]}%e:_(i32) = G_XOR %p, %{arms[0]}\nG_BR %bb.6\n"
                     f"bb.5:\n{trap[1]}%f:_(i32) = G_XOR %p, %{arms[1]}\nG_BR %bb.6\n"
                     f"bb.6:\n%r:_(i32) = G_PHI %e(i32), %bb.4, %f(i32), %bb.5\n{END}")
    here, there = ((2, 1), (5, 4)), ((1, 2), (4, 5))
    two = LESS + "%d:_(i1) = G_ICMP intpred({}), %x(i32), %y\n"
    source, inverted = twice(two.format("ult", "slt"), here), two.format("uge", "sge")
    both(out, "early_inverted", source, twice(inverted, there), PROVED, PROVED)
    both(out, "early_second_inverted", source, twice(two.format("ult", "sge"), (here[0], there[1])), PROVED, PROVED)
    both(out, "early_xor", source, twice(two.format("ult", "slt") + "%n:_(i1) = G_XOR %d, %true\n", (here[0], there[1]),
                                         second="%n"), PROVED, PROVED)
    # One condition for both branches.
    shared = twice(LESS.format("ult"), here, second="%c")
    both(out, "early_shared", shared, twice(LESS.format("uge"), there, second="%c"), PROVED, PROVED)
    both(out, "early_shared_once", shared, twice(two.format("ult", "uge"), (here[0], there[1])), PROVED, PROVED)
    # The complement stays in the invariant of a loop, which does not read it.
    def around(entry, jump):
        return graph(f"{HEAD}{entry}G_BR %bb.1\nbb.1:\n%i:_(i32) = G_PHI %x(i32), %bb.0, %j(i32), %bb.1\n"
                     f"%j:_(i32) = G_SUB %i, %one\n%u:_(i1) = G_ICMP intpred(eq), %j(i32), %zero\n{branch('%u', 2, 1)}"
                     f"bb.2:\n{branch('%c', *jump)}bb.3:\n%a:_(i32) = G_ADD %y, %one\nG_BR %bb.5\n"
                     f"bb.4:\n%b:_(i32) = G_SUB %y, %one\nG_BR %bb.5\n"
                     f"bb.5:\n%r:_(i32) = G_PHI %a(i32), %bb.3, %b(i32), %bb.4\n{END}")
    before = around(LESS.format("ult"), (4, 3))
    both(out, "early_around_loop", before, around(LESS.format("uge"), (3, 4)), PROVED, PROVED)
    # Only one of the two changes, other arms, or a trap on the other path.
    both(out, "early_around_loop_wrong", before, around(LESS.format("uge"), (4, 3)), REFUTED, REFUTED)
    both(out, "early_condition_only", source, twice(inverted, (there[0], here[1])), REFUTED, REFUTED)
    both(out, "early_successors_only", source, twice(two.format("uge", "slt"), there), REFUTED, REFUTED)
    both(out, "early_shared_wrong", shared, twice(LESS.format("uge"), (there[0], here[1]), second="%c"), REFUTED, REFUTED)
    both(out, "early_other_arms", source, twice(inverted, there, arms=("wide", "one")), REFUTED, REFUTED)
    division = twice(two.format("ult", "slt"), here, divide=(1, None))
    both(out, "early_trap", division, twice(inverted, there, divide=(1, None)), PROVED, PROVED)
    both(out, "early_trap_other_path", division, twice(inverted, there, divide=(None, 1)), REFUTED, REFUTED)


def dead(out):
    """B26 and B27."""
    straight(out, "dead_poison", BIG + SAME, SAME, PROVED, PROVED)
    straight(out, "dead_poison_chain", BIG + "%m = nsw G_ADD %k, %y\n" + SAME, SAME, PROVED, PROVED)
    straight(out, "dead_poison_select", BIG + "%c:_(i1) = G_ICMP intpred(ult), %k(i32), %y\n%m = G_SELECT %c(i1), %x, %k\n"
             + SAME, SAME, PROVED, PROVED)
    # The value is dead, and the division has an effect: a zero divisor is undefined behavior.
    straight(out, "dead_division", "%m = G_UDIV %x, %y\n" + SAME, SAME, PROVED, REFUTED)
    # The division reads poison: this is undefined behavior and not a poison value.
    straight(out, "dead_division_by_poison", BIG + "%m = G_UDIV %x, %k\n" + SAME, BIG + SAME, PROVED, REFUTED)
    # Dead in one arm only.
    keep, two = "%a:_(i32) = G_ADD %x, %one\n", "%b:_(i32) = COPY %y(i32)\n"
    both(out, "dead_poison_in_arm", diamond("%u:_(i32) = G_SHL %x, %wide(i32)\n" + keep, two), diamond(keep, two),
         PROVED, PROVED)
    phi = "%r:_(i32) = G_PHI %a(i32), %bb.1, %b(i32), %bb.2\n"
    unused = "%u:_(i32) = G_PHI %k(i32), %bb.1, %y(i32), %bb.2\n"
    big = LESS.format("ult") + "%k:_(i32) = G_SHL %x, %wide(i32)\n"
    out["dead_poison_phi"] = diamond(keep, two, cond=big, phi=unused + phi), diamond(keep, two, cond=big, phi=phi), VALID
    # B27: poison reaches an observed location.
    straight(out, "observe_poison", BIG + "%r = G_XOR %k, %k" + TAIL, "%r = G_XOR %x, %x" + TAIL, PROVED, REFUTED)
    straight(out, "observe_one_of_two", "%r = nsw G_ADD %x, %y\n%s = G_XOR %x, %y", "%r = G_ADD %x, %y\n%s = G_XOR %x, %y",
             PROVED, REFUTED, "%s %r")
    straight(out, "observe_copy_of_poison", BIG + "%s = COPY %k(i32)", "%s = COPY %x(i32)", PROVED, REFUTED)


def loops(out):
    """B27 and B28 in a loop, and the parallel assignment of the PHIs."""
    count = "%i:_(i32) = G_PHI %x(i32), %bb.0, %j(i32), %bb.2\n%s:_(i32) = G_PHI %zero(i32), %bb.0, %t(i32), %bb.2\n"
    body = "%j:_(i32) = {}G_SUB %i, %one\n%t:_(i32) = {}G_ADD %s, {}\n"
    plain = loop(count, body.format("", "", "%i"))
    # The counter goes down from an unsigned number to zero, so the subtraction never wraps.
    both(out, "loop_counter_nuw", loop(count, body.format("nuw ", "", "%i")), plain, PROVED, VALID)
    # The sum can wrap, and it is observed.
    both(out, "loop_sum_nuw", loop(count, body.format("", "nuw ", "%y")), loop(count, body.format("", "", "%y")),
         PROVED, REFUTED)
    both(out, "loop_body", plain, loop(count, "%m:_(i32) = G_CONSTANT i32 -1\n%j:_(i32) = G_ADD %i, %m\n"
                                              "%t:_(i32) = G_ADD %i, %s\n"), PROVED, PROVED)
    both(out, "loop_wrong_step", plain, loop(count, body.format("", "", "%one")), REFUTED, REFUTED)
    # The loop condition with its successors.
    both(out, "loop_inverted", plain, loop(count, body.format("", "", "%i"), pred="ne", jump=branch("%c", 2, 3)),
         PROVED, PROVED)
    both(out, "loop_inverted_wrong", plain, loop(count, body.format("", "", "%i"), pred="ne"), REFUTED, REFUTED)
    # The two PHIs exchange their values: each reads the value before the edge.
    swap = ("%i:_(i32) = G_PHI %x(i32), %bb.0, %j(i32), %bb.2\n%s:_(i32) = G_PHI %y(i32), %bb.0, %u(i32), %bb.2\n"
            "%u:_(i32) = G_PHI %one(i32), %bb.0, {}(i32), %bb.2\n")
    step = "%j:_(i32) = G_SUB %i, %one\n"
    both(out, "loop_parallel_phis", loop(swap.format("%s"), step), loop(swap.format("%u"), step), REFUTED, REFUTED)
    lines = swap.format("%s").splitlines()
    both(out, "loop_phi_order", loop(swap.format("%s"), step), loop("\n".join([lines[0], lines[2], lines[1]]) + "\n", step),
         PROVED, PROVED)
    # B28: the shared fixtures.
    small = "%4:_(i32) = G_AND %0, %9\n"
    out["shared_diamond"] = fx.DIAMOND.splitlines(), fx.DIAMOND.replace(small, "").replace("%4, %10", "%0, %10").splitlines(), PROVED
    out["shared_diamond_wrong"] = fx.DIAMOND.splitlines(), fx.DIAMOND.replace("i32 15", "i32 14").splitlines(), REFUTED


def build():
    out = {}
    for part in (selects, merges, branches, conditions, dead, loops):
        part(out)
    return out


__all__ = ["OPEN", "VALID", "add", "build"]
