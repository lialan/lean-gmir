"""MIR pairs with facts and nondeterministic values (acceptance case 27A16).

The format is that of choice_cases.py: (source, target, expected). The width is 2, so `test_region_choice.Reference` can
examine each entry state and each choice.

`%f` and `%g` are two freezes of the same value `%x`. If `%x` is defined, they are equal. If it is poison, each one takes its
own value. In block 2 the branch says `%f = 1`. This is a fact about `%f` in each execution, and it is no fact about `%g`.
"""
PROVED, REFUTED = "PROVED", "REFUTED"

ARM = """bb.0:
successors: %bb.1, %bb.2
%x:_(i2) = COPY $vgpr0
%one:_(i2) = G_CONSTANT i2 1
%zero:_(i2) = G_CONSTANT i2 0
%f:_(i2) = G_FREEZE %x
{second}%c:_(i1) = G_ICMP intpred(eq), %f(i2), %one
G_BRCOND %c(i1), %bb.2
G_BR %bb.1
bb.1:
successors: %bb.3
%a:_(i2) = COPY %zero(i2)
G_BR %bb.3
bb.2:
successors: %bb.3
{arm}G_BR %bb.3
bb.3:
%r:_(i2) = G_PHI %a(i2), %bb.1, %b(i2), %bb.2
S_ENDPGM 0, implicit %r(i2), implicit %f(i2)"""
SECOND = "%g:_(i2) = G_FREEZE %x\n"

# Both arms give a value below 2. The site between the PHI and the mask does not write the PHI.
JOIN = """bb.0:
successors: %bb.1, %bb.2
%x:_(i2) = COPY $vgpr0
%y:_(i2) = COPY $vgpr1
%one:_(i2) = G_CONSTANT i2 1
%f:_(i2) = G_FREEZE %x
%c:_(i1) = G_ICMP intpred(eq), %f(i2), %one
G_BRCOND %c(i1), %bb.2
G_BR %bb.1
bb.1:
successors: %bb.3
%a:_(i2) = G_AND %y, %one
G_BR %bb.3
bb.2:
successors: %bb.3
%b:_(i2) = G_AND %f, %one
G_BR %bb.3
bb.3:
%p:_(i2) = G_PHI %a(i2), %bb.1, %b(i2), %bb.2
%g:_(i2) = G_FREEZE %y
{use}S_ENDPGM 0, implicit %r(i2), implicit %g(i2)"""

PAIR = """bb.0:
%x:_(i2) = COPY $vgpr0
%f:_(i2) = G_FREEZE %x
%g:_(i2) = G_FREEZE %x
S_ENDPGM 0, implicit %f(i2), implicit %{other}(i2)"""


def build():
    out = {}
    mask, keep = "%b:_(i2) = G_AND %{}, %one\n", "%b:_(i2) = COPY %{}(i2)\n"
    for name, value, expected in (("freeze_repeated", "f", PROVED), ("freeze_independent", "g", REFUTED)):
        out[name] = (ARM.format(second=SECOND, arm=mask.format(value)), ARM.format(second=SECOND, arm=keep.format(value)), expected)
    # One definition is replaced by the other one.
    out["freeze_exchanged"] = (ARM.format(second=SECOND, arm=mask.format("f")), ARM.format(second=SECOND, arm=mask.format("g")),
                               REFUTED)
    use = "%r:_(i2) = {}\n"
    for name, value, expected in (("freeze_after_join", "p", PROVED), ("freeze_of_join_operand", "g", REFUTED)):
        out[name] = (JOIN.format(use=use.format(f"G_AND %{value}, %one")), JOIN.format(use=use.format(f"COPY %{value}(i2)")), expected)
    # Two observations of one freeze are equal. Two freezes can give two values.
    out["freeze_pair"] = PAIR.format(other="f"), PAIR.format(other="g"), REFUTED
    out["freeze_pair_back"] = PAIR.format(other="g"), PAIR.format(other="f"), PROVED
    # The negative pairs exercise two independent choices on a poison operand.
    poison = "%base:_(i2) = COPY $vgpr0\n%width:_(i2) = G_CONSTANT i2 2\n%x:_(i2) = G_SHL %base, %width(i2)"
    for name in ("freeze_independent", "freeze_exchanged", "freeze_pair"):
        a, b, expected = out[name]
        out[name] = a.replace("%x:_(i2) = COPY $vgpr0", poison), b.replace("%x:_(i2) = COPY $vgpr0", poison), expected
    return {name: (a.splitlines(), b.splitlines(), expected) for name, (a, b, expected) in out.items()}
