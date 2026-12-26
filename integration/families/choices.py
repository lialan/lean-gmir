"""Undefined values, G_FREEZE and G_ANYEXT: the opcodes with a nondeterministic result.

integration/region_choice.py places the sites and has the sources for these rules. This file says what one site is.
"""
from family import POISON, Choice, Family, Site


def wide_minimum(source, target):
    """The straight-line signed-order fragment with a non-enumerable source pick."""
    from region_program import SOURCE_BITS, is_site

    for program in (source, target):
        if len(program.blocks) != 1 or program.blocks[0][1][0] != "ret":
            return False
        for inst in program.blocks[0][0]:
            if is_site(inst):
                if inst[0] not in ("pick", "freeze"):
                    return False
            elif inst[2][0] == "op" and inst[2][1] not in ("G_SMIN", "G_TRUNC", "G_SEXT"):
                return False
    body = source.blocks[0][0]
    return (any(i[0] == "pick" and i[1] > SOURCE_BITS for i in body)
            and any(not is_site(i) and i[2][:2] == ("op", "G_SMIN") for i in body))


def minimum_separation(source, target, inputs, required):
    """Try the sign abstraction first. A miss needs the full signed comparison."""
    from region_cycle import Transfer

    class Exact(Transfer):
        def enumeration(self, inst, regs, guard, used):
            # The kernel proves separation for symbolic source picks.
            return used

    class Signs(Exact):
        def operation(self, w, name, args):
            if name != "G_SMIN":
                return super().operation(w, name, args)
            (left, a), (right, b) = args
            low = self.fresh(w - 1)[1]
            # Arbitrary even on the target side. A separation must hold for
            # every completion, including the actual low bits of both minima.
            self.universal.update(self.support(low))
            return self.both(left, right), (*low, self.either(a[-1], b[-1]))

    return Signs(inputs, required).solve(source, target) or Exact(inputs, required).solve(source, target)


def minimum_proof(coins):
    return f"""by
  apply ChoiceProgram.not_refinesOn_of_returns (coins := {coins}) legal
  unfold old new
  separateMinima"""


def freeze(w, dst, atom):
    return ("freeze", w, dst, atom[1]) if atom[2] == w else None


def any_extend(w, dst, atom):
    return ("anyext", atom[2], w, dst, atom[1]) if atom[2] < w else None


def run_freeze(x, read, number):
    value = read(x.w, x.src)
    return number % (1 << x.w) if value == POISON else value


def run_extend(x, read, number):
    """The source bits stay, and the number gives the others."""
    value = read(x.v, x.src)
    return POISON if value == POISON else value | number % (1 << x.w) & ~((1 << x.v) - 1)


def run_use(x, read, number):
    missing = read(1, x.flag)
    return missing if missing == POISON else number % (1 << x.w) if missing else read(x.w, x.src)


FAMILY = Family(
    name="choices",
    operations=(),
    choices=(
        Choice("G_IMPLICIT_DEF", 0, lambda w, dst, atom: ("pick", w, dst)),
        Choice("G_FREEZE", 1, freeze),
        Choice("G_ANYEXT", 1, any_extend),
        # It defines a register without a value, so it has no Lean instruction. Each use of the register has a site.
        Choice("IMPLICIT_DEF", 0, None),
    ),
    sites=(
        # An undefined value, an undef operand, or one use of an IMPLICIT_DEF register.
        Site("pick", ("w", "dst"), lambda x: [], lambda x: f"fun _ n => .val (BitVec.ofNat {x.w} n)", 1,
             lambda x, read, number: number % (1 << x.w), lambda x, read: range(1 << x.w)),
        Site("freeze", ("w", "dst", "src"), lambda x: [(x.w, x.src)],
             lambda x: f"fun s n => GMIR.freeze (s {x.w} {x.src}) (BitVec.ofNat {x.w} n)", 2,
             run_freeze, lambda x, read: range(1 << x.w if read(x.w, x.src) == POISON else 1)),
        # From width v to width w.
        Site("anyext", ("v", "w", "dst", "src"), lambda x: [(x.v, x.src)],
             lambda x: f"fun s n => GMIR.anyext (s {x.v} {x.src}) (BitVec.ofNat {x.w} n)", 2,
             run_extend, lambda x, read: range(1) if read(x.v, x.src) == POISON else range(0, 1 << x.w, 1 << x.v)),
        # One use of a register that has no value if the flag is 1.
        Site("use", ("w", "dst", "src", "flag"), lambda x: [(x.w, x.src), (1, x.flag)],
             lambda x: f"fun s n => useValue (s 1 {x.flag}) (s {x.w} {x.src}) (BitVec.ofNat {x.w} n)", 3,
             run_use, lambda x, read: range(1 << x.w if read(1, x.flag) == 1 else 1)),
    ),
    tests=("test_region_choice", "test_choice_production", "test_shared_choices", "tests/RegionChoice.lean"),
    document="docs/families/choices.md",
    lemmas=("GMIR/Choice.lean", "GMIR/ChoiceMinimum.lean", "GMIR/ChoiceMove.lean", "GMIR/ChoiceRegion.lean",
            "GMIR/ChoiceUnread.lean"),
)
