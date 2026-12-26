"""Division and remainder. A zero or poison divisor and a signed overflow are immediate undefined behavior.

`Expr.traps` of GMIR/Program.lean is this rule, and integration/traps.py writes the conditions of a local statement.
"""
from family import Family, Operation, POISON, Step, Strategy, atoms, node, same, signed, truncated


def traps(w, values, signs):
    """A poison divisor can be zero, and a poison dividend can be the signed minimum."""
    a, b = values
    return b in (POISON, 0) or signs and b == (1 << w) - 1 and a in (POISON, 1 << (w - 1))


def divide(signs):
    """(quotient, remainder) of the operand values, or None for a trap. `traps` decides a trap before a value is used."""
    def run(shape):
        w, exact = shape.outs[0], "exact" in shape.flags

        def both(a, b):
            x, y = (signed(a, w), signed(b, w)) if signs else (a, b)
            if not y or signs and x == -(1 << (w - 1)) and y == -1:
                return None
            q = truncated(x, y)
            return None if exact and x - q * y else (q, x - q * y)
        return both
    return run


def one(signs, slot):
    def run(shape):
        both = divide(signs)(shape)

        def value(a, b):
            result = both(a, b)
            return None if result is None else result[slot]
        return value
    return run


def no_remainder(x):
    return node("G_ICMP:eq", 1, node(x.op[:3] + "REM", x.w, x.a, x.b), x.zero)


def operations():
    for signs in (True, False):
        name, flag = "G_S" if signs else "G_U", str(signs).lower()

        def trap(w, values, extra, signs=signs):
            return traps(w, values, signs)
        yield Operation(name + "DIV", 2, same, f".division {flag} false false {{0}} {{1}}", one(signs, 0), True, traps=trap,
                        flags=dict(exact=no_remainder))
        yield Operation(name + "REM", 2, same, f".division {flag} false true {{0}} {{1}}", one(signs, 1), True, traps=trap)
        # The two results of the combined operation have the condition of the separate ones: `rem_traps` in GMIR/Traps.lean.
        yield Operation(name + "DIVREM", 2, lambda outs, ins, extra: outs[1] == outs[0] and ins == [outs[0]] * 2,
                        tuple(f".division {flag} true {rem} {{0}} {{1}}" for rem in ("false", "true")), divide(signs), True,
                        traps=trap, outs=lambda first, w: [first, first])


OPERATIONS = tuple(operations())
NAMES = {op.name for op in OPERATIONS}


def candidate(dag, layout):
    """The folds of GMIR/DivisionFolds.lean. Each input adds a poison case."""
    return (not (layout and "scalable" in layout) and dag["guard"] == ["true"] and 1 <= len(dag["inputs"]) <= 4
            and any(op in NAMES for op, _, _ in dag["nodes"]))


def theorem(dag):
    cases = " <;> ".join(f"cases e.read {w} {i}" for i, w in enumerate(dag["inputs"]))
    powers = set()
    for op, _, args in dag["nodes"]:
        if op == "G_SHL" and args[0][0] == "lit":
            _, w, bits = args[0]
            p = int(bits, 16)
            if p.bit_count() == 1:
                powers.add(f"{p.bit_length()-1} {p}#{w} (by rfl)")
    normalize = ""
    if powers:
        bounds = ", ".join(f"power_shift {p}" for p in sorted(powers))
        folds = ", ".join(f"power_div {p}" for p in sorted(powers))
        normalize = f"""
  all_goals try
    simp only [← ne_eq, {bounds}] at *
    try simp (disch := assumption) only [{folds}]
    simp +ground only [BitVec.toNat_add, BitVec.toNat_ofNat] at *
    all_goals first | omega | (congr 1 <;> omega) | (congr 2 <;> omega)
    done"""
    return f"""
set_option linter.all false in
open GMIR.DivisionFolds in
theorem verified : rewrite.Valid := by
  intro e he hg o ho
  clear he hg
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [Expr.eval, Op.eval]
    {cases}
  all_goals divisionCases{normalize}
  all_goals divisionFold
"""


def narrow_div(dag, src, dst):
    if src[0] != "n" or dst[0] != "n":
        return None
    nodes = dag["nodes"]
    op, _, args = nodes[src[1]]
    ext, _, refs = nodes[dst[1]]
    halves = ext == "G_MERGE_VALUES" and refs[1:] == [["lit",32,"00000000"]]
    if (not halves and ext not in ("G_SEXT", "G_ZEXT")) or refs[0][0] != "n":
        return None
    narrow, _, parts = nodes[refs[0][1]]
    signed = ext == "G_SEXT"
    prefix = "G_S" if signed else "G_U"
    pair = prefix + "DIVREM"
    rem = op == prefix + "REM" or src[2] == 1
    single = prefix + ("REM" if rem else "DIV")
    if op not in (single, pair) or narrow not in (single, pair):
        return None
    if narrow == pair and refs[0][2] != int(rem):
        return None
    for atom, h in atoms(dag["guard"]):
        if atom[0] != ("sdivfits" if signed else "udivfits"):
            continue
        _, w, i, j, k = atom
        if args != [["in",i,w],["in",j,w]]:
            continue
        split = ["G_UNMERGE_VALUES",[32,32]] if halves else ["G_TRUNC",[k]]
        if not all(p[0] == "n" and p[2] == 0 and nodes[p[1]] == [*split,[a]]
                   for p,a in zip(parts,args,strict=True)):
            continue
        flags = " ".join(str(b).lower() for b in (op == pair, narrow == pair, rem))
        if halves:
            if (w,k) == (64,32):
                return f"unsignedHalves e {i} {j} {flags} {h}"
        else:
            return f"narrowDiv e {w} {k} {i} {j} {str(signed).lower()} {flags} (by decide) {h}"


FAMILY = Family(
    name="division",
    operations=OPERATIONS,
    strategies=(Strategy("division", 10, candidate, theorem),),
    steps=(Step("narrowDiv", narrow_div),),
    tests=("test_divisions", "test_multi_result", "tests/RegionDivisions.lean"),
    document="docs/families/division.md",
    lemmas=("GMIR/DivisionFolds.lean", "GMIR/Division.lean", "GMIR/Traps.lean"),
)
