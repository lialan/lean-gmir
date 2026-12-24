"""Reify the actual AND networks for exhaustive kernel reduction."""
from float_format import Format
from symbolic_bits import Circuit
from symbolic_encoding import lit, vector
import symbolic_float_arith as fp

TINY = Format("tiny", "", "tiny", 4, 1)
HEADER = """import GMIR.FPRefute
open GMIR
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option linter.unusedVariables false
def tiny : FPFormat := ⟨"tiny", 4, 1⟩
"""


def arithmetic(op):
    c = Circuit()
    xs = [c.word(TINY.width) for _ in range(1 if op == "root" else 3 if op == "fma" else 2)]
    invalid, result = fp.root(c, TINY, *xs) if op == "root" else fp.arithmetic(c, TINY, op, *xs)
    name = dict(fma="fused", root="root").get(op, "arith ." + op)
    args = " ".join(f"{vector(x)}.toNat" for x in xs)
    guard = " || ".join(f"tiny.isNaN {vector(x)}.toNat" for x in xs)
    return c, [f"let expected := if {guard} then none else tiny.{name} {args}",
               f"(if {lit(invalid)} then none else some {vector(result)}.toNat) == expected"]


def definitions(c, body):
    """Separate definitions keep the kernel's reduction stack shallow."""
    import re
    lines = ["def g1 (_ : Input) : Bool := true"]
    gates = {z: (a, b) for (a, b), z in c.gates.items()}
    n = 0

    def apply(term):
        return re.sub(r"g(\d+)", r"(g\1 u)", term)

    for z in range(2, c.size+1):
        if z in gates:
            a, b = gates[z]
            expr = apply(f"{lit(a)} && {lit(b)}")
        else:
            expr = f"u.getLsbD {n}"
            n += 1
        lines.append(f"def g{z} (u : Input) : Bool := {expr}")
    lines.append("def check (u : Input) : Bool :=\n  " + "\n  ".join(map(apply, body)))
    return f"abbrev Input := BitVec {n}\n" + "\n".join(lines) + "\n"


def source(c, body):
    return (HEADER + definitions(c, body) +
            "theorem network : ∀ u, check u = true := by decide +kernel\n#print axioms network\n")


def fused_modules():
    """A complete partition on the addend, checked again at the join."""
    yield "Fused", HEADER + definitions(*arithmetic("fma"))
    width = TINY.width
    parts = range(1 << width)
    for k in parts:
        yield f"Part{k}", (f"import Fused\ntheorem network{k} : ∀ u : BitVec {2*width}, "
                           f"check (({k} : BitVec {width}) ++ u) = true := by decide +kernel\n"
                           f"#print axioms network{k}\n")
    imports = "".join(f"import Part{k}\n" for k in parts)
    cover = " ∨ ".join(f"x = {k}" for k in parts)
    cases = " | ".join(f"h{k}" for k in parts)
    branches = "".join(f"  · rw [h{k}]\n    exact network{k} _\n" for k in parts)
    yield "AllFused", imports + f"""
set_option maxHeartbeats 0
theorem cover : ∀ x : BitVec {width}, {cover} := by decide +kernel
theorem splitInput (u : Input) : u = u.extractLsb' {2*width} {width} ++ u.extractLsb' 0 {2*width} := by
  bv_decide
theorem network : ∀ u, check u = true := by
  intro u
  rw [splitInput u]
  rcases cover (u.extractLsb' {2*width} {width}) with {cases}
{branches}#print axioms network
"""


def conversions():
    from symbolic_float_sites import flush, via_single
    from symbolic_bits import bits
    from float_format import DOUBLE, SINGLE
    c = Circuit()
    x = c.word(4)
    yield "Class", c, [f"{vector(fp.classify(c, TINY, x))}.toNat == tiny.classBit {vector(x)}.toNat"]
    c = Circuit()
    x, n = c.word(4), c.fresh()
    body = []
    for mode, name in (("preservesign", "preserveSign"), ("positivezero", "positiveZero"), ("ieee", "ieee")):
        result = flush(c, mode, TINY, x, n)
        body.append(f"({vector(result)}.toNat == Flush.output .{name} tiny {vector(x)}.toNat {lit(n)}.toNat)")
    yield "Flush", c, [" && ".join(body)]
    for signed in (True, False):
        c = Circuit()
        x = c.word(4)
        b = str(signed).lower()
        result = fp.from_integer(c, TINY, x, signed)
        yield "Int" + b, c, [f"{vector(result)}.toNat == intValue {b} 4 tiny {vector(x)}.toNat"]
        c = Circuit()
        x = c.word(4)
        raw, poison = fp.to_integer(c, TINY, x, 2, signed, False)
        sat, _ = fp.to_integer(c, TINY, x, 2, signed, True)
        decode = "r.toInt" if signed else "(r.toNat : Int)"
        yield "Back" + b, c, [
            f"let x := {vector(x)}.toNat",
            "let m := if tiny.isInf x then 2^2 else tiny.units x / tiny.one",
            "let i := FloatingFold.signed (tiny.sign x == 1) m",
            f"let r := sat 2 {b} i",
            f"({lit(poison)} == (tiny.isNaN x || {decode} != i)) &&",
            f"({lit(poison)} || {vector(raw)} == r) && ({vector(sat)} == if tiny.isNaN x then 0 else r)"]
    wider = Format("wider", "", "wider", 6, 2)
    for a, b in ((TINY, wider), (wider, TINY)):
        c = Circuit()
        x = c.word(a.width)
        r = fp.cast(c, a, b, x)
        yield "Cast" + a.name, c, [
            'let wider : FPFormat := ⟨"wider", 6, 2⟩',
            f"let x := {vector(x)}.toNat",
            f"let a := {a.name}", f"let b := {b.name}",
            "let expected := if a.isInf x then b.inf (a.sign x) else",
            "  b.round (a.sign x == 1) (a.units x * b.one) a.one",
            f"a.isNaN x || {vector(r)}.toNat == expected"]
    # The exponent just below the single normal range. Vary the sign,
    # high fraction, guard, sticky and intermediate flush independently.
    c = Circuit()
    x = c.word(1) + bits(28, 0) + c.word(1) + bits(21, 0) + c.word(1)
    x += bits(11, DOUBLE.bias-SINGLE.bias) + c.word(1)
    j = c.fresh()
    direct, stepped = via_single(c, x, "preservesign", "positivezero", j)
    yield "Via", c, [f"let x := {vector(x)}.toNat",
                     f"let j := {lit(j)}.toNat",
                     f"({vector(direct)}.toNat == viaSingle false .preserveSign .positiveZero x j) &&",
                     f"({vector(stepped)}.toNat == viaSingle true .preserveSign .positiveZero x j)"]


def sites():
    from symbolic_float_sites import extremes, nan_word
    from symbolic_ops import order_bit
    from symbolic_bits import bits
    c = Circuit()
    x, y = c.word(4), c.word(4)
    r = order_bit(c, c.either(fp.nan(c, TINY, x), fp.nan(c, TINY, y)),
                  c.equal(x, y), -c.any(x[:-1]+y[:-1]), x[-1], y[-1], c.less(x, y))
    yield "Order", c, [f"let x := {vector(x)}.toNat", f"let y := {vector(y)}.toNat",
                       "let expected := if tiny.isNaN x || tiny.isNaN y then 8 else",
                       "  if tiny.ordEq x y then 1 else if tiny.place x < tiny.place y then 4 else 2",
                       f"{vector(r)}.toNat == expected"]
    # A nonempty payload distinguishes signaling NaNs from infinity.
    f = Format("payload", "", "", 5, 2)
    for op in ("minnum", "maxnum_ieee", "minimum", "maximumnum"):
        c = Circuit()
        x, y = c.word(5), c.word(5)
        low, high = c.word(2)
        terms = []
        for g, bad, r in extremes(c, op, f, x, y, low, high):
            terms.append(f"(if {lit(g)} then [if {lit(bad)} then none else some {vector(r)}.toNat] else [])")
        yield op, c, ['let f : FPFormat := ⟨"payload", 5, 2⟩',
                      f"let actual : List (Option Nat) := {' ++ '.join(terms)}",
                      f"let expected := FPExtreme.outcomes .{op} f {lit(low)} {lit(high)} "
                      f"{vector(x)}.toNat {vector(y)}.toNat",
                      "actual.all expected.contains && expected.all actual.contains"]
    c = Circuit()
    operands = [(c.fresh(), c.fresh(), c.word(1)) for _ in range(2)]
    coin = c.word(f.coins)
    # q=0, p=0 is possible after carrying a payload to a narrower format.
    result = nan_word(c, f, operands, coin)
    ins = " ++ ".join(f"(if {lit(g)} then [({lit(q)}.toNat, {vector(p)}.toNat)] else [])" for g, q, p in operands)
    yield "Payload", c, ['let f : FPFormat := ⟨"payload", 5, 2⟩',
                         f"let ins : List (Nat × Nat) := {ins}",
                         f"{vector(result)}.toNat == nanResult f (fun _ => false) ins {vector(coin)}.toNat"]
    c = Circuit()
    from symbolic_float_sites import alternatives
    from float_format import HALF
    x = c.word(1) + bits(HALF.width-2, 0) + c.word(1)
    n = c.word(1)
    ((_, r),) = alternatives(c, ("flip", "f16", 16, 1, 0), [x], n)
    yield "Flip", c, [f"{vector(r)}.toNat == flipRun .half {vector(x)}.toNat {vector(n)}.toNat"]


def choices():
    from symbolic_float import clash, transfer
    from symbolic_float_sites import canonical, free
    from symbolic_ops import Value
    c = Circuit()
    x, n = c.word(4), c.fresh()
    words = canonical(c, TINY, "ieee", "positivezero", x, n)
    terms = ", ".join(f"{vector(w)}.toNat" for w in words)
    yield "Canon", c, [f"[{terms}] == (FPOp.canonIn .ieee .positiveZero tiny).values {vector(x)}.toNat {lit(n)}.toNat"]
    c = Circuit()
    x, y = c.word(2), c.word(2)
    old = Value(free(2))
    left = ("", [(2, 0, old), (2, 0, old)])
    right = ("", [(2, 0, Value(x)), (2, 0, Value(y))])
    bad = clash(c, left, right)
    yield "Shared", c, [
        "let v := SVal.bits [2, 4]",
        'let a := SEnd.done "" [(2, 0, v), (2, 0, v)]',
        f'let b := SEnd.done "" [(2, 0, .known {vector(x)}.toNat), (2, 0, .known {vector(y)}.toNat)]',
        f"({lit(bad)} == a.clash b) && ({lit(bad)} == decide (∀ z : BitVec 2, z ≠ {vector(x)} ∨ z ≠ {vector(y)}))"]
    c = Circuit()
    pick, original, poison = c.word(1), c.word(4), c.fresh()
    regs = {(1, 0): Value(pick), (4, 1): Value(original, poison)}
    rewrite = ("rewrite", "contract", "expr", "tiny", 4, 2, 1, 1, 1)
    ((guard, regs[4, 2]),) = transfer(c, regs, rewrite, None)
    select = (4, 3, ("op", "G_SELECT", 4, [("in", 0, 1), ("in", 2, 4), ("in", 1, 4)]))
    results = list(transfer(c, regs, select, None))
    unknown = c.any(g for g, v in results if v.word is None)
    kept = c.any(g for g, v in results if v == regs[4, 1])
    yield "Rewrite", c, [
        "let s : SRegs := fun _ _ => .unknown",
        f"let v : SVal := if {lit(poison)} then .poison else .known {vector(original)}.toNat",
        f"let s := (s.set 4 1 v).set 1 0 (.known {vector(pick)}.toNat)",
        'let i := FPInst.rewrite ⟨[.contract], "expr", tiny⟩ 2 1 1 1',
        "match i.alts s 1 none with",
        f"| [.unknown] => {lit(guard)} && (match symEval (s.set 4 2 .unknown) "
        "(.select (.input 0) (.input 2) (.input 1) : Expr 4) with",
        f"  | .unknown => {lit(unknown)} && !{lit(kept)}",
        f"  | .poison => {lit(kept)} && !{lit(unknown)} && {lit(poison)}",
        f"  | .known n => {lit(kept)} && !{lit(unknown)} && !{lit(poison)} && n == {vector(original)}.toNat",
        "  | _ => false)",
        "| _ => false"]
    c = Circuit()
    x = c.word(6)
    q, r = fp.isqrt(c, x)
    yield "RootRelation", c, [f"let q := {vector(q)}.toNat", f"let x := {vector(x)}.toNat",
                              f"q == isqrt x && q*q + {vector(r)}.toNat == x && decide (x < (q+1)*(q+1))"]


def whole_memory():
    """A wide store and an overlapping load with a separate final permission."""
    import region_memory
    from symbolic_bits import bits
    from symbolic_encoding import term
    from symbolic_float_memory import WholeMemory
    from symbolic_memory import Entry
    from symbolic_ops import Value

    c = Circuit()
    m = WholeMemory(Entry(c), True)
    size = 18
    w = 8 * size
    value = Value(bits(8, 0) + c.word(1) + bits(w-10, 0) + c.word(1), c.fresh())
    read = c.fresh()
    for i in range(size+1):
        m.entry.cells[0, bits(64, i+1)] = (bits(8, 0), read if i == size else 1, -1 if i == size else 1)
    regs = {(64, 0): Value(bits(64, 1)), (64, 1): Value(bits(64, 2)), (w, 2): value}
    store = dict(kind="store", place=("space", 1), aw=64, addr=0, size=size, align=1, w=w, reg=2, origin=0)
    load = dict(store, kind="load", addr=1, reg=3)
    ok = m.access(regs, store, 1)
    allowed = m.access(regs, load, ok)
    return c, ["let r : Regs := fun _ _ => .poison",
               f"let r := ((r.set 64 0 (.val 1)).set 64 1 (.val 2)).set {w} 2 {term(value)}",
               f"let level := fun (_ a : Nat) => if a == {size+1} then {lit(read)}.toNat else 2",
               "let x : World := ⟨r, ⟨fun _ _ => .val 0, level⟩⟩",
               f"let st : MemoryEffect := {region_memory.lean_effect(store)}",
               f"let ld : MemoryEffect := {region_memory.lean_effect(load)}",
               "match st.run x with",
               "| none => false",
               f"| some y => {lit(ok)} && ({lit(m.defined)} == (MemoryInst.access ld).readsDefined y) &&",
               "  (match ld.run y with",
               f"   | none => !{lit(allowed)}",
               f"   | some z => {lit(allowed)} && (z.regs {w} 3 == {term(regs[w, 3])}))"]


def bfloat_fused():
    """Quantify both signs of the addend below the single rounding bit.
    The high and low fraction bits of the factors can place the product
    exactly halfway between adjacent bfloat results.
    """
    from float_format import BFLOAT, SINGLE
    from symbolic_bits import bits
    from symbolic_float_sites import wide

    c = Circuit()
    f = BFLOAT
    field = bits(8, f.bias)
    x = bits(f.frac-1, 0) + c.word(1) + field + c.word(1)
    y = c.word(1) + bits(f.frac-1, 0) + field + c.word(1)
    z = bits(f.frac, 0) + bits(8, f.bias-SINGLE.frac-2) + c.word(1)
    inst = ("wide", "fma", f.name, f.width, 3, 0, 1, 2)
    outputs = [f"(if {lit(bad)} then none else some {vector(r)}.toNat)"
               for _, bad, r in wide(c, inst, (x, y, z), None)]
    return c, [f"[{', '.join(outputs)}] == (FPWide.fma .bfloat).outcomes true true true "
               f"{vector(x)}.toNat {vector(y)}.toNat {vector(z)}.toNat"]
