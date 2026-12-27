"""Generate universal Lean checks of the actual Boolean networks, including poison.

Input bits are universally quantified. Only Lean reduces the checks. No SAT
answer, interpreter trace or computed table enters the statement.
"""
from types import SimpleNamespace

import region_memory
import region_program as rp
from symbolic_dag import contains, guard
from symbolic_memory import Entry, Memory
from symbolic_bits import Circuit, bits
from symbolic_ops import Value, class_bit, decided, mismatch, operation, order_bit, site, traps
from symbolic_program import Execution, difference, expression, universal


def lit(i):
    return f"g{i}" if i > 0 else f"(!g{-i})"


def vector(word):
    return "(BitVec.ofBoolListLE [" + ", ".join(map(lit, word)) + "])"


def term(v):
    return f"(if {lit(v.poison)} then Value.poison else Value.val {vector(v.word)})"


def theorem(index, c, body):
    gates = {z: f"{lit(a)} && {lit(b)}" for (a, b), z in c.gates.items()}
    lines = ["let g1 := true"]
    n = 0
    for i in range(2, c.size + 1):
        if i in gates:
            lines.append(f"let g{i} := {gates[i]}")
        else:
            lines.append(f"let g{i} := u.getLsbD {n}")
            n += 1
    name = f"network{index}"
    lines.extend(body)
    return (f"def test{index} (u : BitVec {n}) : Bool :=\n  " + "\n  ".join(lines) +
            f"\ntheorem {name} : ∀ u, test{index} u = true := by decide +kernel\n"
            f"#print axioms {name}\n")


def encoding(key, w, widths):
    c = Circuit()
    args = [("in", i, v) for i, v in enumerate(widths)]
    regs = {(v, i): Value(c.word(v), c.fresh()) for i, v in enumerate(widths)}
    body = ["let r : Regs := fun _ _ => .poison"]
    for (v, i), item in regs.items():
        body.append(f"let r := r.set {v} {i} {term(item)}")
    values = list(regs.values())
    if key in ("COPY", "G_BITCAST", "G_CONSTANT_FOLD_BARRIER", "G_FABS", "G_FNEG"):
        result, = operation(c, key, [w], values)
        expected = (f"FPBits.signOp {str(key == 'G_FNEG').lower()} (r 2 0)"
                    if key in ("G_FABS", "G_FNEG") else "r 2 0")
        body.append(f"{term(result)} == {expected}")
    else:
        tree = rp.tree_of(key, w, args)
        result = expression(c, regs, tree)
        bad = traps(c, key.partition("+")[0], values)
        body += [f"let op := {rp.lean_tree(tree)}",
                 f"({term(result)} == op.eval r.env) && ({lit(bad)} == op.traps r.env)"]
        if "FIX" in key or key in ("G_UBFX", "G_SBFX"):
            valid = decided(c, key, values)
            body[-1] += f" && ({lit(valid)} == op.decided r.env)"
    return c, body


def operations():
    for op in ("COPY", "G_BITCAST", "G_CONSTANT_FOLD_BARRIER", "G_FABS", "G_FNEG", "G_SEXT_INREG:1"):
        yield op, 2, [2]
    for op in ("G_TRUNC", "G_TRUNC+nuw", "G_TRUNC+nsw", "TRUTH", "G_EXTRACT:1"):
        yield op, 1, [2]
    for op in ("G_SEXT", "G_ZEXT", "G_ZEXT+nneg"):
        yield op, 2, [1]
    yield "G_INSERT:1", 2, [2, 1]
    yield "G_MERGE_VALUES", 2, [1, 1]
    yield "G_UNMERGE_VALUES#0", 1, [2]
    yield "G_UNMERGE_VALUES#1", 1, [2]
    yield "G_SELECT", 2, [1, 2, 2]
    yield "G_USHLSAT", 3, [3, 2]
    yield "G_SSHLSAT", 3, [3, 1]
    for op in ("AND OR XOR OR+disjoint ADD SUB MUL SHL ASHR LSHR USHLSAT SSHLSAT UADDSAT SADDSAT "
               "ASHR+exact LSHR+exact UDIV SDIV UREM SREM SDIV+exact UDIV+exact FCOPYSIGN").split():
        yield "G_" + op, 2, [2, 2]
    for op in ("CTPOP CTLZ CTTZ CTLS CTLZ_ZERO_POISON CTTZ_ZERO_POISON").split():
        yield "G_" + op, 2, [3]
    yield "G_ABS", 2, [2]
    yield "G_BITREVERSE", 2, [2]
    yield "G_BSWAP", 8, [8]
    for op in ("G_TRUNC_SSAT_S", "G_TRUNC_SSAT_U", "G_TRUNC_USAT_U"):
        yield op, 2, [3]
    for op in ("G_FSHL", "G_FSHR"):
        yield op, 2, [2, 2, 2]
    for op in ("G_ROTL", "G_ROTR"):
        yield op, 3, [3, 2]
    for op in ("UADDE SADDE USUBE SSUBE").split():
        yield f"G_{op}#0", 2, [2, 2, 1]
        yield f"G_{op}#1", 1, [2, 2, 1]
    for op in ("G_SDIVREM", "G_UDIVREM"):
        yield op + "#0", 2, [2, 2]
        yield op + "#1", 2, [2, 2]
    for op in ("USUBSAT SSUBSAT SMULH UMULH ABDS ABDU SAVGFLOOR SAVGCEIL UAVGFLOOR UAVGCEIL "
               "SCMP UCMP CLMUL CLMULH CLMULR").split():
        yield "G_" + op, 2, [2, 2]
    for op in ("G_SMIN", "G_SMAX", "G_UMIN", "G_UMAX"):
        yield op, 2, [2, 2]
    for op in ("G_UBFX", "G_SBFX"):
        yield op, 2, [2, 2, 2]
    for sign in "SU":
        for kind in ("MUL", "DIV"):
            for suffix in (":1", ":1:edge", "SAT:1"):
                yield f"G_{sign}{kind}FIX{suffix}", 2, [2, 2, 1]
    for op in ("ADD", "SUB", "MUL", "SHL"):
        for flag in ("nuw", "nsw", "nuw+nsw"):
            yield f"G_{op}+{flag}", 2, [2, 2]
    for pred in "eq ne ult ule ugt uge slt sle sgt sge".split():
        yield "G_ICMP:" + pred, 1, [2, 2]
    for op in "UADDO SADDO USUBO SSUBO UMULO SMULO".split():
        yield f"G_{op}#0", 2, [2, 2]
        yield f"G_{op}#1", 1, [2, 2]


def other():
    c = Circuit()
    a, b = c.word(2)
    z = c.both(a, b)
    # Quantify the DIMACS output independently of the gate function.
    clauses = ["(" + " || ".join(map(lit, row)) + ")" for row in c.clauses]
    c.gates.clear()
    yield c, [f"({' && '.join(clauses)}) == ({lit(z)} == ({lit(a)} && {lit(b)}))"]
    c = Circuit()
    x, y = (Value(c.word(2), c.fresh()) for _ in range(2))
    yield c, [f"{lit(mismatch(c, x, y))} == (!Value.refinesB {term(x)} {term(y)})"]
    for tag in ("pick", "anyext", "freeze", "use"):
        c = Circuit()
        w = 1 if tag == "anyext" else 2
        coin = c.word(2)
        x, flag = Value(c.word(w), c.fresh()), Value(c.word(1), c.fresh())
        fields = SimpleNamespace(w=2, v=w, src=0, flag=1)
        result = site(c, tag, fields, lambda width, reg: (x, flag)[reg], coin)
        expected = {"pick": f"Value.val {vector(coin)}", "anyext": f"anyext {term(x)} {vector(coin)}",
                    "freeze": f"freeze {term(x)} {vector(coin)}",
                    "use": f"useValue {term(flag)} {term(x)} {vector(coin)}"}[tag]
        yield c, [f"{term(result)} == {expected}"]
    c = Circuit()
    x, y = c.word(2), c.word(2)
    coins = c.word(2)
    result = c.add(x, coins)[0]
    both = universal(c, -c.equal(result, y), coins[:1])
    yield c, [f"let x := {vector(x)}", f"let y := {vector(y)}",
              f"{lit(both)} == decide (∀ b : Bool, x + BitVec.ofBoolListLE [b, {lit(coins[1])}] ≠ y)"]


def guards():
    c = Circuit()
    item, z, o = Value(c.word(2), c.fresh()), c.word(2), c.word(2)
    yield c, [f"let f : Facts 2 := ⟨{vector(z)}, {vector(o)}⟩",
              f"{lit(contains(c, item, z, o))} == decide (f.Contains {term(item)})"]
    values = [
        (["and", ["true"], ["defined", 2, 0]], "conj .always (.defined 2 0)"),
        (["sdivfits", 2, 0, 1, 1], "divFits true 2 1 0 1"),
        (["udivfits", 2, 0, 1, 1], "divFits false 2 1 0 1"),
        (["nonzero", 2, 0], "fact 2 0 .nonzero"),
        (["powerof2", 2, 0], "fact 2 0 .powerOfTwo"),
        (["signbit", 2, 0, True], "fact 2 0 (.signBit true)"),
        (["signbits", 2, 0, 2], "fact 2 0 (.signBits 2)"),
        (["align", 2, 0, "1"], "fact 2 0 (.aligned 1)"),
        (["srange", 2, 0, "3", "1"], "fact 2 0 (.range true 3 1)"),
        (["urange", 2, 0, "1", "2"], "fact 2 0 (.range false 1 2)"),
        (["ranges", 2, 0, ["3", "1", "1", "2"]], "fact 2 0 (.intervals [(3,1),(1,2)])")]
    masks = [
        (["masks", 2, 0, 1, True], "masks 2 0 1 true"),
        (["masks", 2, 0, 1, False], "masks 2 0 1 false"),
        (["zero", 2, 0], "zero 2 0"), (["ones", 2, 1], "ones 2 1"),
        (["knownbits", 2, 0, "1", "2"], "knownBits 2 0 1 2"),
        (["required", 2, 0, "2"], "required 2 0 2"),
        (["ult", 2, 0, 1], "ult 2 0 1")]
    for checks in (values, masks):
        c = Circuit()
        zero = bits(2, 0)
        rows = [(Value(c.word(2), c.fresh()), zero, zero) if checks is values else
                (Value(zero), c.word(2), c.word(2)) for _ in range(2)]
        facts = [f"⟨{vector(z)}.setWidth w, {vector(o)}.setWidth w⟩" for _, z, o in rows]
        body = ["let r : Regs := fun _ _ => .poison",
                f"let r := (r.set 2 0 {term(rows[0][0])}).set 2 1 {term(rows[1][0])}",
                f"let e : Env := ⟨r, fun w i => if i = 0 then {facts[0]} else {facts[1]}⟩"]
        body.append(" &&\n  ".join(f"({lit(guard(c, rows, g))} == (Guard.{h}).holds e)" for g, h in checks))
        yield c, body


def control():
    c = Circuit()
    cond, x = (Value(c.word(1), c.fresh()) for _ in range(2))
    entry = {"$vgpr0": ((1, 0), cond), "$vgpr1": ((1, 1), x)}
    body = ["let r : Regs := fun _ _ => .poison", f"let r := (r.set 1 0 {term(cond)}).set 1 1 {term(x)}"]
    sides = []
    for name, bit in (("p", "0"), ("q", "1")):
        terms = [("brcond", 0, 1, [], 2, []), ("br", 3, [(1, 3, ("in", 1, 1))]),
                 ("br", 3, [(1, 3, ("lit", 1, bit))]), ("ret", "end", [(1, 3), (1, 1)])]
        prog = SimpleNamespace(blocks=[([], t) for t in terms], names={"phi": 3}, where={})
        graph = dict(instrs=[], blocks=[dict(id=str(i)) for i in range(4)])
        sides.append(Execution(c, prog, graph, entry))
        blocks = rp.lean_list("⟨[], " + rp.lean_term(t) + "⟩" for t in terms)
        body.append(f"let {name} : Program := ⟨{blocks}, by decide +kernel⟩")
    yield c, body + [f"{lit(difference(c, *sides))} == p.refutes q r (.stop 4) (.stop 4)"]


def memory_effect(kind, *, size=1, align=1, reg=1, big=False):
    """Whole-width access used by the symbolic and Lean network checks."""
    return dict(kind=kind, place=("space", 1), aw=64, addr=0, size=size, align=align,
                w=8 * size, reg=reg, origin=0, big=big)


def memory():
    for kind in ("load", "store"):
        c = Circuit()
        entry, addr = Entry(c), bits(64, 4)
        v = Value(c.word(8), c.fresh())
        byte = v.word if kind == "load" else bits(8, 0)
        entry.cells[0, addr] = byte, 1, 1
        m = Memory(entry, True)
        initial = Value(bits(8, 0)) if kind == "load" else v
        regs = {(64, 0): Value(addr), (8, 1): initial}
        effect = memory_effect(kind, align=1)
        allowed = m.access(regs, effect, 1)
        result = regs[8, 1] if kind == "load" else m.read(0, addr)
        read = "y.regs 8 1" if kind == "load" else "y.mem.bytes 0 4"
        yield c, ["let r : Regs := fun _ _ => .poison",
                  f"let r := (r.set 64 0 (.val 4)).set 8 1 {term(initial)}",
                  f"let x : World := ⟨r, ⟨fun _ _ => .val {vector(byte)}, fun _ _ => 2⟩⟩",
                  f"let e : MemoryEffect := {region_memory.lean_effect(effect)}",
                  f"match e.run x with\n  | none => !{lit(allowed)}\n  | some y => {lit(allowed)} && ({read} == {term(result)})"]
    for kind in ("load", "store"):
        c = Circuit()
        entry = Entry(c)
        addr = Value(c.word(2) + bits(62, 1), c.fresh())
        read, write = c.word(2)
        entry.cells[0, addr.word] = bits(8, 0), c.either(read, write), write
        effect = memory_effect(kind, align=2)
        ok = Memory(entry, True).access({(64, 0): addr}, effect, 1)
        yield c, ["let r : Regs := fun _ _ => .poison",
                  f"let r := r.set 64 0 {term(addr)}",
                  f"let level : Nat := if {lit(write)} then 2 else if {lit(read)} then 1 else 0",
                  "let x : World := ⟨r, ⟨fun _ _ => .val 0, fun _ _ => level⟩⟩",
                  f"let e : MemoryEffect := {region_memory.lean_effect(effect)}",
                  f"{lit(ok)} == (e.run x).isSome"]


def floating():
    # Factor through the exact tests in FPBits. All Boolean combinations,
    # including unreachable combinations, are quantified by the kernel.
    for network, spec in ((class_bit, "classTests"), (order_bit, "orderTests")):
        c = Circuit()
        inputs = c.word(6)
        output = network(c, *inputs)
        yield c, [f"{vector(output)}.toNat == {spec} {' '.join(map(lit, inputs))}"]


    # Embed all five-bit words in binary16. Independent payload, quiet,
    # exponent and sign bits make all ten classes possible.
    c = Circuit()
    payload, quiet, lo, hi, sign = c.word(5)
    x = Value((payload,) + bits(8, 0) + (quiet, lo) + (hi,) * 4 + (sign,), c.fresh())
    classified, = operation(c, "G_IS_FPCLASS:341", [1], [x])
    z = bits(16, 0)
    allowed = guard(c, [(x, z, z)], ["fpclasses", 16, 0, 682])
    yield c, ["let r : Regs := fun _ _ => .poison", f"let r := r.set 16 0 {term(x)}",
              f"({term(classified)} == FPBits.classify 341 (r 16 0)) &&",
              f"({lit(allowed)} == (Guard.fact 16 0 (.fpClasses 682)).holds r.env)"]

    # For both operands quantify sign, exponent, payload and poison.
    # Check unordered and signed order with the same decoded predicate.
    c = Circuit()
    def operand():
        mantissa, exponent, sign = c.word(3)
        return Value((mantissa,) + bits(9, 0) + (exponent,) * 5 + (sign,), c.fresh())

    x, y = operand(), operand()
    result, = operation(c, "G_FCMP:ult", [1], [x, y])
    yield c, [f"{term(result)} == FPBits.compare 12 {term(x)} {term(y)}"]


def source():
    checks = [encoding(*case) for case in operations()] + list(other()) + list(guards()) + list(control()) + list(memory()) + list(floating())
    return """import GMIR
open GMIR
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.unusedVariables false
instance (f : Facts w) (x : Value w) : Decidable (f.Contains x) := by
  cases x <;> unfold Facts.Contains <;> dsimp <;> infer_instance
def classTests (nan inf zero small neg quiet : Bool) : Nat :=
  if nan then if quiet then 2 else 1
  else if inf then if neg then 4 else 512
  else if zero then if neg then 32 else 64
  else if small then if neg then 16 else 128
  else if neg then 8 else 256

def orderTests (nan same zeros sx sy lt : Bool) : Nat :=
  if nan then 8 else if same || zeros then 1
  else if sx != sy then if sx then 4 else 2
  else if lt != sx then 4 else 2

open FPBits
theorem networkClass (x : BitVec w) :
    let f := if w == 16 then 10 else if w == 32 then 23 else 52
    let inf := 2^(w-1) - 2^f
    let m := magnitude x
    classTests (decide (m > inf)) (m == inf) (m == 0) (decide (m < 2^f)) x.msb (x.getLsbD (f-1))
      = classBit x := by
  simp only [classTests, classBit, decide_eq_true_eq]
#print axioms networkClass

theorem networkOrder (x y : BitVec w) :
    orderTests (classBit x ≤ 2 || classBit y ≤ 2) (x == y) (magnitude x == 0 && magnitude y == 0)
      x.msb y.msb (x.ult y) = orderBit x y := by rfl
#print axioms networkOrder
""" + "".join(theorem(i, *check) for i, check in enumerate(checks))
