"""Generate kernel-checked proofs about operations that LLVM lowers to a short scalar sequence (27B01).

The operations are the averages, the saturating truncations, the three-way comparisons, G_CTLS and the carry-less
products with a literal. The lemmas are in GMIR/SpecialFolds.lean. This file selects the statements and writes the
poison cases and the instances of the lemmas for the literals of the statement.
"""
import pairs

AVERAGES = {"G_SAVGFLOOR", "G_SAVGCEIL", "G_UAVGFLOOR", "G_UAVGCEIL"}
TRUNCATIONS = {"G_TRUNC_SSAT_S", "G_TRUNC_SSAT_U", "G_TRUNC_USAT_U"}
THREE_WAY = {"G_SCMP": "signedOrder", "G_UCMP": "unsignedOrder"}
PRODUCTS = {"G_CLMUL", "G_CLMULH", "G_CLMULR"}
SPECIAL = AVERAGES | TRUNCATIONS | THREE_WAY.keys() | PRODUCTS | {"G_CTLS"}
OTHERS = {"G_ADD", "G_SUB", "G_AND", "G_OR", "G_XOR", "G_TRUNC", "G_ZEXT", "G_SEXT", "G_LSHR", "G_ASHR", "G_SHL",
          "G_SMAX", "G_SMIN", "G_UMAX", "G_UMIN", "G_CTLZ", "G_SELECT"}


def literals(dag):
    """Each literal operand as (width, value)."""
    return sorted({(a[1], int(a[2], 16)) for _, _, args in dag["nodes"] for a in args if a[0] == "lit"})


def factors(dag):
    """The literal second factors of the carry-less products, or None if a product has another factor."""
    rows = [args[1] for op, _, args in dag["nodes"] if op in PRODUCTS]
    return sorted({(a[1], int(a[2], 16)) for a in rows}) if all(a[0] == "lit" for a in rows) else None


def candidate(dag, layout):
    if layout and (layout.keys() != {"inputs", "outputs"} or any(n != 1 for _, n, _ in layout["inputs"])
                   or any(n != 1 for n, _ in layout["outputs"])):
        return False
    ops = pairs.ops_of(dag)
    return ("model" not in dag and "freeze" not in dag and dag["guard"] == ["true"] and bool(ops & SPECIAL)
            and 1 <= len(dag["inputs"]) <= 3 and len(dag["nodes"]) <= 24
            and all(op in SPECIAL | OTHERS or op.startswith("G_ICMP:") for op in ops) and factors(dag) is not None)


def orders(dag):
    """One case split for each three-way comparison of two operands that are inputs or literals."""
    rows = []
    for op, _, args in dag["nodes"]:
        if op in THREE_WAY and all(a[0] in ("in", "lit") for a in args) and any(a[0] == "in" for a in args):
            names = [f"x{a[1]}" if a[0] == "in" else f"{int(a[2], 16)}#{a[1]}" for a in args]
            rows.append(f"rcases {THREE_WAY[op]} {names[0]} {names[1]} with h | h | h")
    return " <;> ".join(rows)


def instances(dag):
    """The lemmas about the literals: carry-less products as shifts, and the copied sign bit of G_CTLS."""
    products, signs = [], []
    for k, (w, n) in enumerate(factors(dag)):
        terms = "".join(f" ^^^ (x.toNat <<< {i})" for i in range(w) if n >> i & 1)
        products.append(f"theorem product{k} (x : BitVec {w}) : polynomialProduct x {n}#{w} = 0{terms} := rfl")
    if "G_CTLS" in pairs.ops_of(dag):
        for w in sorted({ws[0] for op, ws, _ in dag["nodes"] if op == "G_XOR"}):
            sides = "x", f"x.sshiftRight {w - 1}"
            for (left, right), lemma in ((sides, "signFold"), (sides[::-1], "signFold'")):
                signs.append(f"theorem sign{len(signs)} (x : BitVec {w}) : {left} ^^^ {right} = "
                             f"if x.msb then ~~~x else x :=\n  GMIR.SpecialFolds.{lemma} (by decide) x")
    return products, signs


def theorem(dag):
    cases = " <;> ".join(f"rcases e.read {w} {i} with x{i} | _" for i, w in enumerate(dag["inputs"]))
    masks = "".join(f", maskNat {n.bit_length()} _ {n}#{w} (by decide)" for w, n in literals(dag) if n and not n & n + 1)
    products, signs = instances(dag)
    product = "".join(f", product{k}" for k in range(len(products)))
    sign = "".join(f", sign{k}" for k in range(len(signs)))
    split = orders(dag)
    order = f"\n    | ({split} <;> simp [h] <;> done)" if split else ""
    return "\n" + "\n".join(products + signs) + f"""

set_option linter.all false in
open GMIR.SpecialFolds in
theorem verified : rewrite.Valid := by
  intro e he hg o ho
  clear he hg
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [Expr.eval, Op.eval]
    {cases}
  all_goals
    simp only [Count.eval, SaturatingTrunc.eval, threeWay, add, sub, band, bor, bxor, strict, resizeVal, compareVal,
      choose, shift, Refines, BitVec.reduceToNat, Nat.reduceLT, Nat.reduceSub, ite_true, ite_false,
      Bool.false_eq_true, ↓reduceIte]
  all_goals first
    | done
    | exact True.intro
    | with_reducible rfl
    | (simp only [BitVec.setWidth_eq, BitVec.ofNat_eq_ofNat{sign}]
       done){order}
    | (apply BitVec.eq_of_getLsbD_eq
       intro i hi
       simp only [BitVec.getLsbD_ofNat, Nat.testBit_shiftRight{product}]
       simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.zero_testBit,
         BitVec.testBit_toNat]
       simp [hi]
       try grind
       done)
    | (apply BitVec.eq_of_toNat_eq
       simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ushiftRight,
         Nat.shiftRight_eq_div_pow, Nat.reducePow]
       omega)
    | (refine BitVec.eq_of_toNat_eq (Int.ofNat_inj.mp ?_)
       simp (disch := decide) only [sat, truncInt, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.slt,
         BitVec.ult, BitVec.sle, BitVec.ule, BitVec.toInt_add, BitVec.toInt_signExtend_of_le, BitVec.toNat_ofInt,
         BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ushiftRight,
         Nat.shiftRight_eq_div_pow{masks}, decide_eq_true_eq, ite_true, Bool.false_eq_true, ↓reduceIte,
         Nat.reduceSub, Nat.reducePow, Int.reducePow, Int.reduceNeg, Int.reduceSub, Int.reduceMul]
       try simp only [Int.bmod_def]
       repeat' split
       all_goals (try simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat] at *)
       all_goals omega)
    | fail "special could not prove the goal"
"""
