"""Generate kernel-checked proofs about integer instructions with two results (M01).

The proof unfolds both results to one exact value. Carry chains, sums and differences become linear facts
about `BitVec.toNat`. A signed overflow becomes a fact about sign bits, or about the exact signed value. A
multiplication overflow becomes a fact about the high half of the product. The operations on single bits that
combine two carries become conditions.
"""
# One record holds both results of these operations, so their relation is kept.
# G_UMULL and G_SMULL are not generic opcodes of the model pin (integration/opcodes.txt).
OVERFLOW = {"G_UADDO", "G_SADDO", "G_USUBO", "G_SSUBO", "G_UMULO", "G_SMULO"}
CARRY = {"G_UADDE", "G_SADDE", "G_USUBE", "G_SSUBE"}
DIVREM = {"G_SDIVREM", "G_UDIVREM"}
PAIRS = OVERFLOW | CARRY | DIVREM
OTHERS = {"G_ADD", "G_SUB", "G_MUL", "G_UMULH", "G_SMULH", "G_AND", "G_OR", "G_XOR", "G_TRUNC", "G_ZEXT", "G_SEXT",
          "G_LSHR", "G_ASHR", "G_SHL", "G_MERGE_VALUES", "G_UNMERGE_VALUES", "G_SELECT", "TRUTH", "G_SDIV", "G_UDIV", "G_SREM", "G_UREM"}


def ops_of(dag):
    return {op for op, _, _ in dag.get("nodes", ())}


def defined_inputs(guard):
    """The inputs that the precondition requires to be defined, or None if it has another part.

    The choices of a target are such inputs (`planRule` in GMIR/ChoiceRegion.lean).
    """
    if guard == ["true"]:
        return []
    if guard[0] == "defined":
        return [guard[2]]
    parts = [defined_inputs(g) for g in guard[1:]] if guard[0] == "and" else [None]
    return None if None in parts else sum(parts, [])


def candidate(dag, layout):
    if layout and (layout.keys() != {"inputs", "outputs"} or any(n != 1 for _, n, _ in layout["inputs"])
                   or any(n != 1 for n, _ in layout["outputs"])):
        return False
    ops = ops_of(dag)
    return ("model" not in dag and "freeze" not in dag and defined_inputs(dag["guard"]) is not None
            and bool(ops & PAIRS) and 1 <= len(dag["inputs"]) <= 6 and len(dag["nodes"]) <= 32
            and all(op in PAIRS | OTHERS or op.startswith("G_ICMP:") for op in ops))


def theorem(dag):
    cases = " <;> ".join(f"cases h{i} : e.read {w} {i}" for i, w in enumerate(dag["inputs"]))
    guard, given = "clear he hg", defined_inputs(dag["guard"])
    if given:
        guard = "clear he\n  simp only [rewrite, Guard.holds, Bool.and_eq_true, bne_iff_ne, ne_eq] at hg"
        # A poison value of such an input contradicts the precondition.
        cases += f" <;> try (exfalso; simp [{', '.join(f'h{i}' for i in given)}] at hg; done)"
    widths = sorted({w for op, ws, _ in dag["nodes"] if op == "G_SMULO" for w in ws[:1] if w > 1})
    # The carry is bit 0 of a register that holds 0 or 1 (integration/families/truths.py).
    truth = "\n  all_goals try simp (disch := decide) only [TruthFolds.truthMask, TruthFolds.truthWide, TruthFolds.truthBit]" \
        if "TRUTH" in ops_of(dag) else ""
    products = "".join(f", pairSmul (w := {w}) (by decide)" for w in widths)
    return PRELUDE + f"""
set_option linter.unusedSimpArgs false in
theorem verified : rewrite.Valid := by
  intro e he hg o ho
  {guard}
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [Expr.eval, Pieces.eval, Op.eval, Overflow.eval]
    {cases} <;>
      simp only [Carry.eval, uaddo, add, sub, band, bor, bxor, strict, resizeVal, compareVal,
        choose, shift, Refines, BitVec.reduceToNat, Nat.reduceLT, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte]{truth}
  all_goals first
    | done
    | exact True.intro
    | with_reducible rfl
    | (simp (disch := decide) only [WordFolds.exactAdd, WordFolds.exactSub, WordFolds.exactWord, WordFolds.exactAddLoss,
         WordFolds.exactSubLoss]
       done)
    | (simp (disch := decide) only [TruthFolds.umulLoss, TruthFolds.smulLoss]
       done)
    | (simp (disch := decide) only [TruthFolds.mulLow, TruthFolds.smulLow]
       done)
    | (simp only [BitVec.saddOverflow_eq, BitVec.ssubOverflow_eq, BitVec.slt_zero_eq_msb, BitVec.msb_and,
         BitVec.msb_xor]
       refine congrArg BitVec.ofBool ?_
       first | grind only | grind)
    | (simp only [pairUmul{products}, BitVec.reduceToNat, Nat.reduceSub]
       try with_reducible rfl
       done)
    | (apply BitVec.eq_of_toNat_eq
       simp (disch := decide) only [BitVec.uaddOverflow, BitVec.usubOverflow, BitVec.ult, BitVec.ule, BitVec.toNat_ofBool,
         BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofInt,
         BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, pairMerge, bne, Bool.toNat, cond_eq_ite,
         decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
       repeat' split
       all_goals omega){EXACT}
"""


# LLVM narrows a wide signed operation to an unsigned chain with a signed top part, and lowers an operation to
# comparisons whose bits it combines with G_AND, G_OR or G_XOR. Both readings of an operand become linear facts
# about `BitVec.toNat`, and `omega` decides the conditions without a case split here.
EXACT = """
    | (refine BitVec.eq_of_toNat_eq (Int.ofNat_inj.mp ?_)
       simp (disch := decide) only [BitVec.signExtend, BitVec.saddOverflow, BitVec.ssubOverflow, BitVec.uaddOverflow, BitVec.usubOverflow,
         BitVec.toNat_ofBool, BitVec.toInt_ofInt, Int.bmod_def, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt,
         BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
         Nat.shiftRight_eq_div_pow, pairMerge, bne, Bool.toNat, cond_eq_ite, Bool.or_eq_true, decide_eq_true_eq,
         Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq, ne_eq, pairCast, Nat.reduceSub, Nat.reducePow,
         Int.reducePow, BitVec.slt, BitVec.sle, BitVec.ult, BitVec.ule, pairAnd, pairOr, pairXor, ← BitVec.toNat_inj,
         BitVec.and_zero, BitVec.ofNat_eq_ofNat, Bool.false_eq_true, ↓reduceIte, Int.natCast_add, Int.natCast_mul,
         Int.natCast_emod, Int.natCast_ediv]
       all_goals omega)
    | fail "pairs could not prove the goal\""""

PRELUDE = """
theorem pairCast (p : Prop) [Decidable p] (a b : Nat) :
    ((if p then a else b : Nat) : Int) = if p then (a : Int) else (b : Int) := by split <;> rfl

-- The conditions are over `Int`, because `omega` splits an `if` only there.
theorem pairAnd (x y : BitVec 1) : (x &&& y).toNat = if (x.toNat : Int) = 1 ∧ (y.toNat : Int) = 1 then 1 else 0 := by
  revert x y; decide

theorem pairOr (x y : BitVec 1) : (x ||| y).toNat = if (x.toNat : Int) = 1 ∨ (y.toNat : Int) = 1 then 1 else 0 := by
  revert x y; decide

theorem pairXor (x y : BitVec 1) : (x ^^^ y).toNat = if (x.toNat : Int) = y.toNat then 0 else 1 := by
  revert x y; decide

theorem pairMerge {v u : Nat} (w : Nat) (x : BitVec v) (y : BitVec u) (h : v + u ≤ w) :
    (x.setWidth w ||| (y.setWidth w <<< v)).toNat = x.toNat + 2 ^ v * y.toNat := by
  have hx : x.toNat < 2 ^ w := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))
  have hy : y.toNat < 2 ^ w := Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by decide) (by omega))
  have hs : y.toNat * 2 ^ v < 2 ^ w := by
    calc y.toNat * 2 ^ v < 2 ^ u * 2 ^ v := Nat.mul_lt_mul_of_pos_right y.isLt (Nat.two_pow_pos v)
      _ = 2 ^ (v + u) := by rw [← Nat.pow_add, Nat.add_comm]
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) h
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hs, Nat.or_comm,
    ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt x.isLt, Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm]

theorem pairUmul {w : Nat} (x y : BitVec w) :
    x.umulOverflow y = (BitVec.ofNat w ((x.toNat * y.toNat) >>> w) != 0#w) := by
  have pos := Nat.two_pow_pos w
  have small : (x.toNat * y.toNat) / 2 ^ w < 2 ^ w :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' x.isLt y.isLt)
  rw [Bool.eq_iff_iff]
  simp only [BitVec.umulOverflow, decide_eq_true_eq, bne_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt small, Nat.zero_mod, Nat.div_eq_zero_iff]
  omega

theorem pairSmul {w : Nat} (hw : 1 < w) (x y : BitVec w) :
    x.smulOverflow y = (BitVec.ofInt w (x.toInt * y.toInt / 2 ^ w) != (x * y).sshiftRight (w - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 2 := ⟨w - 2, by omega⟩
  have hi := BitVec.toInt_mul_toInt_le (x := x) (y := y)
  have lo := BitVec.le_toInt_mul_toInt (x := x) (y := y)
  have low : (x * y).toInt = (x.toInt * y.toInt).bmod (2 ^ (n + 2)) := BitVec.toInt_mul x y
  have p1 : (2 : Int) ^ (n + 2) = 4 * 2 ^ n := by rw [Int.pow_add]; omega
  have p2 : (2 : Int) ^ ((n + 2) * 2 - 2) = 2 ^ (n + 2) * 2 ^ n := by
    rw [← Int.pow_add]; congr 1; omega
  have p3 : (2 : Int) ^ (n + 1) = 2 * 2 ^ n := by rw [Int.pow_succ]; omega
  have pos : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
  rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, ← BitVec.toInt_inj, BitVec.toInt_ofInt, BitVec.toInt_sshiftRight,
    Int.shiftRight_eq_div_pow, low]
  simp only [BitVec.smulOverflow, Bool.or_eq_true, decide_eq_true_eq,
    show n + 2 - 1 = n + 1 by omega]
  rw [p2] at hi lo
  generalize x.toInt * y.toInt = p at *
  have q1 : p / 2 ^ (n + 2) ≤ 2 ^ n := Int.ediv_le_of_le_mul (by omega) (by rw [Int.mul_comm]; exact hi)
  have q0 : -(2 ^ n) ≤ p / 2 ^ (n + 2) := by
    apply Int.le_ediv_of_mul_le (by omega)
    rw [Int.neg_mul, Int.mul_comm]; exact lo
  have e : p % 2 ^ (n + 2) + 2 ^ (n + 2) * (p / 2 ^ (n + 2)) = p := Int.emod_add_mul_ediv p _
  have r0 : 0 ≤ p % 2 ^ (n + 2) := Int.emod_nonneg p (by omega)
  have r1 : p % 2 ^ (n + 2) < 2 ^ (n + 2) := Int.emod_lt_of_pos p (by omega)
  have cast4 : ((2 ^ (n + 2) : Nat) : Int) = 4 * 2 ^ n := by rw [← p1]; simp
  have cast2 : ((2 ^ (n + 1) : Nat) : Int) = 2 * 2 ^ n := by rw [← p3]; simp
  have keep : (p / 2 ^ (n + 2)).bmod (2 ^ (n + 2)) = p / 2 ^ (n + 2) := by
    apply Int.bmod_eq_of_le <;> omega
  have wrap : p.bmod (2 ^ (n + 2)) = if p % 2 ^ (n + 2) < 2 * 2 ^ n then p % 2 ^ (n + 2)
      else p % 2 ^ (n + 2) - 4 * 2 ^ n := by
    rw [Int.bmod_def, cast4, p1]
    have half : (4 * (2 : Int) ^ n + 1) / 2 = 2 * 2 ^ n := by omega
    rw [half]
  rw [keep, wrap, cast2, p3]
  rw [p1] at *
  generalize p / (4 * 2 ^ n) = q at *
  generalize p % (4 * 2 ^ n) = r at *
  generalize (2 : Int) ^ n = m at *
  have sign : (if r < 2 * m then r else r - 4 * m) / (2 * m) = if r < 2 * m then 0 else -1 := by
    split
    · exact Int.ediv_eq_zero_of_lt r0 (by omega)
    · rw [Int.ediv_eq_iff_of_pos (by omega)]; omega
  rw [sign]
  have big : 1 ≤ q → 4 * m ≤ 4 * m * q := fun h => by
    simpa using Int.mul_le_mul_of_nonneg_left h (show 0 ≤ 4 * m by omega)
  have small : q ≤ -2 → 4 * m * q ≤ 4 * m * (-2) := fun h =>
    Int.mul_le_mul_of_nonneg_left h (by omega)
  have none : q = 0 → 4 * m * q = 0 := fun h => by simp [h]
  have minus : q = -1 → 4 * m * q = -(4 * m) := fun h => by simp [h]
  generalize 4 * m * q = t at *
  split <;> omega
"""
