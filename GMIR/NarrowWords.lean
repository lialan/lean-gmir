import Lean
import GMIR.BitOps
import GMIR.Region
open Lean Meta
namespace GMIR.NarrowWords

theorem and_lowMask (k : Nat) (m x : BitVec w) (h : m = (BitVec.allOnes k).setWidth w) :
    x &&& m = (x.setWidth k).setWidth w := by
  subst h; ext i hi; simp [BitVec.getElem_setWidth, hi]
  by_cases g : i < k <;> simp [g]

theorem setWidth_sub (x y : BitVec w) (h : k ≤ w) :
    (x - y).setWidth k = x.setWidth k - y.setWidth k := by
  rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ h, BitVec.setWidth_neg_of_le h, BitVec.sub_eq_add_neg]

theorem setWidth_lshr (x : BitVec k) (n : Nat) (h : k ≤ w) :
    ((x.setWidth w) >>> n).setWidth k = x >>> n := by
  ext i hi
  simp
  intro g
  have := BitVec.lt_of_getLsbD g
  omega

theorem setWidth_signExtend (x : BitVec k) (h : w ≤ v) : (x.signExtend v).setWidth w = x.signExtend w := by
  ext i hi
  have : i < v := by omega
  simp [BitVec.getElem_signExtend, this]

theorem setWidth_ashr (x : BitVec k) (n : Nat) (h : k ≤ w) (_ : n < k) :
    ((x.signExtend w).sshiftRight n).setWidth k = x.sshiftRight n := by
  ext i hi
  have a : i < w := by omega
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getElem_sshiftRight, BitVec.getLsbD_signExtend,
    BitVec.msb_signExtend]
  by_cases b : n + i < k
  · have : n + i < w := by omega
    simp [b, this, a, BitVec.getLsbD_eq_getElem]
  · by_cases c : n + i < w
    · simp [b, c, a]
    · by_cases f : w ≤ k
      · obtain rfl : k = w := by omega
        simp [b, BitVec.msb, hi, show 0 < k by omega]
      · simp [b, c, a, f, show 0 < w by omega]

theorem mod_and (n a b : Nat) (h : b ≤ a) : n % 2 ^ a &&& (2 ^ b - 1) = n % 2 ^ b := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)]

/-- The limits of a signed value, with one name for half of the range. -/
theorem range (x : BitVec w) (h : 0 < w) :
    ∃ p : Int, 0 < p ∧ (2 : Int) ^ (w - 1) = p ∧ (2 : Int) ^ w = 2 * p ∧ -p ≤ x.toInt ∧ x.toInt < p := by
  have e : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
    simp [Int.pow_succ, Int.mul_comm]
  refine ⟨2 ^ (w - 1), Int.pow_pos (by decide), rfl, e, ?_, BitVec.toInt_lt⟩
  exact BitVec.le_toInt x

theorem bmod_cases (a p : Int) (h : 0 < p) (lo : -2 * p ≤ a) (hi : a < 2 * p) (m : Nat) (e : (m : Int) = 2 * p) :
    a.bmod m = if a < -p then a + 2 * p else if p ≤ a then a - 2 * p else a := by
  have q : p.toNat = p := Int.toNat_of_nonneg (by omega)
  have mm : m = 2 * p.toNat := by omega
  split
  · rw [← Int.add_bmod_right, Int.bmod_eq_of_le (by omega) (by omega)]; omega
  · split
    · rw [← Int.sub_bmod_right, Int.bmod_eq_of_le (by omega) (by omega)]; omega
    · rw [Int.bmod_eq_of_le (by omega) (by omega)]

theorem third {a b c d : Prop} [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    (h : (a ∨ b) ↔ ¬(c ↔ d)) : (decide a || decide b) = (decide c ^^ decide d) := by
  by_cases a <;> by_cases b <;> by_cases c <;> by_cases d <;> simp_all

theorem sadd (x y : BitVec w) (h : 0 < w) : x.saddOverflow y = (y.slt 0#w ^^ (x + y).slt x) := by
  obtain ⟨p, pos, e1, e2, a, b⟩ := range x h
  obtain ⟨q, _, f1, _, c, d⟩ := range y h
  obtain rfl : p = q := e1.symm.trans f1
  simp only [BitVec.saddOverflow, BitVec.slt, BitVec.toInt_add, BitVec.toInt_zero, e1,
    bmod_cases (x.toInt + y.toInt) p pos (by omega) (by omega) (2 ^ w) (by simpa using e2)]
  split
  · exact third (by omega)
  · split
    · exact third (by omega)
    · exact third (by omega)

theorem ssub (x y : BitVec w) (h : 0 < w) : x.ssubOverflow y = ((0#w).slt y ^^ (x - y).slt x) := by
  obtain ⟨p, pos, e1, e2, a, b⟩ := range x h
  obtain ⟨q, _, f1, _, c, d⟩ := range y h
  obtain rfl : p = q := e1.symm.trans f1
  simp only [BitVec.ssubOverflow, BitVec.slt, BitVec.toInt_sub, BitVec.toInt_zero, e1,
    bmod_cases (x.toInt - y.toInt) p pos (by omega) (by omega) (2 ^ w) (by simpa using e2)]
  split
  · exact third (by omega)
  · split
    · exact third (by omega)
    · exact third (by omega)

/-- The two forms of the overflow test of a difference. -/
theorem ssub_order (x y : BitVec w) (h : 0 < w) :
    ((0#w).slt y ^^ (x - y).slt x) = (x.slt y ^^ (x - y).slt 0#w) := by
  obtain ⟨p, pos, e1, e2, a, b⟩ := range x h
  obtain ⟨q, _, f1, _, c, d⟩ := range y h
  obtain rfl : p = q := e1.symm.trans f1
  rw [← ssub x y h]
  simp only [BitVec.ssubOverflow, BitVec.slt, BitVec.toInt_sub, BitVec.toInt_zero, e1,
    bmod_cases (x.toInt - y.toInt) p pos (by omega) (by omega) (2 ^ w) (by simpa using e2)]
  split
  · exact third (by omega)
  · split
    · exact third (by omega)
    · exact third (by omega)

theorem ssub_less (x y : BitVec w) (h : 0 < w) : x.ssubOverflow y = (x.slt y ^^ (x - y).slt 0#w) :=
  (ssub x y h).trans (ssub_order x y h)

/-- The product does not fit if its high word is not zero. -/
theorem umul (x y : BitVec w) :
    x.umulOverflow y = decide (BitVec.ofNat w ((x.toNat * y.toNat) >>> w) ≠ 0#w) := by
  have s : (x.toNat * y.toNat) >>> w < 2 ^ w := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' x.isLt y.isLt)
  rw [BitVec.umulOverflow, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt s, Nat.zero_mod]
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]
  have := Nat.two_pow_pos w
  omega

/-- The signed product does not fit if its high word is not the sign of its low word. -/
theorem smul (x y : BitVec w) (h : 0 < w) :
    x.smulOverflow y = decide (BitVec.ofInt w ((x.toInt * y.toInt) >>> w) ≠ (x * y).sshiftRight (w - 1)) := by
  obtain ⟨q, pos, e1, e2, _, _⟩ := range x h
  have hi := BitVec.toInt_mul_toInt_le (x := x) (y := y)
  have lo := BitVec.le_toInt_mul_toInt (x := x) (y := y)
  have sq : (2 : Int) ^ (w * 2 - 2) = q * q := by
    rw [← e1, ← Int.pow_add]; congr 1; omega
  rw [sq] at hi lo
  have qq : q * (2 * q) = 2 * (q * q) := by rw [Int.mul_left_comm]
  have pp : 0 < q * q := Int.mul_pos pos pos
  have M : ((2 ^ w : Nat) : Int) = 2 * q := by simpa using e2
  have Q : ((2 ^ (w - 1) : Nat) : Int) = q := by simpa using e1
  generalize ea : x.toInt * y.toInt = a at hi lo
  have l1 : -q ≤ a / (2 * q) := (Int.le_ediv_iff_mul_le (by omega)).2 (by rw [Int.neg_mul]; omega)
  have l2 : a / (2 * q) < q := (Int.ediv_lt_iff_lt_mul (by omega)).2 (by omega)
  have z0 : a / (2 * q) = 0 ↔ 0 ≤ a ∧ a < 2 * q := by
    have g1 := Int.le_ediv_iff_mul_le (a := 0) (b := a) (c := 2 * q) (by omega)
    have g2 := Int.ediv_lt_iff_lt_mul (a := a) (b := 1) (c := 2 * q) (by omega)
    omega
  have z1 : a / (2 * q) = -1 ↔ -(2 * q) ≤ a ∧ a < 0 := by
    have g1 := Int.le_ediv_iff_mul_le (a := -1) (b := a) (c := 2 * q) (by omega)
    have g2 := Int.ediv_lt_iff_lt_mul (a := a) (b := 0) (c := 2 * q) (by omega)
    omega
  have low := BitVec.toInt_mul x y
  rw [ea] at low
  obtain ⟨_, _, k1, _, m1, m2⟩ := range (x * y) h
  obtain rfl := e1.symm.trans k1
  have s : ((x * y).sshiftRight (w - 1)).toInt = if (x * y).toInt < 0 then -1 else 0 := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, Q]
    have g0 := Int.le_ediv_iff_mul_le (a := 0) (b := (x * y).toInt) (c := q) pos
    have g1 := Int.ediv_lt_iff_lt_mul (a := (x * y).toInt) (b := 1) (c := q) pos
    have g2 := Int.le_ediv_iff_mul_le (a := -1) (b := (x * y).toInt) (c := q) pos
    have g3 := Int.ediv_lt_iff_lt_mul (a := (x * y).toInt) (b := 0) (c := q) pos
    split <;> omega
  have r := Int.bmod_def a (2 ^ w)
  rw [BitVec.smulOverflow, ea, e1]
  simp only [← Bool.decide_or, ne_eq, decide_eq_decide]
  rw [← BitVec.toInt_inj, s, BitVec.toInt_ofInt, Int.shiftRight_eq_div_pow, M,
    Int.bmod_eq_of_le (by omega) (by omega)]
  rw [M] at r
  rw [low, r]
  have t1 := Int.emod_nonneg a (b := 2 * q) (by omega)
  have t2 := Int.emod_lt_of_pos a (b := 2 * q) (by omega)
  have t3 := Int.mul_ediv_add_emod a (2 * q)
  by_cases c0 : a / (2 * q) = 0
  · rw [c0] at t3 ⊢; split <;> split <;> omega
  · by_cases c1 : a / (2 * q) = -1
    · rw [c1] at t3 ⊢; split <;> split <;> omega
    · split <;> split <;> omega

/-- `x &&& (2^k - 1)` reads the low `k` bits of `x`. -/
simproc_decl lowMask ((_ : BitVec _) &&& (_ : BitVec _)) := fun e => do
  let_expr HAnd.hAnd _ _ _ _ x m ← e | return .continue
  let some ⟨w, v⟩ ← getBitVecValue? m | return .continue
  let k := (v.toNat + 1).log2
  unless 0 < k && k < w && v.toNat + 1 == 2 ^ k do return .continue
  let full ← mkAppM ``BitVec.setWidth #[mkNatLit w, ← mkAppM ``BitVec.allOnes #[mkNatLit k]]
  let h ← mkDecideProof (← mkEq m full)
  let proof ← mkAppM ``and_lowMask #[mkNatLit k, m, x, h]
  let some (_, _, rhs) := (← inferType proof).eq? | return .continue
  return .visit { expr := rhs, proof? := proof }

/-- The same for the value of a shift amount. -/
simproc_decl lowAmount ((_ : Nat) % _ &&& _) := fun e => do
  let_expr HAnd.hAnd _ _ _ _ l m ← e | return .continue
  let_expr HMod.hMod _ _ _ _ n p ← l | return .continue
  let some m ← Nat.fromExpr? m | return .continue
  let some p ← Nat.fromExpr? p | return .continue
  let (a, b) := (p.log2, (m + 1).log2)
  unless p == 2 ^ a && m + 1 == 2 ^ b && b ≤ a do return .continue
  let h ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit b, mkNatLit a])
  let proof ← mkAppM ``mod_and #[n, mkNatLit a, mkNatLit b, h]
  let rhs ← mkAppM ``HMod.hMod #[n, mkNatLit (2 ^ b)]
  return .visit { expr := rhs, proof? := ← mkExpectedTypeHint proof (← mkEq e rhs) }

/-- Decide the innermost condition of an `if` in the goal. A `split` takes the outer `match` first and leaves
the `if` in a hypothesis. -/
elab "decideInner" : tactic => Lean.Elab.Tactic.withMainContext do
  let goal ← instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
  let isIte (e : Lean.Expr) := e.isAppOfArity ``ite 5 && !e.hasLooseBVars
  let some e := goal.find? fun e => isIte e && ((e.getArg! 1).find? isIte).isNone
    | throwError "no condition"
  let c ← Lean.Elab.Term.exprToSyntax (e.getArg! 1)
  Lean.Elab.Tactic.evalTactic (← `(tactic| by_cases h : $c <;> simp only [h, reduceIte, Bool.false_eq_true]))

/-- Run a tactic with its own limit of heartbeats (in thousands). At the limit it fails as each other tactic does, so
that the next alternative can run. Without this, the limit ends the complete proof. -/
elab "within " n:num t:tacticSeq : tactic => do
  let limit := n.getNat * 1000 * 1000
  let inner : Lean.Elab.Tactic.TacticM Unit := Lean.Elab.Tactic.evalTactic t
  let bounded := withTheReader Core.Context (fun c => { c with maxHeartbeats := limit }) (withCurrHeartbeats inner)
  tryCatchRuntimeEx bounded fun e => do
    if e.isRuntime then throwError "the limit of this step" else throw e

syntax "narrowWords" : tactic
macro_rules
  | `(tactic| narrowWords) => `(tactic| (
    try simp only [lowAmount, lowMask, Overflow.eval, uaddo, strict, Carry.zero]
    repeat' decideInner
    all_goals repeat' split
    all_goals try simp only [reduceCtorEq, Value.val.injEq] at *
    all_goals try subst_vars
    all_goals try simp (disch := omega) [Refines, lowAmount, lowMask, setWidth_sub, setWidth_lshr, setWidth_ashr,
      setWidth_signExtend, BitVec.setWidth_add, BitVec.setWidth_mul]
    all_goals try omega))

/-- An overflow flag and the comparison that computes it. -/
syntax "overflowWords" : tactic
macro_rules
  | `(tactic| overflowWords) => `(tactic| (
    simp only [*, strict, add, sub, band, bor, bxor, resizeVal, shift, compareVal, choose, Carry.zero, Overflow.eval,
      uaddo]
    try simp (disch := decide) only [sadd, ssub_less, umul, smul]
    simp [Refines, ssub_order, Int.shiftRight_eq_div_pow, bne, Bool.beq_eq_decide_eq]
    repeat' decideInner
    all_goals simp_all))
end GMIR.NarrowWords
