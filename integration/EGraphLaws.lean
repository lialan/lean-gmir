import GMIR.Region
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace GMIR.EGraph
variable {w v k : Nat}

/-- Even a retained observer of the extension can keep its original choice. -/
theorem narrow (a : Value w) (fill : BitVec v) (hw : w < v) (hk : k ≤ w) :
    (resizeVal false (anyext a fill) : Value k) = resizeVal false a := by
  cases a with
  | poison => rfl
  | val x =>
    simp only [anyext, resizeVal, Bool.false_eq_true, ↓reduceIte, Value.val.injEq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show i < w by omega, show i < v by omega]

theorem same (a : Value w) (fill : BitVec v) (hw : w < v) :
    (resizeVal false (anyext a fill) : Value w) = a := by
  rw [narrow a fill hw (Nat.le_refl w)]
  cases a <;> simp [resizeVal]

theorem definedFreeze (a fill : BitVec w) : freeze (.val a) fill = .val a := rfl

private theorem shiftAmount {n : Nat} (h : n < w) :
    (BitVec.ofNat w n).toNat = n := by
  exact Nat.mod_eq_of_lt (Nat.lt_trans h Nat.lt_two_pow_self)

theorem unsignedField (a : Value w) (l k : Nat) (hk : 0 < k) (bound : l + k ≤ w) :
    bitField false l k a =
      band (shift (· >>> ·) a (.val (BitVec.ofNat w l)))
        (.val ((BitVec.allOnes k).setWidth w)) := by
  have hl : l < w := by omega
  cases a with
  | poison => rfl
  | val x =>
    simp [bitField, band, strict, shift, shiftAmount hl, hl]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, Bool.and_comm]

theorem signedField (a : Value w) (l k : Nat) (hk : 0 < k) (bound : l + k ≤ w) :
    bitField true l k a =
      shift BitVec.sshiftRight
        (shift (· <<< ·) a (.val (BitVec.ofNat w (w - l - k))))
        (.val (BitVec.ofNat w (w - k))) := by
  have left : w - l - k < w := by omega
  have right : w - k < w := by omega
  cases a with
  | poison => rfl
  | val x =>
    simp [bitField, shift, shiftAmount left, shiftAmount right, left, right]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight]
    by_cases h : i < k
    · simp [hi, Nat.not_le.mpr hi, h, show l + i < w by omega,
        show w - k + i < w by omega,
        show ¬w - k + i < w - l - k by omega,
        show w - k + i - (w - l - k) = l + i by omega]
    · simp [hi, Nat.not_le.mpr hi, h, show l + (k - 1) < w by omega,
        show ¬w - k + i < w by omega, BitVec.msb_eq_getLsbD_last,
        show w - 1 < w by omega, show k - 1 < k by omega, show ¬w - 1 < w - l - k by omega,
        show w - 1 - (w - l - k) = l + (k - 1) by omega]

-- Widening the truncation can expose an arbitrary choice. Dropping a
-- freeze on poison can introduce poison where every choice was defined.
example : (resizeVal false (anyext (.val 0#1) 2#3) : Value 2) ≠ resizeVal false (.val 0#1) := by decide
example : ¬ Refines (freeze .poison 0#1) .poison := by simp [Refines, freeze]

-- The finite XOR sum below keeps all product bits until a rule projects them.
private def series (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => series f n ^^^ f n

private theorem linear (g : Nat → Nat) (zero : g 0 = 0)
    (step : ∀ a b, g (a ^^^ b) = g a ^^^ g b) (f : Nat → Nat) (n : Nat) :
    g (series f n) = series (fun i => g (f i)) n := by
  induction n with
  | zero => exact zero
  | succ n ih => simp only [series, step, ih]

private def scale (y : BitVec w) (a : Nat) (i : Nat) :=
  if y.getLsbD i then a <<< i else 0

private def product (y : BitVec w) (a : Nat) := series (scale y a) w

private theorem full (x y : BitVec w) : polynomialProduct x y = product y x.toNat := by
  unfold polynomialProduct product
  suffices ∀ n, (List.range n).foldl (fun acc i =>
      if y.getLsbD i then acc ^^^ (x.toNat <<< i) else acc) 0 =
      series (scale y x.toNat) n from this w
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, series]
    cases h : y.getLsbD n <;> simp [scale, ih, h]

private theorem scaleLinear (y : BitVec w) (i a b : Nat) :
    scale y (a ^^^ b) i = scale y a i ^^^ scale y b i := by
  apply Nat.eq_of_testBit_eq
  intro j
  unfold scale
  split <;> simp [Nat.testBit_shiftLeft, Nat.testBit_xor, Bool.and_xor_distrib_left]

private theorem productLinear (y : BitVec w) (a b : Nat) :
    product y (a ^^^ b) = product y a ^^^ product y b := by
  unfold product
  suffices ∀ n, series (scale y (a ^^^ b)) n =
      series (scale y a) n ^^^ series (scale y b) n from this w
  intro n
  induction n with
  | zero => simp [series]
  | succ n ih =>
    simp only [series, ih, scaleLinear]
    ac_rfl

private theorem productZero (y : BitVec w) : product y 0 = 0 := by
  simpa using productLinear y 0 0

private theorem swap (x y : BitVec w) (a : Nat) :
    product x (product y a) = product y (product x a) := by
  change product x (series _ w) = _
  rw [linear _ (productZero x) (productLinear x)]
  unfold product
  congr 1
  funext i
  rw [linear (fun t => scale y t i) (by simp [scale]) (scaleLinear y i)]
  congr 1
  funext j
  simp only [scale]
  split <;> split <;> simp [← Nat.shiftLeft_add, Nat.add_comm]

private theorem bits (x : BitVec w) : product x 1 = x.toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  have aux (n : Nat) : (series (scale x 1) n).testBit i =
      (decide (i < n) && x.getLsbD i) := by
    induction n with
    | zero => simp [series]
    | succ n ih =>
      rw [series, Nat.testBit_xor, ih]
      by_cases h : n = i
      · subst n
        cases e : x.getLsbD i <;> simp [scale, e, Nat.one_shiftLeft]
      · have eq : i < n+1 ↔ i < n := by omega
        cases e : x.getLsbD n <;> simp [scale, e, Nat.one_shiftLeft, h, eq]
  unfold product
  rw [aux]
  by_cases h : i < w
  · simpa [h] using (show x.getLsbD i = x.toNat.testBit i from rfl)
  · change _ = x.getLsbD i
    simp [h, BitVec.getLsbD_of_ge x i (by omega)]

private theorem comm (x y : BitVec w) : polynomialProduct x y = polynomialProduct y x := by
  rw [full, full, ← bits x, ← bits y, swap]

private theorem truncate (y : BitVec w) (a : Nat) :
    BitVec.ofNat w (product y (BitVec.ofNat w a).toNat) = BitVec.ofNat w (product y a) := by
  suffices ∀ n, BitVec.ofNat w (series (scale y (BitVec.ofNat w a).toNat) n) =
      BitVec.ofNat w (series (scale y a) n) from this w
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [series, BitVec.ofNat_xor, ih]
    congr 1
    unfold scale
    split
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft, BitVec.toNat_ofNat,
        Nat.testBit_mod_two_pow, show i - n < w by omega, decide_true, Bool.true_and]
    · rfl

theorem clmulComm (x y : Value w) : Op.clmul.eval x y = Op.clmul.eval y x := by
  cases x <;> cases y <;> simp [Op.eval, strict, comm]

theorem clmulhComm (x y : Value w) : Op.clmulh.eval x y = Op.clmulh.eval y x := by
  cases x <;> cases y <;> simp [Op.eval, strict, comm]

theorem clmulrComm (x y : Value w) : Op.clmulr.eval x y = Op.clmulr.eval y x := by
  cases x <;> cases y <;> simp [Op.eval, strict, comm]

theorem clmulAssoc (x y z : Value w) :
    Op.clmul.eval (Op.clmul.eval x y) z = Op.clmul.eval x (Op.clmul.eval y z) := by
  rw [clmulComm x y, clmulComm x (Op.clmul.eval y z)]
  cases x <;> cases y <;> cases z <;> try rfl
  simp only [Op.eval, strict, Value.val.injEq, full, truncate]
  rw [swap]

theorem factor (x y z : Value w) :
    bxor (Op.clmul.eval x y) (Op.clmul.eval x z) = Op.clmul.eval x (bxor y z) := by
  rw [clmulComm x y, clmulComm x z, clmulComm x (bxor y z)]
  cases x <;> cases y <;> cases z <;>
    simp [Op.eval, bxor, strict, full, productLinear, BitVec.ofNat_xor]

theorem factorId (x y : Value w) :
    bxor (Op.clmul.eval x y) x = Op.clmul.eval x (bxor y (.val 1)) := by
  rw [← factor]
  suffices Op.clmul.eval x (.val 1) = x by rw [this]
  rw [clmulComm]
  cases x with
  | poison => rfl
  | val a =>
    simp only [Op.eval, strict, Value.val.injEq, full, BitVec.ofNat_eq_ofNat]
    rw [truncate, bits, BitVec.ofNat_toNat, BitVec.setWidth_eq]

-- Match the admissibility check of the integer fold adapter. The arithmetic
-- equations on their own say nothing about immediate undefined behavior.
def safe (s : Bool) (a b : BitVec w) : Prop :=
  b ≠ 0#w ∧ ¬(s = true ∧ a.toNat = 2^(w-1) ∧ b.toInt = -1)

theorem zeroDividend (s : Bool) (x : BitVec w) (_ : safe s 0 x) :
    divRem s 0 x = (0,0) := by
  cases s <;> simp [divRem]

theorem selfDivision (s : Bool) (x : BitVec w) (h : safe s x x) :
    divRem s x x = (1,0) := by
  cases s <;> simp [divRem, BitVec.udiv_self, BitVec.sdiv_self, h.1]

theorem minusOne (x : BitVec w) (hw : 0 < w) (_ : safe true x (-1#w)) :
    divRem true x (-1#w) = (0#w - x,0#w) := by
  simp only [divRem, ↓reduceIte, BitVec.sdiv_eq, BitVec.srem_eq]
  have hm : (-1#w).msb = true := by
    rw [BitVec.neg_one_eq_allOnes, BitVec.msb_allOnes hw]
  cases h : x.msb <;> simp only [hm, BitVec.neg_neg, BitVec.udiv_eq, BitVec.udiv_one,
    BitVec.umod_one, BitVec.neg_zero, BitVec.zero_sub]

-- Poison in the condition also propagates through the chosen divisor.
private def byDivisor (s r : Bool) (d : BitVec w) : Value w → Value w
  | .poison => .poison
  | .val x => .val (if r then (divRem s d x).2 else (divRem s d x).1)

theorem selectDivisor (s r : Bool) (c : Value 1) (d a b : BitVec w)
    (_ : safe s d a) (_ : safe s d b) :
    byDivisor s r d (choose c (.val a) (.val b)) =
      choose c (byDivisor s r d (.val a)) (byDivisor s r d (.val b)) := by
  cases c with
  | poison => rfl
  | val c =>
    simp only [choose]
    split <;> rfl

example : ¬ safe false (0#8) 0 := by simp [safe]
example : ¬ safe true (128#8) (-1#8) := by unfold safe; decide

-- The offline consumer shifts the double-width product. An absent result
-- means the non-saturating product is outside the supported domain.
private def fixedProduct (signed saturate : Bool) (scale : Nat) :
    Value w → Value w → Option (Value w)
  | .val x, .val y =>
    let extend (a : BitVec w) := if signed then a.signExtend (2*w) else a.setWidth (2*w)
    let p := extend x * extend y
    let q := if signed then p.sshiftRight scale else p >>> scale
    if saturate then some (.val (sat w signed (if signed then q.toInt else q.toNat)))
    else if extend (q.setWidth w) = q then some (.val (q.setWidth w)) else none
  | _, _ => some .poison

theorem fixedComm (signed saturate : Bool) (scale : Nat) (_ : scale < w) (a b : Value w) :
    fixedProduct signed saturate scale a b = fixedProduct signed saturate scale b a := by
  cases a <;> cases b <;> try rfl
  simp only [fixedProduct]
  rw [BitVec.mul_comm]

example : fixedProduct true false 1 (.val 127#8) (.val 3#8) = none := by decide
example : fixedProduct true true 1 (.val 127#8) (.val 3#8) = some (.val 127#8) := by decide
example : fixedProduct false true 1 (.val 255#8) (.val 3#8) = some (.val 255#8) := by decide
example : fixedProduct true false 1 (.val (-3#8)) (.val 1#8) = some (.val (-2#8)) := by decide

-- A full or empty exact comparison region would give the same result on
-- every defined input. The constant and its complement disagree.
theorem notConstant (p : Pred) (hp : p = .eq ∨ p = .ne) (c : BitVec w) (hw : 0 < w) :
    ¬ ∃ r, ∀ a : BitVec w, compareVal p (.val a) (.val c) = r := by
  rintro ⟨r, h⟩
  have diff : ~~~c ≠ c := by
    intro e
    have z := congrArg (fun a => a.getLsbD 0) e
    simp [hw] at z
  have clash := (h (~~~c)).trans (h c).symm
  rcases hp with rfl | rfl <;> simp [compareVal, diff, beq_eq_false_iff_ne.mpr diff] at clash

open Lean in
run_cmd do
  for (rule, name) in [
      ("trunc-of-anyext-narrow", ``narrow), ("trunc-of-anyext-same", ``same),
      ("freeze-of-defined", ``definedFreeze), ("ubfx-to-shift-mask", ``unsignedField),
      ("sbfx-to-shifts", ``signedField),
      ("clmul-comm", ``clmulComm),
      ("clmulh-comm", ``clmulhComm),
      ("clmulr-comm", ``clmulrComm),
      ("clmul-assoc", ``clmulAssoc),
      ("factor-clmul-xor", ``factor),
      ("factor-clmul-xor-id", ``factorId),
      ("udiv-left-zero", ``zeroDividend),
      ("urem-left-zero", ``zeroDividend),
      ("sdiv-left-zero", ``zeroDividend),
      ("srem-left-zero", ``zeroDividend),
      ("udiv-self", ``selfDivision),
      ("urem-self", ``selfDivision),
      ("sdiv-self", ``selfDivision),
      ("srem-self", ``selfDivision),
      ("sdiv-ones-to-neg", ``minusOne),
      ("srem-ones", ``minusOne),
      ("select-fold-udiv-l", ``selectDivisor),
      ("select-fold-urem-l", ``selectDivisor),
      ("select-fold-sdiv-l", ``selectDivisor),
      ("select-fold-srem-l", ``selectDivisor),
      ("smulfix-comm", ``fixedComm),
      ("smulfixsat-comm", ``fixedComm),
      ("umulfix-comm", ``fixedComm),
      ("umulfixsat-comm", ``fixedComm),
      ("icmp-eq-range", ``notConstant),
      ("icmp-ne-range", ``notConstant)] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
    IO.println (toJson (rule, name.toString, axioms.map toString)).compress

end GMIR.EGraph
