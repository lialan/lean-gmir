import GMIR.FPValueFlags

namespace GMIR
open RegionCore

private theorem neg_fields {f : FPFormat} (h : f ∈ FPFormat.byWidth) (x : BitVec f.width) :
    let y := (x ^^^ BitVec.intMin f.width).toNat
    f.sign y = 1 - f.sign x.toNat ∧ f.exponent y = f.exponent x.toNat ∧
      f.fraction y = f.fraction x.toNat := by
  have pos : 0 < f.width := by clear x; revert f; decide
  have mag := FPBits.magnitude_neg pos x
  have sign := FPBits.msb_neg pos x
  rw [BitVec.msb_eq_decide, BitVec.msb_eq_decide] at sign
  have different : ¬(2 ^ (f.width - 1) ≤ (x ^^^ BitVec.intMin f.width).toNat ↔
      2 ^ (f.width - 1) ≤ x.toNat) := by
    intro he
    simp only [he] at sign
    simp at sign
  have lt := x.isLt
  have lt' := (x ^^^ BitVec.intMin f.width).isLt
  simp only [FPFormat.byWidth, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;>
    simp only [FPBits.magnitude, FPFormat.half, FPFormat.single,
      FPFormat.double, FPFormat.sign, FPFormat.exponent, FPFormat.fraction, Nat.reduceSub,
      Nat.reducePow] at mag different lt lt' ⊢ <;>
    omega

/-- Negation commutes with choosing either sign of a zero operand. -/
theorem flip_neg {f : FPFormat} (h : f ∈ FPFormat.byWidth) (env : FPEnv)
    (n : Nat) (y : Value f.width) :
    siteValue f.width ((FPMark.flip f).run env) n (FPBits.signOp true y) =
      FPBits.signOp true (siteValue f.width ((FPMark.flip f).run env) n y) := by
  cases y with
  | poison => rfl
  | val x =>
    obtain ⟨s, e, m⟩ := neg_fields h x
    simp only [siteValue, FPBits.signOp, ite_true, FPMark.run, flipRun, FPFormat.isZero, s, e, m]
    split <;> rename_i z
    · simp only [z, ite_true]
      have b : f.sign x.toNat < 2 := Nat.mod_lt _ (by decide)
      generalize f.sign x.toNat = a at b ⊢
      clear z s e m x env n
      have ha : a = 0 ∨ a = 1 := by omega
      rcases ha with rfl | rfl <;> revert f <;> decide
    · simp only [z, Bool.false_eq_true, ite_false, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem sub_exact_neg {f : FPFormat} (h : f ∈ FPFormat.byWidth) (x y : BitVec f.width) :
    f.arithExact .sub x.toNat y.toNat =
      f.arithExact .add x.toNat (y ^^^ BitVec.intMin f.width).toNat := by
  obtain ⟨s, e, m⟩ := neg_fields h y
  simp only [FPFormat.arithExact, FPFormat.isNaN, FPFormat.arith, FPFormat.sum, FPFormat.isInf,
    FPFormat.units, s, e, m]
  rfl

private theorem reject_nan_result {f : FPFormat} (h : f ∈ FPFormat.all)
    (mask : Nat) (hm : mask = 1020 ∨ mask = 504)
    (nan : ∀ x : BitVec f.width, FloatingFold.nan x = f.isNaN x.toNat)
    (extra : Nat → Bool) (xs : List Nat) (n : Nat) :
    let x := Value.val (BitVec.ofNat f.width (nanResult f extra (f.nans xs) n))
    requireBit (FPBits.classify mask x) x = .poison := by
  obtain ⟨bad, lt⟩ := nanResult_isNaN h extra xs n
  dsimp only
  have invalid : FloatingFold.nan (BitVec.ofNat f.width (nanResult f extra (f.nans xs) n)) = true := by
    rw [nan, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, bad]
  generalize BitVec.ofNat f.width _ = x at invalid ⊢
  simp only [FloatingFold.nan, decide_eq_true_eq] at invalid
  have cls : FPBits.classBit x = 1 ∨ FPBits.classBit x = 2 := by
    have := FPBits.class_cases x
    omega
  simp only [FPBits.classify]
  rcases cls with c | c <;> rw [c] <;> rcases hm with rfl | rfl <;> rfl

/-- The operation-specific extra NaN payloads can differ. The result
    promise must reject NaNs, including those from infinity minus infinity. -/
theorem sub_neg_result {f : FPFormat} (h : f ∈ FPFormat.byWidth) (env : FPEnv)
    (mask : Nat) (hm : mask = 1020 ∨ mask = 504)
    (n : Nat) (x y : Value f.width) :
    let check := fun z : Value f.width => requireBit (FPBits.classify mask z) z
    check (siteValue₂ f.width (arithRun env .sub f) n x y) =
      check (siteValue₂ f.width (arithRun env .add f) n x (FPBits.signOp true y)) := by
  have nan : ∀ x : BitVec f.width, FloatingFold.nan x = f.isNaN x.toNat := by
    simp only [FPFormat.byWidth, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact nan_half
    · exact nan_single
    · exact nan_double
  have hf : f ∈ FPFormat.all := by
    simp only [FPFormat.byWidth, FPFormat.all, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    grind
  cases x with
  | poison => rfl
  | val a =>
    cases y with
    | poison => rfl
    | val b =>
      have eq := sub_exact_neg h a b
      unfold FPFormat.arithExact at eq
      simp only [FPBits.signOp, ite_true, siteValue₂, arithRun, eq]
      split
      · rfl
      · simp only [reject_nan_result hf mask hm nan]

theorem number_neg {w mask : Nat} (hm : mask = 1020 ∨ mask = 504)
    (h : FPBits.supported w = true) (x : Value w) :
    FPBits.classify mask (FPBits.signOp true x) = FPBits.classify mask x := by
  cases x with
  | poison => rfl
  | val a =>
    simp only [FPBits.classify, FPBits.signOp, ite_true, FPBits.class_neg h]
    rcases FPBits.class_cases a with c | c | c | c | c | c | c | c | c | c <;> rw [c] <;>
      rcases hm with rfl | rfl <;> rfl

end GMIR
