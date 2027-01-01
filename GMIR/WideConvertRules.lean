import GMIR.WideSigned
import GMIR.DivisionWords

/-!
The conversion from an integer of 64 bits to binary64, the sign step of G_FPTOSI, the signed conversion to binary16, and the values and tactics for the claims of the conversions of 64 bits
(mir-infra/gmir/ConversionProof.cpp).
-/

namespace GMIR
namespace WideConvert
open FloatingFold FPBits DivisionEstimate AMDGPUGMIR
set_option exponentiation.threshold 2100

/-! ## Conversions from 64 bits to binary64 -/

theorem pack_double (s : Bool) (a : Nat) : (FloatingFold.pack 64 1 s a 1).1 = BitVec.ofNat 64 (FPFormat.double.round s a 1) := by
  have p : (FloatingFold.pack 64 1 s a 1).1.toNat = FPFormat.double.round s a 1 := pack_round (f := .double) (by decide) s a 1
  rw [← p, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem integer_double (i : Int) : fromInteger 64 i = BitVec.ofNat 64 (FPFormat.double.round (decide (i < 0)) (i.natAbs * FPFormat.double.one) 1) := by
  rw [FPConvert.fromInteger_eq (.inr (.inr rfl)), show scale 64 = FPFormat.double.one by decide +kernel, pack_double]

/-- An integer of 33 bits has a number. -/
theorem number_integer {i : Int} (le : i.natAbs ≤ 2 ^ 32) :
    Number .double (.val (fromInteger 64 i)) (decide (i < 0)) (i.natAbs * FPFormat.double.one) := by
  rw [integer_double]
  have fin : Finite .double (i.natAbs * 2 ^ 1074) := finite_scaled (.inr rfl) ⟨i.natAbs, 0, by
    show _ < 2 * 2 ^ 52; omega, (Nat.mul_one _).symm⟩ (by omega) (by decide +kernel)
  have := round_number (f := .double) (decide (i < 0)) (b := 1) (by decide) fin
  rw [Nat.mul_one] at this
  exact this

theorem number_scale {x : BitVec 64} {s : Bool} {A : Nat} (h : Number .double (.val x) s A) (fin : Finite .double (A * 2 ^ 32)) :
    nan x = false ∧ Number .double (.val (FloatingFold.ldexp 1 x 32).1) s (A * 2 ^ 32) := by
  obtain ⟨m, e, lt, rfl⟩ := h
  cases e
  obtain ⟨n1, i1, s1, u1, _⟩ := folded (.inr rfl) s lt
  refine ⟨n1, ?_⟩
  have mg : FloatingFold.zero (BitVec.ofNat FPFormat.double.width (pattern .double s m)) = (m == 0) := by
    rw [FloatingFold.zero, magnitude, (pattern_facts (.inr rfl) s lt).1]
    congr 1
    cases s <;>
      simp only [pattern, FPFormat.double, FPFormat.top, Nat.reducePow, Nat.reduceSub, Nat.reduceMul, ite_true, ite_false, Bool.false_eq_true] at lt ⊢ <;>
      omega
  have n1 : nan (BitVec.ofNat 64 (pattern .double s m)) = false := n1
  have i1 : inf (BitVec.ofNat 64 (pattern .double s m)) = false := i1
  have s1 : (BitVec.ofNat 64 (pattern .double s m)).msb = s := s1
  have u1 : units (BitVec.ofNat 64 (pattern .double s m)) = FPFormat.double.magUnits m := u1
  have mg : FloatingFold.zero (BitVec.ofNat 64 (pattern .double s m)) = (m == 0) := mg
  change Number .double (.val (FloatingFold.ldexp 1 (BitVec.ofNat 64 (pattern .double s m)) 32).1) s _
  simp only [FloatingFold.ldexp, n1, i1, s1, u1, mg, Bool.false_or, Bool.false_eq_true, ite_false]
  by_cases z : m = 0
  · subst z
    exact ⟨0, rfl, lt, by decide⟩
  · rw [ite_eq_right (by simpa using z), ite_eq_right (by decide), show min 4096 (32 : Int).natAbs = 32 by decide, Nat.shiftLeft_eq]
    have r := round_number (f := .double) s (b := 1) (by decide) fin
    rw [Nat.mul_one] at r
    rw [pack_double]
    exact r

theorem number_sum {v z : Value 64} {s : Bool} {A B : Nat} (ha : Number .double v s A) (hb : Number .double z false B) (lt : s = true → B < A)
    (env : FPEnv) (n : Nat) : siteValue₂ 64 (arithRun env .add .double) n v z =
      .val (BitVec.ofNat 64 (FPFormat.double.round s (if s then A - B else A + B) 1)) := by
  obtain ⟨m, rfl, l1, rfl⟩ := ha
  obtain ⟨m', rfl, l2, rfl⟩ := hb
  obtain ⟨p, n1, i1, s1, u1⟩ := pattern_facts (.inr rfl) s l1
  obtain ⟨p', n2, i2, s2, u2⟩ := pattern_facts (.inr rfl) false l2
  have p : (BitVec.ofNat 64 (pattern .double s m)).toNat = pattern .double s m := p
  have p' : (BitVec.ofNat 64 (pattern .double false m')).toNat = pattern .double false m' := p'
  change siteValue₂ 64 (arithRun env .add .double) n (.val (BitVec.ofNat 64 _)) (.val (BitVec.ofNat 64 _)) = _
  simp only [siteValue₂, p, p', arithRun, FPFormat.arith, FPFormat.sum, n1, n2, i1, i2, s1, s2, u1, u2, Bool.or_false, Bool.false_eq_true, ite_false]
  cases s with
  | false => simp only [Bool.toNat_false, ite_true, Bool.false_eq_true, ite_false, FPFormat.roundSign_eq .double (show 0 < 2 by decide)]; rfl
  | true =>
    have lt := lt rfl
    rw [ite_eq_right (by decide), ite_eq_right (by omega), ite_eq_left lt]
    simp only [Bool.toNat_true, ite_true, FPFormat.roundSign_eq .double (show 1 < 2 by decide)]
    rfl

/-- G_SITOFP and G_UITOFP from 64 bits to binary64. -/
theorem itofp64_site (env : FPEnv) (n : Nat) (sg : Bool) (x : BitVec 64) :
    siteValue₂ 64 (arithRun env .add ⟨"f64", 64, 52⟩) n
      (scaleVal (convert sg (.val (DivisionEstimate.up x)) : Value 64) (.val 32#32 : Value 32))
      (convert false (.val (low x))) = convert sg (.val x) := by
  have wx := words_nat x
  have l1 := (low x).isLt
  have u1 := (DivisionEstimate.up x).isLt
  -- the integer of the high word
  obtain ⟨i, hi, le, sum⟩ : ∃ i : Int, (if sg then (DivisionEstimate.up x).toInt else ((DivisionEstimate.up x).toNat : Int)) = i ∧ i.natAbs ≤ 2 ^ 32 ∧
      (if sg then x.toInt else (x.toNat : Int)) = i * 2 ^ 32 + (low x).toNat := by
    refine ⟨_, rfl, ?_⟩
    cases sg
    · simp only [Bool.false_eq_true, ite_false]; omega
    · simp only [ite_true, BitVec.toInt_eq_toNat_cond]; omega
  have hl : ((low x).toNat : Int).natAbs = (low x).toNat := Int.natAbs_natCast _
  have a := number_integer le
  have b := number_integer (i := ((low x).toNat : Int)) (by omega)
  rw [hl, show decide (((low x).toNat : Int) < 0) = false by simp] at b
  have fin : Finite .double (i.natAbs * FPFormat.double.one * 2 ^ 32) := by
    have := finite_scaled (f := .double) (N := i.natAbs * 2 ^ 32) (j := 1074) (.inr rfl) ⟨i.natAbs, 32, by show _ < 2 * 2 ^ 52; omega, rfl⟩ (by omega)
      (by decide +kernel)
    rwa [Nat.mul_right_comm] at this
  obtain ⟨nn, c⟩ := number_scale a fin
  change siteValue₂ 64 (arithRun env .add .double) n (.val (if nan (fromInteger 64 (if sg then (DivisionEstimate.up x).toInt else ((DivisionEstimate.up x).toNat : Int))) = true
    then _ else (FloatingFold.ldexp 1 (fromInteger 64 (if sg then (DivisionEstimate.up x).toInt else ((DivisionEstimate.up x).toNat : Int))) 32).1))
    (.val (fromInteger 64 ((low x).toNat : Int))) = .val (fromInteger 64 (if sg then x.toInt else (x.toNat : Int)))
  rw [hi, sum, nn, ite_eq_right (by decide)]
  have pos : 0 < FPFormat.double.one := Nat.two_pow_pos _
  have rest : decide (i < 0) = true → (low x).toNat < i.natAbs * 2 ^ 32 := by
    intro t; have t := of_decide_eq_true t; omega
  refine (number_sum c b (fun t => by rw [Nat.mul_right_comm]; exact Nat.mul_lt_mul_of_pos_right (rest t) pos) env n).trans ?_
  rw [integer_double]
  have sg : decide (i * 2 ^ 32 + ((low x).toNat : Int) < 0) = decide (i < 0) := by rw [decide_eq_decide]; omega
  rw [sg, Nat.mul_right_comm i.natAbs]
  congr 4
  by_cases t : i < 0
  · rw [decide_eq_true t, ite_eq_left rfl, ← Nat.sub_mul]; congr 1; omega
  · rw [decide_eq_false t, ite_eq_right (by decide), ← Nat.add_mul]; congr 1; omega

/-! ## The values of the instructions -/

theorem truncate_poison {v w : Nat} (sg : Bool) : truncateFP (v := v) (w := w) sg .poison = .poison := by
  unfold truncateFP
  split
  · next hv =>
    subst hv
    split
    · next hw => subst hw; rfl
    · rfl
  · rfl

/-- Selects the lowering of a conversion from a number to 64 bits. -/
theorem wide_site {f : FPFormat} (hf : Wide f) {c d : Value f.width} (hc : Constants f c d) {sg : Bool} (hs : sg = true → f = .double)
    {w : Nat} (pos : 0 < w) (le : w ≤ 64) (x : Value f.width) (env : FPEnv) (n1 n2 n3 n4 : Nat) :
    let t := siteValue₃ f.width (FPWide.run env (.integral .ieee .ieee .trunc f)) n1 x x x
    let p := siteValue₂ f.width (arithRun env .mul f) n2 t c
    let g := siteValue₃ f.width (FPWide.run env (.integral .ieee .ieee .floor f)) n3 p p p
    ∃ k : Nat, Refines (anyext (truncateFP (w := w) sg x) (BitVec.ofNat 64 k))
      (mergeStep 32 (truncateFP false (siteValue₃ f.width (FPWide.run env (.fma f)) n4 g d t))
        (resizeVal false (truncateFP sg g : Value 32)) : Value 64) := by
  intro t p g
  cases e : (truncateFP (w := w) sg x) with
  | poison => exact ⟨0, trivial⟩
  | val r =>
    cases x with
    | poison => rw [truncate_poison] at e; cases e
    | val x =>
      obtain ⟨lo, hi, a, b, m⟩ := wide_integer hf hc hs pos le e env n1 n2 n3 n4
      refine ⟨(lo.setWidth 64 ||| hi.setWidth 64 <<< 32).toNat, ?_⟩
      rw [anyext_pick m, a, b]
      exact Refines.refl _

theorem anyext_same {w : Nat} (x : Value w) (n : BitVec w) : anyext x n = x := by
  cases x with
  | poison => rfl
  | val x => rw [anyext]; congr 1; simp

/-- The lowering of a conversion from a number to an integer of 64 bits. -/
theorem wide_site64 {f : FPFormat} (hf : Wide f) {c d : Value f.width} (hc : Constants f c d) {sg : Bool} (hs : sg = true → f = .double)
    (x : Value f.width) (env : FPEnv) (n1 n2 n3 n4 : Nat) :
    let t := siteValue₃ f.width (FPWide.run env (.integral .ieee .ieee .trunc f)) n1 x x x
    let p := siteValue₂ f.width (arithRun env .mul f) n2 t c
    let g := siteValue₃ f.width (FPWide.run env (.integral .ieee .ieee .floor f)) n3 p p p
    Refines (truncateFP (w := 64) sg x)
      (mergeStep 32 (truncateFP false (siteValue₃ f.width (FPWide.run env (.fma f)) n4 g d t))
        (resizeVal false (truncateFP sg g : Value 32)) : Value 64) := by
  intro t p g
  obtain ⟨k, h⟩ := wide_site hf hc hs (w := 64) (by decide) (by decide) x env n1 n2 n3 n4
  rwa [anyext_same] at h

/-- The mask of a narrow integer in a wide register. -/
theorem mask_site {w : Nat} (k : Nat) (x m : BitVec w) (h : m = (BitVec.allOnes k).setWidth w) :
    Op.and.eval (.val x) (.val m) = .val ((x.setWidth k).setWidth w) := by
  rw [← mask_and k x m h]
  rfl

theorem convert_wide {v w u : Nat} (le : v ≤ w) (x : BitVec v) : (convert false (.val (x.setWidth w)) : Value u) = convert false (.val x) := by
  simp only [convert, Bool.false_eq_true, ite_false, BitVec.toNat_setWidth_of_le le]

/-! ## The sign of G_FPTOSI from binary32 -/

theorem shift_signs (x : BitVec 32) : x.sshiftRight 31 = if x.msb then BitVec.allOnes 32 else 0#32 := by
  apply BitVec.eq_of_toInt_eq
  have l := x.isLt
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond, BitVec.msb_eq_decide]
  by_cases c : 2 ^ 31 ≤ x.toNat
  · rw [ite_eq_right (by omega), ite_eq_left (by simpa using c), show (BitVec.allOnes 32).toInt = -1 by decide]; omega
  · rw [ite_eq_left (by omega), ite_eq_right (by simpa using c), show (0#32).toInt = 0 by decide]; omega

theorem signs_words (x : BitVec 32) : (x.sshiftRight 31).setWidth 64 ||| (x.sshiftRight 31).setWidth 64 <<< 32 = signs x := by
  rw [shift_signs, signs]; split <;> decide
theorem low_signs (x : BitVec 32) : low (signs x) = x.sshiftRight 31 := by rw [shift_signs, signs]; split <;> decide
theorem up_signs (x : BitVec 32) : up (signs x) = x.sshiftRight 31 := by rw [shift_signs, signs]; split <;> decide

/-- Two words of a value of 64 bits. -/
theorem merge_words (a b : BitVec 32) : mergeStep 32 (.val a) (resizeVal false (.val b)) = (.val (a.setWidth 64 ||| b.setWidth 64 <<< 32) : Value 64) := rfl

/-- The sign step of the lowering: an exclusive or and a subtraction with a borrow. -/
theorem sign_step (M : BitVec 64) (x : BitVec 32) :
    let q : Value 32 := shift BitVec.sshiftRight (.val x) (.val 31#32)
    let m : Value 64 := Op.xor.eval (.val M) (mergeStep 32 q (resizeVal false q))
    (mergeStep 32 (Overflow.usub.eval (extractBits (0 * 32) m) q).1
      (resizeVal false (Carry.usub.eval (extractBits (1 * 32) m) q (Overflow.usub.eval (extractBits (0 * 32) m) q).2).1) : Value 64) = .val ((M ^^^ signs x) - signs x) := by
  intro q m
  have hq : q = .val (x.sshiftRight 31) := shift_val _ _ _ (by decide)
  have hm : m = .val (M ^^^ signs x) := by
    change Op.xor.eval (.val M) _ = _
    rw [hq, merge_words, signs_words]
    rfl
  rw [hm, hq]
  simp only [Nat.zero_mul, Nat.one_mul, extractBits_val, BitVec.ushiftRight_zero, low_eq, low_shift, wrapped_usub, overflow_usub, carry_usub, merge_words]
  congr 1
  have l := low_sub (M ^^^ signs x) (signs x)
  have u := up_sub (M ^^^ signs x) (signs x)
  rw [up_signs, low_signs] at u
  rw [low_signs] at l
  rw [l, u, join]

/-- The lowering of G_FPTOSI from binary32. -/
theorem signed_site {c d : Value 32} (hc : Constants .single c d) {w : Nat} (pos : 0 < w) (le : w ≤ 64) (x : Value 32) (env : FPEnv) (n1 n2 n3 n4 : Nat) :
    let t := siteValue₃ 32 (FPWide.run env (.integral .ieee .ieee .trunc .single)) n1 x x x
    let a := FPBits.signOp false t
    let p := siteValue₂ 32 (arithRun env .mul .single) n2 a c
    let g := siteValue₃ 32 (FPWide.run env (.integral .ieee .ieee .floor .single)) n3 p p p
    let q : Value 32 := shift BitVec.sshiftRight x (.val 31#32)
    let m : Value 64 := Op.xor.eval (mergeStep 32 (truncateFP false (siteValue₃ 32 (FPWide.run env (.fma .single)) n4 g d a))
        (resizeVal false (truncateFP false g : Value 32)))
      (mergeStep 32 q (resizeVal false q))
    ∃ k : Nat, Refines (anyext (truncateFP (w := w) true x) (BitVec.ofNat 64 k))
      (mergeStep 32 (Overflow.usub.eval (extractBits (0 * 32) m) q).1
        (resizeVal false (Carry.usub.eval (extractBits (1 * 32) m) q (Overflow.usub.eval (extractBits (0 * 32) m) q).2).1) : Value 64) := by
  intro t a p g q m
  cases e : (truncateFP (w := w) true x) with
  | poison => exact ⟨0, trivial⟩
  | val r =>
    cases x with
    | poison => rw [truncate_poison] at e; cases e
    | val x =>
      obtain ⟨lo, hi, e1, e2, e3⟩ := signed_words hc pos le e env n1 n2 n3 n4
      have hm : m = Op.xor.eval (.val (lo.setWidth 64 ||| hi.setWidth 64 <<< 32))
          (mergeStep 32 q (resizeVal false q)) := by
        change Op.xor.eval (mergeStep 32 _ (resizeVal false (truncateFP false g : Value 32))) _ = _
        rw [e1, e2, merge_words]
      rw [hm]
      refine ⟨(((lo.setWidth 64 ||| hi.setWidth 64 <<< 32) ^^^ signs x) - signs x).toNat, ?_⟩
      rw [sign_step, anyext_pick e3]
      exact Refines.refl _

theorem signed_site64 {c d : Value 32} (hc : Constants .single c d) (x : Value 32) (env : FPEnv) (n1 n2 n3 n4 : Nat) :
    let t := siteValue₃ 32 (FPWide.run env (.integral .ieee .ieee .trunc .single)) n1 x x x
    let a := FPBits.signOp false t
    let p := siteValue₂ 32 (arithRun env .mul .single) n2 a c
    let g := siteValue₃ 32 (FPWide.run env (.integral .ieee .ieee .floor .single)) n3 p p p
    let q : Value 32 := shift BitVec.sshiftRight x (.val 31#32)
    let m : Value 64 := Op.xor.eval (mergeStep 32 (truncateFP false (siteValue₃ 32 (FPWide.run env (.fma .single)) n4 g d a))
        (resizeVal false (truncateFP false g : Value 32)))
      (mergeStep 32 q (resizeVal false q))
    Refines (truncateFP (w := 64) true x)
      (mergeStep 32 (Overflow.usub.eval (extractBits (0 * 32) m) q).1
        (resizeVal false (Carry.usub.eval (extractBits (1 * 32) m) q (Overflow.usub.eval (extractBits (0 * 32) m) q).2).1) : Value 64) := by
  intro t a p g q m
  obtain ⟨k, h⟩ := signed_site hc (w := 64) (by decide) (by decide) x env n1 n2 n3 n4
  rwa [anyext_same] at h

/-- A conversion of poison permits each result. -/
theorem poison_site {v w : Nat} (sg : Bool) (r : Value w) : Refines (convert sg (.poison : Value v)) r := by
  rw [FPConvert.convert_poison]; trivial

theorem poison_anyext {v w u : Nat} (sg : Bool) (k : BitVec u) (r : Value u) : Refines (anyext (convert sg (.poison : Value v) : Value w) k) r := by
  rw [FPConvert.convert_poison]; trivial

/-! ## G_SITOFP to binary16 through binary32 -/

theorem round_signed (f : FPFormat) (s : Bool) (a b : Nat) : f.round s a b = (if s then 2 ^ (f.width - 1) else 0) + f.round false a b := by
  rw [FPFormat.round_eq, FPFormat.round_eq, show f.roundBits s a b = f.roundBits false a b from rfl]
  simp

private theorem cast_pattern (s : Bool) {p : Nat} (fin : p < 255 * 2 ^ 23) :
    castValue .single .half (pattern .single s p) = FPFormat.half.round s (FPFormat.single.magUnits p * FPFormat.half.one) FPFormat.single.one := by
  have lt : p < FPFormat.single.top * 2 ^ FPFormat.single.frac := fin
  obtain ⟨e, n, i, sg, u⟩ := pattern_facts (.inl rfl) s lt
  have small : pattern .single s p < 2 ^ 32 := by rw [← e]; exact (BitVec.ofNat 32 _).isLt
  rw [castValue_round (by decide) (by decide) (by decide) small (by
    cases s <;> simp only [pattern, FPFormat.exponent, FPFormat.top, FPFormat.single, Nat.reducePow, Nat.reduceSub, ite_true, ite_false, Bool.false_eq_true] at small ⊢ <;> omega), sg, u]
  cases s <;> rfl

theorem half_signed {i : Int} (le : i.natAbs ≤ 2 ^ 64) :
    castValue .single .half (fromInteger 32 i).toNat = (fromInteger 16 i).toNat := by
  have step : ∀ j : Int, j.natAbs ≤ 2 ^ 64 → castValue .single .half (fromInteger 32 j).toNat =
      FPFormat.half.round (decide (j < 0)) (FPFormat.single.magUnits (bits j.natAbs) * FPFormat.half.one) FPFormat.single.one := by
    intro j le
    obtain ⟨e, fin⟩ := integer_single le
    have lt : bits j.natAbs < FPFormat.single.top * 2 ^ FPFormat.single.frac := fin
    rw [e]
    exact (congrArg _ (pattern_facts (.inl rfl) _ lt).1).trans (cast_pattern _ fin)
  have last : ∀ j : Int, (fromInteger 16 j).toNat = FPFormat.half.round (decide (j < 0)) (j.natAbs * scale 16) 1 := by
    intro j
    rw [FPConvert.fromInteger_eq (.inl rfl)]
    exact pack_round (f := .half) (by decide) _ _ 1
  have h := half_integer (i := i.natAbs) (by omega)
  rw [step _ (by rwa [Int.natAbs_natCast]), last, Int.natAbs_natCast, show decide ((i.natAbs : Int) < 0) = false by simp] at h
  rw [step i le, last, round_signed, h, ← round_signed]

/-- G_SITOFP from 64 bits to binary16 through binary32. -/
theorem signed_half_site (env : FPEnv) (n : Nat) (x : BitVec 64) :
    siteValue 16 (castRun env ⟨"f32", 32, 23⟩ ⟨"f16", 16, 10⟩) n (convert (w := 32) true (.val x)) = convert true (.val x) := by
  have le : x.toInt.natAbs ≤ 2 ^ 64 := by have := x.isLt; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  change siteValue 16 _ _ (.val (fromInteger 32 x.toInt)) = .val (fromInteger 16 x.toInt)
  change siteValue 16 (castRun env .single .half) _ _ = _
  rw [siteValue, castRun, (nan_single _).symm.trans (scaled_zero le).1, ite_eq_right (by decide), half_signed le,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The operand of a conversion from a narrow signed integer. -/
theorem convert_extended {v w u : Nat} (le : v ≤ w) (x : BitVec v) : (convert true (.val (x.signExtend w)) : Value u) = convert true (.val x) := by
  simp only [convert, ite_true, BitVec.toInt_signExtend_of_le le]

/-! ## Tactics -/

/-- The value of a lowered conversion from an integer of 64 bits with a defined operand. -/
macro "integer_values" "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (disch := decide) only [Nat.reduceMul, extractBits_val, BitVec.ushiftRight_zero, low_eq, low_shift, BitVec.ofNat_eq_ofNat,
    lead_site, sign_lead_site, uitofp64_site, sitofp64_site, itofp64_site, half_site, signed_half_site, $facts,*])

/-- Two results of 16 bits in one register. -/
macro "packed_values" : tactic => `(tactic|
  simp (disch := decide) only [FPConvert.convert_val, resizeVal, Bool.false_eq_true, ite_false, Op.eval, bor, strict_val, shift_val, extractBits_val,
    BitVec.reduceToNat, BitVec.ushiftRight_zero, pack_low, pack_high, narrow_wide, Nat.reduceMul])

/-- The lowering of a conversion from a number to an integer. -/
macro "wide_integer_site" : tactic => `(tactic| first
  | exact wide_site64 (.inl rfl) single_constants (fun h => absurd h (by decide)) _ _ _ _ _ _
  | exact wide_site64 (.inr rfl) double_constants (fun _ => rfl) _ _ _ _ _ _
  | exact wide_site (.inl rfl) single_constants (fun h => absurd h (by decide)) (by decide) (by decide) _ _ _ _ _ _
  | exact wide_site (.inr rfl) double_constants (fun _ => rfl) (by decide) (by decide) _ _ _ _ _ _
  | exact signed_site64 single_constants _ _ _ _ _ _
  | exact signed_site single_constants (by decide) (by decide) _ _ _ _ _ _)

/-- The operand of the conversion is poison. -/
macro "poison_operand" : tactic => `(tactic| first
  | exact poison_site _ _
  | exact ⟨0, poison_anyext _ _ _⟩
  | (simp only [resizeVal]; first | exact poison_site _ _ | exact ⟨0, poison_anyext _ _ _⟩))

/-- The result of the steps before is the term of the claim. -/
macro "integer_result" : tactic => `(tactic| first
  | (with_reducible first | exact Refines.refl _ | exact ⟨_, Refines.refl _⟩)
  | (packed_values; with_reducible first | exact Refines.refl _ | exact ⟨_, Refines.refl _⟩))

end WideConvert
end GMIR
