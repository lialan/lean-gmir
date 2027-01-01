import GMIR.WideTruncate

/-!
The signed conversions between binary32 and an integer of 64 bits (`legalizeITOFP` and `legalizeFPTOI` in AMDGPULegalizerInfo.cpp).

`G_SITOFP` shifts the redundant sign bits out and then does the steps of `G_UITOFP` on a signed word. The sticky bit of a negative
number in two's complement is the sticky bit of its magnitude. `G_FPTOSI` from binary32 converts the magnitude and then applies the
sign.
-/

namespace GMIR
namespace WideConvert
open FloatingFold FPBits DivisionEstimate AMDGPUGMIR
set_option exponentiation.threshold 2100

/-! ## Binary32 numbers with a sign -/

/-- The bits of the rounded integer without the sign. -/
abbrev bits (n : Nat) : Nat := FPFormat.single.roundBits false (n * 2 ^ 149) 1

theorem round_sign (s : Bool) {a : Nat} (le : a ≤ 2 ^ 270) :
    FPFormat.single.round s a 1 = pattern .single s (FPFormat.single.roundBits false a 1) ∧ FPFormat.single.roundBits false a 1 < 255 * 2 ^ 23 := by
  have f := (round_finite (a := a) (b := 1) (by decide) (by omega)).2
  refine ⟨?_, f⟩
  rw [FPFormat.round_eq, show FPFormat.single.roundBits s a 1 = FPFormat.single.roundBits false a 1 from rfl, pattern,
    show FPFormat.single.top * 2 ^ FPFormat.single.frac = 255 * 2 ^ 23 by decide, Nat.min_eq_left (Nat.le_of_lt f)]

theorem small_units {n : Nat} (le : n ≤ 2 ^ 64) : n * 2 ^ 149 ≤ 2 ^ 270 := by
  have := Nat.mul_le_mul_right (2 ^ 149) le
  rw [← Nat.pow_add] at this
  exact Nat.le_trans this (Nat.pow_le_pow_right (by decide) (by decide))

theorem integer_single {i : Int} (le : i.natAbs ≤ 2 ^ 64) :
    fromInteger 32 i = BitVec.ofNat 32 (pattern .single (decide (i < 0)) (bits i.natAbs)) ∧ bits i.natAbs < 255 * 2 ^ 23 := by
  have r := round_sign (decide (i < 0)) (small_units le)
  refine ⟨?_, r.2⟩
  rw [FPConvert.fromInteger_eq (.inr (.inl rfl)), show scale 32 = 2 ^ 149 by decide +kernel, ← r.1]
  have p := pack_round (f := .single) (by decide) (decide (i < 0)) (i.natAbs * 2 ^ 149) 1
  apply BitVec.eq_of_toNat_eq
  refine p.trans ?_
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  rw [← p]
  exact BitVec.isLt _

theorem ldexp_pattern (s : Bool) {p j : Nat} (fin : p < 255 * 2 ^ 23) (small : j ≤ 4096) :
    nan (BitVec.ofNat 32 (pattern .single s p)) = false ∧ (FloatingFold.ldexp 1 (BitVec.ofNat 32 (pattern .single s p)) (j : Int)).1 =
      BitVec.ofNat 32 (if p = 0 then pattern .single s 0 else FPFormat.single.round s (FPFormat.single.magUnits p * 2 ^ j) 1) := by
  have lt : p < FPFormat.single.top * 2 ^ FPFormat.single.frac := fin
  obtain ⟨n, i, m, u, _⟩ := folded (.inl rfl) s lt
  have z : FloatingFold.zero (BitVec.ofNat FPFormat.single.width (pattern .single s p)) = (p == 0) := by
    rw [FloatingFold.zero, magnitude, (pattern_facts (.inl rfl) s lt).1]
    congr 1
    cases s <;>
      simp only [pattern, FPFormat.single, FPFormat.top, Nat.reducePow, Nat.reduceSub, Nat.reduceMul, ite_true, ite_false, Bool.false_eq_true] at lt ⊢ <;>
      omega
  have n : nan (BitVec.ofNat 32 (pattern .single s p)) = false := n
  have i : inf (BitVec.ofNat 32 (pattern .single s p)) = false := i
  have m : (BitVec.ofNat 32 (pattern .single s p)).msb = s := m
  have u : units (BitVec.ofNat 32 (pattern .single s p)) = FPFormat.single.magUnits p := u
  have z : FloatingFold.zero (BitVec.ofNat 32 (pattern .single s p)) = (p == 0) := z
  refine ⟨n, ?_⟩
  simp only [FloatingFold.ldexp, n, i, m, u, z, Bool.false_or, Bool.false_eq_true, ite_false]
  by_cases z : p = 0
  · subst z; rfl
  · rw [ite_eq_right z, ite_eq_right (by simpa using z), ite_eq_right (by omega), show min 4096 (j : Int).natAbs = j by omega, Nat.shiftLeft_eq]
    have r := pack_round (f := .single) (by decide) s (FPFormat.single.magUnits p * 2 ^ j) 1
    apply BitVec.eq_of_toNat_eq
    refine r.trans ?_
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    rw [← r]
    exact BitVec.isLt _

/-- The scaled word. -/
theorem scaled_word {i : Int} {j : Nat} (le : i.natAbs ≤ 2 ^ 32) (big : 2 ^ 23 ≤ i.natAbs) (hj : j ≤ 32) :
    nan (fromInteger 32 i) = false ∧
    (FloatingFold.ldexp 1 (fromInteger 32 i) (j : Int)).1 = BitVec.ofNat 32 (pattern .single (decide (i < 0)) (j * 2 ^ 23 + bits i.natAbs)) := by
  obtain ⟨e, fin⟩ := integer_single (i := i) (by omega)
  have bot : 2 ^ 149 ≤ FPFormat.single.magUnits (bits i.natAbs) := fl_ge (rep_pow 149) (Nat.le_mul_of_pos_left _ (by omega))
  have up : FPFormat.single.magUnits (bits i.natAbs) ≤ 2 ^ 181 :=
    fl_le (rep_pow 181) (by
      have := Nat.mul_le_mul_right (2 ^ 149) le
      rwa [← Nat.pow_add] at this)
  obtain ⟨n, l⟩ := ldexp_pattern (decide (i < 0)) fin (show j ≤ 4096 by omega)
  rw [e]
  refine ⟨n, l.trans ?_⟩
  generalize bits i.natAbs = p at *
  have z : p ≠ 0 := by
    intro z
    rw [z, show FPFormat.single.magUnits 0 = 0 by decide] at bot
    exact absurd bot (by decide +kernel)
  rw [ite_eq_right z]
  have s := roundBits_shift .single false (a := FPFormat.single.magUnits p) j
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by decide)) bot)
  have x := FPFormat.single.roundBits_exact false p (b := 1) (by decide)
  rw [Nat.mul_one] at x
  rw [x] at s
  have f := round_sign (decide (i < 0)) (a := FPFormat.single.magUnits p * 2 ^ j) (by
    refine Nat.le_trans (Nat.mul_le_mul up (Nat.pow_le_pow_right (show 0 < 2 by decide) hj)) ?_
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide))
  rw [f.1, s]
  rfl

/-- A scale by `2^0`. -/
theorem scaled_zero {i : Int} (le : i.natAbs ≤ 2 ^ 64) : nan (fromInteger 32 i) = false ∧ (FloatingFold.ldexp 1 (fromInteger 32 i) 0).1 = fromInteger 32 i := by
  obtain ⟨e, fin⟩ := integer_single le
  obtain ⟨n, l⟩ := ldexp_pattern (decide (i < 0)) fin (show 0 ≤ 4096 by decide)
  rw [e]
  refine ⟨n, l.trans ?_⟩
  split
  · next z => rw [z]
  · have x := FPFormat.single.roundBits_exact false (bits i.natAbs) (b := 1) (by decide)
    have g : FPFormat.single.magUnits (bits i.natAbs) ≤ 2 ^ 270 := by
      have := small_units le
      refine Nat.le_trans (fl_le (rep_pow 213) ?_) (Nat.pow_le_pow_right (by decide) (by decide))
      have := Nat.mul_le_mul_right (2 ^ 149) le
      rwa [← Nat.pow_add] at this
    rw [Nat.pow_zero, (round_sign _ (by rw [Nat.mul_one]; exact g)).1, x]

/-! ## G_SITOFP from 64 bits to binary32 -/

/-- The shift of the signed lowering: one less than the number of equal bits at the top, and at most 31 or 32 from the low word. -/
def signLead (x : BitVec 64) : BitVec 32 :=
  BitVec.ofNat 32 (if foldSign (up x) = 0#32 then (if (low x).msb = (up x).msb then 32 else 31) else (foldSign (up x)).clz.toNat - 1)

theorem foldSign_nat (x : BitVec 32) : (foldSign x).toNat = if 2 ^ 31 ≤ x.toNat then 2 ^ 32 - 1 - x.toNat else x.toNat := by
  rw [foldSign, BitVec.msb_eq_decide]
  by_cases c : 2 ^ 31 ≤ x.toNat
  · rw [ite_eq_left (by simpa using c), ite_eq_left c, BitVec.toNat_not]
  · rw [ite_eq_right (by simpa using c), ite_eq_right c]

/-- The range of the shifted magnitude. -/
theorem sign_normalized (x : BitVec 64) : (signLead x).toNat ≤ 32 ∧
    ((signLead x).toNat = 32 ∧ -(2 ^ 31 : Int) ≤ x.toInt ∧ x.toInt < 2 ^ 31 ∨
      2 ^ 62 ≤ x.toInt.natAbs * 2 ^ (signLead x).toNat ∧ x.toInt.natAbs * 2 ^ (signLead x).toNat ≤ 2 ^ 63 ∧
        (x.toInt.natAbs * 2 ^ (signLead x).toNat = 2 ^ 63 → x.toInt < 0)) := by
  have w := words_nat x
  have l := (low x).isLt
  have u := (up x).isLt
  have t := BitVec.toInt_eq_toNat_cond x
  have f := foldSign_nat (up x)
  by_cases z : foldSign (up x) = 0#32
  · have z' : (foldSign (up x)).toNat = 0 := by rw [z]; rfl
    rw [z'] at f
    rw [signLead, ite_eq_left z]
    by_cases m : (low x).msb = (up x).msb
    · rw [ite_eq_left m]
      refine ⟨by decide, .inl ⟨rfl, ?_⟩⟩
      rw [BitVec.msb_eq_decide, BitVec.msb_eq_decide, decide_eq_decide] at m
      split at f <;> omega
    · rw [ite_eq_right m]
      refine ⟨by decide, .inr ?_⟩
      rw [BitVec.msb_eq_decide, BitVec.msb_eq_decide, decide_eq_decide] at m
      rw [show (BitVec.ofNat 32 31).toNat = 31 from rfl]
      split at f <;> omega
  · have lo := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (x := foldSign (up x)) (by decide) z
    have hi := BitVec.toNat_lt_two_pow_sub_clz (x := foldSign (up x))
    have lt : (foldSign (up x)).clz.toNat < 32 := by
      have := BitVec.lt_def.1 ((BitVec.clz_lt_iff_ne_zero (x := foldSign (up x))).2 z)
      simpa using this
    have pos : (foldSign (up x)).clz.toNat ≠ 0 := by
      intro c
      rw [c] at lo
      split at f <;> omega
    rw [signLead, ite_eq_right z]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero pos
    rw [hk] at lo hi lt ⊢
    have e : (BitVec.ofNat 32 (k.succ - 1)).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [e]
    refine ⟨by omega, .inr ?_⟩
    have p := Nat.two_pow_pos k
    have a := Nat.mul_le_mul_right (2 ^ k) lo
    have b := Nat.mul_le_mul_right (2 ^ k) (Nat.succ_le_of_lt hi)
    rw [← Nat.pow_add, show 32 - 1 - k.succ + k = 30 by omega] at a
    rw [← Nat.pow_add, show 32 - k.succ + k = 31 by omega, Nat.succ_mul] at b
    have d := Nat.mul_lt_mul_of_pos_right l p
    have d' : 2 ^ 32 * 2 ^ k ≤ 2 ^ 32 * (2 ^ 31 - (foldSign (up x)).toNat * 2 ^ k) := Nat.mul_le_mul_left _ (by omega)
    by_cases s : 2 ^ 31 ≤ (up x).toNat
    · rw [ite_eq_left s] at f
      have n : x.toInt.natAbs = ((foldSign (up x)).toNat + 1) * 2 ^ 32 - (low x).toNat := by omega
      have neg : x.toInt < 0 := by omega
      rw [n, Nat.sub_mul, Nat.mul_right_comm, Nat.add_mul, Nat.one_mul]
      generalize (foldSign (up x)).toNat * 2 ^ k = A at *
      generalize (low x).toNat * 2 ^ k = B at *
      generalize 2 ^ k = K at *
      refine ⟨by omega, by omega, fun _ => neg⟩
    · rw [ite_eq_right s] at f
      have n : x.toInt.natAbs = (foldSign (up x)).toNat * 2 ^ 32 + (low x).toNat := by omega
      rw [n, Nat.add_mul, Nat.mul_right_comm]
      generalize (foldSign (up x)).toNat * 2 ^ k = A at *
      generalize (low x).toNat * 2 ^ k = B at *
      generalize 2 ^ k = K at *
      refine ⟨by omega, by omega, fun _ => by omega⟩

/-- The joined word of the shifted integer, as a signed number. -/
theorem joined_sign {x n : BitVec 64} {c : Nat} (e : n.toNat = x.toNat * 2 ^ c % 2 ^ 64)
    (lo : 2 ^ 62 ≤ x.toInt.natAbs * 2 ^ c) (hi : x.toInt.natAbs * 2 ^ c ≤ 2 ^ 63) (strict : x.toInt.natAbs * 2 ^ c = 2 ^ 63 → x.toInt < 0) :
    (joined n).toInt.natAbs = sticky (x.toInt.natAbs * 2 ^ c) ∧ ((joined n).toInt < 0 ↔ x.toInt < 0) := by
  have t := BitVec.toInt_eq_toNat_cond x
  have xl := x.isLt
  have j := joined_sticky n
  have jt := BitVec.toInt_eq_toNat_cond (joined n)
  have p := Nat.two_pow_pos c
  by_cases neg : x.toInt < 0
  · have a : x.toNat = 2 ^ 64 - x.toInt.natAbs := by omega
    have b : n.toNat = 2 ^ 64 - x.toInt.natAbs * 2 ^ c := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p)
      rw [e, a, Nat.sub_mul]
      have m : 2 ^ 64 * 2 ^ c = 2 ^ 64 * k + 2 ^ 64 := by rw [hk, Nat.mul_succ]
      rw [m]
      generalize x.toInt.natAbs * 2 ^ c = M at *
      omega
    rw [b] at j
    generalize x.toInt.natAbs * 2 ^ c = M at *
    have s : sticky (2 ^ 64 - M) = 2 ^ 32 - sticky M ∧ 2 ^ 30 ≤ sticky M ∧ sticky M ≤ 2 ^ 31 := by
      unfold sticky
      by_cases z : M % 2 ^ 32 = 0
      · rw [ite_eq_left z, ite_eq_left (by omega)]; omega
      · rw [ite_eq_right z, ite_eq_right (by omega)]; omega
    rw [s.1] at j
    generalize sticky M = S at *
    omega
  · have a : x.toNat = x.toInt.natAbs := by omega
    have b : n.toNat = x.toInt.natAbs * 2 ^ c := by
      rw [e, a, Nat.mod_eq_of_lt (by omega)]
    rw [b] at j
    have lt : x.toInt.natAbs * 2 ^ c < 2 ^ 63 := Nat.lt_of_le_of_ne hi fun h => neg (strict h)
    generalize x.toInt.natAbs * 2 ^ c = M at *
    have s : sticky M < 2 ^ 31 := by unfold sticky; split <;> omega
    omega

/-- G_SITOFP from 64 bits to binary32. -/
theorem sitofp64 (x : BitVec 64) :
    nan (fromInteger 32 (joined (x <<< (signLead x).toNat)).toInt) = false ∧
    (FloatingFold.ldexp 1 (fromInteger 32 (joined (x <<< (signLead x).toNat)).toInt) (32#32 - signLead x).toInt).1 = fromInteger 32 x.toInt := by
  obtain ⟨kl, r⟩ := sign_normalized x
  have e : (32#32 - signLead x).toInt = ((32 - (signLead x).toNat : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt] <;> rw [BitVec.toNat_sub] <;> simp <;> omega
  have n : (x <<< (signLead x).toNat).toNat = x.toNat * 2 ^ (signLead x).toNat % 2 ^ 64 := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have xl : x.toInt.natAbs ≤ 2 ^ 64 := by have := BitVec.toInt_eq_toNat_cond x; have := x.isLt; omega
  rw [e]
  rcases r with ⟨k, lo, hi⟩ | ⟨lo, hi, st⟩
  · have s : (joined (x <<< (signLead x).toNat)).toInt = x.toInt := by
      have j := joined_sticky (x <<< (signLead x).toNat)
      have jt := BitVec.toInt_eq_toNat_cond (joined (x <<< (signLead x).toNat))
      have t := BitVec.toInt_eq_toNat_cond x
      have xl := x.isLt
      rw [n] at j
      rw [show sticky (x.toNat * 2 ^ (signLead x).toNat % 2 ^ 64) = x.toNat % 2 ^ 32 by rw [k]; unfold sticky; split <;> omega] at j
      omega
    rw [s, k]
    exact scaled_zero xl
  · obtain ⟨a, sg⟩ := joined_sign n lo hi st
    have b := roundBits_word kl lo (by omega)
    rw [← a] at b
    have big : 2 ^ 23 ≤ (joined (x <<< (signLead x).toNat)).toInt.natAbs ∧ (joined (x <<< (signLead x).toNat)).toInt.natAbs ≤ 2 ^ 32 := by
      rw [a]; unfold sticky; split <;> omega
    obtain ⟨nn, l⟩ := scaled_word (i := (joined (x <<< (signLead x).toNat)).toInt) (j := 32 - (signLead x).toNat) big.2 big.1 (by omega)
    refine ⟨nn, l.trans ?_⟩
    rw [(integer_single xl).1, show decide ((joined (x <<< (signLead x).toNat)).toInt < 0) = decide (x.toInt < 0) by rw [decide_eq_decide]; exact sg]
    rw [show bits x.toInt.natAbs = (32 - (signLead x).toNat) * 2 ^ 23 + bits (joined (x <<< (signLead x).toNat)).toInt.natAbs from b]

theorem sign_lead_site (x : BitVec 64) :
    Op.umin.eval
      (Op.sub.eval (choose (compareVal .eq (Count.sign.eval (.val (up x)) : Value 32) (.val 31#32)) (.val 4294967295#32)
        (Op.add.eval (Count.sign.eval (.val (up x)) : Value 32) (.val 1#32))) (.val 1#32))
      (Op.add.eval (.val 32#32) (shift BitVec.sshiftRight (Op.xor.eval (.val (low x)) (.val (up x))) (.val 31#32))) =
      .val (signLead x) := by
  rw [signScan_select, signScan]
  have sh : (Op.add.eval (.val 32#32) (shift BitVec.sshiftRight (Op.xor.eval (.val (low x)) (.val (up x))) (.val 31#32)) : Value 32) =
      .val (if (low x).msb = (up x).msb then 32#32 else 31#32) := by
    have e : Op.xor.eval (.val (low x)) (.val (up x)) = .val (low x ^^^ up x) := rfl
    rw [e, shift_val _ _ _ (by decide)]
    simp only [Op.eval, add, strict_val]
    congr 1
    have m : (low x ^^^ up x).msb = ((low x).msb ^^ (up x).msb) := BitVec.msb_xor
    have s : (low x ^^^ up x).sshiftRight (31#32).toNat = if (low x ^^^ up x).msb then 4294967295#32 else 0#32 := by
      generalize low x ^^^ up x = z
      have := z.isLt
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond z, show (31#32).toNat = 31 from rfl]
      cases c : z.msb <;> rw [BitVec.msb_eq_decide] at c
      · have c := of_decide_eq_false c
        rw [show (if false = true then 4294967295#32 else 0#32).toInt = 0 from rfl]
        omega
      · have c := of_decide_eq_true c
        rw [show (if true = true then 4294967295#32 else 0#32).toInt = -1 from rfl]
        omega
    rw [s, m]
    cases (low x).msb <;> cases (up x).msb <;> decide
  rw [sh]
  simp only [scan, signLead, Op.eval, sub, strict]
  by_cases z : foldSign (up x) = 0#32
  · rw [z]
    by_cases m : (low x).msb = (up x).msb <;> simp [m]
  · have c : (foldSign (up x)).clz.toNat < 32 := by
      have := BitVec.lt_def.1 ((BitVec.clz_lt_iff_ne_zero (x := foldSign (up x))).2 z)
      simpa using this
    have pos : 1 ≤ (foldSign (up x)).clz.toNat := by
      refine Nat.pos_of_ne_zero fun c => ?_
      have lo := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (x := foldSign (up x)) (by decide) z
      have f := foldSign_nat (up x)
      rw [c] at lo
      split at f <;> omega
    simp only [Bool.false_eq_true, ite_false, beq_iff_eq, z, BitVec.setWidth_eq]
    congr 1
    have e : ((foldSign (up x)).clz - 1#32).toNat = (foldSign (up x)).clz.toNat - 1 := by
      rw [BitVec.toNat_sub, show (1#32).toNat = 1 from rfl]; omega
    have lt : ((foldSign (up x)).clz - 1#32).ult (if (low x).msb = (up x).msb then 32#32 else 31#32) = true := by
      rw [BitVec.ult_iff_lt, BitVec.lt_def, e]
      split <;> simp <;> omega
    rw [show (if foldSign (up x) = 0 then 4294967295 else (foldSign (up x)).clz) = (foldSign (up x)).clz from ite_eq_right z, lt, ite_eq_left rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact e

theorem sitofp64_site (x : BitVec 64) :
    scaleVal (convert true (Op.or.eval (extractBits 32 (shift (fun a b => a <<< b) (.val x) (.val (signLead x))))
        (Op.umin.eval (.val 1#32) (extractBits 0 (shift (fun a b => a <<< b) (.val x) (.val (signLead x)))))) : Value 32)
      (Op.sub.eval (.val 32#32) (.val (signLead x))) = convert (w := 32) true (.val x) := by
  have sh : shift (fun a b => a <<< b) (.val x) (.val (signLead x)) = .val (x <<< (signLead x).toNat) :=
    shift_val _ _ _ (by have := (sign_normalized x).1; omega)
  rw [sh]
  simp only [extractBits_val, BitVec.ushiftRight_zero, low_eq, low_shift, Op.eval, strict_val]
  obtain ⟨n, e⟩ := sitofp64 x
  change (Value.val (if nan (fromInteger 32 (joined (x <<< (signLead x).toNat)).toInt) = true then _ else
    (FloatingFold.ldexp 1 (fromInteger 32 (joined (x <<< (signLead x).toNat)).toInt) (32#32 - signLead x).toInt).1)) = _
  rw [n, ite_eq_right (by decide), e]
  rfl

/-! ## G_FPTOSI from binary32 to 64 bits -/

/-- G_FABS of a finite number. -/
theorem number_abs {v : Value 32} {s : Bool} {A : Nat} (h : Number .single v s A) : Number .single (FPBits.signOp false v) false A := by
  obtain ⟨m, rfl, lt, e⟩ := h
  refine ⟨m, ?_, lt, e⟩
  have lt' : m < 255 * 2 ^ 23 := lt
  change FPBits.signOp false (.val (BitVec.ofNat 32 (pattern .single s m))) = .val (BitVec.ofNat 32 (pattern .single false m))
  simp only [FPBits.signOp, Bool.false_eq_true, ite_false]
  congr 1
  have mask : ∀ x : BitVec 32, x &&& ~~~(BitVec.intMin 32) = (x.setWidth 31).setWidth 32 := by
    intro x
    exact mask_and 31 x _ (by decide)
  rw [mask]
  apply BitVec.eq_of_toNat_eq
  cases s <;>
    simp only [pattern, FPFormat.single, Nat.reduceSub, Nat.reducePow, BitVec.toNat_setWidth, BitVec.toNat_ofNat, ite_true, ite_false, Bool.false_eq_true] <;>
    omega

/-- All ones for a negative number. -/
def signs (x : BitVec 32) : BitVec 64 := if x.msb then BitVec.allOnes 64 else 0#64

theorem msb_number {x : BitVec 32} {s : Bool} {A : Nat} (h : Number .single (.val x) s A) : x.msb = s := by
  obtain ⟨m, e, lt, _⟩ := h
  cases e
  exact (folded (.inl rfl) s lt).2.2.1

theorem negate (s : Bool) (q : Nat) : (BitVec.ofInt 64 (integerOf false q) ^^^ (if s then BitVec.allOnes 64 else 0#64)) - (if s then BitVec.allOnes 64 else 0#64) =
    BitVec.ofInt 64 (integerOf s q) := by
  cases s with
  | false => simp [integerOf]
  | true =>
    simp only [ite_true, integerOf, Bool.false_eq_true, ite_false, BitVec.xor_allOnes]
    rw [show BitVec.allOnes 64 = -1#64 by decide, BitVec.sub_eq_add_neg, BitVec.neg_neg, ← BitVec.neg_eq_not_add, BitVec.ofInt_neg]

/-- The lowering of G_FPTOSI from binary32 to 64 bits: the words of the magnitude, and then the sign. -/
theorem signed_words {c d : Value 32} (hc : Constants .single c d) {w : Nat} (pos : 0 < w) (le : w ≤ 64) {x : BitVec 32} {r : BitVec w}
    (h : truncateFP (w := w) true (.val x) = .val r) (env : FPEnv) (n1 n2 n3 n4 : Nat) :
    let t := siteValue₃ 32 (FPWide.run env (.integral .ieee .ieee .trunc .single)) n1 (.val x) (.val x) (.val x)
    let a := FPBits.signOp false t
    let p := siteValue₂ 32 (arithRun env .mul .single) n2 a c
    let g := siteValue₃ 32 (FPWide.run env (.integral .ieee .ieee .floor .single)) n3 p p p
    ∃ lo hi : BitVec 32, truncateFP false (siteValue₃ 32 (FPWide.run env (.fma .single)) n4 g d a) = .val lo ∧ truncateFP false g = .val hi ∧
      (((lo.setWidth 64 ||| hi.setWidth 64 <<< 32) ^^^ signs x) - signs x).setWidth w = r := by
  intro t a p g
  obtain ⟨s, A, hx, range, rfl⟩ := truncate_defined (f := .single) (.inl rfl) pos h
  obtain ⟨ht, few⟩ := truncated (.inl rfl) hx (range_small pos le range) env n1
  have small : A / FPFormat.single.one ≤ 2 ^ 63 := by
    have top : (2 : Int) ^ (w - 1) ≤ 2 ^ 63 := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show w - 1 ≤ 63 by omega)
      have := Int.ofNat_le.2 this
      simpa using this
    cases s <;> simp only [InRange, integerOf, Bool.false_eq_true, ite_true, ite_false] at range <;> omega
  obtain ⟨lo, hi, e1, e2, e3⟩ := wide_words (.inl rfl) hc (sg := false) (fun h => absurd h (by decide)) (w := 64) (by decide) (by decide) (number_abs ht) few
    (by simp only [InRange, integerOf, Bool.false_eq_true, ite_false]; omega) env n2 n3 n4
  refine ⟨lo, hi, e1, e2, ?_⟩
  rw [BitVec.setWidth_eq] at e3
  rw [e3, signs, msb_number hx, negate]
  exact narrow_ofInt le _

end WideConvert
end GMIR
