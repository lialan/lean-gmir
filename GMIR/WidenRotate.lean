import GMIR.Choices

namespace GMIR

/-- A mask restricted to the original width discards every arbitrary fill bit. -/
theorem maskedAnyExt {n m : Nat} (a : Value n) (fill : BitVec m) (mask : BitVec n) :
    band (anyext a fill) (.val (mask.setWidth m)) =
      band (resizeVal false a) (.val (mask.setWidth m)) := by
  cases a <;> simp [band, strict, anyext, resizeVal]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < n
  · simp [hi, h]
  · simp [hi, h, BitVec.getLsbD_of_ge mask i (Nat.le_of_not_lt h)]

/-- A power-of-two rotate only reads the low bits of its count. -/
theorem rotateAnyExt {k n m : Nat} (h : k ≤ n) (left : Bool) (x : Value (2^k))
    (a : Value n) (fill : BitVec m) :
    rotate left x (anyext a fill) = rotate left x (resizeVal (w := m) false a) := by
  cases x <;> cases a <;> simp only [rotate, anyext, resizeVal, Value.val.injEq]
  rename_i x a
  have low : (a.setWidth m ||| (fill &&& ~~~((BitVec.allOnes n).setWidth m))).setWidth k =
      (a.setWidth m).setWidth k := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show i < n by omega]
  have eq := congrArg BitVec.toNat low
  simp only [BitVec.toNat_setWidth] at eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases left <;> simp only [Bool.false_eq_true, ite_false, ite_true,
    BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft, BitVec.toNat_setWidth, eq]

def repeatLow (w : Nat) (x : BitVec 32) :=
  (x &&& (BitVec.allOnes w).setWidth 32) ||| (x <<< w)

def repeatWord (w : Nat) (x : BitVec 32) :=
  repeatLow 16 (if w = 8 then repeatLow 8 x else x)

private theorem repeated (x : BitVec 32) (w i : Nat) (hw : w = 8 ∨ w = 16)
    (hi : i < 2*w) :
    (repeatLow w x).getLsbD i = x.getLsbD (i % w) := by
  have h32 : i < 32 := by omega
  unfold repeatLow
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_allOnes, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
  by_cases h : i < w
  · simp [h32, h, Nat.mod_eq_of_lt h]
  · simp [h32, h, show i - w < 32 by omega, show i % w = i - w by rcases hw with rfl|rfl <;> omega]

private theorem lowAmount (a : BitVec 32) (fill : BitVec 64) :
    ((a.setWidth 64 ||| (fill &&& ~~~((BitVec.allOnes 32).setWidth 64))).toNat % 32)
      = a.toNat % 32 := by
  have h : (a.setWidth 64 ||| (fill &&& ~~~((BitVec.allOnes 32).setWidth 64))).setWidth 5 =
      a.setWidth 5 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show i < 32 by omega]
  simpa only [BitVec.toNat_setWidth] using congrArg BitVec.toNat h

private theorem wordBit (x : BitVec 32) (w i : Nat) (hw : w = 8 ∨ w = 16)
    (hi : i < 32) : (repeatWord w x).getLsbD i = x.getLsbD (i % w) := by
  unfold repeatWord
  rw [repeated _ 16 _ (.inr rfl) hi]
  rcases hw with rfl | rfl
  · rw [ite_eq_left rfl, repeated _ 8 _ (.inl rfl) (by omega), Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16)]
  · rfl

private theorem lowRotate (x a : BitVec 32) (fill : BitVec 64) (w : Nat)
    (hw : w = 8 ∨ w = 16) (left : Bool) :
    let b := if left then 0 - a else a
    ((repeatWord w x).rotateRight
      (b.setWidth 64 ||| (fill &&& ~~~((BitVec.allOnes 32).setWidth 64))).toNat).setWidth w =
      if left then (x.setWidth w).rotateLeft (a.setWidth w).toNat
      else (x.setWidth w).rotateRight (a.setWidth w).toNat := by
  have neg : (0 - a).toNat = (2^32 - a.toNat) % 2^32 := by simp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases left <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft, lowAmount, neg,
      BitVec.toNat_setWidth, hi, show i < 32 by omega, decide_true, Bool.true_and] <;>
    split <;> rw [wordBit _ _ _ hw (by omega)] <;> split <;>
    rcases hw with rfl | rfl <;>
    rw [decide_eq_true (by omega), Bool.true_and] <;> congr 1 <;> omega

def duplicate (w : Nat) (x : Value 32) : Value 32 :=
  bor (band x (.val ((BitVec.allOnes w).setWidth 32)))
    (shift (· <<< ·) x (.val (BitVec.ofNat 64 w)))

/-- For each target choice, match the sole observable source ANYEXT result. -/
theorem widenRotate (w : Nat) (hw : w = 8 ∨ w = 16) (left : Bool)
    (x a : Value 32) (fill : BitVec 64) :
    ∃ src : BitVec 32, Refines
      (anyext (rotate left (resizeVal false x : Value w) (resizeVal false a : Value w)) src)
      (rotate false (duplicate 16 (if w = 8 then duplicate 8 x else x))
        (anyext (if left then sub (.val 0) a else a) fill)) := by
  cases x with
  | poison => exact ⟨0, trivial⟩
  | val x =>
    cases a with
    | poison => exact ⟨0, trivial⟩
    | val a =>
      have h := lowRotate x a fill w hw left
      rcases hw with rfl | rfl <;> cases left <;>
        simp [repeatWord, repeatLow, resizeVal, rotate, anyext, duplicate, band, sub,
          strict, bor, shift, Refines] at h ⊢ <;>
        rw [← h] <;>
        exact (extendTruncated _ _).imp (fun _ he => Value.val.inj he)

theorem truncateRotate (w : Nat) (hw : w = 8 ∨ w = 16) (left : Bool)
    (x a : Value 32) (fill : BitVec 64) :
    Refines (rotate left (resizeVal false x : Value w) (resizeVal false a : Value w))
      (resizeVal false (rotate false (duplicate 16 (if w = 8 then duplicate 8 x else x))
        (anyext (if left then sub (.val 0) a else a) fill))) := by
  cases x with
  | poison => trivial
  | val x =>
    cases a with
    | poison => trivial
    | val a =>
      have h := lowRotate x a fill w hw left
      rcases hw with rfl | rfl <;> cases left <;>
        simp [repeatWord, repeatLow, resizeVal, rotate, anyext, duplicate, band, sub,
          strict, bor, shift, Refines] at h ⊢ <;> exact h.symm

end GMIR
