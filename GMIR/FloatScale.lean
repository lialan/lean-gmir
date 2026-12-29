import GMIR.FloatingFold

namespace GMIR.FloatingFold

/-- Signed exponent of a finite binary value with the fraction in [0.5,1).
    Use zero for zero and the AMDGPU non-finite result. -/
def frexpExp {w : Nat} (x : BitVec w) : Int :=
  let m := FPBits.magnitude x
  let bias := 2^(w - fraction w - 2) - 1
  if m = 0 ∨ infinity w ≤ m then 0
  else if m < hidden w then (m.log2 : Int) + 2 - bias - fraction w
  else (m / hidden w : Nat) + (1 : Int) - bias

private theorem range {w : Nat} (x : BitVec w) (hw : w = 16 ∨ w = 32 ∨ w = 64) :
    -1073 ≤ frexpExp x ∧ frexpExp x ≤ 1024 := by
  unfold frexpExp
  dsimp only
  split
  · decide
  rename_i finite
  split
  · rename_i sub
    have h := (Nat.log2_lt (show FPBits.magnitude x ≠ 0 from fun h => finite (.inl h))).mpr
      (show FPBits.magnitude x < 2^fraction w from sub)
    rcases hw with rfl|rfl|rfl <;> simp [fraction] at * <;> omega
  · rcases hw with rfl|rfl|rfl <;> simp [infinity, hidden, fraction] at * <;> omega

/-- The fractional result is unchanged. Truncation and sign extension both
    coincide with encoding the exponent directly at the requested width. -/
theorem frexpResize (w mid dst : Nat) (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (hm : mid = dst ∨ mid = 16 ∨ mid = 32) (x fractionBits : BitVec w) :
    (fractionBits, BitVec.ofInt dst (frexpExp x)) =
      (fractionBits, (BitVec.ofInt mid (frexpExp x)).signExtend dst) := by
  rcases hm with rfl|hm
  · rw [BitVec.signExtend_eq]
  have h := range x hw
  rw [BitVec.signExtend, BitVec.toInt_ofInt, Int.bmod_eq_of_le]
  · rcases hm with rfl|rfl <;> omega
  · rcases hm with rfl|rfl <;> omega

/-- Non-finite inputs allow any exponent. A target NaN payload can be
    reused by the source, independently of the integer result width. -/
def frexpResult {w k : Nat} (x mant payload : BitVec w) (choice : BitVec k) :=
  (if nan x then payload else mant,
   if infinity w ≤ FPBits.magnitude x then choice else BitVec.ofInt k (frexpExp x))

theorem frexpChoice {w mid dst : Nat} (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (hm : mid = dst ∨ mid = 16 ∨ mid = 32)
    (x mant payload : BitVec w) (choice : BitVec mid) :
    frexpResult x mant payload (choice.signExtend dst) =
      Prod.map id (BitVec.signExtend dst) (frexpResult x mant payload choice) := by
  simp only [frexpResult, Prod.map, id_eq]
  by_cases h : infinity w ≤ FPBits.magnitude x <;> simp only [h, ite_true, ite_false]
  exact frexpResize w mid dst hw hm x _

theorem sextExponent {w mid dst : Nat} (x : BitVec w)
    (hw : w = 16 ∨ w = 32 ∨ w = 64) (hm : mid = 16 ∨ mid = 32) :
    (BitVec.ofInt mid (frexpExp x)).signExtend dst = BitVec.ofInt dst (frexpExp x) :=
  (congrArg Prod.snd (frexpResize w mid dst hw (.inr hm) x x)).symm

theorem truncExponent {w mid dst : Nat} (x : BitVec w)
    (hw : w = 16 ∨ w = 32 ∨ w = 64) (hm : mid = 16 ∨ mid = 32) (h : dst ≤ mid) :
    (BitVec.ofInt mid (frexpExp x)).setWidth dst = BitVec.ofInt dst (frexpExp x) := by
  rw [← BitVec.signExtend_eq_setWidth_of_le _ h, sextExponent x hw hm]

/-- Scaling depends on the signed value of the exponent. This includes
    NaNs, signed zeros, subnormals and the overflow paths of pack. -/
theorem extendScale (w k dst : Nat) (hk : k ≤ dst) (x : BitVec w) (e : BitVec k) :
    ldexp 0 x (e.signExtend dst).toInt = ldexp 0 x e.toInt := by
  rw [BitVec.toInt_signExtend_of_le hk]

/-- The model saturates the magnitude of the shift at 4096. Bounding
    the signed exponent to the i16 range leaves both the shift and sign intact. -/
private theorem ldexpClamp (rm : Nat) (x : BitVec w) (e : Int) :
    ldexp rm x (max (-32768) (min 32767 e)) = ldexp rm x e := by
  have mag : min 4096 (max (-32768) (min 32767 e)).natAbs = min 4096 e.natAbs := by omega
  have sign : max (-32768) (min 32767 e) < 0 ↔ e < 0 := by omega
  simp only [ldexp, mag, sign]

theorem ldexpNarrow (rm : Nat) (x : BitVec w) (e : BitVec 32) :
    ldexp rm x ((if (if e.slt 0xffff8000#32 then 0xffff8000#32 else e).slt 32767#32 then
      (if e.slt 0xffff8000#32 then 0xffff8000#32 else e) else 32767#32).setWidth 16).toInt =
      ldexp rm x e.toInt := by
  rw [← ldexpClamp rm x e.toInt]
  congr 1
  simp only [BitVec.slt, decide_eq_true_eq]
  split
  · simp_all
    omega
  · simp only [BitVec.reduceToInt] at *
    split
    · rw [← BitVec.signExtend_eq_setWidth_of_le _ (by decide), BitVec.toInt_signExtend_eq_toInt_bmod_of_le _ (by decide),
        Int.bmod_eq_of_le] <;> omega
    · simp
      omega
end GMIR.FloatingFold
