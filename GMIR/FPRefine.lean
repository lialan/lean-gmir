import GMIR.Region

namespace GMIR.FPBits

open FloatingFold

/-- The exponent and sign are fixed. The fraction can vary freely. -/
theorem normalBits (x : Value 32) (mask : Nat) :
    Refines (classify mask (bor (band x (.val 0x7fffff)) (.val 0x3f800000)))
      (.val (BitVec.ofBool (256 &&& mask != 0))) := by
  cases x with
  | poison => trivial
  | val x =>
    let y := (x &&& 0x7fffff) ||| 0x3f800000
    have bounds : 1065353216 ≤ y.toNat ∧ y.toNat < 1073741824 := by
      rw [show y = (x &&& 0x7fffff) ||| 0x3f800000 from rfl, BitVec.toNat_or, BitVec.toNat_and]
      change 1065353216 ≤ (x.toNat &&& 8388607) ||| 1065353216 ∧ _
      refine ⟨Nat.right_le_or, Nat.lt_of_le_of_lt Nat.or_le_add ?_⟩
      change (x.toNat &&& 8388607) + 1065353216 < 1073741824
      have := Nat.and_le_right (n := x.toNat) (m := 8388607)
      omega
    have hm : magnitude y = y.toNat := Nat.mod_eq_of_lt (by omega)
    have hs : y.msb = false := by rw [BitVec.msb_eq_false_iff_two_mul_lt]; omega
    have hc : classBit y = 256 := by
      simp [classBit, hm, hs]
      repeat' first | omega | split
    change BitVec.ofBool (classBit y &&& mask != 0) = _
    rw [hc]

/-- Once the result fits in i8, widening the conversion cannot saturate
    and the low byte is unchanged. -/
private theorem widened (s : Bool) (n : Int)
    (h : (if s then (sat 8 s n).toInt else ((sat 8 s n).toNat : Int)) = n) :
    (if s then (sat 16 s n).toInt else ((sat 16 s n).toNat : Int)) = n ∧
      sat 8 s n = (sat 16 s n).setWidth 8 := by
  have lo := BitVec.le_toInt (sat 8 s n)
  have hi := BitVec.toInt_lt (x := sat 8 s n)
  have u := (sat 8 s n).isLt
  cases s
  · have hn : 0 ≤ n ∧ n < 256 := by simp at h; omega
    simp [sat, Int.max_eq_right, Int.min_eq_left, show n ≤ 255 by omega, hn.1,
      show n ≤ 65535 by omega]
    constructor
    · omega
    · apply BitVec.eq_of_toNat_eq
      simp
      omega
  · have hn : -128 ≤ n ∧ n < 128 := by simp at h; omega
    simp [sat, Int.max_eq_right, Int.min_eq_left, show n ≤ 127 by omega, hn.1,
      show n ≤ 32767 by omega, show -32768 ≤ n by omega, Int.bmod_def]
    constructor
    · split <;> omega
    · apply BitVec.eq_of_toNat_eq
      simp
      omega

theorem narrowHalf (s : Bool) (x : Value 16) :
    Refines (truncateFP s x : Value 8) (resizeVal false (truncateFP s x : Value 16)) := by
  cases x with
  | poison => trivial
  | val x =>
    by_cases h : nan x
    · cases s <;> simp [truncateFP, truncateFP.generic, integer, h, Refines]
    by_cases hi : inf x
    · cases s <;> cases hs : x.msb <;>
        simp [truncateFP, truncateFP.generic, integer, h, toInt, hi, signed, hs] <;> trivial
    have eq : toInt 16 0 x = toInt 8 0 x := by simp [toInt, hi]
    have step (n : Int) := widened s n
    by_cases fits : (if s then (sat 8 s (toInt 8 0 x)).toInt else
      ((sat 8 s (toInt 8 0 x)).toNat : Int)) = toInt 8 0 x
    · obtain ⟨hw, he⟩ := step _ fits
      cases s <;> simp at fits hw <;>
        simp [truncateFP, truncateFP.generic, integer, h, eq, fits, hw] <;> exact he
    · cases s <;> simp at fits <;>
        simp [truncateFP, truncateFP.generic, integer, h, eq, fits, Refines]

end GMIR.FPBits
