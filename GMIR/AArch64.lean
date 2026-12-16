import GMIR.BFloatLower
import GMIR.Legalizer

namespace GMIR.AArch64

/-- NaN choices for ordinary binary arithmetic on extended bf16 inputs.
    The profile allows either sign, default NaN and quieted operand payloads.
    The non-NaN result need not be computed to prove the rounding step. -/
inductive Arithmetic (x y : BitVec 16) : BitVec 32 → Prop where
  | number (z) (h : ¬FloatingFold.nan z) : Arithmetic x y z
  | preferred (s) : Arithmetic x y (BFloat.payload 0x7fc0 s)
  | left (s) : Arithmetic x y (BFloat.payload x s)
  | right (s) : Arithmetic x y (BFloat.payload y s)

theorem roundArithmetic (x y : BitVec 16) (z : BitVec 32) (h : Arithmetic x y z) :
    BFloat.truncate z = BFloat.roundBits z := by
  apply BFloat.arithmeticBits x y
  intro hn
  cases h with
  | number _ h => contradiction
  | preferred s => exact ⟨s, .inl rfl⟩
  | left s => exact ⟨s, .inr (.inl rfl)⟩
  | right s => exact ⟨s, .inr (.inr rfl)⟩

/-- Model a 64-bit GPR to scalar SIMD copy by the low lane of a 128-bit
    register. The unrelated upper bits cannot affect the return value. -/
def sqadd (a b : BitVec 128) : BitVec 64 :=
  sat 64 true ((a.setWidth 64).toInt + (b.setWidth 64).toInt)

theorem sqaddCopies (x y hiX hiY : BitVec 64) :
    Op.saddsat.eval (.val x) (.val y) = .val (sqadd (hiX ++ x) (hiY ++ y)) := by
  rw [sqadd, BitVec.setWidth_append_eq_right, BitVec.setWidth_append_eq_right]
  rfl

/-- An explicit target policy for a non-native v3i16 load at alignment 8.
    Each event records its relative offset, size and guaranteed alignment. -/
def loadEvents (offset size align : Nat) : List (Nat × Nat × Nat) :=
  if size = 6 ∧ align = 8 then
    [(offset,2,8), (offset+2,2,2), (offset+4,2,4)]
  else [(offset,size,align)]

theorem volatileSplit :
    loadEvents 0 6 8 = loadEvents 0 2 8 ++ loadEvents 2 2 2 ++ loadEvents 4 2 4 ∧
    loadEvents 0 6 8 ≠ loadEvents 0 8 8 ∧
    Legalizer.bytes [(0,2),(2,2),(4,2)] = Legalizer.bytes [(0,6)] := by decide

end GMIR.AArch64
