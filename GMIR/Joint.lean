import GMIR.Scalar

namespace GMIR

variable {w : Nat}

theorem subtractMask (x mask : BitVec w) : x - (mask &&& x) = x ^^^ (mask &&& x) := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  rw [BitVec.add_eq_or_of_and_eq_zero]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
    grind

def jointSource (x : Value 64) :=
  let m := band (.val 15) x
  (m, sub x m)

def jointTarget (x : Value 64) :=
  let m := band (.val 15) x
  (m, bxor x m)

theorem andSub (x : BitVec 64) :
    PairRefines (jointSource (.val x)) (jointTarget (.val x)) :=
  ⟨rfl, subtractMask x 15⟩

theorem swapped :
    let t := jointTarget (.val 17)
    ¬ PairRefines (jointSource (.val 17)) (t.2, t.1) := by
  simp [jointSource, jointTarget, PairRefines, Refines, sub, bxor, band, strict]

theorem sumAndCarry (x y : BitVec w) :
    PairRefines (add (.val x) (.val y), .val (BitVec.ofBool ((x + y).ult x)))
      (uaddo (.val x) (.val y)) := by
  constructor
  · exact Eq.refl (x + y)
  · change BitVec.ofBool ((x + y).ult x) = BitVec.ofBool (x.uaddOverflow y)
    simp [BitVec.ult, BitVec.uaddOverflow, BitVec.toNat_add]
    apply congrArg BitVec.ofBool
    simp only [decide_eq_decide]
    have hx := x.isLt
    have hy := y.isLt
    by_cases h : x.toNat + y.toNat < 2 ^ w
    · rw [Nat.mod_eq_of_lt h]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega

theorem splitFreeze :
    ¬ ∃ x : BitVec 8, PairRefines (freeze .poison x, freeze .poison x)
      (freeze .poison 0#8, freeze .poison 1#8) := by
  simp [PairRefines, Refines, freeze]

end GMIR
