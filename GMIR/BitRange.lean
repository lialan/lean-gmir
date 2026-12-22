import GMIR.BitOps

/-!
Bit fields with an offset and a size from registers (Phase 2.7, B2).

`G_UBFX` and `G_SBFX` read the offset and the size from registers. The pin gives
the range of the operands and no result outside it (GenericOpcode.md, G_SBFX and
G_UBFX; GenericOpcodes.td, "Bitfield extraction"):

    0 <= lsb < lsb + width <= source bitwidth, where all values are unsigned

`dynamicField` is `bitField` in this range and poison outside it. The range uses
natural numbers, so the sum cannot wrap in the type of the operands. A size of
zero is outside the range. The poison result is one reading of the pin. In the
other reading, `fieldRuns` is the condition that there is no undefined behavior.
A function verdict must hold for both (GMIR/Reading.lean).
-/

namespace GMIR

/-- The range that the pin gives for the offset `o` and the size `s` in a source of `w` bits. -/
def fieldRange (w o s : Nat) : Bool := decide (0 < s) && decide (o + s ≤ w)

theorem fieldRange_iff {w o s : Nat} : fieldRange w o s = true ↔ o < o + s ∧ o + s ≤ w := by
  simp [fieldRange]

def dynamicField {w v : Nat} (signed : Bool) (a : Value w) : Value v → Value v → Value w
  | .val o, .val s => if fieldRange w o.toNat s.toNat then bitField signed o.toNat s.toNat a else .poison
  | _, _ => .poison

/-- The operands are defined and in the range. A poison operand can be each value, so the answer is no. -/
def fieldRuns {v : Nat} (w : Nat) : Value v → Value v → Bool
  | .val o, .val s => fieldRange w o.toNat s.toNat
  | _, _ => false

theorem fieldRuns_mono {w v : Nat} {o o' s s' : Value v} (ho : Refines o o') (hs : Refines s s')
    (h : fieldRuns w o s = true) : fieldRuns w o' s' = true := by
  cases o <;> cases s <;> cases o' <;> cases s' <;> simp_all [fieldRuns, Refines]

section
variable {w v : Nat}

theorem dynamicField_source (signed : Bool) (o s : Value v) :
    dynamicField signed (.poison : Value w) o s = .poison := by
  cases o <;> cases s <;> simp [dynamicField, bitField]

theorem dynamicField_offset (signed : Bool) (a : Value w) (s : Value v) :
    dynamicField signed a .poison s = .poison := by cases s <;> rfl

theorem dynamicField_size (signed : Bool) (a : Value w) (o : Value v) :
    dynamicField signed a o .poison = .poison := by cases o <;> rfl

/-- In the range, the form with registers is the form with literals. -/
theorem dynamicField_eq (signed : Bool) (a : Value w) (o s : BitVec v)
    (h : fieldRange w o.toNat s.toNat = true) :
    dynamicField signed a (.val o) (.val s) = bitField signed o.toNat s.toNat a := by
  simp [dynamicField, h]

/-- Outside the range there is no result, for each source value. -/
theorem dynamicField_out (signed : Bool) (a : Value w) (o s : BitVec v)
    (h : fieldRange w o.toNat s.toNat = false) :
    dynamicField signed a (.val o) (.val s) = .poison := by
  simp [dynamicField, h]

/-- Bit `i` of a field in the range. Above the field it is the top bit of the field or zero. -/
theorem bitField_bit (signed : Bool) (o s : Nat) (x : BitVec w) (h : fieldRange w o s = true) :
    ∃ y, bitField signed o s (.val x) = .val y ∧ ∀ i, i < w →
      y.getLsbD i = if i < s then x.getLsbD (o + i) else signed && x.getLsbD (o + s - 1) := by
  obtain ⟨pos, fits⟩ := fieldRange_iff.1 h
  refine ⟨_, rfl, fun i hi => ?_⟩
  cases signed
  · by_cases l : i < s <;> simp [l, hi]
  · have e : o + (s - 1) = o + s - 1 := by omega
    have p : 0 < s := by omega
    have key : (BitVec.signExtend w (BitVec.setWidth s (x >>> o))).getLsbD i =
        if i < s then x.getLsbD (o + i) else x.getLsbD (o + s - 1) := by
      rw [BitVec.getLsbD_signExtend, BitVec.msb_setWidth, decide_eq_true hi, decide_eq_true p,
        Bool.true_and, Bool.true_and]
      by_cases l : i < s
      · rw [ite_eq_left l, ite_eq_left l, BitVec.getLsbD_setWidth, decide_eq_true l, Bool.true_and,
          BitVec.getLsbD_ushiftRight]
      · rw [ite_eq_right l, ite_eq_right l, BitVec.getLsbD_ushiftRight, e]
    change (BitVec.signExtend w (BitVec.setWidth s (x >>> o))).getLsbD i = _
    rw [key, Bool.true_and]

end

end GMIR
