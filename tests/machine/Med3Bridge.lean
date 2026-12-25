import GMIR.AMDGPUMed3
import Lean.Util.CollectAxioms
import RjIsa.Logic.Cdna5.Auto.Lanes
import RjIsa.Exec.Families.Cdna5.Gen.VintAlu

/-! Check the defined result bits, without DPP, packing or source modifiers.
The pre-selection model does not execute a wave or select an encoding. -/
namespace Med3Bridge
open GMIR GMIR.AMDGPUGMIR RjArith.Int RjArith.Int.ArithBits
open RjIsa.Logic.Cdna5.Auto RjIsa.Exec.Families.Cdna5.Gen.VintAlu

/-- The True16 descriptors use the unpacked three-input kernel. -/
theorem true16_entry (s : Bool) :
    (if s then c831 else c832).shape =
      .int16 (RjArith.Api.IntegerArith.vop3 32 RjArith.Frame.instructionFlags false
        (Int16Ternary.ternary .median s false))
        [.bit .clamp 1 RjArith.aluClamp, .bit .opsel 8 RjArith.aluHighD,
         .bit .opsel 1 RjArith.aluHighA, .bit .opsel 2 RjArith.aluHighB,
         .bit .opsel 4 RjArith.aluHighC] 3 false false (.dst 0) (.src 0) (.src 1) (.src 2) := by
  cases s <;> rfl

private theorem widen_unsigned (x : BitVec 16) :
    (Int16.widen false x).toInt = x.toNat :=
  BitVec.toInt_setWidth'_of_lt (by decide : 16 < 64) (x := x)

private theorem narrow (s : Bool) (x : BitVec 16) (y : BitVec 64)
    (h : (Int16.widen s x).toInt = y.toInt) : x = y.setWidth 16 := by
  rw [← BitVec.eq_of_toInt_eq h]
  cases s <;> ext i hi <;> simp [Int16.widen, BitVec.getElem_signExtend, hi, show i < 64 by omega]

theorem half (s : Bool) (a b c : BitVec 16) :
    median s (.val a) (.val b) (.val c) =
      .val (Int16Ternary.element .median s false false a b c) := by
  cases s <;> apply congrArg GMIR.Value.val <;> unfold Int16Ternary.element
  · have lo (x y : BitVec 64) : (sminimum x y).toInt = min y.toInt x.toInt := smin_toInt y x
    have hi (x y : BitVec 64) : (smaximum x y).toInt = max x.toInt y.toInt := smax_toInt x y
    apply narrow false
    simp only [Int16Ternary.value, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      lo, hi, widen_unsigned, umin_toNat, umax_toNat]
    omega
  · apply narrow true
    simp only [Int16Ternary.value, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      sminimum, smaximum, Int16.widen, BitVec.toInt_signExtend_of_le (by decide : 16 ≤ 64),
      smin_toInt, smax_toInt]
    omega

private theorem bias (x : BitVec 32) :
    ((x ^^^ 0x80000000#32).toNat : Int) = x.toInt + 2^31 := by
  change ((x ^^^ BitVec.intMin 32).toNat : Int) = _
  have low : (x ^^^ BitVec.intMin 32).toNat % 2^31 = x.toNat % 2^31 := by
    rw [BitVec.toNat_xor, BitVec.toNat_intMin_of_pos (by decide), Nat.xor_mod_two_pow,
      Nat.mod_self, Nat.xor_zero]
  have high : (x ^^^ BitVec.intMin 32).msb = !x.msb := by
    rw [BitVec.msb_xor, BitVec.msb_intMin]
    simp
  rw [BitVec.toInt_eq_msb_cond]
  cases h : x.msb <;> rw [h] at high <;>
    simp only [Bool.not_false, Bool.not_true, BitVec.msb_eq_true_iff_two_mul_ge,
      BitVec.msb_eq_false_iff_two_mul_lt] at h high <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem word (s : Bool) (a b c : BitVec 32) :
    median s (.val a) (.val b) (.val c) =
      .val (if s then lane_med3_i32 a b c else lane_med3_u32 a b c) := by
  cases s <;> apply congrArg GMIR.Value.val
  · apply BitVec.eq_of_toNat_eq
    change _ = (umaximum (uminimum (umaximum (a ^^^ 0#32) (b ^^^ 0#32)) (c ^^^ 0#32))
      (uminimum (a ^^^ 0#32) (b ^^^ 0#32)) ^^^ 0#32).toNat
    simp only [BitVec.xor_zero, uminimum, umaximum, umin_toNat, umax_toNat]
    omega
  · apply (BitVec.xor_left_inj 0x80000000#32).mp
    apply BitVec.eq_of_toNat_eq
    let k := 0x80000000#32
    change _ = (umaximum (uminimum (umaximum (a ^^^ k) (b ^^^ k)) (c ^^^ k))
      (uminimum (a ^^^ k) (b ^^^ k)) ^^^ k ^^^ k).toNat
    simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, uminimum, umaximum,
      umin_toNat, umax_toNat, k]
    have ha := bias a
    have hb := bias b
    have hc := bias c
    apply Int.ofNat_inj.mp
    simp only [bias, smin_toInt, smax_toInt]
    omega

open Lean in
run_cmd do
  for name in [``true16_entry, ``half, ``word] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "untrusted axiom {ax} in {name}"

end Med3Bridge
