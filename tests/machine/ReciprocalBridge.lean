import GMIR.DeviceReciprocal
import GMIR.FPFits
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import RjArith.Amdgpu.Math.RcpIflag

/-!
The reciprocal of `GMIR/DeviceReciprocal.lean` and the one of the rocjitsu model.

* `reciprocal`: the two functions are equal for each operand.
* `instruction`: each active lane of `V_RCP_IFLAG_F32` of gfx11 and gfx12, without an instruction modifier, has the value of
  `DeviceReciprocal.run` for each operand that is not a NaN. This is so in each floating-point mode. The model must run with an exact
  semantics, because its loose one divides with the host.

The equality is with the model and not with the device. The source of the model (math/rcp_model.h) says that it reproduces each
normalized reciprocal that was captured on a physical gfx1100 and a physical gfx1201.
-/
namespace ReciprocalBridge
open GMIR

set_option maxRecDepth 100000

theorem coefficients : DeviceReciprocal.rcpCoefficients = RjArith.Amdgpu.Math.Tables.rcpCoefficients := rfl
theorem offsets : DeviceReciprocal.rcpCorrectionOffsets = RjArith.Amdgpu.Math.Tables.rcpCorrectionOffsets := rfl
theorem corrections : DeviceReciprocal.rcpCorrections = RjArith.Amdgpu.Math.Tables.rcpCorrections := rfl

theorem polynomial : DeviceReciprocal.rcpPolynomial = RjArith.Amdgpu.Math.rcpPolynomial := by
  funext mantissa
  unfold DeviceReciprocal.rcpPolynomial RjArith.Amdgpu.Math.rcpPolynomial
  rw [coefficients]
  rfl

theorem bound (below : Nat → Bool) (steps : Nat) : ∀ first last,
    DeviceReciprocal.lowerBound below first last steps = RjArith.Amdgpu.Math.Fixed.lowerBound below first last steps := by
  induction steps with
  | zero => intros; rfl
  | succ steps next =>
    intro first last
    unfold DeviceReciprocal.lowerBound RjArith.Amdgpu.Math.Fixed.lowerBound
    simp only [next]

theorem normalized : DeviceReciprocal.rcpNormalizedBits = RjArith.Amdgpu.Math.rcpNormalizedBits := by
  funext mantissa
  unfold DeviceReciprocal.rcpNormalizedBits RjArith.Amdgpu.Math.rcpNormalizedBits
    DeviceReciprocal.correctBucketed RjArith.Amdgpu.Math.Fixed.correctBucketed
  simp only [polynomial, offsets, corrections, bound]
  rfl

theorem reciprocal : DeviceReciprocal.rcpF32Bits = RjArith.Amdgpu.Math.rcpF32Bits := by
  funext bits quiet
  unfold DeviceReciprocal.rcpF32Bits RjArith.Amdgpu.Math.rcpF32Bits
  rw [normalized]

/-! ## The instruction

`rcpIflagEntry (.rdna true)` is `V_RCP_IFLAG_F32` of gfx11, and `.rdna false` is the one of gfx12. LLVM selects the instruction
without ABS, NEG, OMOD, CLAMP, DPP and SDWA, so its control word is 0. -/

open RjArith RjArith.Amdgpu RjArith.Amdgpu.Math

/-- A number has a magnitude that is not above infinity. -/
theorem number {x : BitVec 32} (h : FloatingFold.nan x = false) : ¬ x &&& 0x7fffffff > (0x7f800000 : BitVec 32) := by
  rw [FPRound.nan_iff, decide_eq_false_iff_not] at h
  intro above
  apply h
  have m : (x &&& 0x7fffffff).toNat = x.toNat % 2 ^ 31 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 31
  have := BitVec.lt_def.mp above
  rw [m] at this
  exact this

theorem field (s m : BitVec 32) {e : Nat} (lo : 0 < e) (hi : e < 255) :
    (s ||| (BitVec.ofNat 32 e <<< 23) ||| (m &&& 0x7fffff)) &&& 0x7f800000 ≠ 0 := by
  intro z
  have all : e = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : i < 8
    · have b : ((s ||| (BitVec.ofNat 32 e <<< 23) ||| (m &&& 0x7fffff)) &&& 0x7f800000).getLsbD (i + 23) = false := by
        rw [z]; exact BitVec.getLsbD_zero
      have c : ∀ i < 8, (0x7f800000 : BitVec 32).getLsbD (i + 23) = true := by decide
      rw [BitVec.getLsbD_and, c i h, Bool.and_true, BitVec.getLsbD_or, BitVec.getLsbD_or, Bool.or_eq_false_iff,
        Bool.or_eq_false_iff, BitVec.getLsbD_shiftLeft] at b
      have b := b.1.2
      simp only [show i + 23 < 32 by omega, show ¬ i + 23 < 23 by omega, decide_true, decide_false, Bool.not_false, Bool.true_and,
        Nat.add_sub_cancel, BitVec.getLsbD_ofNat, show i < 32 by omega] at b
      rw [b, Nat.zero_testBit]
    · rw [Nat.zero_testBit, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi
        (Nat.le_trans (by decide : 255 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))))]
  omega

/-- A result with the exponent 0 is a zero. -/
theorem no_denormal {x : BitVec 32} (h : FloatingFold.nan x = false) (q : Bool)
    (z : Math.rcpF32Bits x q &&& 0x7f800000 = 0) : Math.rcpF32Bits x q &&& 0x80000000 = Math.rcpF32Bits x q := by
  have inf : ∀ s : BitVec 32, (s ||| 0x7f800000) &&& 0x7f800000 ≠ 0 := by
    intro s z
    have := congrArg (·.getLsbD 23) z
    simp at this
  revert z
  unfold Math.rcpF32Bits
  simp only [number h, ite_false]
  split
  · exact fun z => absurd z (inf _)
  split
  · intro; rw [BitVec.and_assoc, BitVec.and_self]
  split
  · intro; rw [BitVec.and_assoc, BitVec.and_self]
  split
  · exact fun z => absurd z (inf _)
  · exact fun z => absurd z (field _ _ (by omega) (by omega))

/-- The value of one lane. The modes of the function (denormals, IEEE, rounding, DX10_CLAMP) have no effect. -/
theorem lane {x : BitVec 32} (h : FloatingFold.nan x = false) (rdna3 : Bool) (g : GuestFp) :
    unaryExactValue .rcp rdna3 g 0 x = Math.rcpF32Bits x true := by
  have quiet : ∀ q, Math.rcpF32Bits x q = Math.rcpF32Bits x true := by
    intro q; unfold Math.rcpF32Bits; simp only [number h, ite_false]
  have isNaN : Fp.isNaNF32 x = false := decide_eq_false (number h)
  have omod : ((0 : BitVec 64) >>> 6 &&& 3).toNat = 0 := by decide
  have abs : ((0 : BitVec 64) &&& aluAbsA != 0) = false := by decide
  have neg : ((0 : BitVec 64) &&& aluNegA != 0) = false := by decide
  have clamp : ((0 : BitVec 64) &&& aluClamp != 0) = false := by decide
  have flushes : UnaryOp.rcp.flushes = true := rfl
  simp only [unaryExactValue, unaryExactOutput, abs, neg, clamp, omod, flushes, Bool.false_eq_true, ite_false, ite_true, isNaN,
    Bool.and_false, quiet, ne_eq, not_true_eq_false, Bool.false_and]
  split
  · next z => exact no_denormal h true (beq_iff_eq.mp z)
  · rfl

/-- Each active lane of each successful execution with an exact semantics has the value of `DeviceReciprocal.run`. -/
theorem instruction (rdna3 : Bool) {flags : BitVec 64} {exec : BitVec 32} {d a : Vgpr 32} {r : MathResult 32} (i : Fin 32) (n : Nat)
    (exact_ : isExact (resolveCompatibility flags semStrictWithFpStatus) = true)
    (runs : rcpIflagEntry (.rdna rdna3) flags 0 exec d a = .ok r) (active : exec[i.val] = true)
    (h : FloatingFold.nan a[i] = false) : r.d[i] = BitVec.ofNat 32 (DeviceReciprocal.run a[i].toNat n) := by
  have some : (exec == 0) = false := by
    rw [beq_eq_false_iff_ne]; rintro rfl; simp at active
  have value : BitVec.ofNat 32 (DeviceReciprocal.run a[i].toNat n) = Math.rcpF32Bits a[i] true := by
    simp only [DeviceReciprocal.run, BitVec.ofNat_toNat, BitVec.setWidth_eq, h, Bool.false_eq_true, ite_false, reciprocal]
  rw [value, ← lane h rdna3 (.ofFlags (resolveCompatibility flags semStrictWithFpStatus))]
  have high : ((0 : BitVec 64) >>> 32 != 0) = false := by decide
  have masked : ∀ m : BitVec 64, 0 &&& m = 0 := fun m => BitVec.zero_and
  unfold rcpIflagEntry rcpIflagEntryCore rcpIflagRdna rcpIflag at runs
  simp only [high, Bool.false_and, Bool.false_eq_true, ite_false, masked, some, ite_self, bind, Except.bind, pure,
    Except.pure] at runs
  split at runs
  · cases runs
  split at runs
  · cases runs
  injection runs with runs
  subst runs
  simp only [rcpIflagLanes, exact_, ite_true, Bool.not_false, Bool.and_true, Bool.true_or, Vgpr.mapExec, Fin.getElem_fin, Vector.getElem_ofFn, active]

open Lean
run_cmd do
  for ax in (← collectAxioms ``instruction) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end ReciprocalBridge
