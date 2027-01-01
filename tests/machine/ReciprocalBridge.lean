import GMIR.DeviceReciprocal
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import RjArith.Amdgpu.Math.Models

/-! The reciprocal of `GMIR/DeviceReciprocal.lean` is the one of the rocjitsu model, for each operand.
`RjArith/Amdgpu/Math/RcpIflag.lean` uses this function for each lane of `V_RCP_IFLAG_F32` on gfx11 and gfx12. -/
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

open Lean
run_cmd do
  for ax in (← collectAxioms ``reciprocal) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end ReciprocalBridge
