import GMIR.AMDGPUIntrinsics
import RjIsa.Logic.Cdna5.Auto.ReadFirstLane
import Lean.Util.CollectAxioms

/-! Compare only successful reads. Hardware defaults on an empty EXEC and
index wrapping do not justify an intrinsic result in the partial model. -/
namespace IntrinsicBridge

open GMIR.AMDGPU GMIR.Machine RjIsa.Logic.Cdna5.Auto

def values (a : RjArith.Vgpr 32) (i : Lane) := some (a.lane i.val)

theorem first (e : BitVec 64) (lane : Lane) (a : RjArith.Vgpr 32) (v : Word)
    (h : WaveContext.readFirstLane ⟨e.setWidth 32, lane⟩ (values a) = some v) :
    a.lane (firstLane e) = v := by
  let c : WaveContext := ⟨e.setWidth 32, lane⟩
  rw [← firstActiveLane_eq]
  change a.lane (c.firstSource.getD 0) = _
  change c.firstSource.bind (c.read (values a)) = some v at h
  cases src : c.firstSource with
  | none => simp [src] at h
  | some index =>
    rw [src] at h
    obtain ⟨i, hi, _, _, hv⟩ := c.reachable (values a) index v h
    subst index
    exact Option.some.inj hv

theorem indexed (c : WaveContext) (a : RjArith.Vgpr 32) (indices : Lane → Option Word)
    (flags mode : BitVec 64) (valid : RjArith.Lane.noDppValidate flags mode = .ok ())
    (v : Word) (h : c.readLane (values a) indices = some v) :
    ∃ index, (∀ i, c.participates i → indices i = some index) ∧
      RjArith.Lane.readLane flags mode a index = .ok v := by
  obtain ⟨index, same, found⟩ := c.uniform _ _ _ h
  obtain ⟨i, hi, _, _, hv⟩ := c.reachable _ _ _ found
  refine ⟨index, same, ?_⟩
  unfold RjArith.Lane.readLane
  rw [valid, ← hi, Nat.mod_eq_of_lt i.isLt]
  exact congrArg Except.ok (Option.some.inj hv)

theorem leastActiveSource (c : WaveContext) (h : c.execMask ≠ 0) :
    c.execMask.getLsbD (c.firstSource.getD 0) = true ∧
    ∀ j < c.firstSource.getD 0, c.execMask.getLsbD j = false :=
  RjArith.Lane.firstActiveLane_spec c.execMask h

private def lanes (i : Lane) : Option Nat := some i.val

-- Same consumer, different participation. Selecting an inactive source,
-- changing the consumer, or supplying a divergent selector must fail closed.
example : WaveContext.readFirstLane ⟨10, 3⟩ lanes = some 1 := by decide
example : WaveContext.readFirstLane ⟨8, 3⟩ lanes = some 3 := by decide
example : WaveContext.readFirstLane ⟨10, 0⟩ lanes = none := by decide
example : WaveContext.readFirstLane ⟨10, 3⟩ (fun _ => (none : Option Nat)) = none := by decide
example : WaveContext.readLane ⟨10, 3⟩ lanes (fun _ => some 3) = some 3 := by decide
example : WaveContext.readLane ⟨10, 3⟩ lanes (fun _ => some 2) = none := by decide
example : WaveContext.readLane ⟨10, 3⟩ lanes (fun i => some (BitVec.ofNat 32 i.val)) = none := by decide
example : WaveContext.readLane ⟨1, 0⟩ lanes (fun _ => some 32) = none := by decide
example : WaveContext.readLane ⟨0, 0⟩ lanes (fun _ => some 0) = none := by decide

open Lean in
run_cmd do
  for name in [``first, ``indexed, ``leastActiveSource, ``WaveContext.empty, ``WaveContext.reachable,
      ``WaveContext.uniform, ``GMIR.AMDGPUGMIR.representable, ``GMIR.AMDGPUGMIR.workitem_steps,
      ``GMIR.AMDGPUGMIR.group_exact, ``GMIR.AMDGPUGMIR.group_steps] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "untrusted axiom {ax} in {name}"

end IntrinsicBridge
