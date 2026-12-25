import GMIR.PureExpansion
import GMIR.Machine.State

namespace GMIR.AMDGPUGMIR

/-- A shared entry word encodes every possible X coordinate. This is a
    workgroup coordinate, independent of the physical lane number. -/
def workitemX (word : Value 32) : Value 32 :=
  Op.and.eval word (.val 1023)

/-- AMDHSA and AMDPAL materialize the machine function's static LDS byte count. -/
def groupStaticSize (bytes : Nat) : Value 32 :=
  .val (BitVec.ofNat 32 bytes)

theorem workitem_range (x : BitVec 32) :
    workitemX (.val x) = .val (x.setWidth 10 |>.setWidth 32) := by
  apply congrArg Value.val
  change x &&& 1023 = _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 10 ≤ 32), BitVec.toNat_setWidth]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 10

theorem representable (x : BitVec 32) (hx : x.toNat < 1024) :
    workitemX (.val x) = .val x := by
  rw [workitem_range]
  apply congrArg Value.val
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

theorem group_exact (bytes : Nat) (h : bytes ≤ 327680) :
    ∃ word, groupStaticSize bytes = .val word ∧ word.toNat = bytes := by
  refine ⟨_, rfl, ?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem workitem_steps (input tmp dst : Nat) (_fresh : tmp ≠ dst ∧ tmp ≠ input ∧ dst ≠ input) :
    PureExpansion "llvm.amdgcn.workitem.id.x" 32 dst [tmp] (fun s => workitemX (s 32 input))
      [⟨32, tmp, .input input⟩, ⟨32, dst, .bin .and (.input tmp) (.lit 1023)⟩] := by
  constructor
  intro s
  let t := s.set 32 tmp (s 32 input)
  refine ⟨t.set 32 dst (workitemX (s 32 input)), ?_, Regs.set_same .., ?_⟩
  · simp [execInsts, Inst.exec, Expr.traps, Expr.eval, Regs.env, t, workitemX]
  · intro v i hi
    simp only [List.mem_singleton] at hi
    rw [Regs.set_other _ _ _ _ _ _ (by grind)]
    exact Regs.set_other _ _ _ _ _ _ (by grind)

theorem group_steps (bytes tmp dst : Nat) (_fresh : tmp ≠ dst) :
    PureExpansion "llvm.amdgcn.groupstaticsize" 32 dst [tmp] (fun _ => groupStaticSize bytes)
      [⟨32, tmp, .lit (BitVec.ofNat 32 bytes)⟩, ⟨32, dst, .input tmp⟩] := by
  constructor
  intro s
  let t := s.set 32 tmp (groupStaticSize bytes)
  refine ⟨t.set 32 dst (groupStaticSize bytes), ?_, Regs.set_same .., ?_⟩
  · simp [execInsts, Inst.exec, Expr.traps, Expr.eval, Regs.env, t, groupStaticSize]
  · intro v i hi
    simp only [List.mem_singleton] at hi
    rw [Regs.set_other _ _ _ _ _ _ (by grind)]
    exact Regs.set_other _ _ _ _ _ _ (by grind)

end GMIR.AMDGPUGMIR

namespace GMIR.AMDGPU

open Machine

/-- One dynamic instruction in one Wave32. The consumer is a hardware
    lane. A missing source value is distinct from a present poison value. -/
structure WaveContext where
  execMask : BitVec 32
  consumer : Lane

namespace WaveContext

def participates (c : WaveContext) (lane : Lane) : Bool := c.execMask.getLsbD lane.val

theorem control_active (state : Control) (consumer src : Lane) :
    participates ⟨state.execMask, consumer⟩ src = state.active src := rfl

def firstSource (c : WaveContext) : Option Nat :=
  (List.range 32).find? c.execMask.getLsbD

/-- Check both participation and source availability at the same dynamic
    event. Never supply a value for an inactive or absent source. -/
def read (c : WaveContext) (values : Lane → Option α) (index : Nat) : Option α :=
  if h : index < 32 then
    let src : Lane := ⟨index, h⟩
    if c.participates c.consumer && c.participates src then values src else none
  else none

def readFirstLane (c : WaveContext) (values : Lane → Option α) : Option α :=
  c.firstSource.bind (c.read values)

/-- A single selector is justified by agreement over all participating
    lanes. Refuse out-of-range indices even if hardware wraps them. -/
def readLane (c : WaveContext) (values : Lane → Option α)
    (indices : Lane → Option Word) : Option α := do
  let index ← indices c.consumer
  guard ((List.finRange 32).all fun i => !c.participates i || indices i == some index)
  c.read values index.toNat

theorem reachable (c : WaveContext) (values : Lane → Option α) (index : Nat) (x : α)
    (h : c.read values index = some x) :
    ∃ src : Lane, src.val = index ∧ c.participates c.consumer ∧ c.participates src ∧ values src = some x := by
  unfold read at h
  split at h
  · rename_i bound
    refine ⟨⟨index, bound⟩, rfl, ?_⟩
    simpa [and_assoc] using h
  · contradiction

theorem empty (lane : Lane) (values : Lane → Option α) :
    readFirstLane ⟨0, lane⟩ values = none := by
  rw [readFirstLane, show firstSource ⟨0, lane⟩ = none by
    change (List.range 32).find? (0 : BitVec 32).getLsbD = none
    decide]
  rfl

theorem uniform (c : WaveContext) (values : Lane → Option α)
    (indices : Lane → Option Word) (x : α) (h : c.readLane values indices = some x) :
    ∃ index, (∀ i, c.participates i → indices i = some index) ∧ c.read values index.toNat = some x := by
  unfold readLane at h
  cases hi : indices c.consumer with
  | none => simp [hi] at h
  | some index =>
    refine ⟨index, ?_⟩
    simp [hi, guard, List.all_eq_true] at h
    split at h
    · rename_i same
      exact ⟨fun i active => (same i).resolve_left (by simp [active]), h⟩
    · contradiction

end WaveContext
end GMIR.AMDGPU
