import GMIR.Machine.Arithmetic
import GMIR.Machine.Observation

namespace GMIR.Machine

/-- First define the temporary, then consume it to compute the visible result. -/
def chain (a : Add) (tmp : Reg) (s : State) : State :=
  Add.run ⟨a.dst, tmp, a.lhs⟩ ({ a with dst := tmp }.run s)

def Scratch (a : Add) (r : Reg) : Prop := r ≠ a.dst ∧ r ≠ a.lhs ∧ r ≠ a.rhs

/-- Both scratch locations are dead on exit. Everything else is live. -/
structure Live (x y : Reg) (s t : State) : Prop where
  regs : ∀ r, r ≠ x → r ≠ y → s.vgpr r = t.vgpr r
  memory : s.memory = t.memory
  control : s.control = t.control

def Preserves (x y : Reg) (f g : State → State) : Prop :=
  RegionCore.BehaviorRefines (block f).nondet (block g).nondet id id
    (fun _ => True) (Live x y)

theorem rename (a : Add) (x y : Reg) (hx : Scratch a x) (hy : Scratch a y) :
    Preserves x y (chain a x) (chain a y) := by
  apply (block_iff _ _ _ _ _ _).mpr
  intro s _
  refine ⟨fun r rx ry => ?_, rfl, rfl⟩
  funext l
  have same : s.control.fallThrough.active l = s.control.active l := rfl
  cases h : s.control.active l <;> simp [same, h, chain, Add.run, rx, ry, Ne.symm hx.2.1, Ne.symm hy.2.1]

end GMIR.Machine
