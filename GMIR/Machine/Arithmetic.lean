import GMIR.Machine.State

namespace GMIR.Machine

/-- No carry output. Both operands are read before any writes. -/
def Add.run (a : Add) (s : State) : State :=
  { s with
    vgpr := fun r l =>
      if r = a.dst ∧ s.control.active l = true then s.vgpr a.lhs l + s.vgpr a.rhs l
      else s.vgpr r l
    control := s.control.fallThrough }

theorem Add.active (a : Add) (s : State) (l : Lane) (h : s.control.active l = true) :
    ((a.run s).vgpr a.dst l).toNat =
      ((s.vgpr a.lhs l).toNat + (s.vgpr a.rhs l).toNat) % 2^32 := by
  simp [run, h, BitVec.toNat_add]

theorem Add.inactive (a : Add) (s : State) (l : Lane) (h : s.control.active l = false) :
    (a.run s).vgpr a.dst l = s.vgpr a.dst l := by simp [run, h]

theorem Add.frame (a : Add) (s : State) :
    (∀ r, r ≠ a.dst → (a.run s).vgpr r = s.vgpr r) ∧
    (a.run s).memory = s.memory ∧
    (a.run s).control = { s.control with pc := s.control.pc + 4 } := by
  refine ⟨fun r h => ?_, rfl, rfl⟩
  funext l
  simp [run, h]

end GMIR.Machine
