import GMIR.Machine.State
import GMIR.Program

namespace GMIR.Bridge
open Machine

def Concretizes {w : Nat} : Value w → BitVec w → Prop
  | .val x, y => x = y
  | .poison, _ => True

/-- One witness for coverage only. Execution never resolves a poison operand. -/
def bits {w : Nat} : Value w → BitVec w
  | .val x => x
  | .poison => 0

theorem bits_spec {w : Nat} (x : Value w) : Concretizes x (bits x) := by
  cases x <;> simp [bits, Concretizes]

/-- Operand IDs after the physical COPYs and a fresh SSA result ID.
Whole storage cells have distinct logical IDs. Repeated reads use one ID. -/
structure RegisterMapping where
  input : Reg → Nat
  result : Nat
  distinct : ∀ r t, input r = input t → r = t
  fresh : ∀ r, input r ≠ result

def RegisterMapping.exit (m : RegisterMapping) (dst r : Reg) : Nat :=
  if r = dst then m.result else m.input r

def RegistersMatch (loc : Reg → Nat) (s : Lane → Regs) (t : Reg → Lane → Word) : Prop :=
  ∀ r l, Concretizes (s l 32 (loc r)) (t r l)

end GMIR.Bridge
