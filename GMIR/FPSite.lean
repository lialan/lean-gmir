import GMIR.Choice
import GMIR.FPMode

/-!
The registers after a floating-point operation with a choice (Phase 2.9, A2).

A site is one instruction, `ChoiceInst.call`. `FPInst.compile` of GMIR/FPProgram.lean gives the operation.
-/

namespace GMIR
open RegionCore

/-- The registers after a `call` with the choice number `n`: one operand of width `v` in register `src`. -/
def siteRegs (v w : Nat) (run : Nat → Nat → Nat) (dst src : Nat) (s : Regs) (n : Nat) : Regs :=
  s.set w dst (siteValue w run n (s v src))

end GMIR
