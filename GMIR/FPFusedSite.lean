import GMIR.FPArithSite
import GMIR.FPFused
import GMIR.FPExtreme

/-!
The registers after an operation with three operands and a choice (Phase 2.9, B3).
-/

namespace GMIR
open RegionCore

/-- The registers after a `call₃` with the choice number `n`: operands of width `v` in registers `a`, `b` and `d`. -/
def siteRegs₃ (v w : Nat) (run : Nat → Nat → Nat → Nat → Nat) (dst a b d : Nat) (s : Regs) (n : Nat) : Regs :=
  s.set w dst (siteValue₃ w run n (s v a) (s v b) (s v d))

end GMIR
