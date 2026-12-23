import GMIR.FPArith
import GMIR.FPSite

/-!
The registers after an operation with two operands and a choice (Phase 2.9, B2).
-/

namespace GMIR
open RegionCore

/-- The registers after a `call₂` with the choice number `n`: operands of width `v` in registers `a` and `b`. -/
def siteRegs₂ (v w : Nat) (run : Nat → Nat → Nat → Nat) (dst a b : Nat) (s : Regs) (n : Nat) : Regs :=
  s.set w dst (siteValue₂ w run n (s v a) (s v b))

end GMIR
