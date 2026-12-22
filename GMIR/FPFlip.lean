import GMIR.FPArith
import GMIR.FPSite

/-!
The choice of `nsz` for one operand (Phase 2.9, C2).

LangRef.md, "Fast-Math Flags": the sign bit of a zero input operand can be flipped
non-deterministically. This says nothing about a value that is not a zero, and it makes no
value poison. One execution of the instruction makes one choice for each operand.
-/

namespace GMIR

/-- An odd choice changes the sign of a zero. -/
def flipRun (f : FPFormat) (x n : Nat) : Nat :=
  if f.isZero x && n % 2 == 1 then f.zero (1 - f.sign x) else x

theorem flipRun_other {f : FPFormat} {x : Nat} (h : f.isZero x = false) (n : Nat) : flipRun f x n = x := by
  simp only [flipRun, h, Bool.false_and, Bool.false_eq_true, ite_false]

theorem flipRun_even (f : FPFormat) (x : Nat) : flipRun f x 0 = x := by
  simp only [flipRun, Nat.zero_mod, Nat.reduceBEq, Bool.and_false, Bool.false_eq_true, ite_false]

def flipSite (f : FPFormat) (dst src tmp : Nat) : List ChoiceInst :=
  fpSite f.width f.width 1 (flipRun f) dst src tmp

end GMIR
