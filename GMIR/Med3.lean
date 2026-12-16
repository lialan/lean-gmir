import GMIR.FloatingFold

namespace GMIR.Med3
open FloatingFold

/-- Binary32 numerical order with negative zero below positive zero. -/
def key (x : BitVec 32) : Int :=
  if x.msb then -(FPBits.magnitude x : Int) - 1 else FPBits.magnitude x

/-- Outer MAX with numeric ordered bounds. A quiet NaN selects the
    upper bound in the inner MIN unless the inner instruction has nnan. -/
def maxMin (nnan : Bool) (x lo hi : BitVec 32) : Value 32 :=
  if nnan && nan x then .poison
  else
    let t := if nan x || decide (key hi < key x) then hi else x
    .val (if key t < key lo then lo else t)

/-- FMED3 for ordered numeric bounds and a canonicalized first operand. -/
def median (x lo hi : BitVec 32) : Value 32 :=
  .val (if nan x || decide (key x < key lo) then lo
        else if key hi < key x then hi else x)

theorem guarded (nnan : Bool) (x lo hi : BitVec 32)
    (ordered : key lo ≤ key hi) (safe : nnan ∨ nan x = false) :
    Refines (maxMin nnan x lo hi) (median x lo hi) := by
  cases hn : nan x
  · simp [maxMin, median, hn, Refines]
    grind
  · simp [hn] at safe
    simp [maxMin, hn, safe, Refines]

/-- In the old matcher a non-NaN *result* did not rule out a QNaN input.
    Check both paths against the concrete fold model at 2.0 and 4.0. -/
theorem oldGuard :
    let x := 0x7fc00000#32
    let lo := 0x40000000#32
    let hi := 0x40800000#32
    let src := minmax "FMAXNUM" (minmax "FMINNUM" x hi) lo
    let dst := minmax "FMINNUM" (minmax "FMINNUM" x lo) hi
    nan src = false ∧ maxMin false x lo hi = .val src ∧ median x lo hi = .val dst ∧
      src = hi ∧ dst = lo ∧ src ≠ dst := by decide +kernel

end GMIR.Med3
