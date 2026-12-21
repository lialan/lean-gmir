import GMIR

/-!
Arithmetic flags in complete programs (I01).

GMIR/Flags.lean says when each flag gives poison. This file applies it: the
boundary values of LangRef, width one, and whole programs. A flag can be dropped
(B01), it cannot be introduced without a reason (B02, B03), and it does not hide
a trap.
-/

namespace RegionFlags
open GMIR Flags

def at2 {w : Nat} (x y : BitVec w) : Env :=
  Regs.env (Regs.set (Regs.set (fun _ _ => .poison) w 0 (.val x)) w 1 (.val y))
def run2 {w v : Nat} (f : Expr w → Expr w → Expr v) (x y : BitVec w) : Option Nat :=
  match (f (.input 0) (.input 1)).eval (at2 x y) with
  | .val z => some z.toNat
  | .poison => none

/-- The unsigned and the signed limit are different limits. -/
theorem add_limits :
    run2 addNUW 0x7fffffff#32 1#32 = some 0x80000000 ∧ run2 addNSW 0x7fffffff#32 1#32 = none ∧
    run2 addNUW 0xffffffff#32 1#32 = none ∧ run2 addNSW 0xffffffff#32 1#32 = some 0 ∧
    run2 addBoth 0x7fffffff#32 1#32 = none ∧ run2 addBoth 0xffffffff#32 1#32 = none ∧
    run2 addBoth 0x7ffffffe#32 1#32 = some 0x7fffffff := by decide +kernel

theorem mul_limits :
    run2 mulNUW 0x40000000#32 2#32 = some 0x80000000 ∧ run2 mulNSW 0x40000000#32 2#32 = none ∧
    run2 mulNSW 0x80000000#32 0xffffffff#32 = none ∧ run2 mulNSW 0x80000000#32 1#32 = some 0x80000000 ∧
    run2 mulNUW 0xffffffff#32 0xffffffff#32 = none ∧ run2 mulNSW 0xffffffff#32 0xffffffff#32 = some 1 := by
  decide +kernel

/-- At width one the only signed values are 0 and -1, so `-1 + -1` and `-1 * -1` do not fit. -/
theorem one_bit :
    run2 addNSW 1#1 1#1 = none ∧ run2 mulNSW 1#1 1#1 = none ∧ run2 mulNUW 1#1 1#1 = some 1 ∧
    run2 subNSW 0#1 1#1 = none ∧ run2 subNSW 1#1 1#1 = some 0 ∧ run2 addNSW 1#1 0#1 = some 1 := by
  decide +kernel

theorem cast_limits :
    run2 (fun a (_ : Expr 32) => truncNUW 16 a) 0x8000#32 0 = some 0x8000 ∧
    run2 (fun a (_ : Expr 32) => truncNSW 16 a) 0x8000#32 0 = none ∧
    run2 (fun a (_ : Expr 32) => truncNUW 16 a) 0xffff8000#32 0 = none ∧
    run2 (fun a (_ : Expr 32) => truncNSW 16 a) 0xffff8000#32 0 = some 0x8000 ∧
    run2 (fun a (_ : Expr 32) => truncBoth 16 a) 0x7fff#32 0 = some 0x7fff ∧
    run2 (fun a (_ : Expr 16) => zextNNEG 32 a) 0x8000#16 0 = none ∧
    run2 (fun a (_ : Expr 16) => zextNNEG 32 a) 0x7fff#16 0 = some 0x7fff := by decide +kernel

theorem division_and_or :
    run2 udivExact 12#32 4#32 = some 3 ∧ run2 udivExact 13#32 4#32 = none ∧
    run2 sdivExact 0xfffffff4#32 4#32 = some 0xfffffffd ∧ run2 sdivExact 0xfffffff3#32 4#32 = none ∧
    run2 orDisjoint 0xf0#32 0x0f#32 = some 0xff ∧ run2 orDisjoint 3#32 1#32 = none := by decide +kernel

/-! ## Whole programs -/

def inputs : List Inst := [⟨32, 0, .input firstLocation⟩, ⟨32, 1, .input (firstLocation + 1)⟩]
def program (e : Expr 32) : Program :=
  ⟨[⟨inputs ++ [⟨32, 2, e⟩], .ret "ret" [(32, 2)]⟩], rfl⟩
def entry (x y : Nat) : Regs := entryRegs [(32, firstLocation, x), (32, firstLocation + 1, y)]

/-- B02 and B03 on whole programs: an input that overflows is the counterexample. -/
theorem introduce_nsw : ¬ (program (.bin .add (.input 0) (.input 1))).Refines (program (addNSW (.input 0) (.input 1))) :=
  Program.not_refines_of_refutes (z := entry 0x7fffffff 1) (eo := .stop 1) (en := .stop 1) (by decide +kernel)
theorem introduce_nuw : ¬ (program (.bin .add (.input 0) (.input 1))).Refines (program (addNUW (.input 0) (.input 1))) :=
  Program.not_refines_of_refutes (z := entry 0xffffffff 1) (eo := .stop 1) (en := .stop 1) (by decide +kernel)

/-- B04: neither flag gives the other. -/
theorem nuw_is_not_nsw : ¬ (program (addNUW (.input 0) (.input 1))).Refines (program (addNSW (.input 0) (.input 1))) :=
  Program.not_refines_of_refutes (z := entry 0x7fffffff 1) (eo := .stop 1) (en := .stop 1) (by decide +kernel)
theorem nsw_is_not_nuw : ¬ (program (addNSW (.input 0) (.input 1))).Refines (program (addNUW (.input 0) (.input 1))) :=
  Program.not_refines_of_refutes (z := entry 0xffffffff 1) (eo := .stop 1) (en := .stop 1) (by decide +kernel)

/-- The boundary to I04: an exact division by zero traps, and a flag on top does not change that. -/
theorem exact_traps : (udivExact (.input 0) (.input 1) : Expr 32).traps (at2 5#32 0#32) = true ∧
    (sdivExact (.input 0) (.input 1) : Expr 32).traps (at2 0x80000000#32 0xffffffff#32) = true ∧
    (udivExact (.input 0) (.input 1) : Expr 32).traps (at2 5#32 4#32) = false := by decide +kernel

/-- An overflow alone is poison and never a trap. -/
theorem overflow_is_no_trap (a b : Expr 32) (e : Env) : (addBoth a b).traps e = false := rfl

end RegionFlags

#print axioms GMIR.Flags.Means.both
#print axioms GMIR.Flags.add_nuw_iff
#print axioms GMIR.Flags.add_nsw_iff
#print axioms GMIR.Flags.sub_nuw_iff
#print axioms GMIR.Flags.sub_nsw_iff
#print axioms GMIR.Flags.mul_nuw_iff
#print axioms GMIR.Flags.mul_nsw_iff
#print axioms GMIR.Flags.udiv_exact_iff
#print axioms GMIR.Flags.sdiv_exact_iff
#print axioms GMIR.Flags.or_disjoint_iff
#print axioms GMIR.Flags.trunc_nuw_iff
#print axioms GMIR.Flags.trunc_nsw_iff
#print axioms GMIR.Flags.zext_nneg_iff
#print axioms GMIR.Flags.drop
#print axioms GMIR.Flags.introduce_wrong
#print axioms GMIR.Flags.disjointAdd
#print axioms GMIR.Flags.disjointXor
#print axioms GMIR.Program.refines_of_blocks
#print axioms RegionFlags.introduce_nsw
#print axioms RegionFlags.introduce_nuw
#print axioms RegionFlags.nuw_is_not_nsw
#print axioms RegionFlags.exact_traps
