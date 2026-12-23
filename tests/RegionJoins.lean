import GMIR

/-!
Facts at joins, loops and choice sites (27A11, 27A12, 27A16 and 27A17). `tests/test_joins.py` makes Lean check this file.
-/

namespace RegionJoins
open GMIR RegionCore

/-- `y = y &&& 15` for register 5. -/
def low : Inst := ⟨32, 5, .bin .and (.input 5) (.lit 15)⟩

theorem and_twice (x m : BitVec 32) : x &&& m &&& m = x &&& m := by rw [BitVec.and_assoc, BitVec.and_self]

/-! ## 27A12: the backedge of a loop -/

/-- The latch computes `v + 1` and masks it. Register 5 is the PHI. -/
def step (m : BitVec 32) : List Inst := [⟨32, 6, .bin .add (.input 5) (.lit 1)⟩, ⟨32, 7, .bin .and (.input 6) (.lit m)⟩]
def latch (m : BitVec 32) : Context := ⟨step m, [], [(32, 5)]⟩
def back : List Inst := [⟨32, 5, .input 7⟩]

theorem back_gives : (latch 15).Gives back low := by
  intro e _ _
  show Op.and.eval (Op.add.eval (e.read 32 0) (.val 1)) (.val 15)
    = Op.and.eval (Op.and.eval (Op.add.eval (e.read 32 0) (.val 1)) (.val 15)) (.val 15)
  cases e.read 32 0 with
  | poison => rfl
  | val x => exact congrArg Value.val (and_twice (x + 1) 15).symm

/-- The induction step: the equations of the latch give the fact for the next iteration. -/
theorem induction_step : FactFlow (step 15) [] none back [low] := .deduce [0, 1] rfl back_gives

/-- The entry case: the PHI reads zero. -/
theorem entry_case : FactFlow [] [] none [⟨32, 5, .lit 0⟩] [low] :=
  .deduce (C := ⟨[], [], []⟩) [] rfl (fun _ _ _ => rfl)

/-- Registers 5, 6 and 7 after one iteration that starts with `v = 15`, if the latch has the mask 31. -/
def sixteen : Regs := entryRegs [(32, 5, 15), (32, 6, 16), (32, 7, 16)]

/-- Only the latch is different, and the fact has no reason. -/
theorem wrong_latch : ¬ FactFlow (step 31) [] none back [low] := by
  intro h
  have facts : FactsOn sixteen (step 31) := by
    intro f m
    simp only [step, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> (show (_ : Value 32) = _; decide)
  have g := h sixteen sixteen facts rfl (fun _ c => by cases c) low (.head _)
  exact absurd (show (sixteen 32 7) = Op.and.eval (sixteen 32 7) (.val 15) from g) (by decide)

/-! ## 27A17: a fact is no reason for itself -/

/-- Without facts before the edge, the PHI of an unknown value gives no fact. -/
theorem no_circle : ¬ FactFlow [] [] none back [low] := by
  intro h
  have g := h sixteen sixteen (.nil _) rfl (fun _ c => by cases c) low (.head _)
  exact absurd (show (sixteen 32 7) = Op.and.eval (sixteen 32 7) (.val 15) from g) (by decide)

/-! ## 27A16: one freeze and two freezes

Register 0 is the operand. All programs return register 3, or two registers. The refutations have 8 bits, because the
kernel tries each result of the source: 256 results for a poison operand. -/

def one (insts : List ChoiceInst) (obs : List (Nat × Nat)) : ChoiceProgram := ⟨[⟨insts, .ret "ret" obs⟩], rfl⟩

def xor (w a b : Nat) : ChoiceInst := .det ⟨w, 3, .bin .xor (.input a) (.input b)⟩
/-- Both operands are the result of one freeze. -/
def repeated (w : Nat) : List ChoiceInst := [.freeze w 1 0, xor w 1 1]
/-- The operands are the results of two freezes of the same value. -/
def independent (w : Nat) : List ChoiceInst := [.freeze w 1 0, .freeze w 2 0, xor w 1 2]
def zero : List ChoiceInst := [.det ⟨32, 3, .lit 0⟩]

/-- The two uses read one value, so the result is zero, also for a poison operand. -/
theorem repeated_use : ChoiceValid (repeated 32) zero [] [(32, 3, 3)] := by
  refine ChoiceValid.of_coins fun so sn _ _ _ ns => ⟨[], ?_⟩
  show ∃ tn, _ ∧ _
  refine ⟨_, rfl, ?_⟩
  intro o ho
  obtain rfl := List.mem_singleton.1 ho
  show GMIR.Refines (bxor (GMIR.freeze (so 32 0) (BitVec.ofNat 32 0))
    (GMIR.freeze (so 32 0) (BitVec.ofNat 32 0))) (.val 0#32)
  cases so 32 0 <;> simp [GMIR.freeze, bxor, strict, GMIR.Refines]

theorem repeated_refines : (one (repeated 32) [(32, 3)]).Refines (one zero [(32, 3)]) :=
  ChoiceProgram.refines_of_blocks (fun _ => {}) (by decide)
    (.cons (.mk (.region (D' := { kill := killSet [1] }) repeated_use (by decide)) (by decide)) (.nil _))

/-- With independent freezes the result can be 1, and the source never gives 1. -/
theorem independent_differs : ¬ (one (repeated 8) [(8, 3)]).Refines (one (independent 8) [(8, 3)]) :=
  ChoiceProgram.not_refines_of_refutes (z := entryRegs []) (fuel := 1) (coins := [[0, 1, 0]]) (by decide +kernel)

/-- The observation `(a, a)` does not permit `(a, b)`: one source execution gives both values. -/
theorem pair_differs : ¬ (one [.freeze 8 1 0] [(8, 1), (8, 1)]).Refines
    (one [.freeze 8 1 0, .freeze 8 2 0] [(8, 1), (8, 2)]) :=
  ChoiceProgram.not_refines_of_refutes (z := entryRegs []) (fuel := 1) (coins := [[0, 1]]) (by decide +kernel)

/-- A fact about the first freeze stays when the second one runs, and it says nothing about the second one. -/
def masked (r : Nat) : Inst := ⟨32, r, .bin .and (.input r) (.lit 15)⟩

theorem first_stays {s t : Regs} {n : Nat} (h : (masked 1).On s) (run : (ChoiceInst.freeze 32 2 0).run s n = some t) :
    (masked 1).On t := h.site run (by decide)

theorem second_is_free : ∃ s t : Regs, (masked 1).On s ∧ (ChoiceInst.freeze 32 2 0).run s 16 = some t ∧ ¬ (masked 2).On t := by
  refine ⟨entryRegs [(32, 1, 0)], _, ?_, rfl, fun h => ?_⟩
  · exact show (.val 0 : Value 32) = Op.and.eval (.val 0) (.val 15) by decide
  · exact absurd (show (.val 16 : Value 32) = Op.and.eval (.val 16) (.val 15) from h) (by decide)

#print axioms back_gives
#print axioms induction_step
#print axioms entry_case
#print axioms wrong_latch
#print axioms no_circle
#print axioms repeated_use
#print axioms repeated_refines
#print axioms independent_differs
#print axioms pair_differs
#print axioms first_stays
#print axioms second_is_free
#print axioms GMIR.FactFlow.deduce
#print axioms GMIR.FactFlow.append
#print axioms GMIR.Context.Gives.of_rule
#print axioms GMIR.Sym.Describes.transfer
#print axioms GMIR.Inst.On.site
#print axioms GMIR.Inst.edge_on
#print axioms GMIR.Context.given_holds
#print axioms GMIR.TrapValid.contextKeep
#print axioms GMIR.ChoiceProgram.refines_of_factBlocks

end RegionJoins
