import GMIR

/-!
The readings of a field outside its range and of a product that does not fit (GMIR/Reading.lean), on whole
programs. tests/test_readings.py runs this file.
-/

namespace RegionReading
open GMIR RegionCore

def inputs : List Inst := [⟨32, 0, .input firstLocation⟩, ⟨32, 1, .input (firstLocation + 1)⟩]
def program (rest : List Inst) (r : Nat) : Program := ⟨[⟨inputs ++ rest, .ret "ret" [(32, r)]⟩], rfl⟩
def entry (x y : Nat) : Regs := entryRegs [(32, firstLocation, x), (32, firstLocation + 1, y)]
def x : Expr 32 := .input 0
def y : Expr 32 := .input 1
def product (a b : Expr 32) : Expr 32 := .fix ⟨true, false, false⟩ 0 false false a b (.lit 0)
def quotient (sat edge : Bool) : Expr 32 := .fix ⟨true, true, sat⟩ 1 edge false x y (.lit 0)
def field (o k : Expr 32) : Expr 32 := .field false false x o k

/-- A result that nothing reads. The execution is undefined in one reading, so no claim of a return is
    possible without a proof of the range. -/
theorem unused_product (field : Bool) :
    ((program [⟨32, 2, product x y⟩] 0).read ⟨field, true⟩).endsAs (entry 1073741824 2) (.stop 1) .undefined = true ∧
    ((program [⟨32, 2, product x y⟩] 0).read ⟨field, false⟩).endsAs (entry 1073741824 2) (.stop 1) .returns = true := by
  cases field <;> decide +kernel

theorem unused_field (product : Bool) :
    ((program [⟨32, 2, field y (.lit 1)⟩] 0).read ⟨true, product⟩).endsAs (entry 5 32) (.stop 1) .undefined = true ∧
    ((program [⟨32, 2, field y (.lit 1)⟩] 0).read ⟨false, product⟩).endsAs (entry 5 32) (.stop 1) .returns = true := by
  cases product <;> decide +kernel

/-- A quotient that does not fit is undefined behavior in each reading. With saturation it is a value. -/
theorem quotient_overflow (r : Reading) (edge : Bool) :
    ((program [⟨32, 2, quotient false edge⟩] 0).read r).endsAs (entry 1073741824 1) (.stop 1) .undefined = true ∧
    ((program [⟨32, 2, quotient true edge⟩] 0).read r).endsAs (entry 1073741824 1) (.stop 1) .returns = true := by
  obtain ⟨a, b⟩ := r
  cases a <;> cases b <;> cases edge <;> decide +kernel

/-- Thus such an input is no counterexample. -/
theorem quotient_no_counterexample (edge : Bool) :
    (program [⟨32, 2, quotient false edge⟩] 0).refutes (program [⟨32, 2, .lit 1⟩] 2) (entry 1073741824 1)
      (.stop 1) (.stop 1) = false := by cases edge <;> decide +kernel

/-- The poison reading alone permits a new product that nothing reads. The claim of a proof does not. -/
theorem new_product : ¬ (program [] 0).RefinesInEach (program [⟨32, 2, product x y⟩] 0) := fun h =>
  Program.not_refines_of_refutes (z := entry 1073741824 2) (eo := .stop 1) (en := .stop 1) (by decide +kernel)
    (h ⟨false, true⟩)

theorem new_field : ¬ (program [] 0).RefinesInEach (program [⟨32, 2, field y (.lit 1)⟩] 0) := fun h =>
  Program.not_refines_of_refutes (z := entry 5 32) (eo := .stop 1) (en := .stop 1) (by decide +kernel)
    (h ⟨true, false⟩)

/-- The condition of a changed step. The new operation needs the condition of the old one that `ks` names. -/
def ins : List (Nat × Nat × Nat) := [(32, 0, 0), (32, 1, 1)]

theorem exchanged_factors :
    newNeeds [⟨32, 2, product y x⟩] ins [] = pickNeeds (oldNeeds [⟨32, 2, product x y⟩] ins []) [(0, true)] := rfl

theorem wrong_pairs_are_rejected : True := by
  -- Without the exchange, with another operand, with another size, and without a pair.
  fail_if_success
    have : newNeeds [⟨32, 2, product y x⟩] ins [] = pickNeeds (oldNeeds [⟨32, 2, product x y⟩] ins []) [(0, false)] := rfl
  fail_if_success
    have : newNeeds [⟨32, 2, product x x⟩] ins [] = pickNeeds (oldNeeds [⟨32, 2, product x y⟩] ins []) [(0, false)] := rfl
  fail_if_success
    have : newNeeds [⟨32, 2, field y (.lit 2)⟩] ins [] =
      pickNeeds (oldNeeds [⟨32, 2, field y (.lit 1)⟩] ins []) [(0, false)] := rfl
  fail_if_success
    have : newNeeds [⟨32, 2, product x y⟩] ins [] = pickNeeds (oldNeeds [⟨32, 2, product x y⟩] ins []) [] := rfl
  fail_if_success
    have : ([⟨32, 2, product x y⟩] : List Inst).all (fun i => i.e.needs.isNone) = true := by decide +kernel
  trivial

end RegionReading

#print axioms GMIR.Program.read_plain
#print axioms GMIR.Program.refinesInEach_iff
#print axioms GMIR.Program.RefinesInEach.relabel
#print axioms GMIR.Program.RefinesInEach.rename
#print axioms GMIR.EachSim.same
#print axioms GMIR.EachSim.plain
#print axioms GMIR.EachSim.region
#print axioms GMIR.Program.refinesInEach_of_blocks
#print axioms GMIR.Program.not_refinesInSomeAt
#print axioms GMIR.Program.not_totalInSomeAt
#print axioms GMIR.Program.RefutedInRange.not_refines
#print axioms GMIR.Program.TotalRefutedInRange.not_total
#print axioms GMIR.ChoiceProgram.RefutedInRange.not_refines
#print axioms RegionReading.unused_product
#print axioms RegionReading.unused_field
#print axioms RegionReading.quotient_overflow
#print axioms RegionReading.quotient_no_counterexample
#print axioms RegionReading.new_product
#print axioms RegionReading.new_field
#print axioms RegionReading.exchanged_factors
