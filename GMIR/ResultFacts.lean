import GMIR.Refute

/-!
What the LLVM IR part says about the result of a function.

A result outside its `range`, `nonnull` or `align` is poison, and an undefined `noundef` result is undefined behavior. A
function with `willreturn` or `mustprogress` that does not return has undefined behavior. In each of these cases the new side can
do anything. So an entry state shows a wrong rewrite only if the old side keeps the facts there.

A counterexample proves `¬ old.RefinesOn new fun z => A z ∧ old.Keeps F z`. A proof does not use the facts, so its statement is
stronger.
-/

namespace GMIR
open RegionCore

structure ResultFacts where
  /-- The number of low bits of the register that have the result. The next two facts are about these bits. -/
  bits : Nat := 0
  /-- Each `(lo, hi)` permits the values from `lo` up to `hi`, without `hi`. If `hi < lo`, the range wraps. -/
  ranges : List (Nat × Nat) := []
  align : Nat := 1
  /-- Each returned value is defined. -/
  defined : Bool := false
  /-- The function returns. -/
  returns : Bool := false

def ResultFacts.within (n : Nat) (r : Nat × Nat) : Bool :=
  if r.1 ≤ r.2 then decide (r.1 ≤ n) && decide (n < r.2) else decide (r.1 ≤ n) || decide (n < r.2)

/-- The facts about bits need exactly one returned value. -/
def ResultFacts.holds (F : ResultFacts) (o : Obs) : Bool :=
  (!F.defined || o.values.all fun x => x.value != .poison) &&
  ((F.ranges.isEmpty && F.align == 1) ||
    match o.values with
    | [x] => match x.value with
      | .poison => true
      | .val v => let n := v.toNat % 2 ^ F.bits
        F.ranges.all (within n) && n % F.align == 0
    | _ => false)

/-- The execution of `p` from `z` keeps the facts. -/
def Program.Keeps (p : Program) (F : ResultFacts) (z : Regs) : Prop :=
  (∀ o, p.machine.Returns (Program.init z) o → F.holds o = true) ∧
  (F.returns = true → ¬ p.machine.Diverges (Program.init z))

/-- `Program.Keeps`, from the evidence for the ending. -/
def Program.keeps (p : Program) (F : ResultFacts) (z : Regs) (e : Ending) : Bool :=
  match p.fate z e with
  | some (.returns o) => F.holds o
  | some .undefined => true
  | some .diverges => !F.returns
  | none => false

theorem Program.keeps_sound {p : Program} {F : ResultFacts} {z : Regs} {e : Ending} (h : p.keeps F z e = true) :
    p.Keeps F z := by
  unfold Program.keeps at h
  cases r : p.fate z e with
  | none => simp [r] at h
  | some f =>
    have s := Program.fate_sound r
    rw [r] at h
    cases f with
    | returns o =>
      exact ⟨fun o' r' => Machine.Returns.unique s r' ▸ h, fun _ d => Machine.not_returns_of_diverges d s⟩
    | undefined =>
      refine ⟨fun _ r' => absurd r' (Machine.not_returns_of_undefined s), fun _ d => ?_⟩
      obtain ⟨n, e⟩ := s
      obtain ⟨t, e'⟩ := d n
      rw [e] at e'
      cases e'
    | diverges =>
      refine ⟨fun _ r' => absurd r' (Machine.not_returns_of_diverges s), fun k => ?_⟩
      simp [k] at h

end GMIR
