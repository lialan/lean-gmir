import GMIR.Choice
import GMIR.VectorLanes

namespace GMIR.ChoiceProgram
open RegionCore

/-- Both executions must return, and the joint observation must disagree. -/
def separateReturns : Step Config Obs → Step Config Obs → Prop
  | .done a, .done b => ¬ a.refinesB b = true
  | _, _ => False

/-- Both sides return one value, and the low `n` bits differ. The caller does not read the other bits of the register. A new
    value that is poison differs in each bit. -/
def differsBelow (n : Nat) (a b : Obs) : Prop :=
  match a.values, b.values with
  | [x], [y] => match x.value, y.value with
    | .val u, .val v => u.setWidth n ≠ v.setWidth n
    | .val _, .poison => True
    | .poison, _ => False
  | _, _ => False

def separateBelow (n : Nat) : Step Config Obs → Step Config Obs → Prop
  | .done a, .done b => differsBelow n a b
  | _, _ => False

theorem separateBelow.returns {n : Nat} {r s : Step Config Obs} (h : separateBelow n r s) : separateReturns r s := by
  match r, s, h with
  | .done ⟨_, [⟨_, w, x⟩]⟩, .done ⟨_, [⟨_, w', y⟩]⟩, h =>
    intro same
    simp only [Obs.refinesB, seenAllB, Seen.refinesB, Bool.and_eq_true] at same
    obtain ⟨_, ⟨_, eq⟩, _⟩ := same
    split at eq
    · rename_i e
      cases e
      cases x <;> cases y <;> simp_all [separateBelow, differsBelow, Value.refinesB]
    · cases eq

/-- A symbolic proof about every list of source coins avoids enumerating a wide
    pick. The target coins and entry are fixed by a single solver model. -/
theorem not_refinesOn_of_returns {p q : ChoiceProgram} {z : Regs} {A : Regs → Prop}
    {coins : List (List Nat)} (legal : A z)
    (bad : ∀ ns, separateReturns (p.next ns (Program.init z)) (q.follow coins (Program.init z))) :
    ¬ p.RefinesOn q A := by
  have all : ∀ r, p.StepTo (Program.init z) r → separateReturns r (q.follow coins (Program.init z)) := by
    rintro r (⟨e, rfl⟩ | ⟨b, m, e, run, rfl⟩)
    · simpa only [next, e] using bad []
    · obtain ⟨ns, rfl⟩ := runs_iff.mp run
      simpa only [next, e] using bad ns
  cases ht : q.follow coins (Program.init z) with
  | next _ | undef =>
    have h := bad []
    rw [ht] at h
    cases e : p.next [] (Program.init z) <;> simp [e, separateReturns] at h
  | done o =>
    rw [ht] at all
    refine not_refinesOn_of_allDone (n := 1) (t := .ret [] o) legal ?_ (follow_done ht)
    refine ⟨all .undef, fun a h rel => all (.done a) h (Obs.refinesB_of rel.2),
      fun d h => False.elim (all (.next d) h)⟩

end GMIR.ChoiceProgram

namespace GMIR

/-- Exact transfer for the bit kept by the abstract signed minimum. -/
theorem smin_sign {w : Nat} (x y : BitVec w) :
    (if x.slt y then x else y).msb = (x.msb || y.msb) := by
  simp only [BitVec.msb_eq_toInt, smin_toInt]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem equal_signed_bits {w : Nat} (x y : BitVec w) :
    (Value.val x).refinesB (.val y) = true ↔ x.toInt = y.toInt := by
  simp only [Value.refinesB, beq_iff_eq, BitVec.toInt_inj]

/-- Expose the trap guard before simplifying the rest of the block. This avoids
    reducing nested matches on the entire register file in the kernel. -/
theorem runWith_det {w d : Nat} {e : Expr w} {ns : List Nat} {s : Regs} {xs : List ChoiceInst} :
    runWith (.det ⟨w, d, e⟩ :: xs) ns s =
      if e.traps s.env then none else runWith xs ns.tail (s.set w d (e.eval s.env)) := by
  cases h : e.traps s.env <;> simp [runWith, ChoiceInst.run, Inst.exec, h]

/-- Reduce both actual programs at the candidate entry, leaving every
    source pick symbolic. Signed minima and widening then use integer order. -/
macro "separateMinima" : tactic => `(tactic| (
  intro ns
  -- Reduce reads at concrete locations. Unfolding set duplicates the previous
  -- register file under both conditionals at every symbolic write.
  simp (config := { maxSteps := 200000 }) (disch := decide) only [ChoiceProgram.next, ChoiceProgram.follow,
    Program.init, List.getElem?_cons_zero, Jump.after, Jump.exec, ↓runWith_det, runWith, ChoiceInst.run,
    Inst.exec, Expr.traps, Expr.eval, Regs.env, Regs.set_same, Regs.set_other, Nat.reduceBEq,
    ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, entryRegs, List.find?, List.headD, List.tail,
    Bool.and_self, Bool.false_and, Bool.and_false, List.map_cons, List.map_nil, freeze,
    Op.eval, strict, resizeVal, ChoiceProgram.separateReturns, Obs.refinesB, seenAllB,
    Seen.refinesB, Bool.and_eq_true, equal_signed_bits]
  all_goals simp (config := { failIfUnchanged := false }) (disch := decide) only
    [BitVec.toInt_signExtend_of_le, smin_toInt]
  all_goals simp +ground -failIfUnchanged
  all_goals omega))

end GMIR
