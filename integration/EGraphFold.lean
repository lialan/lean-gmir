import GMIR.Quote

namespace GMIR.EGraph

mutual
def closed : {w : Nat} → Expr w → Bool
  | _, .input _ => false
  | _, .lit _ => true
  | _, .requireBit a b => closed a && closed b
  | _, .within a b l h => closed a && closed b && closed l && closed h
  | _, .mulLow _ _ _ a b | _, .classMask _ a b => closed a && closed b
  | _, .maskedField _ _ a b c => closed a && closed b && closed c
  | _, .frexpMant _ a | _, .frexpExp a
  | _, .orc a | _, .fraction _ a | _, .exponent _ a | _, .scaledNibble _ a
  | _, .fpSign _ a | _, .fpClass _ a | _, .truth a | _, .fpResize a
  | _, .fromFPSat _ a | _, .fromFP _ a | _, .toFP _ a | _, .sextInReg _ a
  | _, .resize _ a | _, .abs a | _, .truncSat _ a | _, .extract _ a
  | _, .bfx _ a _ _ | _, .part a _ | _, .count _ a | _, .reverse _ a => closed a
  | _, .ldexp a b
  | _, .division _ _ _ a b | _, .bin _ a b | _, .rotateBy _ a b | _, .shlSat _ a b | _, .cmp3 _ a b
  | _, .shl a b | _, .lshr a b | _, .ashr a b | _, .copySign a b
  | _, .fcmp _ a b | _, .cmp _ a b | _, .insert _ a b | _, .wrapped _ a b
  | _, .overflow _ a b => closed a && closed b
  | _, .select a b c | _, .funnelShift _ a b c | _, .field _ _ a b c | _, .fix _ _ _ _ a b c | _, .fixRuns _ _ _ a b c | _, .carryLow _ a b c
  | _, .carryOut _ a b c => closed a && closed b && closed c
  | _, .merge xs => closedPieces xs

def closedPieces : {w : Nat} → Pieces w → Bool
  | _, .last a => closed a
  | _, .more a rest => closed a && closedPieces rest
end

variable {w : Nat}

theorem independent (e f : Env) (a : Expr w) (h : closed a) : a.eval e = a.eval f := by
  induction a using Expr.rec
    (motive_2 := fun _ xs => closedPieces xs → ∀ n, xs.eval (w := n) e = xs.eval f) <;>
    simp only [closed, closedPieces, Bool.and_eq_true, Expr.eval, Pieces.eval] at *
  all_goals grind

private def empty : Env := ⟨fun _ _ => .poison, fun _ _ => ⟨0, 0⟩⟩

/-- The offline hook can produce a literal only for a closed, defined term. -/
def computed (a : Expr w) : Option (BitVec w) :=
  if closed a then
    match a.eval empty with
    | .val x => some x
    | .poison => none
  else none

theorem computed_iff (a : Expr w) (x : BitVec w) :
    computed a = some x ↔ closed a ∧ ∀ e, a.eval e = .val x := by
  by_cases h : closed a
  · simp only [computed, h, ↓reduceIte, true_and]
    constructor
    · intro hx e
      rw [independent e empty a h]
      cases hv : a.eval empty <;> simp [hv] at hx ⊢
      exact hx
    · intro hv
      rw [hv empty]
  · simp [computed, h]

/-- Reject poison even if both sides would give the same failed fold. -/
def matchesFold (o : Output) : Bool :=
  (computed o.src).isSome && decide (computed o.src = computed o.dst)

def ExactFold (r : Rule) : Prop :=
  ∀ e : Env, ∀ o ∈ r.outputs, ∃ x, o.src.eval e = .val x ∧ o.dst.eval e = .val x

theorem foldExact (r : Rule) (h : r.outputs.all matchesFold) : ExactFold r := by
  intro e o ho
  have he := List.all_eq_true.mp h o ho
  simp only [matchesFold, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨x, hs⟩ := Option.isSome_iff_exists.mp he.1
  exact ⟨x, ((computed_iff _ _).mp hs).2 e,
    ((computed_iff _ _).mp (he.2.symm.trans hs)).2 e⟩

theorem ExactFold.valid {r : Rule} (h : ExactFold r) : r.Valid := by
  intro e _ _ o ho
  obtain ⟨x, hs, ht⟩ := h e o ho
  rw [hs, ht]
  exact sameValue _

open Lean Lean.Elab Lean.Meta

set_option exponentiation.threshold 1074
set_option maxHeartbeats 5000000
run_cmd do
  let some path ← IO.getEnv "GMIR_JOBS" | throwError "missing jobs"
  let .ok (.arr jobs) := Json.parse (← IO.FS.readFile path) | throwError "invalid jobs"
  for (job, i) in jobs.zipIdx do
    let .ok r := decode job | throwError "invalid fold {i}"
    let name := Name.mkSimple s!"fold_{i}"
    Command.liftTermElabM do
      let goal := mkApp (mkConst ``ExactFold) (toExpr r)
      let proof ← `(by apply foldExact; decide +kernel)
      let term ← Term.elabTermEnsuringType proof goal
      Term.synthesizeSyntheticMVarsNoPostponing
      let value ← instantiateMVars term
      addDecl (.thmDecl {name, type := goal, value, levelParams := []})
    let axs ← collectAxioms name
    unless axs.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "unexpected axioms {axs} in {name}"
    IO.println (Json.mkObj [("dag", r.json), ("index", toJson i),
      ("axioms", toJson (axs.map Name.toString)), ("tier", .str "kernel")]).compress

end GMIR.EGraph
