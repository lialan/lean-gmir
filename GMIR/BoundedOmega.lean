import Lean
open Lean Meta Elab Tactic

/-!
`omega` with a limit. Lean 4.37.0 does not compare the heartbeats with `maxHeartbeats` in the elimination loop of `omega`.
A false goal with many variables can add constraints without an end, so neither `maxHeartbeats` nor `within` stops it.

`omegaBounded` is the same procedure with `checkSystem` in each loop. The functions below are copied from Lean 4.37.0,
`Lean/Elab/Tactic/Omega/Core.lean` (`fourierMotzkin`, `runOmega` with `elimination`, `solveEqualities`) and
`Frontend.lean` (`splitDisjunction` with `omegaImpl`, `omega`, `omegaTactic` with `evalOmega`), without their trace messages. All other steps, and the
construction of the proof, are the functions of Lean. The kernel checks the proof. After an update of Lean, compare these
functions with the new source. If Lean has the check itself, delete this file.
-/
namespace GMIR.BoundedOmega
open Omega Omega.Problem

/-- `Problem.solveEqualities`. -/
partial def solveEqualities (p : Problem) : OmegaM Problem := do
  checkSystem "omega"
  if p.possible then
    match p.selectEquality with
    | some (c, m) => solveEqualities (← p.solveEquality c m)
    | none => return p
  else return p

/-- `Problem.fourierMotzkin`. -/
def fourierMotzkin (p : Problem) : OmegaM Problem := do
  let ⟨_, irrelevant, lower, upper, _, _⟩ ← fourierMotzkinSelect p.fourierMotzkinData
  let mut r : Problem := { assumptions := p.assumptions, eliminations := p.eliminations }
  for f in irrelevant do
    r := r.insertConstraint f
  for ⟨f, b⟩ in lower do
    for ⟨g, a⟩ in upper do
      checkSystem "omega"
      r := r.addConstraint (Fact.combo a f (-b) g).tidy
  return r

/-- `Problem.runOmega` and `Problem.elimination`. -/
partial def runOmega (p : Problem) : OmegaM Problem := do
  let p ← solveEqualities p
  if p.possible && !p.isEmpty then runOmega (← fourierMotzkin p) else return p

mutual
/-- `splitDisjunction`. -/
partial def splitDisjunction (m : MetaProblem) : OmegaM Expr := do
  match m.disjunctions with
  | [] => throwError "omega could not prove the goal:\n{← formatErrorMessage m.problem}"
  | h :: t =>
    let type ← whnfD (← inferType h)
    let_expr Or a b := type | throwError "Unexpected disjunction {type}"
    let left? ← withoutModifyingState do withLocalDeclD `h₁ a fun x => do
      let (m, n) ← { m with facts := [x], disjunctions := t }.processFacts
      if 0 < n then return some (← mkLambdaFVars #[x] (← omegaImpl m)) else return none
    let some left := left? | splitDisjunction { m with disjunctions := t }
    withLocalDeclD `h₂ b fun x => do
      let right ← mkLambdaFVars #[x] (← omegaImpl { m with facts := [x], disjunctions := t })
      return mkApp6 (mkConst ``Or.elim) a b (mkConst ``False) h left right

/-- `omegaImpl`. -/
partial def omegaImpl (m : MetaProblem) : OmegaM Expr := do
  let (m, _) ← m.processFacts
  let p ← runOmega m.problem
  if p.possible then splitDisjunction m else
    let some proof := p.proveFalse? | throwError "omega found a contradiction without a proof"
    instantiateMVars (← proof)
end

/-- `omega`, the function behind the tactic. -/
def prove (facts : List Expr) (g : MVarId) : MetaM Unit := g.withContext do
  let type ← g.getType
  let proof ← OmegaM.run (omegaImpl { facts }) {}
  g.assign (← mkAuxTheorem type (← instantiateMVars proof) (zetaDelta := true))

/-- `omega`, which stops at `maxHeartbeats` and at the limit of `within`. -/
elab "omegaBounded" : tactic => liftMetaFinishingTactic fun g => do
  if ← withReducibleAndInstances g.assumptionCore then return
  let some g ← g.falseOrByContra | return
  g.withContext do prove (← getLocalHyps).toList g

end GMIR.BoundedOmega
