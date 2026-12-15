import GMIR.Quote

open Lean Lean.Elab Lean.Meta GMIR

def readBits (w : Nat) (s : String) : TermElabM (Option Nat) := do
  if s == "poison" then return none
  let .ok x := hex w s | throwError "invalid output bits"
  return some x.toNat

/-- Rebuild the assignment from data and prove that the named output fails.
    Neither the evaluator's verdict nor its reported output values are premises. -/
def refute (job : Json) (id : Nat) : TermElabM Unit := do
  let .ok r := (job.getObjVal? "dag").bind decode | throwError "invalid statement"
  let .ok (.arr row) := job.getObjVal? "witness" | throwError "missing witness"
  let .ok k := job.getObjValAs? Nat "output" | throwError "missing output"
  unless row.size == r.inputs.length && k < r.outputs.length do
    throwError "wrong input arity or output index"
  let mut a ← `(Assignment.empty)
  for (w, i) in r.inputs.zipIdx do
    let .arr #[.str x, .str z, .str o] := row[i]! | throwError "invalid binding"
    let .ok zero := hex w z | throwError "invalid zero mask"
    let .ok one := hex w o | throwError "invalid one mask"
    if zero &&& one != 0 then throwError "conflicting masks"
    let v ← if x == "poison" then `(Value.poison) else do
      let .ok b := hex w x | throwError "invalid bits"
      `(Value.val (BitVec.ofNat $(quote w) $(quote b.toNat)))
    a ← `(Assignment.bind $a $(quote w) $(quote i)
      ⟨$v, ⟨$(quote zero.toNat), $(quote one.toNat)⟩, by unfold Facts.Contains; decide⟩)
  let .ok (.arr pairs) := job.getObjVal? "outputs" | throwError "missing outputs"
  unless pairs.size == r.outputs.length do throwError "wrong output count"
  let expected ← r.outputs.mapIdxM fun i o => do
    let .arr #[.str x, .str y] := pairs[i]! | throwError "invalid output pair"
    return (← readBits o.width x, ← readBits o.width y)
  let assignment ← Term.elabTermEnsuringType a (mkConst ``Assignment)
  let values := mkApp2 (mkConst ``Rule.observations) (toExpr r) assignment
  let goal := mkAnd (mkNot (mkApp (mkConst ``Rule.Valid) (toExpr r)))
    (← mkEq values (toExpr expected))
  let proof ← `(by
    refine ⟨?_, by decide⟩
    refine Assignment.refute $a _ $(quote k) ?_ ?_ ?_ <;> decide)
  let term ← Term.elabTermEnsuringType proof goal
  Term.synthesizeSyntheticMVarsNoPostponing
  let name := Name.mkSimple s!"refutation_{id}"
  addDecl (.thmDecl {name, type := ← instantiateMVars goal, value := ← instantiateMVars term, levelParams := []})
  let axs ← collectAxioms name
  unless axs.all (fun ax => [``propext, ``Classical.choice, ``Quot.sound].contains ax) do
    throwError "unexpected axioms {axs}"
  IO.println (Json.mkObj [("dag", r.json), ("witness", .arr row), ("output", toJson k),
    ("outputs", .arr pairs)]).compress

set_option maxHeartbeats 1000000
run_cmd do
  let some path ← IO.getEnv "GMIR_JOBS" | throwError "missing job file"
  let raw ← IO.FS.readFile path
  let .ok (.arr jobs) := Json.parse raw | throwError "invalid feedback"
  for (job, i) in jobs.zipIdx do
    Command.liftTermElabM (refute job i)
