import GMIR.Premises
import GMIR.Separate.Command

/-!
The query for the premises of a claim. It prints one assignment of defined inputs, or the positions of facts that
contradict each other. The generated file after it has the proof, and it makes no query.
-/

namespace GMIR.Separate
open Lean Bit

/-- A model of these facts with its input values. -/
def premiseModel (r : Rule) (facts : List Guard) : IO (Option (List Nat)) := do
  let build : S (Lit × Inputs) := do
    let i ← inputs (r.inputs.zipIdx.map fun (w, k) => { w, reg := k }) false
    let value : Reader := i.file.read
    return ((← facts.foldlM (fun b g => do Bit.and b (← guardHolds value (fun w k => return (← value w k).x) g)) tt).v, i)
  match build {} {} with
  | .error why => missing why
  | .ok (((goal, i), _), s) =>
    if goal == -1 then return none
    match ← (problem s).solve #[goal] 20000 with
    | .model m => return some (i.words.toList.map fun (_, _, x) => m.word x)
    | .none => return none
    | .unknown => missing "the solver reached its limit of 20000 conflicts"

/-- Print `VALUES`, or `CORE` with the positions of facts that no defined input satisfies together. If each fact is
    necessary, no smaller core exists. -/
def premises (r : Rule) : IO Unit := do
  let facts := r.guard.atoms
  if let some xs := ← premiseModel r facts then
    IO.println s!"VALUES {(toJson (xs.map toString)).compress}"
    return
  let mut core := facts.zipIdx
  -- Each step makes one query.
  if core.length ≤ 32 then
    for (_, k) in facts.zipIdx do
      let rest := core.filter (·.2 != k)
      if (← premiseModel r (rest.map (·.1))).isNone then core := rest
  IO.println s!"CORE {(toJson (core.map (·.2))).compress}"

end GMIR.Separate
