import Lean.Elab.Tactic

namespace GMIR
open Lean

/-- Run a tactic with its own limit of heartbeats (in thousands). At the limit it fails as each other tactic does, so
that the next alternative can run. Without this, the limit ends the complete proof. -/
elab "within " n:num t:tacticSeq : tactic => do
  let limit := n.getNat * 1000 * 1000
  let inner : Lean.Elab.Tactic.TacticM Unit := Lean.Elab.Tactic.evalTactic t
  let bounded := withTheReader Core.Context (fun c => { c with maxHeartbeats := limit }) (withCurrHeartbeats inner)
  tryCatchRuntimeEx bounded fun e => do
    if e.isRuntime then throwError "the limit of this step" else throw e

end GMIR
