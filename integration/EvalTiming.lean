import GMIR.Decode

open Lean GMIR

-- Decode once so the timed interval measures the compiled evaluator alone.
def inputs (j : Json) : Result (Output × Array Env) := do
  let r ← decode (← j.getObjVal? "dag")
  let [o] := r.outputs | throw "output count"
  let rows ← (← j.getObjVal? "samples").getArr?
  let envs ← rows.mapM fun row => do
    let xs ← row.getArr?
    if xs.size != r.inputs.length then throw "sample arity"
    let vs ← r.inputs.mapIdxM fun i w => do
      let [.str v,_,_] := (← xs[i]!.getArr?).toList | throw "sample"
      if v == "poison" then return none
      return some (← hex w v).toNat
    return Env.mk (fun w i => match vs[i]?.join with
      | some n => .val (BitVec.ofNat w n)
      | none => .poison) (fun _ _ => ⟨0,0⟩)
  return (o,envs)

def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let (o, envs) ← IO.ofExcept ((Json.parse line).bind inputs)
  let start ← IO.monoNanosNow
  let values := envs.map fun e => o.src.eval e
  let elapsed := (← IO.monoNanosNow) - start
  let bits := values.map fun v => match v with
    | .poison => "poison"
    | .val b => b.toHex
  IO.println (toJson (elapsed,bits)).compress
