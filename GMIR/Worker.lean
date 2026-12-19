import GMIR.FoldRequest
import GMIR
import GMIR.Decode

/-! The worker and the command line of the `gmir` executable, without a hardware library.
    `Main.lean` gives the AMDGPU hooks. `MainCore.lean` gives none. -/

open Lean GMIR

/-- What a hardware library adds to the worker. -/
structure Hardware where
  /-- Evaluate one target intrinsic (`evalIntrinsic`). -/
  request : Json → Result Json
  /-- Decode a DAG that can hold target intrinsics. -/
  decode : Json → Result Rule
  /-- The intrinsic names that `capabilities` reports. -/
  names : List String

/-- No hardware library: generic GMIR only. A target intrinsic is not supported. -/
def Hardware.generic : Hardware := ⟨fun _ => throw "unsupported", GMIR.decode, []⟩

def pin := "37a1706d0eac1774701a0a44d9fb4fa542f56fde"
def profile := "pure-stable-scalar-v1"

structure Sample where
  bits : Option Nat
  zero : Nat
  one : Nat

def sample (w : Nat) (j : Json) : Result Sample := do
  let [.str v, .str z, .str o] := (← j.getArr?).toList | throw "sample"
  let a ← hex w z
  let b ← hex w o
  if a &&& b != 0 then throw "conflicting masks"
  if v == "poison" then return ⟨none,a.toNat,b.toNat⟩
  let x ← hex w v
  if x &&& a != 0 || x &&& b != b then throw "inadmissible sample"
  return ⟨some x.toNat,a.toNat,b.toNat⟩

def env (r : Rule) (row : Json) : Result Env := do
  let xs ← row.getArr?
  if xs.size != r.inputs.length then throw "sample arity"
  let vs ← r.inputs.mapIdxM fun i w => sample w xs[i]!
  return {
    read := fun w i => match vs[i]?.bind Sample.bits with
      | some n => .val (BitVec.ofNat w n)
      | none => .poison
    facts := fun w i => match vs[i]? with
      | some s => ⟨BitVec.ofNat w s.zero,BitVec.ofNat w s.one⟩
      | none => ⟨0,0⟩ }

def value {w : Nat} : Value w → Json
  | .poison => .str "poison"
  | .val x => .str x.toHex

def evaluate (r : Rule) (row : Json) : Result Json := do
  let e ← env r row
  let mut valid := true
  let mut vals := #[]
  for o in r.outputs do
    let a := o.src.eval e
    let b := o.dst.eval e
    if a != .poison && a != b then valid := false
    vals := vals.push (toJson [value a,value b])
  return Json.mkObj [("guard",toJson (r.guard.holds e)), ("refines",toJson valid),
                     ("outputs",.arr vals)]

def masks (w : Nat) (j : Json) : Result (Facts w) := do
  let [.str z,.str o] := (← j.getArr?).toList | throw "masks"
  return ⟨← hex w z,← hex w o⟩

def query (method : String) (j : Json) : Result Json := do
  let w ← width (← j.getObjVal? "width")
  let lhs ← j.getObjVal? "lhs"
  let f ← masks w lhs
  let fields := [("width",toJson w),("lhs",lhs)]
  let empty := f.zero &&& f.one != 0
  let verdict := fun s => Json.mkObj [("status",Json.str s)]
  let model := fun s (x : BitVec w) =>
    Json.mkObj [("status",Json.str s),("value",Json.str x.toHex)]
  if method == "feasible" then
    if j != Json.mkObj fields then throw "unexpected field"
    return if empty then verdict "infeasible" else model "feasible" f.one
  let rhs ← j.getObjVal? "rhs"
  if j != Json.mkObj (("rhs",rhs)::fields) then throw "unexpected field"
  let g ← masks w rhs
  if empty then return verdict "vacuous"
  for x in [f.one,~~~f.zero] do
    if !cube g x then return model "refuted" x
  return verdict "proved"

-- Index once per worker. The key retains the entire canonical statement.
def theoremIndex : Std.HashMap String String :=
  Std.HashMap.ofList (checkedRules.map fun c => (c.rule.json.compress, c.lemmaName))

def resultOf (hw : Hardware) (method : String) (j : Json) : Result Json := do
  if method == "evalFold" || method == "evalPinnedFold" then
    return ← FoldRequest.request j (method == "evalPinnedFold")
  if method == "evalIntrinsic" then return ← hw.request j
  if method == "feasible" || method == "implies" then return ← query method j
  -- Candidate selection only. Certificates reduce the check again in the kernel.
  if method == "wordSym" then return toJson (WordSym.check (← GMIR.decode j))
  if method == "wordSymKind" then
    let r ← GMIR.decode j
    if WordSym.check r then return .str "eq-v1"
    if WordSym.checkRefine r then return .str "refine-v1"
    if WordSym.checkGuard r then return .str "guard-v1"
    return .null
  let dag ← j.getObjVal? "dag"
  let r ← hw.decode dag
  let rows ← (← j.getObjVal? "samples").getArr?
  if rows.size > 256 then throw "samples"
  let mut fields := [("dag",dag),("samples",.arr rows)]
  if method == "replay" then fields := ("certificate",← j.getObjVal? "certificate") :: fields
  if j != Json.mkObj fields then throw "unexpected field"
  if method == "evalBatch" then
    return Json.mkObj [("rows",.arr (← rows.mapM (evaluate r)))]
  for row in rows do
    discard <| env r row
  let mut answer := Json.mkObj [("status",.str "unknown")]
  if let some lemmaName := theoremIndex[dag.compress]? then
    answer := Json.mkObj [("status",.str "proved"),("lemma",.str lemmaName),("dag",dag)]
  else
    -- Replay checks only the recorded assignment. Sample order belongs to search.
    let candidates ← if method == "replay" then do
      let cert ← j.getObjVal? "certificate"
      pure #[← cert.getObjVal? "witness"]
    else pure rows
    for witness in candidates do
      let row ← evaluate r witness
      if (← row.getObjValAs? Bool "guard") && !(← row.getObjValAs? Bool "refines") then
        answer := Json.mkObj [("status",.str "refuted"),("dag",dag),
                              ("witness",witness),("observed",row)]
        break
  if method == "replay" then
    if (← answer.getObjVal? "status") == .str "unknown" ||
       (← j.getObjVal? "certificate") != answer then throw "evidence mismatch"
    return Json.mkObj [("status",.str "replay_accepted"),("checked",answer)]
  return answer

def request (hw : Hardware) (j : Json) : Result Json := do
  let method ← j.getObjValAs? String "method"
  let items ← (← j.getObjVal? "items").getArr?
  if j != Json.mkObj [("protocol",toJson 1),("llvm",.str pin),("profile",.str profile),
                       ("method",.str method),("items",.arr items)] then throw "header"
  if items.size > 128 then throw "batch"
  if method == "capabilities" && items.isEmpty then
    return Json.mkObj [("profile",.str profile),("llvm",.str pin),("maxWidth",toJson 256),
      ("maxNodes",toJson 64), ("queries",toJson ["defined-mask-cube"]),("flags",toJson ([] : List String)),("effects",.str "pure"),
      ("gfx1100IEEE",toJson hw.names),
      ("checked",toJson (checkedRules.map fun c => c.rule.json))]
  if !["evalFold","evalPinnedFold","evalIntrinsic","verifyBatch","evalBatch","wordSym","wordSymKind","replay","implies","feasible"].contains method then throw "unsupported"
  if items.isEmpty then throw "empty"
  return .arr (items.map fun i => match resultOf hw method i with
    | .ok j => j
    | .error msg => Json.mkObj [("diagnostic", .str (if msg == "unsupported" || msg == "unsupported divisor" then "unsupported" else "malformed")),
                               ("reason", .str msg)])

def readBytes (s : IO.FS.Stream) (n : Nat) : IO ByteArray := do
  let mut b := ByteArray.empty
  while b.size < n do
    let chunk ← s.read (n - b.size).toUSize
    if chunk.size == 0 then break
    b := b ++ chunk
  return b

def parse (b : ByteArray) : Result Json := do
  let some s := String.fromUTF8? b | throw "utf8"
  -- The wire alphabet excludes escapes, fractions and exponents.
  let mut quoted := false
  let mut depth := 0
  let mut digits := 0
  for c in s.toList do
    if c == '\\' then throw "escape"
    if c == '"' then quoted := !quoted
    else if !quoted then
      if c == '[' || c == '{' then depth := depth + 1
      if c == ']' || c == '}' then depth := depth - 1
      if digits > 0 && c == 'e' then throw "exponent"
      digits := if c.isDigit then digits + 1 else 0
      -- A right-associated conjunction can contain 256 atoms, inside a batch.
      if depth > 264 || digits > 6 || c == '.' || c == 'E' || c == '-' then throw "bounds"
  let j ← Json.parse s
  if j.compress != s then throw "noncanonical"
  return j

def worker (hw : Hardware) : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  for _ in [:256] do
    let h ← readBytes input 4
    if h.size == 0 then return
    let n := h.foldl (fun a b => a * 256 + b.toNat) 0
    if h.size != 4 || n == 0 || n > 262144 then throw (IO.userError "frame")
    let payload ← readBytes input n
    if payload.size != n then throw (IO.userError "short frame")
    let result := match (parse payload).bind (request hw) with
      | .ok j => j
      | .error _ => Json.mkObj [("diagnostic",.str "invalid request")]
    let body := result.compress.toUTF8
    if body.size > 4194304 then throw (IO.userError "response")
    let hdr := ByteArray.mk (#[24,16,8,0].map fun i => (body.size >>> i).toUInt8)
    output.write (hdr ++ body)
    output.flush

def mainWith (hw : Hardware) (args : List String) : IO UInt32 := do
  if args.isEmpty then
    worker hw
    return 0
  let some root := (← IO.appPath).parent.bind (·.parent) |>.bind (·.parent) |>.bind (·.parent)
    | throw (IO.userError "missing Lake project")
  let child ← IO.Process.spawn {
    cmd := "python3", args := #["-E", "-s", "-S", (root / "integration/cli.py").toString] ++ args.toArray }
  child.wait
