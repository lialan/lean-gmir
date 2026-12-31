import GMIR.Machine.Selected
import GMIR.Separate.Search

/-! The query for a cell that separates two selected blocks with one addition. -/

namespace GMIR.Separate
open Machine.Selected GMIR.Separate.Bit

/-- The cell `(reg, lane)` after `Code.run`. `file` has the entry registers. -/
def cell (p : Code) (file : Nat → Word) (active : Bit) (reg lane : Nat) : M Word := do
  let before := file reg
  let added ← if p.copy == p.result && p.op.dst.val == reg then
      select active (← add (file p.op.lhs) (file p.op.rhs)) before
    else pure before
  match p.suffix with
  | .writeLane dst value l => return if dst.val == reg && l.val == lane then bits 32 value.toNat else added
  | _ => return added

def flag (p : Code) (scc : Bit) : Bit :=
  match p.suffix with
  | .compare x y => ofBool (x == y)
  | _ => scc

def named (p : Code) : List Nat × List Nat × List Nat :=
  let more := match p.suffix with
    | .writeLane dst _ lane => ([dst.val], [lane.val])
    | _ => ([], [])
  ([p.op.lhs.val, p.op.rhs.val, p.op.dst.val] ++ more.1, p.op.dst.val :: more.1, more.2)

/-- EXEC, SCC, the entry registers that are not zero, and the separating cell. A
    register or a lane that no instruction names has equal cells on both sides. -/
def selected (old new : Code) : IO (Nat × Bool × List (Nat × Nat) × Nat × Nat) := answer do
  let (words, outs, lanes) := named old
  let (words', outs', lanes') := named new
  let scc ← fresh
  let file ← (words ++ words').eraseDups.mapM fun r => return (r, ← variables 32)
  let read (r : Nat) : Word := (file.lookup r).getD (bits 32 0)
  let changed ← xorL (flag old (of scc)).v (flag new (of scc)).v
  let mut found : Array (Lit × Lit × Nat × Nat) := #[]
  for lane in (0 :: (lanes ++ lanes')).eraseDups do
    let active ← fresh
    for reg in (outs ++ outs').eraseDups do
      let a ← cell old read (of active) reg lane
      let b ← cell new read (of active) reg lane
      found := found.push (← orL changed (← equal a b).not.v, active, reg, lane)
  let rows := found
  let goal ← anyL (rows.map (·.1))
  let keys := (rows.map fun (_, a, _) => #[a]) ++ #[#[scc]] ++ (file.map fun (_, x) => literals x).toArray
  return (goal, keys, fun m =>
    let (_, active, reg, lane) := (rows.find? fun x => m.lit x.1).getD (1, -1, 0, 0)
    (if m.lit active then 2 ^ lane else 0, m.lit scc,
     (file.map fun (r, x) => (r, m.word x)).filter (·.2 != 0), reg, lane))

end GMIR.Separate
