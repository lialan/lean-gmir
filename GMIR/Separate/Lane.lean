import GMIR.Separate.Search
import GMIR.FPSelect

/-!
The query for the lanes of a binary32 comparison and select. Each lane reads its
separate input and has a separate choice, so one lane is enough for a refutation.
-/

namespace GMIR.Separate
open Lean GMIR.Separate.Bit

/-- One lane of `FPSelect`. The coin is absent on the old side. -/
def laneValue (op : FPSelect.Lane) (x : Word) (coin : Option (Nat → S Bit)) : S (Word × Lit) := do
  let f := FPFormat.single
  match op with
  | .maximum c =>
    let c := bits 32 c.toNat
    let nan ← Bit.or (← isNaN f x) (← isNaN f c)
    let known : Lit := if coin.isSome then 1 else -nan.v
    let (bad, r) ← (match ← extremes .maximum f x c none with
      | #[(_, o)] => return o
      | _ => throw "lane" : M Outcome)
    let some coin := coin | return (r, known)
    let row ← (Array.range 5).mapM coin
    let out ← outcome f (← nanOperands f #[x, c]) (some fun k => return row[k]!) (bad, r)
    return (out[0]!.2.x, known)
  | .select c mask loose =>
    let hit ← anyB ((← ordering f x (bits 32 c.toNat)).zipIdx.filterMap fun (b, k) =>
      if mask.testBit k then some b else none)
    let v ← select hit (bits 32 c.toNat) x
    if !loose then return (v, 1)
    let zero ← isZero f v
    let some coin := coin | return (v, -zero.v)
    let flip ← Bit.and zero (← coin 0)
    return (v.pop.push (← Bit.xor (msb v) flip), 1)

/-- The lane, its input, the choice of the new side and both results. The proof
    has the premise that the old result does not depend on a choice. -/
def lanes (pairs : List (FPSelect.Lane × FPSelect.Lane)) : IO (List Nat) := answer do
  let x ← variables 32
  let mut rows : Array (Lit × Word × Word) := #[]
  for (old, new) in pairs do
    let (a, fixed) ← laneValue old x none
    let (b, _) ← laneValue new x (some (coinBit (0, 0)))
    rows := rows.push (← andL fixed (← (← equal a b).not.must), a, b)
  let s ← get
  let found := rows
  return (← anyL (found.map (·.1)), #[literals x] ++ coinKeys s, fun m =>
    let lane := (found.findIdx? fun (l, _) => m.lit l).getD 0
    let (_, a, b) := found[lane]!
    [lane, m.word x, (coinsOf s 1 1 m).flatten.headD 0, m.word a, m.word b])

end GMIR.Separate
