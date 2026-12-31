import GMIR.Licence
import GMIR.Separate.Command

/-!
The query for a refutation under a licence. The new side has one selection of its rewrites, and its result must differ
from the results of ALL variants of the old side.
-/

namespace GMIR.Separate
open Lean Elab Command

def floatingEach (olds : List FPProgram) (new : FPProgram) (entries : List Entry) (fuel := 1)
    (pointers : Option PointerPremise := none) (signs := false) : IO (Registers × Coins) :=
  withSigns signs fun signs => answer (signs := signs) do
    let form (p : FPProgram) := p.blocks.map fun b => ⟨b.insts.map .site, b.term⟩
    let i ← inputs entries false pointers
    let after ← walkPaths true (form new) i.file fuel
    let mut before := #[]
    for old in olds do before := before ++ (← walkPaths false (form old) i.file fuel)
    let goal ← separated before after
    let s ← get
    return (goal, i.keys ++ coinKeys s, fun m => (i.regs m, coinsOf s fuel (longest (form new)) m))

/-- The numbers for selection `k`: one bit of `k` for each marked pick. -/
def pickRow : List Bool → Nat → List Nat
  | true :: bs, k => k % 2 :: pickRow bs (k / 2)
  | false :: bs, k => 0 :: pickRow bs k
  | [], _ => []

/-- Put the selected picks into the row of the other choices. -/
def joinRow : List Bool → List Nat → List Nat → List Nat
  | b :: bs, picks, row => (if b then picks.headD 0 else row.headD 0) :: joinRow bs picks.tail row.tail
  | [], _, row => row

/-- `regs` and `coins`. The query looks only at the selections `ks` of the new side. For each other one the driver knows an
equal form of the old side. -/
def solveLicensed (tag : String) (obs : List (Nat × Nat)) (A B : List FPInst) (as bs : List Bool)
    (ks : List Nat) (entries : List (Nat × Nat)) (pointers : Option PointerPremise := none) (signs := false) :
    CommandElabM Unit := do
  let olds := variantBlocks tag obs A as
  let mut failure := "no selection of the new side"
  let mut first := true
  for k in ks do
    let row := pickRow bs k
    let B' := fixInsts B (fixesOf bs row)
    if h : B'.all FPInst.direct = true then
      try
        let (regs, coins) ← floatingEach olds (oneBlock tag obs B' h) (entriesOf entries) (pointers := pointers)
          (signs := signs)
        let full := joinRow bs row (coins.headD [])
        define `regs regs
        define `coins [(full.reverse.dropWhile (· == 0)).reverse]
        return
      catch e =>
        -- A search without an end is more important than one without an answer.
        let why ← e.toMessageData.toString
        if first || failure == nothing then failure := why
        first := false
  throwError failure

end GMIR.Separate
