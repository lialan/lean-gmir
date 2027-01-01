import GMIR.Separate.Search
import Lean.Elab.Command

/-!
Commands of the generated refutations. Each command solves one query and adds
its answer as definitions. These are data without a proof: the theorem after
the command must hold for them.
-/

namespace GMIR.Separate
open Lean Elab Command

deriving instance ToExpr for GMIR.MemoryWitness

def define {α : Type} [ToExpr α] (name : Name) (x : α) : CommandElabM Unit := do
  let name := (← getCurrNamespace) ++ name
  liftCoreM <| addAndCompile <| .defnDecl {
    name, levelParams := [], type := toTypeExpr α, value := toExpr x
    hints := .abbrev, safety := .safe }
  -- The proof after the command can unfold the definition with `simp`.
  liftCoreM <| enableRealizationsForConst name

def entriesOf (xs : List (Nat × Nat)) : List Entry := xs.map fun (w, r) => { w, reg := r }

/-- `inputs` and `poisonInputs` of a rewrite. -/
def solveRewrite (r : Rule) (poison : Bool) (numbers : Option Numbers) (quiet : List Nat)
    (lanes : Option Nat) : CommandElabM Unit := do
  let (xs, gone) ← rewrite r poison numbers quiet lanes
  define `nativeWitnessInputs xs
  define `poisonInputs gone

/-- `regs`, `coins` and the position `separatingBit`. -/
def solveChoice (old new : ChoiceProgram) (entries : List (Nat × Nat)) (poison : Bool)
    (pointers : Option PointerPremise := none) : CommandElabM Unit := do
  let (regs, coins, bit) ← choice old new (entriesOf entries) poison (pointers := pointers)
  define `regs regs
  define `coins coins
  define `separatingBit bit

/-- `regs` and `coins`. `signs` says that the old side has a free sign for a zero result. -/
def solveFloating (old new : FPProgram) (entries : List (Nat × Nat)) (fuel : Nat)
    (pointers : Option PointerPremise := none) (signs := false) : CommandElabM Unit := do
  let (regs, coins, _) ← floating old new (entriesOf entries) fuel pointers signs
  define `regs regs
  define `coins coins

/-- `witness`, and `targetTraps` for the end of the new side. -/
def solveMemory (C : MemoryContract) (old new : MemoryProgram) (entries : List Entry) (normal : Bool)
    (blocks := false) (pointers : Option PointerPremise := none) (object : Option ObjectPremise := none)
    (origins widths : List (Nat × Nat) := []) : CommandElabM Unit := do
  let w := (← memory old new entries normal (hidden := C.hidden) (blocks := blocks) (origins := origins) (widths := widths)
    (pointers := pointers) (object := object)).witness
  define `witness w
  define `targetTraps (MemoryProgram.traps C new w)

/-- `witness`, for programs with floating-point sites. The new side has no undefined behavior. -/
def solveFloatingMemory (C : MemoryContract) (old new : FPMemoryProgram) (entries : List (Nat × Nat)) (fuel : Nat)
    (pointers : Option PointerPremise := none) (signs := false) : CommandElabM Unit := do
  let w := (← floatingMemory old new (entriesOf entries) true fuel C.hidden pointers signs).witness
  define `witness { w with probes := w.probes.filter fun p => C.observes p.1 }

/-- `inputs`, and the lead and the period `oldTrace` and `newTrace`. -/
def solveProgram (old new : Program) (entries : List (Nat × Nat)) (total : Bool)
    (keep : Option (List (Nat × Nat) × List (Nat × Nat))) (facts : ResultFacts := {})
    (pointers : Option PointerPremise := none) : CommandElabM Unit := do
  let (xs, before, after) ← program old new entries total keep facts pointers
  define `inputs xs
  define `oldTrace before
  define `newTrace after

end GMIR.Separate
