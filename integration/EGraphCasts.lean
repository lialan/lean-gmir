import GMIR.Region
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace GMIR.EGraph
open Expr

/-- All signed and unsigned bytes are exactly representable in both formats. -/
def casts (s : Bool) : List Output :=
  let a : Expr 8 := input 0
  let h : Expr 16 := toFP s a
  let f : Expr 32 := toFP s a
  [⟨32, fpResize h, f⟩,
   ⟨16, fpResize f, h⟩,
   ⟨8, fromFPSat s h, a⟩,
   ⟨16, fromFPSat s h, resize s a⟩,
   ⟨4, fromFPSat s h, truncSat (if s then .signed else .unsigned) a⟩,
   if s then ⟨4, fromFPSat false h, truncSat .signedToUnsigned a⟩
   else ⟨16, fromFPSat true h, resize false a⟩]

def agrees (e : Env) (s : Bool) :=
  (casts s).all fun o => decide (o.src.eval e = o.dst.eval e)

def singleByte (x : Value 8) : Env :=
  ⟨fun _ _ => resizeVal false x, fun _ _ => ⟨0,0⟩⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem defined : ∀ s : Bool, ∀ x : BitVec 8, agrees (singleByte (.val x)) s = true := by
  decide +kernel

theorem exactByte (e : Env) (s : Bool) : ∀ o ∈ casts s, o.src.eval e = o.dst.eval e := by
  suffices agrees e s = true by simpa [agrees] using this
  cases h : e.read 8 0 with
  | poison => cases s <;> simp [agrees, casts, Expr.eval, h, convert, resizeVal, SaturatingTrunc.eval]
  | val x =>
    have eq := defined s x
    cases s <;> simpa only [agrees, casts, List.all_cons, List.all_nil, Expr.eval, h, singleByte, resizeVal,
      Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_eq] using eq

open Lean in
run_cmd do
  let axioms ← collectAxioms ``exactByte
  for ax in axioms do
    unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
      throwError "unexpected axiom {ax} in exactByte"
  let dags := [true, false].flatMap fun s =>
    (casts s).map fun o => (Rule.mk [8] .always [o]).json
  IO.println (toJson ((``exactByte).toString, axioms.map toString, dags)).compress

end GMIR.EGraph
