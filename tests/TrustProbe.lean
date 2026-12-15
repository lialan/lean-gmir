import Std.Tactic.BVDecide
import Lean.Util.CollectAxioms
import Lean.Elab.Command

-- These declarations are negative controls. Never import this file into GMIR.
namespace TrustProbe
open Lean

theorem nativeMask (x y : BitVec 32) (h : y &&& 0xffffffff = 0) : x ^^^ y = x := by
  bv_decide

theorem product (mul : BitVec 32 → BitVec 32 → BitVec 32)
    (x y z : BitVec 32) (h : x &&& 0xffffffff = y) : mul x z = mul y z := by
  fail_if_success bv_decide (config := { cegarRounds := 8 })
  bv_decide (config := { uf := true, cegarRounds := 8 })

theorem abstractSort (α : Type) (p q : α → Prop) (x : α)
    (h : ∀ y, p y → q y) (hx : p x) : q x := by
  bv_decide (config := { epr := true, uf := true, cegarRounds := 8 })

-- The same quantified implication with a concrete sort is outside this tactic path.
example (p q : BitVec 8 → Prop) (x : BitVec 8)
    (h : ∀ y, p y → q y) (hx : p x) : q x := by
  fail_if_success bv_decide (config := { epr := true, uf := true, cegarRounds := 8 })
  exact h x hx

axiom unchecked : False
theorem viaUnchecked : False := unchecked

run_cmd do
  for name in [``nativeMask, ``product, ``abstractSort, ``viaUnchecked, ``sorryAx] do
    let axioms ← collectAxioms name
    unless axioms.any fun ax => ![``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "expected an untrusted dependency in {name}"
    logInfo m!"rejected {name} {axioms}"

end TrustProbe
