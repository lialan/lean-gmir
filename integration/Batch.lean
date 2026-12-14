import GMIR.Decode
import Lean
/- Isolated candidate prover. Never import native proofs into the strict registry. -/
open Lean GMIR
deriving instance ToExpr for GMIR.Op
deriving instance ToExpr for GMIR.Pred
deriving instance ToExpr for GMIR.Expr
deriving instance ToExpr for GMIR.Guard
deriving instance ToExpr for GMIR.Output
deriving instance ToExpr for GMIR.Rule

open Lean.Elab Lean.Meta

theorem oneCases (x : Value 1) :
    x = .val 0 ∨ x = .val 1 ∨ x = .poison := by
  have h : ∀ b : BitVec 1, b = 0 ∨ b = 1 := by decide
  cases x <;> simp
  exact h _

theorem andOneNat {w : Nat} (x : BitVec w) :
    (x &&& 1#w).toNat = if x.getLsbD 0 then 1 else 0 := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases w <;> cases h : x.getLsbD 0 <;> simp_all

theorem selfShift {w : Nat} (x : BitVec w) :
    resizeVal (w := 1) false (shift (· <<< ·) (.val x) (.val x)) =
    if x.toNat < w then .val 0 else .poison := by
  simp only [shift]
  split
  · simp only [resizeVal,Bool.false_eq_true,ite_false,Value.val.injEq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : i = 0 := by omega
    subst i
    by_cases h : x = 0
    · simp [h]
    · have hn : 0 < x.toNat := Nat.pos_of_ne_zero (fun he => h (BitVec.eq_of_toNat_eq he))
      simp [BitVec.getLsbD_shiftLeft, Nat.not_le.mpr hn]
  · rfl

def proveCandidate (r : Rule) (id : Nat) : TermElabM Unit := do
  let name := Name.mkSimple s!"case_{id}"
  let goal := mkApp (mkConst ``Rule.Valid) (toExpr r)
  let env := mkIdent `e
  let mut casesStx := #[]
  for (w,i) in r.inputs.zipIdx do
    if w == 1 then
      casesStx := casesStx.push (← `(tactic| all_goals
        rcases oneCases (GMIR.Env.read $env 1 $(quote i)) with h | h | h <;> try rw [h]))
    else casesStx := casesStx.push (← `(tactic| all_goals cases GMIR.Env.read $env $(quote w) $(quote i)))
  let proof ← `(by
    intro $env _ hg o h
    simp only [Guard.holds] at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    repeat' first | subst o | rcases h with h | h
    all_goals simp only [GMIR.Expr.eval]
    $casesStx:tactic*
    all_goals try simp only [selfShift]
    all_goals try (split <;> simp only [resizeVal,Refines,Op.eval,band,strict])
    all_goals try simp only [Op.eval,compareVal,absVal,choose,shift,resizeVal,band,bor,bxor,
      GMIR.add,sub,strict]
    all_goals try simp only [andOneNat,BitVec.toNat_ofBool, Bool.toNat]
    all_goals try simp [strict, choose,
        resizeVal, shift, compareVal, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
    all_goals try omega
    all_goals try split <;> simp_all [strict, choose, resizeVal, shift, compareVal, bne_iff_ne]
    all_goals try omega
    all_goals repeat' (split <;> simp_all [strict, choose, shift, resizeVal, bne_iff_ne])
    all_goals try simp [Refines]
    all_goals try omega
    all_goals repeat' (split <;> simp_all [Refines, strict, choose, shift, resizeVal])
    all_goals try bv_normalize
    all_goals bv_decide)
  let term ← Term.elabTermEnsuringType proof goal
  Term.synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars term
  addDecl (.thmDecl {name, type := goal, value, levelParams := []})
  let axs ← collectAxioms name
  let extra := axs.filter fun a => ![``propext, ``Classical.choice, ``Quot.sound].contains a
  for a in extra do
    unless a.toString.contains "._native.bv_decide.ax_" do
      throwError "unexpected axiom {a} in {name}"
  IO.println (Json.mkObj [("dag",r.json), ("index",toJson id),
    ("axioms",toJson (axs.map Name.toString)),
    ("tier",.str (if extra.isEmpty then "kernel" else "native"))]).compress

set_option maxErrors 1000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
run_cmd do
  let some path ← IO.getEnv "GMIR_JOBS" | throwError "missing job file"
  let raw ← IO.FS.readFile path
  let .ok (.arr jobs) := Json.parse raw | throwError "bad jobs"
  for (j,i) in jobs.zipIdx do
    let .ok r := decode j | throwError "bad dag {i}"
    Command.liftTermElabM (proveCandidate r i)
