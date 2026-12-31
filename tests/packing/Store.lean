import GMIR.PackedStore
import GMIR.Flags
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean GMIR GMIR.Packing

run_cmd do
  for name in [``extract_pack, ``byte_strictPack, ``store_pack, ``whole_iff, ``footprints, ``store_runs,
               ``firstByte, ``appendByte, ``packed, ``Bytes.permits, ``Packing.refines, ``Packing.not_refines] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "untrusted axiom {ax} in {name}"
    logInfo m!"{name} {axioms}"

/- One sequential context, no external changes to read memory or intermediate
   observations. A successful run for each alignment, at an address with just
   that alignment and with permission for exactly four bytes. -/
private def regs (a : Nat) : Regs := fun w _ => .val (if w = 64 then BitVec.ofNat w a else 0)

private def memory (a : Nat) : MemoryState :=
  ⟨fun _ _ => .poison, fun v b => if v = 1 ∧ a ≤ b ∧ b < a + 4 then 2 else 0⟩

-- The same successful states below meet both parts of the function premise.
example (d : EntryContract) (a : Nat) :
    EntryContract.Holds d (regs a) ∧ MemoryContract.Entry {frames := []} (memory a) := by
  refine ⟨fun _ _ _ => ⟨_, rfl⟩, ?_⟩
  constructor <;> simp [memory]

example (a : Nat) (h : a = 1 ∨ a = 2 ∨ a = 4) :
    ∃ u, MemoryRuns ((vector 0 a).laneInsts 1 0 [(1, 0), (2, 1), (3, 2), (4, 3)] ++
      (vector 0 a).rangeInsts (some 5)) ⟨regs a, memory a⟩ (some u) ∧
      (word 0 1 a).run ⟨regs a, memory a⟩ = some ⟨regs a, u.mem⟩ := by
  let l := [(1, 0), (2, 1), (3, 2), (4, 3)]
  let e := vector 0 a
  have expanded : e.vector 1 l (some 5) = some (e.laneInsts 1 0 l ++ e.rangeInsts (some 5)) := by
    unfold e
    rcases h with rfl | rfl | rfl <;> rfl
  have good : e.whole ⟨regs a, memory a⟩ = some a := by
    unfold e
    rcases h with rfl | rfl | rfl <;> rfl
  have run := (store_runs (dest := 0) (reg := 1) h expanded (memory a) (regs a) (regs a)
    rfl (fun _ => .val 0) (by simp) rfl rfl).2.2
  unfold e at good
  rw [good] at run
  obtain ⟨s, m, step, runs, _⟩ := run
  exact ⟨⟨s, m⟩, (runs _).2 rfl, step⟩

-- The overflow happens after entry, so defined entry bits do not prevent it.
example (e : Env) : (Flags.addNSW (.lit 0x7fffffff) (.lit 1) : Expr 32).eval e = .poison := by
  rfl

-- Any early freeze preserves every defined byte, for every target choice.
example (x : Fin 4 → Value 32) (choice : Fin 4 → BitVec 32) (i : Fin 4) :
    GMIR.Refines (resizeVal false (x i))
      (byteOf (strictPack fun j => freeze (x j) (choice j)) i.val) := by
  rw [byte_strictPack _ (by intro j; cases x j <;> simp [freeze])]
  cases x i <;> simp [resizeVal, freeze, GMIR.Refines]

-- A late freeze permits zero for byte zero, where the vector requires 42.
private def partialLanes (i : Fin 4) : Value 32 :=
  [Value.val 42, .poison, .val 17, .val 99][i.val]

example : strictPack partialLanes = .poison := by rfl
example : ¬ GMIR.Refines (resizeVal false (partialLanes 0))
    (byteOf (freeze (strictPack partialLanes) 0) 0) := by
  change ¬ (42#8 = 0)
  decide
