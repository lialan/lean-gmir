import GMIR

/-!
Control flow, observations and poison in complete programs (B01).

The first part gives the meaning of `G_SELECT`, `G_BRCOND` and `G_PHI`, at each
width. The second part proves and refutes small programs with the lemmas of
`GMIR/Simulation.lean`. `tests/test_control.py` makes Lean check this file.
-/

namespace RegionControl
open GMIR RegionCore

variable {w : Nat}

theorem bit (x : BitVec 1) : x = 1 ∨ x = 0 := by revert x; decide

/-! ## G_SELECT: B21 and B22 -/

/-- The result has a value exactly if the condition has a value and the selected operand has
    this value. The other operand does not occur. -/
theorem select_defined_iff {c : Value 1} {x y : Value w} {v : BitVec w} :
    choose c x y = .val v ↔ (c = .val 1 ∧ x = .val v) ∨ (c = .val 0 ∧ y = .val v) := by
  cases c with
  | poison => simp [choose]
  | val c => rcases bit c with rfl | rfl <;> simp [choose]

theorem select_true (x : BitVec w) : choose (.val 1) (.val x) .poison = .val x := rfl
theorem select_false (x : BitVec w) : choose (.val 0) .poison (.val x) = .val x := rfl
theorem select_poison_condition (x y : Value w) : choose .poison x y = .poison := rfl

/-- A strict Boolean operation is poison if one operand is poison. -/
theorem strict_poison (a : Value 1) :
    Op.and.eval a .poison = .poison ∧ Op.and.eval .poison a = .poison ∧
    Op.or.eval a .poison = .poison ∧ Op.or.eval .poison a = .poison := by
  cases a <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem and_to_select (a b : Value 1) : Refines (Op.and.eval a b) (choose a b (.val 0)) := by
  cases a with
  | poison => trivial
  | val a =>
    cases b with
    | poison => trivial
    | val b => rcases bit a with rfl | rfl <;> rcases bit b with rfl | rfl <;> rfl

theorem or_to_select (a b : Value 1) : Refines (Op.or.eval a b) (choose a (.val 1) b) := by
  cases a with
  | poison => trivial
  | val a =>
    cases b with
    | poison => trivial
    | val b => rcases bit a with rfl | rfl <;> rcases bit b with rfl | rfl <;> rfl

/-- The reverse is wrong: the select skips a poison operand and the strict operation reads it. -/
theorem select_to_and : ¬ ∀ a b : Value 1, Refines (choose a b (.val 0)) (Op.and.eval a b) :=
  fun h => h (.val 0) .poison
theorem select_to_or : ¬ ∀ a b : Value 1, Refines (choose a (.val 1) b) (Op.or.eval a b) :=
  fun h => h (.val 1) .poison

/-! ## G_BRCOND and G_PHI: B23 -/

/-- A branch on poison is immediate undefined behavior, for each pair of successors. -/
theorem branch_poison {s : Regs} {c t f : Nat} {tp fp : List Inst} (h : s 1 c = .poison) :
    (Jump.brcond c t tp f fp).exec s = .undef := by simp [Jump.exec, h]

/-- Only the PHIs of the edge that the execution takes are in the next state. -/
theorem branch_true {s : Regs} {c t f : Nat} {tp fp : List Inst} (h : s 1 c = .val 1) :
    (Jump.brcond c t tp f fp).exec s = .next ⟨t, transfer tp s⟩ := by simp [Jump.exec, h]
theorem branch_false {s : Regs} {c t f : Nat} {tp fp : List Inst} (h : s 1 c = .val 0) :
    (Jump.brcond c t tp f fp).exec s = .next ⟨f, transfer fp s⟩ := by simp [Jump.exec, h]

/-- Each PHI of an edge reads the state before the edge, so the assignment is parallel. -/
theorem phi_value {xs : List Inst} (s : Regs) (once : (xs.map Inst.def).Nodup) {i : Inst} (m : i ∈ xs) :
    transfer xs s i.w i.dst = i.e.eval s.env := transfer_get s once m

/-- Two PHIs that exchange their registers. -/
theorem phi_exchange (s : Regs) :
    let t := transfer [⟨w, 1, .input 2⟩, ⟨w, 2, .input 1⟩] s
    t w 1 = s w 2 ∧ t w 2 = s w 1 := by
  simp [transfer, Regs.set, Expr.eval, Regs.env]

/-! ## The complement of a condition: B24 -/

theorem flip_poison : GMIR.flip .poison = .poison := rfl
theorem flip_val (x : BitVec 1) : GMIR.flip (.val x) = .val (x ^^^ 1) := rfl
theorem flip_flip (x : Value 1) : GMIR.flip (GMIR.flip x) = x := by
  cases x with
  | poison => rfl
  | val x => rcases bit x with rfl | rfl <;> rfl

def blocksOf (p : Pred) (t f : Nat) : List Block :=
  [⟨[⟨1, 1, .cmp p (.input 100 : Expr 32) (.input 101)⟩], .brcond 1 t [] f []⟩,
   ⟨[], .br 3 [⟨32, 5, .input 100⟩]⟩, ⟨[], .br 3 [⟨32, 5, .input 101⟩]⟩, ⟨[], .ret "ret" [(32, 5)]⟩]

/-- The program returns the first input from block 1 and the second input from block 2. The parameters
    are the predicate and the successors of a true and of a false condition. -/
def prog (p : Pred) (t f : Nat) (ok : closedBlocks (blocksOf p t f) = true := by decide) : Program :=
  ⟨blocksOf p t f, ok⟩

def less (p : Pred) : List Inst := [⟨1, 1, .cmp p (.input 100 : Expr 32) (.input 101)⟩]

/-- The local statement: `uge` refines the complement of `ult`, poison included. -/
theorem inverted_rule :
    (flipRule (less .ult) (less .uge) [(32, 100, 100), (32, 101, 101)] [] [] [(true, 1, 1, 1)]).Valid := by
  intro e _ _ o ho
  simp only [flipRule, List.map_cons, List.map_nil, List.mem_singleton] at ho
  subst ho
  show Refines (GMIR.flip (compareVal .ult (e.read 32 0) (e.read 32 1))) (compareVal .uge (e.read 32 0) (e.read 32 1))
  cases e.read 32 0 with
  | poison => trivial
  | val x =>
    cases e.read 32 1 with
    | poison => trivial
    | val y =>
      show BitVec.ofBool (x.ult y) ^^^ 1 = BitVec.ofBool (y.ule x)
      have h : y.ule x = !x.ult y := by
        simp only [BitVec.ule, BitVec.ult]
        rw [← decide_not]
        exact decide_eq_decide.2 (by omega)
      rw [h]
      cases x.ult y <;> rfl

/-- The condition has no claim under its own name. Its complement has one. -/
def after : Rel := { kill := killSet [1], flips := [(1, 1)] }
def rels : Nat → Rel := fun pc => if pc = 0 then {} else { kill := killSet [1] }

theorem inverted_refines : (prog .ult 1 2).Refines (prog .uge 2 1) :=
  Program.refines_of_blocks rels (by decide)
    (.cons (.mk (InstsSim.flipRegion (D' := after) inverted_rule (by decide)) (by decide))
      (.cons (.mk (.same (by decide)) (by decide)) (.cons (.mk (.same (by decide)) (by decide))
        (.cons (.mk (.same (by decide)) (by decide)) (.nil _)))))

/-- The check needs the complement for exchanged successors, and the plain relation for equal ones. -/
theorem exchange_needs_complement : termOK rels {} (.brcond 1 1 [] 2 []) (.brcond 1 2 [] 1 []) = false := by decide
theorem complement_needs_exchange : termOK rels after (.brcond 1 1 [] 2 []) (.brcond 1 1 [] 2 []) = false := by decide
/-- A write to the condition removes the claim. -/
theorem complement_is_framed :
    newOnlyOK after ⟨1, 1, .lit 0⟩ after = false ∧ oldOnlyOK after ⟨1, 1, .lit 0⟩ after = false := by decide

/-! ## Refutations: B25 and B27 -/

def inputs (a b : Nat) : Regs := fun w i => .val (BitVec.ofNat w (if i = 100 then a else b))
def seen (v : Value 32) : Obs := ⟨"ret", [⟨32, 5, v⟩]⟩

theorem refuted {old new : Program} {z : Regs} {n m : Nat} {o o' : Obs}
    (ho : old.machine.run n (Program.init z) = .done o) (hn : new.machine.run m (Program.init z) = .done o')
    (bad : ¬ ObsRefines o o') : ¬ old.Refines new := by
  intro h
  obtain ⟨_, hr, rel⟩ := h.returns z trivial o ⟨n, ho⟩
  exact bad (Machine.Returns.unique hr ⟨m, hn⟩ ▸ rel)

theorem seen_ne {a b : BitVec 32} (h : a ≠ b) : ¬ ObsRefines (seen (.val a)) (seen (.val b)) := by
  simp [ObsRefines, seen, SeenAll, SeenRefines, Refines, h]

theorem condition_only : ¬ (prog .ult 1 2).Refines (prog .uge 1 2) :=
  refuted (z := inputs 1 2) (n := 3) (m := 3) (o := seen (.val 1)) (o' := seen (.val 2)) rfl rfl (seen_ne (by decide))
theorem successors_only : ¬ (prog .ult 1 2).Refines (prog .ult 2 1) :=
  refuted (z := inputs 1 2) (n := 3) (m := 3) (o := seen (.val 1)) (o' := seen (.val 2)) rfl rfl (seen_ne (by decide))

/-! ## Dead and observed poison: B26 and B27 -/

/-- A shift by the width: poison for each input. -/
def big : Inst := ⟨32, 7, .shl (.input 100 : Expr 32) (.lit 32 : Expr 32)⟩
def copy : Inst := ⟨32, 5, .bin .xor (.input 100) (.lit 0)⟩
def one (insts : List Inst) (r : Nat) : Program := ⟨[⟨insts, .ret "ret" [(32, r)]⟩], rfl⟩
def noBig : Rel := { kill := killSet [7] }

theorem big_is_poison (s : Regs) : big.exec s = some (s.set 32 7 .poison) := by
  have h : (big.e).eval s.env = .poison := by
    simp only [big, Expr.eval]
    cases s.env.read 32 100 <;> simp [shift]
  simp only [Inst.exec]
  rw [h]
  rfl

theorem dead_poison_removed : (one [big, copy] 5).Refines (one [copy] 5) :=
  Program.refines_of_blocks (fun _ => {}) (by decide)
    (.cons (.mk ((InstsSim.oldOnly (D' := noBig) (by decide)).append (.same (by decide))) (by decide)) (.nil _))
theorem dead_poison_added : (one [copy] 5).Refines (one [big, copy] 5) :=
  Program.refines_of_blocks (fun _ => {}) (by decide)
    (.cons (.mk ((InstsSim.newOnly (D' := noBig) (by decide)).append (.same (by decide))) (by decide)) (.nil _))

/-- A return of poison is a normal return. It does not refine a defined value. -/
theorem poison_observed : ¬ (one [copy] 5).Refines (one [big] 7) :=
  refuted (z := inputs 3 0) (n := 1) (m := 1) (o := seen (.val 3)) (o' := ⟨"ret", [⟨32, 7, .poison⟩]⟩) rfl rfl
    (by simp [ObsRefines, seen, SeenAll, SeenRefines, Refines])

end RegionControl

#print axioms RegionControl.select_defined_iff
#print axioms RegionControl.strict_poison
#print axioms RegionControl.and_to_select
#print axioms RegionControl.or_to_select
#print axioms RegionControl.select_to_and
#print axioms RegionControl.select_to_or
#print axioms RegionControl.branch_poison
#print axioms RegionControl.branch_true
#print axioms RegionControl.branch_false
#print axioms RegionControl.phi_value
#print axioms RegionControl.phi_exchange
#print axioms RegionControl.flip_flip
#print axioms RegionControl.inverted_rule
#print axioms RegionControl.inverted_refines
#print axioms RegionControl.condition_only
#print axioms RegionControl.successors_only
#print axioms RegionControl.big_is_poison
#print axioms RegionControl.dead_poison_removed
#print axioms RegionControl.dead_poison_added
#print axioms RegionControl.poison_observed
#print axioms GMIR.InstsSim.flipRegion
#print axioms GMIR.InstsSim.flipTraps
#print axioms GMIR.edgeAny_sound
#print axioms GMIR.term_sound
