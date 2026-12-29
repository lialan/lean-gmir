import GMIR.Refute
import GMIR.AllDone

/-!
Programs with nondeterministic values (Phase 2.6, C01).

A `ChoiceProgram` is a `Program` in which an instruction can also be a choice
site. A site takes one arbitrary number each time it executes and writes the
result to a register. The consequences are the choice rules of the model:

* each use of the register reads the same value, in each block and region;
* two sites, or two executions of one site in a loop, have independent choices;
* the result of a site is a defined value, except `anyext` of poison.

| Site | Operation | Result |
|---|---|---|
| `pick` | `G_IMPLICIT_DEF`, an `undef` operand, one use of an `IMPLICIT_DEF` register | any defined value |
| `freeze` | `G_FREEZE` | the operand, or any defined value for poison |
| `anyext` | `G_ANYEXT` | the operand in the low bits, any high bits, poison for poison |
| `use` | one use of a register that `IMPLICIT_DEF` defines on some paths only | the register, or any defined value if its flag is 1 |
| `call` | an operation whose result set is a function of the operand and a choice number, for example a conversion (GMIR/FPProgram.lean) | one of the results, poison for poison |
| `call₂`, `call₃` | the same for two and three operands, for example G_FADD and G_FMA | one of the results, poison if an operand is poison |

`IMPLICIT_DEF` defines a register without a value, and "each use may observe a
different value" (TargetOpcodes.def). So its site is not at the definition: the
importer puts a `pick` before each instruction that uses the register. COPY and
PHI pass on that a register has no value. If this depends on the path, a second
register of width 1 holds the flag, and `use` reads both.

The behaviors are those of an `NMachine`, and the claim is `BehaviorRefines`.
Thus there is one contract for deterministic and nondeterministic programs.
`Program.withChoices_refinesOn` proves that a program without sites has the
same claim in both models.

For `G_IMPLICIT_DEF`, `pick` gives one value to all reads of a definition. LLVM
`undef` can give each read another value. The importer
(`integration/region_choice.py`, `sharing`) reports each program for which the
two readings can differ. Such a program must not get a function verdict.

This file adds only the sites. The meaning of each other instruction, its flags
and its traps are `Inst.exec`, and a branch on poison is undefined by `Jump.exec`.
-/

namespace GMIR
open Lean RegionCore

/-! ## Semantics -/

/-- The value that one use of a register reads. The flag is 1 if the register
    has no value. The importer always defines the flag. -/
def useValue {w : Nat} (flag : Value 1) (x : Value w) (choice : BitVec w) : Value w :=
  match flag with
  | .poison => .poison
  | .val b => if b = 1#1 then .val choice else x

/-- The value of a `call`. A poison operand gives poison. -/
def siteValue {v : Nat} (w : Nat) (run : Nat → Nat → Nat) (n : Nat) : Value v → Value w
  | .poison => .poison
  | .val x => .val (BitVec.ofNat w (run x.toNat n))

/-- The value of a `call₂`. Each poison operand gives poison. -/
def siteValue₂ {v : Nat} (w : Nat) (run : Nat → Nat → Nat → Nat) (n : Nat) : Value v → Value v → Value w
  | .val x, .val y => .val (BitVec.ofNat w (run x.toNat y.toNat n))
  | .val _, .poison => .poison
  | .poison, _ => .poison

/-- The value of a `call₃`. Each poison operand gives poison. -/
def siteValue₃ {v : Nat} (w : Nat) (run : Nat → Nat → Nat → Nat → Nat) (n : Nat) : Value v → Value v → Value v → Value w
  | .val x, .val y, .val z => .val (BitVec.ofNat w (run x.toNat y.toNat z.toNat n))
  | .val _, .val _, .poison => .poison
  | .val _, .poison, _ => .poison
  | .poison, _, _ => .poison

inductive ChoiceInst where
  | det (i : Inst)
  | pick (w dst : Nat)
  | freeze (w dst src : Nat)
  /-- `v` is the width of the operand and `w` the width of the result. -/
  | anyext (v w dst src : Nat)
  /-- `flag` is a register of width 1. -/
  | use (w dst src flag : Nat)
  /-- `run x n` is the result for the operand `x` and the choice number `n`, and `n` has `c` bits.
      The name identifies the function in a report only. -/
  | call (name : String) (v w c : Nat) (run : Nat → Nat → Nat) (dst src : Nat)
  /-- The same for two and three operands of width `v`, for example G_FADD and G_FMA. -/
  | call₂ (name : String) (v w c : Nat) (run : Nat → Nat → Nat → Nat) (dst a b : Nat)
  /-- The same for three operands of width `v`, for example G_FMA. -/
  | call₃ (name : String) (v w c : Nat) (run : Nat → Nat → Nat → Nat → Nat) (dst a b d : Nat)

/-- One execution with the choice number `n`. Each value of width `w` is
    `BitVec.ofNat w n` for some `n`. A deterministic instruction ignores `n`. -/
def ChoiceInst.run (s : Regs) (n : Nat) : ChoiceInst → Option Regs
  | .det i => i.exec s
  | .pick w dst => some (s.set w dst (.val (BitVec.ofNat w n)))
  | .freeze w dst src => some (s.set w dst (GMIR.freeze (s w src) (BitVec.ofNat w n)))
  | .anyext v w dst src => some (s.set w dst (GMIR.anyext (s v src) (BitVec.ofNat w n)))
  | .use w dst src flag => some (s.set w dst (useValue (s 1 flag) (s w src) (BitVec.ofNat w n)))
  | .call _ v w c run dst src => some (s.set w dst (siteValue w run (n % 2 ^ c) (s v src)))
  | .call₂ _ v w c run dst a b => some (s.set w dst (siteValue₂ w run (n % 2 ^ c) (s v a) (s v b)))
  | .call₃ _ v w c run dst a b d => some (s.set w dst (siteValue₃ w run (n % 2 ^ c) (s v a) (s v b) (s v d)))

def ChoiceInst.def : ChoiceInst → Nat × Nat
  | .det i => (i.w, i.dst)
  | .pick w dst => (w, dst)
  | .freeze w dst _ => (w, dst)
  | .anyext _ w dst _ => (w, dst)
  | .use w dst _ _ => (w, dst)
  | .call _ _ w _ _ dst _ => (w, dst)
  | .call₂ _ _ w _ _ dst _ _ => (w, dst)
  | .call₃ _ _ w _ _ dst _ _ _ => (w, dst)

/-- The possible results of an instruction list. `none` is undefined behavior.
    Each instruction has its own choice number. -/
inductive Runs : List ChoiceInst → Regs → Option Regs → Prop
  | nil (s : Regs) : Runs [] s (some s)
  | trap {i : ChoiceInst} {rest : List ChoiceInst} {s : Regs} {n : Nat} :
      i.run s n = none → Runs (i :: rest) s none
  | cons {i : ChoiceInst} {rest : List ChoiceInst} {s t : Regs} {n : Nat} {r : Option Regs} :
      i.run s n = some t → Runs rest t r → Runs (i :: rest) s r

structure ChoiceBlock where
  insts : List ChoiceInst
  term : Jump

/-- The end of a block after the result of its instructions. -/
def Jump.after (j : Jump) : Option Regs → Step Config Obs
  | none => .undef
  | some t => j.exec t

/-- The entry block and each jump target exist. -/
def closedTerms (js : List Jump) : Bool :=
  decide (0 < js.length) && js.all fun j => j.targets.all fun t => decide (t < js.length)

structure ChoiceProgram where
  blocks : List ChoiceBlock
  closed : closedTerms (blocks.map ChoiceBlock.term) = true

/-- One step runs one block, with a new choice for each site. As in
    `Program.step`, the first case is only for a `pc` that no execution has. -/
def ChoiceProgram.StepTo (p : ChoiceProgram) (c : Config) (r : Step Config Obs) : Prop :=
  (p.blocks[c.pc]? = none ∧ r = .undef) ∨
    ∃ b m, p.blocks[c.pc]? = some b ∧ Runs b.insts c.regs m ∧ r = Jump.after b.term m

theorem Runs.total : ∀ (A : List ChoiceInst) (s : Regs), ∃ r, Runs A s r
  | [], s => ⟨some s, .nil s⟩
  | i :: A, s => by
    cases e : i.run s 0 with
    | none => exact ⟨none, .trap e⟩
    | some t =>
      obtain ⟨r, h⟩ := Runs.total A t
      exact ⟨r, .cons e h⟩

theorem ChoiceProgram.stepTo_total (p : ChoiceProgram) (c : Config) : ∃ r, p.StepTo c r := by
  cases e : p.blocks[c.pc]? with
  | none => exact ⟨.undef, Or.inl ⟨e, rfl⟩⟩
  | some b =>
    obtain ⟨m, h⟩ := Runs.total b.insts c.regs
    exact ⟨Jump.after b.term m, Or.inr ⟨b, m, e, h, rfl⟩⟩

/-- The machine of a step relation on GMIR configurations. It has no events. -/
def choiceMachine (S : Config → Step Config Obs → Prop) (h : ∀ c, ∃ r, S c r) : NMachine Empty where
  State := Config
  Obs := GMIR.Obs
  step := S
  progress := h
  log _ := []
  log_mono _ := List.prefix_refl _

def ChoiceProgram.machine (p : ChoiceProgram) : NMachine Empty :=
  choiceMachine p.StepTo p.stepTo_total

/-- The behavioral contract of `RegionCore/Behavior.lean` on the inputs `A`. -/
def ChoiceProgram.RefinesOn (old new : ChoiceProgram) (A : Regs → Prop) : Prop :=
  BehaviorRefines old.machine new.machine Program.init Program.init A ObsRefines

def ChoiceProgram.Refines (old new : ChoiceProgram) : Prop := old.RefinesOn new (fun _ => True)

theorem ChoiceProgram.Refines.refl (p : ChoiceProgram) : p.Refines p :=
  BehaviorRefines.refl p.machine Program.init (fun _ => True) ObsRefines.refl

theorem ChoiceProgram.Refines.trans {a b c : ChoiceProgram} (h : a.Refines b) (g : b.Refines c) :
    a.Refines c :=
  BehaviorRefines.trans (Ma := a.machine) (Mb := b.machine) (Mc := c.machine)
    (R := ObsRefines) (R' := ObsRefines) (Q := ObsRefines) (fun _ _ _ => ObsRefines.trans) h g

/-! ## Sequences -/

theorem Runs.append_split {A B : List ChoiceInst} {s : Regs} {r : Option Regs}
    (h : Runs (A ++ B) s r) :
    (Runs A s none ∧ r = none) ∨ ∃ t, Runs A s (some t) ∧ Runs B t r := by
  induction A generalizing s with
  | nil => exact .inr ⟨s, .nil s, h⟩
  | cons i A ih =>
    have h' : Runs (i :: (A ++ B)) s r := h
    cases h' with
    | trap e => exact .inl ⟨.trap e, rfl⟩
    | cons e rest =>
      rcases ih rest with ⟨a, z⟩ | ⟨t, a, b⟩
      · exact .inl ⟨.cons e a, z⟩
      · exact .inr ⟨t, .cons e a, b⟩

theorem Runs.append {A B : List ChoiceInst} {s t : Regs} {r : Option Regs}
    (h : Runs A s (some t)) (g : Runs B t r) : Runs (A ++ B) s r := by
  induction A generalizing s with
  | nil => cases h; exact g
  | cons i A ih =>
    show Runs (i :: (A ++ B)) s r
    cases h with
    | cons e rest => exact .cons e (ih rest)

theorem Runs.append_none {A : List ChoiceInst} (B : List ChoiceInst) {s : Regs}
    (h : Runs A s none) : Runs (A ++ B) s none := by
  induction A generalizing s with
  | nil => cases h
  | cons i A ih =>
    show Runs (i :: (A ++ B)) s none
    cases h with
    | trap e => exact .trap e
    | cons e rest => exact .cons e (ih rest)

theorem Runs.single {i : ChoiceInst} {s : Regs} {r : Option Regs} (h : Runs [i] s r) :
    ∃ n, i.run s n = r := by
  cases h with
  | trap e => exact ⟨_, e⟩
  | cons e rest => cases rest; exact ⟨_, e⟩

theorem Runs.one {i : ChoiceInst} {s t : Regs} {n : Nat} (e : i.run s n = some t) :
    Runs [i] s (some t) := .cons e (.nil t)

/-- A deterministic list has exactly the result of `execInsts`. -/
theorem runs_det_iff {A : List Inst} {s : Regs} {r : Option Regs} :
    Runs (A.map ChoiceInst.det) s r ↔ execInsts A s = r := by
  constructor
  · intro h
    induction A generalizing s with
    | nil => cases h; rfl
    | cons i A ih =>
      have h' : Runs (ChoiceInst.det i :: A.map ChoiceInst.det) s r := h
      cases h' with
      | trap e =>
        have e : i.exec s = none := e
        simp only [execInsts, e]
      | cons e rest =>
        have e : i.exec s = some _ := e
        simp only [execInsts, e]
        exact ih rest
  · intro h
    induction A generalizing s with
    | nil => subst h; exact .nil s
    | cons i A ih =>
      show Runs (ChoiceInst.det i :: A.map ChoiceInst.det) s r
      cases e : i.exec s with
      | none =>
        have z : none = r := by rw [← h]; simp only [execInsts, e]
        subst z
        exact .trap (n := 0) e
      | some t =>
        have z : execInsts A t = r := by rw [← h]; simp only [execInsts, e]
        exact .cons (n := 0) e (ih z)

theorem ChoiceInst.run_keep {i : ChoiceInst} {s t : Regs} {n : Nat} (e : i.run s n = some t)
    {w r : Nat} (h : ¬ (w, r) = i.def) : t w r = s w r := by
  cases i with
  | det i =>
    simp only [ChoiceInst.run, Inst.exec] at e
    split at e
    · cases e
    · cases e
      exact Regs.set_other _ _ _ _ _ _ fun ⟨a, b⟩ => h (by simp [ChoiceInst.def, a, b])
  | pick w' d =>
    simp only [ChoiceInst.run, Option.some.injEq] at e
    subst e
    exact Regs.set_other _ _ _ _ _ _ fun ⟨a, b⟩ => h (by simp [ChoiceInst.def, a, b])
  | freeze w' d x =>
    simp only [ChoiceInst.run, Option.some.injEq] at e
    subst e
    exact Regs.set_other _ _ _ _ _ _ fun ⟨a, b⟩ => h (by simp [ChoiceInst.def, a, b])
  | anyext v w' d x =>
    simp only [ChoiceInst.run, Option.some.injEq] at e
    subst e
    exact Regs.set_other _ _ _ _ _ _ fun ⟨a, b⟩ => h (by simp [ChoiceInst.def, a, b])
  | use w' d x f =>
    simp only [ChoiceInst.run, Option.some.injEq] at e
    subst e
    exact Regs.set_other _ _ _ _ _ _ fun ⟨a, b⟩ => h (by simp [ChoiceInst.def, a, b])
  | call | call₂ | call₃ =>
    simp only [ChoiceInst.run, Option.some.injEq] at e
    subst e
    exact Regs.set_other _ _ _ _ _ _ fun ⟨a, b⟩ => h (by simp [ChoiceInst.def, a, b])

theorem Runs.keep {A : List ChoiceInst} {s t : Regs} (h : Runs A s (some t)) {w r : Nat}
    (no : (w, r) ∉ A.map ChoiceInst.def) : t w r = s w r := by
  induction A generalizing s with
  | nil => cases h; rfl
  | cons i A ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at no
    cases h with
    | cons e rest => rw [ih rest no.2]; exact ChoiceInst.run_keep e no.1

/-! ## Evidence: runs with listed choices -/

/-- The run that takes its choice numbers from a list, one for each
    instruction. A missing number is 0. -/
def runWith : List ChoiceInst → List Nat → Regs → Option Regs
  | [], _, s => some s
  | i :: rest, ns, s =>
    match i.run s (ns.headD 0) with
    | none => none
    | some t => runWith rest ns.tail t

theorem runs_runWith (A : List ChoiceInst) (ns : List Nat) (s : Regs) : Runs A s (runWith A ns s) := by
  induction A generalizing ns s with
  | nil => exact .nil s
  | cons i A ih =>
    cases e : i.run s (ns.headD 0) with
    | none => simp only [runWith, e]; exact .trap e
    | some t => simp only [runWith, e]; exact .cons e (ih _ _)

/-- The lists of choice numbers give all results and no others. -/
theorem runs_iff {A : List ChoiceInst} {s : Regs} {r : Option Regs} :
    Runs A s r ↔ ∃ ns, runWith A ns s = r := by
  constructor
  · intro h
    induction h with
    | nil s => exact ⟨[], rfl⟩
    | @trap i rest s n e =>
      refine ⟨[n], ?_⟩
      show (match i.run s n with | none => none | some t => runWith rest [] t) = none
      simp only [e]
    | @cons i rest s t n r e _ ih =>
      obtain ⟨ns, h⟩ := ih
      refine ⟨n :: ns, ?_⟩
      show (match i.run s n with | none => none | some t => runWith rest ns t) = r
      rw [e]
      exact h
  · rintro ⟨ns, rfl⟩
    exact runs_runWith A ns s

def ChoiceProgram.next (p : ChoiceProgram) (ns : List Nat) (c : Config) : Step Config Obs :=
  match p.blocks[c.pc]? with
  | none => .undef
  | some b => Jump.after b.term (runWith b.insts ns c.regs)

theorem ChoiceProgram.stepTo_next (p : ChoiceProgram) (ns : List Nat) (c : Config) :
    p.StepTo c (p.next ns c) := by
  cases e : p.blocks[c.pc]? with
  | none =>
    refine Or.inl ⟨e, ?_⟩
    simp only [ChoiceProgram.next, e]
  | some b =>
    refine Or.inr ⟨b, _, e, runs_runWith b.insts ns c.regs, ?_⟩
    simp only [ChoiceProgram.next, e]

/-- One execution. The list has the choice numbers of each visited block. -/
def ChoiceProgram.follow (p : ChoiceProgram) : List (List Nat) → Config → Step Config Obs
  | [], c => .next c
  | ns :: rest, c =>
    match p.next ns c with
    | .next d => ChoiceProgram.follow p rest d
    | .done o => .done o
    | .undef => .undef

theorem ChoiceProgram.follow_done {p : ChoiceProgram} {o : Obs} : ∀ {coins : List (List Nat)}
    {c : Config}, p.follow coins c = .done o → p.machine.Returns c [] o
  | [], _, h => by cases h
  | ns :: rest, c, h => by
    have st := p.stepTo_next ns c
    cases e : p.next ns c with
    | next d =>
      rw [ChoiceProgram.follow, e] at h
      rw [e] at st
      exact NMachine.Returns.of_reaches ⟨1, .cons st (.refl _)⟩ (ChoiceProgram.follow_done h)
    | done o' =>
      rw [ChoiceProgram.follow, e] at h
      rw [e] at st
      cases h
      exact ⟨c, ⟨0, .refl _⟩, st, rfl⟩
    | undef => rw [ChoiceProgram.follow, e] at h; cases h

theorem ChoiceProgram.follow_undef {p : ChoiceProgram} : ∀ {coins : List (List Nat)}
    {c : Config}, p.follow coins c = .undef → p.machine.Undefined c []
  | [], _, h => by cases h
  | ns :: rest, c, h => by
    have st := p.stepTo_next ns c
    cases e : p.next ns c with
    | next d =>
      rw [ChoiceProgram.follow, e] at h
      rw [e] at st
      exact NMachine.Undefined.of_reaches ⟨1, .cons st (.refl _)⟩ (ChoiceProgram.follow_undef h)
    | done o' => rw [ChoiceProgram.follow, e] at h; cases h
    | undef =>
      rw [e] at st
      exact ⟨c, ⟨0, .refl _⟩, st, rfl⟩

/-! ## Deterministic programs -/

def Block.withChoices (b : Block) : ChoiceBlock := ⟨b.insts.map ChoiceInst.det, b.term⟩

/-- A program without choice sites. -/
def Program.withChoices (p : Program) : ChoiceProgram where
  blocks := p.blocks.map Block.withChoices
  closed := by
    have h := p.closed
    have e : (p.blocks.map Block.withChoices).map ChoiceBlock.term = p.blocks.map Block.term := by
      exact List.map_map.trans rfl
    rw [e]
    simpa [closedTerms, closedBlocks, Function.comp_def] using h

theorem Block.exec_after (b : Block) (s : Regs) :
    b.exec s = Jump.after b.term (execInsts b.insts s) := by
  unfold Block.exec
  cases execInsts b.insts s <;> rfl

theorem Program.withChoices_step (p : Program) (c : Config) (r : Step Config Obs) :
    p.withChoices.StepTo c r ↔ p.step c = r := by
  have get : p.withChoices.blocks[c.pc]? = (p.blocks[c.pc]?).map Block.withChoices := by
    show (p.blocks.map Block.withChoices)[c.pc]? = _
    exact List.getElem?_map
  cases e : p.blocks[c.pc]? with
  | none =>
    have g : p.withChoices.blocks[c.pc]? = none :=
      get.trans (congrArg (Option.map Block.withChoices) e)
    have y : p.step c = .undef := by simp only [Program.step, e]
    constructor
    · rintro (⟨_, z⟩ | ⟨b', m, g', _, _⟩)
      · exact y.trans z.symm
      · rw [g] at g'; cases g'
    · exact fun h => Or.inl ⟨g, h.symm.trans y⟩
  | some b =>
    have g : p.withChoices.blocks[c.pc]? = some b.withChoices :=
      get.trans (congrArg (Option.map Block.withChoices) e)
    have y : p.step c = b.exec c.regs := by simp only [Program.step, e]
    constructor
    · rintro (⟨g', _⟩ | ⟨b', m, g', run, z⟩)
      · rw [g] at g'; cases g'
      · have same : b.withChoices = b' := Option.some.inj (g.symm.trans g')
        rw [← same] at run z
        have x := (runs_det_iff (A := b.insts)).mp run
        exact (y.trans ((Block.exec_after b c.regs).trans (congrArg (Jump.after b.term) x))).trans z.symm
    · intro h
      exact Or.inr ⟨b.withChoices, execInsts b.insts c.regs, g, (runs_det_iff (A := b.insts)).mpr rfl,
        h.symm.trans (y.trans (Block.exec_after b c.regs))⟩

/-- **Compatibility.** For programs without choice sites the claim is the claim
    of `Program.lean`. Neither model is a second contract. -/
theorem Program.withChoices_refinesOn {old new : Program} {A : Regs → Prop} :
    old.withChoices.RefinesOn new.withChoices A ↔ old.RefinesOn new A := by
  have key : ∀ (S S' T T' : Config → Step Config Obs → Prop) (_ : S = S') (_ : T = T')
      (h1 : ∀ c, ∃ r, S c r) (h2 : ∀ c, ∃ r, S' c r) (h3 : ∀ c, ∃ r, T c r) (h4 : ∀ c, ∃ r, T' c r),
      BehaviorRefines (choiceMachine S h1) (choiceMachine T h3) Program.init Program.init A ObsRefines ↔
      BehaviorRefines (choiceMachine S' h2) (choiceMachine T' h4) Program.init Program.init A
        ObsRefines := by
    intro S S' T T' e f h1 h2 h3 h4
    subst e
    subst f
    exact Iff.rfl
  exact key old.withChoices.StepTo (fun c r => old.step c = r)
    new.withChoices.StepTo (fun c r => new.step c = r)
    (funext fun c => funext fun r => propext (old.withChoices_step c r))
    (funext fun c => funext fun r => propext (new.withChoices_step c r))
    old.withChoices.stepTo_total (fun _ => ⟨_, rfl⟩) new.withChoices.stepTo_total (fun _ => ⟨_, rfl⟩)

theorem Program.withChoices_refines {old new : Program} :
    old.withChoices.Refines new.withChoices ↔ old.Refines new :=
  Program.withChoices_refinesOn

/-! ## Simulation

For each result of the new instructions, the old instructions have a result
that allows it. The old choices can depend on the new ones, never the other way. -/

def ChoicesSim (D : Rel) (A B : List ChoiceInst) (D' : Rel) : Prop :=
  ∀ so sn, D.Holds so sn → ∀ rn, Runs B sn rn →
    Runs A so none ∨ ∃ to tn, Runs A so (some to) ∧ rn = some tn ∧ D'.Holds to tn

theorem ChoicesSim.nil (D : Rel) : ChoicesSim D [] [] D := by
  intro so sn h rn r
  cases r
  exact .inr ⟨so, sn, .nil so, rfl, h⟩

theorem ChoicesSim.append {D D₁ D₂ : Rel} {A B A' B' : List ChoiceInst}
    (h : ChoicesSim D A B D₁) (g : ChoicesSim D₁ A' B' D₂) :
    ChoicesSim D (A ++ A') (B ++ B') D₂ := by
  intro so sn hd rn run
  rcases run.append_split with ⟨b, _⟩ | ⟨mn, b, b'⟩
  · rcases h so sn hd none b with u | ⟨_, _, _, e, _⟩
    · exact .inl (u.append_none A')
    · cases e
  · rcases h so sn hd (some mn) b with u | ⟨mo, tn, a, e, hm⟩
    · exact .inl (u.append_none A')
    · have e := Option.some.inj e
      rw [← e] at hm
      rcases g mo mn hm rn b' with u | ⟨to, tn', a', e', ht⟩
      · exact .inl (a.append u)
      · exact .inr ⟨to, tn', a.append a', e', ht⟩

theorem ChoicesSim.weaken {D D₁ D₂ : Rel} {A B : List ChoiceInst} (h : ChoicesSim D A B D₁)
    (ok : D₁.implies D₂ = true) : ChoicesSim D A B D₂ := by
  intro so sn hd rn run
  rcases h so sn hd rn run with u | ⟨to, tn, a, e, ht⟩
  · exact .inl u
  · exact .inr ⟨to, tn, a, e, ht.weaken ok⟩

/-- Each step of the deterministic composition is a step here. Thus a region
    without a choice uses its local `Rule.Valid` certificate unchanged. -/
theorem ChoicesSim.det {D D' : Rel} {A B : List Inst} (h : InstsSim D A B D') :
    ChoicesSim D (A.map ChoiceInst.det) (B.map ChoiceInst.det) D' := by
  intro so sn hd rn run
  have eb := runs_det_iff.mp run
  cases ea : execInsts A so with
  | none => exact .inl (runs_det_iff.mpr ea)
  | some to =>
    obtain ⟨tn, en, ht⟩ := h so sn hd to ea
    exact .inr ⟨to, tn, runs_det_iff.mpr ea, eb.symm.trans en, ht⟩

theorem Regs.keep_one (s : Regs) (w d : Nat) (x : Value w) (w' r : Nat) (h : (w', r) ∉ [(w, d)]) :
    s.set w d x w' r = s w' r :=
  Regs.set_other _ _ _ _ _ _ fun ⟨a, b⟩ => h (by simp [a, b])

/-- The instruction writes `f s n` to `(w, d)` and cannot trap. -/
def ChoiceInst.Writes (i : ChoiceInst) (w d : Nat) (f : Regs → Nat → Value w) : Prop :=
  ∀ s n, i.run s n = some (s.set w d (f s n))

/-- Both sides write one register. For each new choice there is an old choice
    with a related value. -/
theorem ChoicesSim.write {D D' : Rel} {i j : ChoiceInst} {w d : Nat} {f g : Regs → Nat → Value w}
    (hi : i.Writes w d f) (hj : j.Writes w d g)
    (ans : ∀ so sn, D.Holds so sn → ∀ n, ∃ m, GMIR.Refines (f so m) (g sn n))
    (ok : frameOK D [(w, d)] [(w, d)] [(w, d, d)] [] [] D' = true) : ChoicesSim D [i] [j] D' := by
  intro so sn hd rn run
  obtain ⟨n, e⟩ := run.single
  obtain ⟨m, r⟩ := ans so sn hd n
  refine .inr ⟨so.set w d (f so m), sn.set w d (g sn n), Runs.one (hi so m), e.symm.trans (hj sn n), ?_⟩
  refine hd.frame ok (Regs.keep_one so w d _) (Regs.keep_one sn w d _) ?_ (by simp) (by simp)
  intro w' a b mem
  simp only [List.mem_singleton, Prod.mk.injEq] at mem
  obtain ⟨rfl, rfl, rfl⟩ := mem
  simp only [Regs.set_same]
  exact r

theorem freeze_match {w : Nat} {x y : Value w} (r : GMIR.Refines x y) (n : Nat) :
    ∃ m, GMIR.Refines (GMIR.freeze x (BitVec.ofNat w m)) (GMIR.freeze y (BitVec.ofNat w n)) := by
  cases x with
  | val a => rw [r.eq_of_val]; exact ⟨n, Refines.refl _⟩
  | poison =>
    cases y with
    | poison => exact ⟨n, Refines.refl _⟩
    | val b => exact ⟨b.toNat, by simp [GMIR.freeze, GMIR.Refines]⟩

/-- An arbitrary value on both sides. -/
theorem ChoicesSim.pick {D D' : Rel} {w d : Nat}
    (ok : frameOK D [(w, d)] [(w, d)] [(w, d, d)] [] [] D' = true) :
    ChoicesSim D [.pick w d] [.pick w d] D' :=
  .write (f := fun _ n => .val (BitVec.ofNat w n)) (g := fun _ n => .val (BitVec.ofNat w n))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ n => ⟨n, Refines.refl _⟩) ok

/-- `freeze` of related operands. The old choice follows the new result, so
    a poison old operand can match a defined new operand. -/
theorem ChoicesSim.freeze {D D' : Rel} {w d a b : Nat} (rel : D.related w a b = true)
    (ok : frameOK D [(w, d)] [(w, d)] [(w, d, d)] [] [] D' = true) :
    ChoicesSim D [.freeze w d a] [.freeze w d b] D' :=
  .write (f := fun s n => GMIR.freeze (s w a) (BitVec.ofNat w n))
    (g := fun s n => GMIR.freeze (s w b) (BitVec.ofNat w n))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ hd n => freeze_match (hd.related rel) n) ok

/-- An arbitrary value allows each `freeze`: it is never poison. -/
theorem ChoicesSim.pickFreeze {D D' : Rel} {w d b : Nat}
    (ok : frameOK D [(w, d)] [(w, d)] [(w, d, d)] [] [] D' = true) :
    ChoicesSim D [.pick w d] [.freeze w d b] D' := by
  refine .write (f := fun _ n => .val (BitVec.ofNat w n))
    (g := fun s n => GMIR.freeze (s w b) (BitVec.ofNat w n)) (fun _ _ => rfl) (fun _ _ => rfl) ?_ ok
  intro so sn _ n
  show ∃ m, GMIR.Refines (Value.val (BitVec.ofNat w m)) (GMIR.freeze (sn w b) (BitVec.ofNat w n))
  cases sn w b with
  | poison => exact ⟨n, Refines.refl _⟩
  | val x => exact ⟨x.toNat, by simp [GMIR.freeze, GMIR.Refines]⟩

theorem ChoicesSim.anyext {D D' : Rel} {v w d a b : Nat} (rel : D.related v a b = true)
    (ok : frameOK D [(w, d)] [(w, d)] [(w, d, d)] [] [] D' = true) :
    ChoicesSim D [.anyext v w d a] [.anyext v w d b] D' := by
  refine .write (f := fun s n => GMIR.anyext (s v a) (BitVec.ofNat w n))
    (g := fun s n => GMIR.anyext (s v b) (BitVec.ofNat w n)) (fun _ _ => rfl) (fun _ _ => rfl) ?_ ok
  intro so sn hd n
  refine ⟨n, ?_⟩
  show GMIR.Refines (GMIR.anyext (so v a) (BitVec.ofNat w n)) (GMIR.anyext (sn v b) (BitVec.ofNat w n))
  rcases refines_iff.1 (hd.related rel) with p | p
  · rw [p]; exact True.intro
  · rw [p]; exact Refines.refl _

/-- An intermediate program can leave a target freeze's operand unchanged.
    This only proves refinement towards the frozen program. A poison operand
    allows every target choice, while a defined operand fixes the result. -/
def ChoiceInst.beforeFreeze : ChoiceInst → ChoiceInst
  | .freeze w d a => .det ⟨w, d, .input a⟩
  | i => i

def ChoiceInst.freezeOK : ChoiceInst → Bool
  | .det i => sameOK {} i {}
  | .freeze .. | .pick .. | .anyext .. => true
  | _ => false

theorem ChoicesSim.insertFreezes {code : List ChoiceInst} (ok : code.all ChoiceInst.freezeOK = true) :
    ChoicesSim {} (code.map ChoiceInst.beforeFreeze) code {} := by
  have frame (w d : Nat) : frameOK {} [(w, d)] [(w, d)] [(w, d, d)] [] [] {} = true := by
    simp [frameOK, Rel.keeps]
  have rel (w a : Nat) : Rel.related {} w a a = true := by simp [Rel.related]
  induction code with
  | nil => exact .nil {}
  | cons i is ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    have step : ChoicesSim {} [i.beforeFreeze] [i] {} := by
      cases i with
      | det j => exact ChoicesSim.det (InstsSim.step (i:=j) ok.1)
      | pick w d => exact .pick (frame w d)
      | anyext v w d a => exact .anyext (rel v a) (frame w d)
      | freeze w d a =>
        refine .write (f := fun s _ => s w a)
          (g := fun s n => GMIR.freeze (s w a) (BitVec.ofNat w n))
          (fun _ _ => rfl) (fun _ _ => rfl) ?_ (frame w d)
        intro so sn h n
        have r := h.related (rel w a)
        refine ⟨0, ?_⟩
        rcases refines_iff.mp r with e | e
        · rw [e]
          trivial
        · rw [e]
          cases sn w a <;> simp [GMIR.freeze, Refines]
      | use | call | call₂ | call₃ => simp [ChoiceInst.freezeOK] at ok
    exact step.append (ih ok.2)

/-- Zero is a permitted value of the unspecified high bits. -/
theorem ChoicesSim.anyextZext {D D' : Rel} {v w d a b : Nat} (rel : D.related v a b = true)
    (ok : frameOK D [(w, d)] [(w, d)] [(w, d, d)] [] [] D' = true) :
    ChoicesSim D [.anyext v w d a] [.det ⟨w, d, .resize false (.input b : Expr v)⟩] D' := by
  refine .write (f := fun s n => GMIR.anyext (s v a) (BitVec.ofNat w n))
    (g := fun s _ => resizeVal false (s v b)) (fun _ _ => rfl)
    (fun _ _ => by first | rfl | simp [ChoiceInst.run, Inst.exec, Expr.traps, Expr.eval, Regs.env])
    ?_ ok
  intro so sn hd _
  refine ⟨0, ?_⟩
  show GMIR.Refines (GMIR.anyext (so v a) (BitVec.ofNat w 0)) (resizeVal false (sn v b))
  rcases refines_iff.1 (hd.related rel) with p | p
  · rw [p]; exact True.intro
  · rw [p]
    cases sn v b with
    | poison => exact True.intro
    | val x => simp [GMIR.anyext, resizeVal, GMIR.Refines]

theorem useValue_refines {w : Nat} {f g : Value 1} {x y : Value w} (flag : GMIR.Refines f g)
    (r : GMIR.Refines x y) (c : BitVec w) : GMIR.Refines (useValue f x c) (useValue g y c) := by
  cases f with
  | poison => exact True.intro
  | val a =>
    rw [flag.eq_of_val]
    by_cases h : a = 1#1
    · have e : ∀ z : Value w, useValue (.val a) z c = .val c := fun z => by simp [useValue, h]
      rw [e x, e y]
      exact Refines.refl _
    · have e : ∀ z : Value w, useValue (.val a) z c = z := fun z => by simp [useValue, h]
      rw [e x, e y]
      exact r

/-- One use on both sides, with related values and related flags. -/
theorem ChoicesSim.use {D D' : Rel} {w d a b f g : Nat} (rel : D.related w a b = true)
    (flag : D.related 1 f g = true)
    (ok : frameOK D [(w, d)] [(w, d)] [(w, d, d)] [] [] D' = true) :
    ChoicesSim D [.use w d a f] [.use w d b g] D' :=
  .write (f := fun s n => useValue (s 1 f) (s w a) (BitVec.ofNat w n))
    (g := fun s n => useValue (s 1 g) (s w b) (BitVec.ofNat w n))
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ hd n => ⟨n, useValue_refines (hd.related flag) (hd.related rel) _⟩) ok

/-- A site of the old side only. No later claim can mention its register. -/
theorem ChoicesSim.oldOnly {D D' : Rel} {i : ChoiceInst} {w d : Nat} {f : Regs → Nat → Value w}
    (hi : i.Writes w d f) (ok : frameOK D [(w, d)] [] [] [] [] D' = true) :
    ChoicesSim D [i] [] D' := by
  intro so sn hd rn run
  cases run
  exact .inr ⟨so.set w d (f so 0), sn, Runs.one (hi so 0), rfl,
    hd.frame ok (Regs.keep_one so w d _) (fun _ _ _ => rfl) (by simp) (by simp) (by simp)⟩

theorem ChoicesSim.newOnly {D D' : Rel} {j : ChoiceInst} {w d : Nat} {g : Regs → Nat → Value w}
    (hj : j.Writes w d g) (ok : frameOK D [] [(w, d)] [] [] [] D' = true) :
    ChoicesSim D [] [j] D' := by
  intro so sn hd rn run
  obtain ⟨n, e⟩ := run.single
  exact .inr ⟨so, sn.set w d (g sn n), .nil so, e.symm.trans (hj sn n),
    hd.frame ok (fun _ _ _ => rfl) (Regs.keep_one sn w d _) (by simp) (by simp) (by simp)⟩

/-! A source choice that the proof fixes. The fixed region has no site, so its
    local certificate is an ordinary `Rule.Valid`, with the ordinary proof search. -/

/-- How the proof fixes one source site. -/
inductive Fix where
  /-- A deterministic instruction. -/
  | keep
  /-- An undefined value takes this number. -/
  | lit (n : Nat)
  /-- An `anyext` becomes a sign extension or a zero extension. -/
  | extend (signed : Bool)

def ChoiceInst.fix : ChoiceInst → Fix → Option Inst
  | .det i, .keep => some i
  | .pick w d, .lit n => some ⟨w, d, .lit (BitVec.ofNat w n)⟩
  | .anyext v w d s, .extend signed => some ⟨w, d, .resize signed (.input s : Expr v)⟩
  | _, _ => none

def fixAll : List ChoiceInst → List Fix → Option (List Inst)
  | [], [] => some []
  | i :: is, f :: fs =>
    match i.fix f, fixAll is fs with
    | some j, some js => some (j :: js)
    | _, _ => none
  | _, _ => none

theorem anyext_resize {v w : Nat} (signed : Bool) (x : Value v) :
    ∃ n, GMIR.anyext x (BitVec.ofNat w n) = (resizeVal signed x : Value w) := by
  cases x with
  | poison => exact ⟨0, rfl⟩
  | val a =>
    cases signed with
    | false => exact ⟨0, by simp [GMIR.anyext, resizeVal]⟩
    | true =>
      refine ⟨(a.signExtend w).toNat, ?_⟩
      simp only [GMIR.anyext, resizeVal, BitVec.ofNat_toNat, BitVec.setWidth_eq, ite_true, Value.val.injEq]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have sign : (a.signExtend w).getLsbD i = (decide (i < w) && if i < v then a.getLsbD i else a.msb) :=
        BitVec.getLsbD_signExtend ..
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_allOnes, sign]
      by_cases h : i < v
      · simp [h, hi]
      · simp [h, hi, BitVec.getLsbD_of_ge a i (Nat.le_of_not_lt h)]

theorem ChoiceInst.run_fix {i : ChoiceInst} {f : Fix} {j : Inst} (h : i.fix f = some j) (s : Regs) :
    ∃ n, i.run s n = j.exec s := by
  cases i <;> cases f <;> simp only [ChoiceInst.fix, Option.some.injEq, reduceCtorEq] at h
  · subst h; exact ⟨0, rfl⟩
  · rename_i w d n
    subst h
    exact ⟨n, by simp [ChoiceInst.run, Inst.exec, Expr.traps, Expr.eval]⟩
  · rename_i v w d a signed
    subst h
    obtain ⟨n, e⟩ := anyext_resize (w := w) signed (s v a)
    exact ⟨n, by simp [ChoiceInst.run, Inst.exec, Expr.traps, Expr.eval, Regs.env, e]⟩

/-- Each run of the fixed list is a run of the list with the sites. -/
theorem runs_fixAll : ∀ {A : List ChoiceInst} {fs : List Fix} {A' : List Inst}, fixAll A fs = some A' →
    ∀ s, Runs A s (execInsts A' s)
  | [], [], _, h, s => by cases h; exact .nil s
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | i :: A, f :: fs, A', h, s => by
    simp only [fixAll] at h
    cases ej : i.fix f with
    | none => simp [ej] at h
    | some j =>
      cases ea : fixAll A fs with
      | none => simp [ej, ea] at h
      | some js =>
        simp only [ej, ea, Option.some.injEq] at h
        subst h
        obtain ⟨n, e⟩ := ChoiceInst.run_fix ej s
        simp only [execInsts]
        cases r : j.exec s with
        | none => exact .trap (e.trans r)
        | some t => exact .cons (e.trans r) (runs_fixAll ea t)

/-- Specialize the source only. The target still ranges over all choices. -/
theorem ChoicesSim.fixSource {D D' : Rel} {A B : List ChoiceInst} {fs : List Fix} {A' : List Inst}
    (fixed : fixAll A fs = some A') (h : ChoicesSim D (A'.map ChoiceInst.det) B D') :
    ChoicesSim D A B D' := by
  intro so sn hd rn run
  have lift {r} (a : Runs (A'.map ChoiceInst.det) so r) : Runs A so r :=
    runs_det_iff.mp a ▸ runs_fixAll fixed so
  rcases h so sn hd rn run with u | ⟨to, tn, a, e, ht⟩
  · exact .inl (lift u)
  · exact .inr ⟨to, tn, lift a, e, ht⟩

/-- A new region without sites. The proof fixes each source choice. -/
theorem ChoicesSim.fixed {D D' : Rel} {A : List ChoiceInst} {fs : List Fix} {A' B : List Inst}
    (fixed : fixAll A fs = some A') (h : InstsSim D A' B D') :
    ChoicesSim D A (B.map ChoiceInst.det) D' :=
  .fixSource fixed (.det h)

/-- The registers hold the listed defined values. -/
def ConstsHold (cs : List (Nat × Nat × Nat)) (s : Regs) : Prop :=
  ∀ w i n, (w, i, n) ∈ cs → s w i = constVal w n

/-- The local claim of a changed region with choices. The inputs are related, and
    `ca` and `cb` are constants that the context of the region defines. For each
    result of the new region, one run of the old region allows all outputs
    together. Thus the outputs stay correlated. -/
def ChoiceValid (A B : List ChoiceInst) (ins outs : List (Nat × Nat × Nat))
    (ca cb : List (Nat × Nat × Nat) := []) : Prop :=
  ∀ so sn : Regs, (∀ x ∈ ins, GMIR.Refines (so x.1 x.2.1) (sn x.1 x.2.2)) → ConstsHold ca so →
    ConstsHold cb sn → ∀ rn, Runs B sn rn →
    Runs A so none ∨ ∃ to tn, Runs A so (some to) ∧ rn = some tn ∧
      ∀ o ∈ outs, GMIR.Refines (to o.1 o.2.1) (tn o.1 o.2.2)

/-- The proof rule for a region. The new choice numbers `ns` are arbitrary, and
    the proof gives old choice numbers `ms` that can depend on them. One `ms`
    must serve all outputs. -/
theorem ChoiceValid.of_coins {A B : List ChoiceInst} {ins outs ca cb : List (Nat × Nat × Nat)}
    (H : ∀ so sn : Regs, (∀ x ∈ ins, GMIR.Refines (so x.1 x.2.1) (sn x.1 x.2.2)) → ConstsHold ca so →
      ConstsHold cb sn → ∀ ns : List Nat, ∃ ms : List Nat,
        match runWith A ms so with
        | none => True
        | some to => ∃ tn, runWith B ns sn = some tn ∧
            ∀ o ∈ outs, GMIR.Refines (to o.1 o.2.1) (tn o.1 o.2.2)) :
    ChoiceValid A B ins outs ca cb := by
  intro so sn hin ho hn rn run
  obtain ⟨ns, e⟩ := runs_iff.1 run
  obtain ⟨ms, h⟩ := H so sn hin ho hn ns
  have a := runs_runWith A ms so
  cases o : runWith A ms so with
  | none =>
    rw [o] at a
    exact .inl a
  | some to =>
    rw [o] at a h
    obtain ⟨tn, en, out⟩ := h
    exact .inr ⟨to, tn, a, e.symm.trans en, out⟩

def choiceRegionOK (D : Rel) (A B : List ChoiceInst) (ins outs : List (Nat × Nat × Nat))
    (D' : Rel) (ca cb : List (Nat × Nat × Nat) := []) : Bool :=
  ins.all (fun x => D.related x.1 x.2.1 x.2.2) &&
  subsetOf ca D.oldConst && subsetOf cb D.newConst &&
  frameOK D (A.map ChoiceInst.def) (B.map ChoiceInst.def) outs [] [] D'

theorem ChoicesSim.region {D D' : Rel} {A B : List ChoiceInst} {ins outs ca cb : List (Nat × Nat × Nat)}
    (valid : ChoiceValid A B ins outs ca cb) (ok : choiceRegionOK D A B ins outs D' ca cb = true) :
    ChoicesSim D A B D' := by
  simp only [choiceRegionOK, Bool.and_eq_true, List.all_eq_true, subsetOf, decide_eq_true_eq] at ok
  intro so sn hd rn run
  rcases valid so sn (fun x m => hd.related (ok.1.1.1 x m)) (fun w i n m => hd.oldConst w i n (ok.1.1.2 _ m))
    (fun w i n m => hd.newConst w i n (ok.1.2 _ m)) rn run with u | ⟨to, tn, a, e, h⟩
  · exact .inl u
  · refine .inr ⟨to, tn, a, e, ?_⟩
    rw [e] at run
    exact hd.frame ok.2 (fun _ _ no => a.keep no) (fun _ _ no => run.keep no)
      (fun w x y m => h (w, x, y) m) (by simp) (by simp)

/-! ## Blocks and programs -/

/-- One old result on the left allows the new result on the right. `V` relates the next states. -/
def StepAnswer (V : Config → Config → Prop) : Step Config Obs → Step Config Obs → Prop
  | .undef, _ => True
  | .done o, r => ∃ o', r = .done o' ∧ ObsRefines o o'
  | .next c, r => ∃ c', r = .next c' ∧ V c c'

/-- A simulation with one old step for each new step. The entry states can differ. -/
theorem ChoiceProgram.refines_of_steps {old new : ChoiceProgram} {io inw : Regs → Config}
    (V : Config → Config → Prop) (entry : ∀ z, V (io z) (inw z))
    (H : ∀ {c c'}, V c c' → ¬ old.StepTo c .undef → ∀ r', new.StepTo c' r' →
      ∃ r, old.StepTo c r ∧ StepAnswer V r r') :
    BehaviorRefines old.machine new.machine io inw (fun _ => True) ObsRefines := by
  refine TargetSim.behaviorRefines (Ms := old.machine) (Mt := new.machine) (R := ObsRefines) (is := io)
    (it := inw) (A := fun _ => True)
    { V := V, rank := fun _ _ => 0, log := fun _ => rfl, answer := ?_ } fun z _ => entry z
  intro c c' v
  by_cases u : old.StepTo c .undef
  · exact .inl ⟨c, ⟨0, .refl _⟩, u, rfl⟩
  · refine .inr ⟨fun st => ?_, fun o' st => ?_, fun t' st => ?_⟩
    · obtain ⟨r, hr, a⟩ := H v u .undef st
      cases r with
      | undef => exact u hr
      | done o => obtain ⟨_, e, _⟩ := a; cases e
      | next d => obtain ⟨_, e, _⟩ := a; cases e
    · obtain ⟨r, hr, a⟩ := H v u (.done o') st
      cases r with
      | undef => exact absurd hr u
      | done o =>
        obtain ⟨o1, e, rel⟩ := a
        cases e
        exact ⟨o, ⟨c, ⟨0, .refl _⟩, hr, rfl⟩, rel⟩
      | next d => obtain ⟨_, e, _⟩ := a; cases e
    · obtain ⟨r, hr, a⟩ := H v u (.next t') st
      cases r with
      | undef => exact absurd hr u
      | done o => obtain ⟨_, e, _⟩ := a; cases e
      | next d =>
        obtain ⟨d1, e, rel⟩ := a
        cases e
        exact ⟨1, d, .cons hr (.refl _), rel, .inl Nat.zero_lt_one⟩

/-- The old block result on the left allows the new one, with the relation of
    the next block. -/
def TermAnswer (Γ : Nat → Rel) : Step Config Obs → Step Config Obs → Prop :=
  StepAnswer fun c c' => c'.pc = c.pc ∧ (Γ c.pc).Holds c.regs c'.regs

theorem termAnswer {Γ : Nat → Rel} {D : Rel} {xo xn : Jump} {so sn : Regs} (h : D.Holds so sn)
    (ok : termOK Γ D xo xn = true) : TermAnswer Γ (xo.exec so) (xn.exec sn) := by
  have t := term_sound h ok
  unfold TermAnswer StepAnswer
  cases e : xo.exec so with
  | undef => trivial
  | done o => rw [e] at t; exact t
  | next c => rw [e] at t; exact t

def ChoiceBlockSim (Γ : Nat → Rel) (D : Rel) (bo bn : ChoiceBlock) : Prop :=
  ∀ so sn, D.Holds so sn → ∀ m, Runs bn.insts sn m →
    Runs bo.insts so none ∨ ∃ to tn, Runs bo.insts so (some to) ∧ m = some tn ∧
      TermAnswer Γ (bo.term.exec to) (bn.term.exec tn)

theorem ChoiceBlockSim.mk {Γ : Nat → Rel} {D D' : Rel} {io inw : List ChoiceInst} {xo xn : Jump}
    (insts : ChoicesSim D io inw D') (term : termOK Γ D' xo xn = true) :
    ChoiceBlockSim Γ D ⟨io, xo⟩ ⟨inw, xn⟩ := by
  intro so sn h m run
  rcases insts so sn h m run with u | ⟨to, tn, a, e, ht⟩
  · exact .inl u
  · exact .inr ⟨to, tn, a, e, termAnswer ht term⟩

/-- All blocks, in order. -/
inductive ChoiceBlocksSim (Γ : Nat → Rel) : Nat → List ChoiceBlock → List ChoiceBlock → Prop where
  | nil (i : Nat) : ChoiceBlocksSim Γ i [] []
  | cons {i : Nat} {bo bn : ChoiceBlock} {os ns : List ChoiceBlock} :
    ChoiceBlockSim Γ (Γ i) bo bn → ChoiceBlocksSim Γ (i+1) os ns →
      ChoiceBlocksSim Γ i (bo :: os) (bn :: ns)

theorem ChoiceBlocksSim.get {Γ : Nat → Rel} {i : Nat} {os ns : List ChoiceBlock}
    (h : ChoiceBlocksSim Γ i os ns) :
    ∀ k bo, os[k]? = some bo → ∃ bn, ns[k]? = some bn ∧ ChoiceBlockSim Γ (Γ (i+k)) bo bn := by
  induction h with
  | nil => intro k bo e; simp at e
  | cons b _ ih => exact block_get_cons (fun i => ChoiceBlockSim Γ (Γ i)) b ih

/-- One new step has an old step that allows it, if the old side has no
    undefined step. -/
theorem ChoiceProgram.answer {old new : ChoiceProgram} {Γ : Nat → Rel}
    (blocks : ChoiceBlocksSim Γ 0 old.blocks new.blocks) {c c' : Config} (pc : c'.pc = c.pc)
    (h : (Γ c.pc).Holds c.regs c'.regs) (u : ¬ old.StepTo c .undef) (r' : Step Config Obs)
    (st : new.StepTo c' r') : ∃ r, old.StepTo c r ∧ TermAnswer Γ r r' := by
  cases eo : old.blocks[c.pc]? with
  | none => exact absurd (show old.StepTo c .undef from Or.inl ⟨eo, rfl⟩) u
  | some bo =>
    obtain ⟨bn, en, sim⟩ := blocks.get c.pc bo eo
    rw [Nat.zero_add] at sim
    rw [← pc] at en
    rcases st with ⟨g, _⟩ | ⟨b', m, g, run, z⟩
    · rw [en] at g; cases g
    · have same : bn = b' := Option.some.inj (en.symm.trans g)
      rw [← same] at run z
      rcases sim c.regs c'.regs h m run with u' | ⟨to, tn, ro, e, a⟩
      · exact absurd (show old.StepTo c .undef from Or.inr ⟨bo, none, eo, u', rfl⟩) u
      · refine ⟨bo.term.exec to, Or.inr ⟨bo, some to, eo, ro, rfl⟩, ?_⟩
        rw [z, e]
        exact a

/-- The function-level theorem for programs with choices. A loop needs no more:
    each execution of a block has its own choices. -/
theorem ChoiceProgram.refines_of_blocks {old new : ChoiceProgram} (Γ : Nat → Rel)
    (entry : (Γ 0).entryOK = true) (blocks : ChoiceBlocksSim Γ 0 old.blocks new.blocks) :
    old.Refines new :=
  ChoiceProgram.refines_of_steps (fun c c' => c'.pc = c.pc ∧ (Γ c.pc).Holds c.regs c'.regs)
    (fun z => ⟨rfl, Rel.holds_entry entry z⟩) fun v u r' st => ChoiceProgram.answer blocks v.1 v.2 u r' st

/-! ## Refutation

One target behavior and a proof about ALL source choices. One run of each side
is not evidence. -/

abbrev ChoiceProgram.AllDone (p : ChoiceProgram) (P : Obs → Prop) : Nat → Config → Prop :=
  GMIR.AllDone p.machine P

theorem ChoiceProgram.AllDone.follow {p : ChoiceProgram} {P : Obs → Prop} :
    ∀ {k n : Nat} {c t : Config}, p.AllDone P n c → p.machine.Steps k c t →
      ∃ m, p.AllDone P m t ∧ m + k = n :=
  fun h st => GMIR.AllDone.follow h st

theorem ChoiceProgram.AllDone.returns {p : ChoiceProgram} {P : Obs → Prop} {n : Nat} {c : Config}
    (h : p.AllDone P n c) : ∀ s : Outcome Empty Obs, p.machine.behaviors c s →
      ∃ o, s = .ret [] o ∧ P o :=
  GMIR.AllDone.returns h

/-- Soundness of refutation: no source choice allows the target behavior `t`. -/
theorem ChoiceProgram.not_refinesOn_of_allDone {old new : ChoiceProgram} {z : Regs} {n : Nat}
    {t : Outcome Empty Obs}
    {A : Regs → Prop} (legal : A z)
    (src : old.AllDone (fun o => ¬ (Outcome.ret [] o : Outcome Empty Obs).Allows ObsRefines t) n
      (Program.init z))
    (tgt : new.machine.behaviors (Program.init z) t) : ¬ old.RefinesOn new A :=
  not_behaviorRefines legal tgt fun s hs al => by
    obtain ⟨o, e, no⟩ := src.returns s hs
    rw [e] at al
    exact no al

theorem ChoiceProgram.not_refines_of_allDone {old new : ChoiceProgram} {z : Regs} {n : Nat}
    {t : Outcome Empty Obs}
    (src : old.AllDone (fun o => ¬ (Outcome.ret [] o : Outcome Empty Obs).Allows ObsRefines t) n
      (Program.init z))
    (tgt : new.machine.behaviors (Program.init z) t) : ¬ old.Refines new :=
  ChoiceProgram.not_refinesOn_of_allDone (A := fun _ => True) trivial src tgt

/-- Choice numbers that give each result of the instruction in the state `s`.
    An `anyext` chooses the high bits only, and nothing for a poison operand. -/
def ChoiceInst.numbers (s : Regs) : ChoiceInst → List Nat
  | .det _ => [0]
  | .pick w _ => List.range (2 ^ w)
  | .freeze w _ src => match s w src with
    | .poison => List.range (2 ^ w)
    | .val _ => [0]
  | .anyext v w _ src => match s v src with
    | .poison => [0]
    | .val _ => (List.range (2 ^ (w - v))).map (· * 2 ^ v)
  | .use w _ _ flag => match s 1 flag with
    | .poison => [0]
    | .val b => if b = 1#1 then List.range (2 ^ w) else [0]
  | .call _ v _ c _ _ src => match s v src with
    | .poison => [0]
    | .val _ => List.range (2 ^ c)
  | .call₂ _ _ _ c _ _ _ _ | .call₃ _ _ _ c _ _ _ _ _ => List.range (2 ^ c)

/-- Every result of one instruction. -/
def ChoiceInst.outcomes (s : Regs) (i : ChoiceInst) : List (Option Regs) :=
  (i.numbers s).map fun n => i.run s n

theorem ofNat_mod (w n : Nat) : BitVec.ofNat w (n % 2 ^ w) = BitVec.ofNat w n := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem mod_mem_range (w n : Nat) : n % 2 ^ w ∈ List.range (2 ^ w) :=
  List.mem_range.2 (Nat.mod_lt _ (Nat.two_pow_pos _))

/-- The low bits of the choice number do not count in an `anyext`. -/
theorem anyext_high {v w : Nat} (x : BitVec v) (n : Nat) :
    GMIR.anyext (.val x) (BitVec.ofNat w (n % 2 ^ w / 2 ^ v * 2 ^ v)) =
      GMIR.anyext (.val x) (BitVec.ofNat w n) := by
  have bit : ∀ i, i < w → ¬ i < v →
      (BitVec.ofNat w (n % 2 ^ w / 2 ^ v * 2 ^ v)).getLsbD i = (BitVec.ofNat w n).getLsbD i := by
    intro i hi h
    rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow,
      Nat.sub_add_cancel (Nat.le_of_not_lt h), Nat.testBit_mod_two_pow]
    simp [hi, Nat.le_of_not_lt h]
  simp only [GMIR.anyext, Value.val.injEq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < v
  · simp [h, hi]
  · have b := bit i hi h
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, b]

theorem anyext_mem (v w n : Nat) :
    n % 2 ^ w / 2 ^ v * 2 ^ v ∈ (List.range (2 ^ (w - v))).map (· * 2 ^ v) := by
  refine List.mem_map.2 ⟨n % 2 ^ w / 2 ^ v, List.mem_range.2 ?_, rfl⟩
  have lt : n % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
  exact Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (by omega))

theorem ChoiceInst.run_mem (i : ChoiceInst) (s : Regs) (n : Nat) : i.run s n ∈ i.outcomes s := by
  suffices h : ∃ m, m ∈ i.numbers s ∧ i.run s m = i.run s n from
    let ⟨m, mem, e⟩ := h
    List.mem_map.2 ⟨m, mem, e⟩
  cases i with
  | det i => exact ⟨0, List.mem_singleton.2 rfl, rfl⟩
  | pick w d => exact ⟨_, mod_mem_range w n, by simp only [ChoiceInst.run, ofNat_mod]⟩
  | freeze w d x =>
    cases e : s w x with
    | poison => exact ⟨_, by simpa only [ChoiceInst.numbers, e] using mod_mem_range w n,
        by simp only [ChoiceInst.run, ofNat_mod]⟩
    | val a => exact ⟨0, by simp [ChoiceInst.numbers, e], by simp only [ChoiceInst.run, e, GMIR.freeze]⟩
  | anyext v w d x =>
    cases e : s v x with
    | poison => exact ⟨0, by simp [ChoiceInst.numbers, e], by simp only [ChoiceInst.run, e, GMIR.anyext]⟩
    | val a => exact ⟨_, by simpa only [ChoiceInst.numbers, e] using anyext_mem v w n,
        by simp only [ChoiceInst.run, e, anyext_high]⟩
  | use w d x f =>
    cases e : s 1 f with
    | poison => exact ⟨0, by simp [ChoiceInst.numbers, e], by simp only [ChoiceInst.run, e, useValue]⟩
    | val b =>
      by_cases h : b = 1#1
      · exact ⟨_, by simpa only [ChoiceInst.numbers, e, h, ite_true] using mod_mem_range w n,
          by simp only [ChoiceInst.run, ofNat_mod]⟩
      · exact ⟨0, by simp [ChoiceInst.numbers, e, h], by simp [ChoiceInst.run, e, useValue, h]⟩
  | call _ v w c run d x =>
    cases e : s v x with
    | poison => exact ⟨0, by simp [ChoiceInst.numbers, e], by simp only [ChoiceInst.run, e, siteValue]⟩
    | val b => exact ⟨n % 2 ^ c, by simpa only [ChoiceInst.numbers, e] using mod_mem_range c n,
        by simp only [ChoiceInst.run, Nat.mod_mod]⟩
  | call₂ _ _ _ c | call₃ _ _ _ c => exact ⟨_, mod_mem_range c n, by simp only [ChoiceInst.run, Nat.mod_mod]⟩

/-- Every result of an instruction list. The size is exponential in the choice
    bits of the source, so this evidence is only for small sites of the source. -/
def allRuns : List ChoiceInst → Regs → List (Option Regs)
  | [], s => [some s]
  | i :: rest, s => (i.outcomes s).flatMap fun r =>
    match r with
    | none => [none]
    | some t => allRuns rest t

theorem Runs.mem_allRuns {A : List ChoiceInst} {s : Regs} {r : Option Regs} (h : Runs A s r) :
    r ∈ allRuns A s := by
  induction h with
  | nil s => exact List.mem_singleton.2 rfl
  | @trap i rest s n e =>
    have x := i.run_mem s n
    rw [e] at x
    rw [allRuns]
    exact List.mem_flatMap.2 ⟨none, x, List.mem_singleton.2 rfl⟩
  | @cons i rest s t n r e _ ih =>
    have x := i.run_mem s n
    rw [e] at x
    rw [allRuns]
    exact List.mem_flatMap.2 ⟨some t, x, ih⟩

def ChoiceProgram.allDoneB (p : ChoiceProgram) (P : Obs → Bool) : Nat → Config → Bool
  | 0, _ => false
  | n+1, c =>
    match p.blocks[c.pc]? with
    | none => false
    | some b => (allRuns b.insts c.regs).all fun m =>
      checkResult P (p.allDoneB P n) (Jump.after b.term m)

theorem ChoiceProgram.allDoneB_sound {p : ChoiceProgram} {P : Obs → Bool} :
    ∀ {n : Nat} {c : Config}, p.allDoneB P n c = true → p.AllDone (fun o => P o = true) n c
  | 0, _, h => by cases h
  | n+1, c, h => by
    cases e : p.blocks[c.pc]? with
    | none => rw [ChoiceProgram.allDoneB, e] at h; cases h
    | some b =>
      rw [ChoiceProgram.allDoneB, e] at h
      have all := List.all_eq_true.1 h
      have step : ∀ r, p.StepTo c r → ∃ m, m ∈ allRuns b.insts c.regs ∧ Jump.after b.term m = r := by
        rintro r (⟨g, _⟩ | ⟨b', m, g, run, z⟩)
        · rw [e] at g; cases g
        · have same : b = b' := Option.some.inj (e.symm.trans g)
          rw [← same] at run z
          exact ⟨m, run.mem_allRuns, z.symm⟩
      exact GMIR.AllDone.of_all (p := p.machine) (P := P) (finish := Jump.after b.term)
        (next := p.allDoneB P n) step all (fun h => ChoiceProgram.allDoneB_sound h)

/-- The kernel test of a refutation: `coins` gives one target execution, and
    each source execution returns within `fuel` steps with a result that does
    not allow it. A target that diverges is not covered. -/
def ChoiceProgram.refutes (old new : ChoiceProgram) (z : Regs) (fuel : Nat)
    (coins : List (List Nat)) : Bool :=
  match new.follow coins (Program.init z) with
  | .done o' => old.allDoneB (fun o => !o.refinesB o') fuel (Program.init z)
  | .undef => old.allDoneB (fun _ => true) fuel (Program.init z)
  | .next _ => false

/-- The behavior that the execution with the choices `coins` from `z` shows. It has none if the choices end first. -/
def ChoiceProgram.Shows (p : ChoiceProgram) (z : Regs) (coins : List (List Nat)) (t : Outcome Empty Obs) : Prop :=
  match p.follow coins (Program.init z) with
  | .done o => t = .ret [] o
  | .undef => t = .ub []
  | .next _ => False

theorem ChoiceProgram.Shows.behavior {p : ChoiceProgram} {z : Regs} {coins : List (List Nat)} {t : Outcome Empty Obs}
    (h : p.Shows z coins t) : p.machine.behaviors (Program.init z) t := by
  unfold ChoiceProgram.Shows at h
  cases e : p.follow coins (Program.init z) with
  | next _ => rw [e] at h; exact h.elim
  | done o => rw [e] at h; cases h; exact ChoiceProgram.follow_done e
  | undef => rw [e] at h; cases h; exact ChoiceProgram.follow_undef e

/-- The execution with the choices `coins` from `z` shows a behavior of the target that no source execution allows. -/
theorem ChoiceProgram.shows_of_refutes {old new : ChoiceProgram} {z : Regs} {fuel : Nat} {coins : List (List Nat)}
    (h : old.refutes new z fuel coins = true) :
    ∃ t, new.Shows z coins t ∧ ∀ s, old.machine.behaviors (Program.init z) s → ¬ s.Allows ObsRefines t := by
  unfold ChoiceProgram.refutes at h
  unfold ChoiceProgram.Shows
  cases e : new.follow coins (Program.init z) with
  | next _ => rw [e] at h; cases h
  | done o' =>
    rw [e] at h
    refine ⟨.ret [] o', rfl, fun s hs al => ?_⟩
    obtain ⟨o, eq, no⟩ := (ChoiceProgram.allDoneB_sound h).returns s hs
    rw [eq] at al
    obtain ⟨_, rel⟩ : ([] : List Empty) = [] ∧ ObsRefines o o' := al
    simp [Obs.refinesB_of rel] at no
  | undef =>
    rw [e] at h
    refine ⟨.ub [], rfl, fun s hs al => ?_⟩
    obtain ⟨o, eq, _⟩ := (ChoiceProgram.allDoneB_sound h).returns s hs
    rw [eq] at al
    exact al

theorem ChoiceProgram.not_refines_of_refutes {old new : ChoiceProgram} {z : Regs} {fuel : Nat}
    {coins : List (List Nat)} (h : old.refutes new z fuel coins = true) : ¬ old.Refines new := by
  obtain ⟨t, shown, bad⟩ := ChoiceProgram.shows_of_refutes h
  exact not_behaviorRefines trivial shown.behavior bad

/-! ## Report

`integration/region_choice.py` computes the same documents from the bound
`FlowGraph/v1` files. -/

def ChoiceInst.json : ChoiceInst → Json
  | .det i => i.json
  | .pick w dst => toJson [toJson "pick", toJson w, toJson dst]
  | .freeze w dst src => toJson [toJson "freeze", toJson w, toJson dst, toJson src]
  | .anyext v w dst src => toJson [toJson "anyext", toJson v, toJson w, toJson dst, toJson src]
  | .use w dst src flag => toJson [toJson "use", toJson w, toJson dst, toJson src, toJson flag]
  | .call name v w c _ dst src =>
    toJson [toJson "call", toJson name, toJson v, toJson w, toJson c, toJson dst, toJson src]
  | .call₂ name v w c _ dst a b =>
    toJson [toJson "call2", toJson name, toJson v, toJson w, toJson c, toJson dst, toJson a, toJson b]
  | .call₃ name v w c _ dst a b d =>
    toJson [toJson "call3", toJson name, toJson v, toJson w, toJson c, toJson dst, toJson a, toJson b, toJson d]

def ChoiceProgram.json (p : ChoiceProgram) : Json :=
  Json.mkObj [("schema", "LeanChoiceProgram/v1"), ("blocks", toJson (p.blocks.map fun b =>
    Json.mkObj [("insts", toJson (b.insts.map ChoiceInst.json)), ("term", b.term.json)]))]

/-- The end of one execution, for the comparison with the Python executor. -/
def ChoiceProgram.traceEnd (p : ChoiceProgram) (coins : List (List Nat)) (z : Regs) : Json :=
  match p.follow coins (Program.init z) with
  | .next _ => toJson ["limit"]
  | .undef => toJson ["undefined"]
  | .done o => toJson [toJson "returns", toJson o.tag, toJson (o.values.map fun v =>
      match v.value with
      | .poison => Json.null
      | .val x => toJson x.toNat)]

end GMIR
