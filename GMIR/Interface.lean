import GMIR.EntryContract
import GMIR.Traps

/-!
Programs with a virtual interface.

The inputs of such a program are the registers from `firstLocation` on. Its results are an
ordered list of registers. No target convention limits the inputs or adds an observation.
`Program.refinesOn_iff_interface` states that the program claim on the entry facts has
exactly the meaning of the local rule: the same inputs, the same facts and the same results.
-/

namespace GMIR
open RegionCore

/-- Input `j` is the register `firstLocation + j`. The two ranges below `2 * firstLocation`
    change places, so each register is the input of one number. -/
def swapEntry (i : Nat) : Nat :=
  if i < firstLocation then i + firstLocation
  else if i < 2 * firstLocation then i - firstLocation
  else i

theorem swapEntry_swap (i : Nat) : swapEntry (swapEntry i) = i := by
  unfold swapEntry
  split <;> split <;> (try split) <;> omega

def entryRead (z : Regs) : (w i : Nat) → Value w := fun w i => z w (swapEntry i)

def entrySym : Sym := fun _ i => .input (swapEntry i)

theorem entrySym_describes (z : Regs) : entrySym.Describes (entryRead z) z := by
  intro w i
  simp [entrySym, Expr.eval, plainEnv, entryRead, swapEntry_swap]

/-- The entry facts `g` on the registers of the inputs. A fact is a statement of an analysis on
    a value. A poison input satisfies it, unless the fact names a defined value. -/
def Guard.Entry (g : Guard) (z : Regs) : Prop :=
  ∃ f : (w i : Nat) → Facts w,
    (⟨entryRead z, f⟩ : Env).Sound ∧ g.holds ⟨entryRead z, f⟩ = true

/-- The value of an expression does not depend on the facts. -/
theorem Expr.eval_facts {r : (w i : Nat) → Value w} {f g : (w i : Nat) → Facts w} {w : Nat}
    (x : Expr w) : x.eval ⟨r, f⟩ = x.eval ⟨r, g⟩ := by
  induction x using Expr.rec
    (motive_2 := fun _ xs => ∀ w, xs.eval (w := w) ⟨r, f⟩ = xs.eval ⟨r, g⟩) <;>
    intros <;> simp only [Expr.eval, Pieces.eval, *]

/-- The program that runs `A` and returns the registers `obs`. -/
def interfaceBlock (A : List Inst) (tag : String) (obs : List (Nat × Nat)) : List Block :=
  [⟨A, .ret tag obs⟩]

/-- The local statement of two programs with the inputs `ws`, the entry facts `g` and the
    results `obs`. -/
def interfaceRule (A B : List Inst) (ws : List Nat) (g : Guard) (obs : List (Nat × Nat)) : Rule where
  inputs := ws
  guard := g
  outputs := obs.map fun o => ⟨o.1, symExec A entrySym o.1 o.2, symExec B entrySym o.1 o.2⟩

theorem interface_step {A : List Inst} {tag : String} {obs : List (Nat × Nat)}
    {c : closedBlocks (interfaceBlock A tag obs) = true} (z : Regs) :
    (Program.mk (interfaceBlock A tag obs) c).machine.step (Program.init z) =
      match execInsts A z with
      | none => .undef
      | some t => .done ⟨tag, obs.map fun o => ⟨o.1, o.2, t o.1 o.2⟩⟩ := by
  show Block.exec _ z = _
  unfold Block.exec
  cases execInsts A z <;> rfl

theorem seenAll_iff {obs : List (Nat × Nat)} {s t : Regs} :
    SeenAll (obs.map fun o => ⟨o.1, o.2, s o.1 o.2⟩) (obs.map fun o => ⟨o.1, o.2, t o.1 o.2⟩) ↔
      ∀ o ∈ obs, Refines (s o.1 o.2) (t o.1 o.2) := by
  induction obs with
  | nil => simp [SeenAll]
  | cons o obs ih => simp [SeenAll, SeenRefines, ih]

/-- A set of facts makes no difference for the conditions of a program. -/
theorem holds_entry {A : List Inst} {z : Regs} {f : (w i : Nat) → Facts w} :
    Holds ⟨entryRead z, f⟩ (trapConds A entrySym) ↔ execInsts A z = some (pureExec A z) := by
  rw [execInsts_conds (entrySym_describes z)]
  unfold Holds plainEnv
  constructor <;> intro h c m
  · rw [← h c m]; exact Expr.eval_facts c
  · rw [← h c m]; exact Expr.eval_facts c

theorem symExec_entry (A : List Inst) (z : Regs) (f : (w i : Nat) → Facts w) (w i : Nat) :
    (symExec A entrySym w i).eval ⟨entryRead z, f⟩ = pureExec A z w i := by
  rw [← symExec_eval A entrySym z (entryRead z) (entrySym_describes z) w i]
  exact Expr.eval_facts _

/-- The program claim on the entry facts is the local statement, in both directions. -/
theorem Program.refinesOn_iff_interface {A B : List Inst} {ws : List Nat} {g : Guard} {tag : String}
    {obs : List (Nat × Nat)} {ca : closedBlocks (interfaceBlock A tag obs) = true}
    {cb : closedBlocks (interfaceBlock B tag obs) = true} :
    (Program.mk (interfaceBlock A tag obs) ca).RefinesOn ⟨interfaceBlock B tag obs, cb⟩ g.Entry ↔
      TrapValid (trapConds A entrySym) (trapConds B entrySym) (interfaceRule A B ws g obs) := by
  constructor
  · intro h e sound guard hs
    -- Each environment of the rule is the entry of one register file.
    obtain ⟨r, f⟩ := e
    obtain ⟨z, rfl⟩ : ∃ z, r = entryRead z :=
      ⟨fun w i => r w (swapEntry i), by funext w i; simp [entryRead, swapEntry_swap]⟩
    have ra := interface_step (tag := tag) (obs := obs) (c := ca) z
    rw [holds_entry.1 hs] at ra
    obtain ⟨o, ro, rel⟩ := h.returns z ⟨f, sound, guard⟩ _ (Machine.Returns.of_step ra)
    have rb := interface_step (tag := tag) (obs := obs) (c := cb) z
    cases run : execInsts B z with
    | none =>
      rw [run] at rb
      exact absurd ro (Machine.not_returns_of_undefined ⟨1, (Machine.run_one _).trans rb⟩)
    | some t =>
      cases execInsts_pure run
      rw [run] at rb
      cases Machine.Returns.unique ro (Machine.Returns.of_step rb)
      refine ⟨holds_entry.2 run, fun x mx => ?_⟩
      obtain ⟨o, mo, rfl⟩ := List.mem_map.1 mx
      simp only [symExec_entry]
      exact seenAll_iff.1 rel.2 o mo
  · intro valid
    refine Program.RefinesOn.of_returns (fun z ⟨f, sound, guard⟩ o ro => ?_) fun z _ d => ?_
    · have ra := interface_step (tag := tag) (obs := obs) (c := ca) z
      cases run : execInsts A z with
      | none =>
        rw [run] at ra
        exact absurd ro (Machine.not_returns_of_undefined ⟨1, (Machine.run_one _).trans ra⟩)
      | some t =>
        cases execInsts_pure run
        rw [run] at ra
        cases Machine.Returns.unique ro (Machine.Returns.of_step ra)
        obtain ⟨ht, vals⟩ := valid _ sound guard (holds_entry.2 run)
        have rb := interface_step (tag := tag) (obs := obs) (c := cb) z
        rw [holds_entry.1 ht] at rb
        refine ⟨_, Machine.Returns.of_step rb, rfl, seenAll_iff.2 fun o mo => ?_⟩
        simpa only [symExec_entry] using vals _ (List.mem_map.2 ⟨o, mo, rfl⟩)
    · obtain ⟨t, ht⟩ := d 1
      have ra := (interface_step (tag := tag) (obs := obs) (c := ca) z).symm.trans
        ((Machine.run_one _).symm.trans ht)
      cases run : execInsts A z <;> simp [run] at ra

/-- Two programs without a trap condition. -/
theorem Program.interface_iff {A B : List Inst} {ws : List Nat} {g : Guard} {tag : String}
    {obs : List (Nat × Nat)} {ca : closedBlocks (interfaceBlock A tag obs) = true}
    {cb : closedBlocks (interfaceBlock B tag obs) = true}
    (na : trapConds A entrySym = []) (nb : trapConds B entrySym = []) :
    (Program.mk (interfaceBlock A tag obs) ca).RefinesOn ⟨interfaceBlock B tag obs, cb⟩ g.Entry ↔
      (interfaceRule A B ws g obs).Valid := by
  rw [Program.refinesOn_iff_interface (ws := ws), na, nb]
  exact ⟨fun v e sound guard => (v e sound guard (fun _ m => by cases m)).2, TrapValid.plain⟩

/-- Two programs with a division that can trap. The rule also compares the conditions. -/
theorem Program.interfaceTraps_iff {A B : List Inst} {ws : List Nat} {g : Guard} {tag : String}
    {obs : List (Nat × Nat)} {ca : closedBlocks (interfaceBlock A tag obs) = true}
    {cb : closedBlocks (interfaceBlock B tag obs) = true} :
    (Program.mk (interfaceBlock A tag obs) ca).RefinesOn ⟨interfaceBlock B tag obs, cb⟩ g.Entry ↔
      (guardRule (trapConds A entrySym) (trapConds B entrySym) (interfaceRule A B ws g obs)).Valid :=
  Program.refinesOn_iff_interface.trans guardRule_valid.symm

/-! ## The entry contract of a function

The physical inputs of a function use the same registers as the inputs of an interface. A rule
that assumes only defined inputs of the contract proves the function claim under the contract. -/

/-- Each fact says that one input of the contract is defined. -/
def Guard.onlyDefined (c : EntryContract) : Guard → Bool
  | .defined w i => decide (i < firstLocation) && c.defined.contains (w, i + firstLocation)
  | .conj l r => l.onlyDefined c && r.onlyDefined c
  | _ => false

theorem Guard.entry_of_contract {c : EntryContract} {g : Guard} {z : Regs}
    (ok : g.onlyDefined c = true) (h : EntryContract.Holds c z) : g.Entry z := by
  refine ⟨fun _ _ => ⟨0, 0⟩, fun w i => ?_, ?_⟩
  · show Facts.Contains ⟨0, 0⟩ (entryRead z w i)
    cases entryRead z w i <;> simp [Facts.Contains]
  · induction g with
    | defined w i =>
      simp only [Guard.onlyDefined, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at ok
      obtain ⟨x, hx⟩ := h _ _ ok.2
      simp [Guard.holds, entryRead, swapEntry, ok.1, hx]
    | conj l r hl hr =>
      simp only [Guard.onlyDefined, Bool.and_eq_true] at ok
      exact Bool.and_eq_true_iff.mpr ⟨hl ok.1, hr ok.2⟩
    | _ => simp [Guard.onlyDefined] at ok

theorem Program.RefinesOn.under_contract {p q : Program} {c : EntryContract} {g : Guard}
    (h : p.RefinesOn q g.Entry) (ok : g.onlyDefined c = true) :
    p.RefinesOn q (EntryContract.Holds c) :=
  BehaviorRefines.restrict h fun _ hz => Guard.entry_of_contract ok hz

end GMIR
