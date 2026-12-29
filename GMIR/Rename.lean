import GMIR.Relabel
import GMIR.Reads

/-!
The numbers of the virtual registers of a program carry no meaning.

A function claim is about two programs that the pipeline numbers by one rule:
each side by its own instruction positions. A composed proof is simpler if two
paired instructions write the same number, so it is proved against the new side
with other numbers. `Program.Refines.rename` carries the result to the numbers
of the claim. Thus a proof and a refutation of one claim name the same two
programs, and `Program.not_refines_of_refutes` and a proof exclude each other.

Two conditions are checked by the kernel:

* `renamingOK`: the renaming is injective and does not move a physical location.
* `Program.readsOK`: the old program reads a virtual register only after it
  wrote it. A renaming also changes which entry value an unwritten register of
  the new side has, so the claim for one entry state uses the proof for another
  one. The old program cannot see the difference.
-/

namespace GMIR
open RegionCore RegionCore.Machine

/-! ## The renamed program -/

def Inst.rename (f : Nat → Nat) (i : Inst) : Inst :=
  ⟨i.w, f i.dst, i.e.subst fun _ r => .input (f r)⟩

def Jump.rename (f : Nat → Nat) : Jump → Jump
  | .br t phis => .br t (phis.map (Inst.rename f))
  | .brcond c t tp e ep => .brcond (f c) t (tp.map (Inst.rename f)) e (ep.map (Inst.rename f))
  | .ret tag obs => .ret tag (obs.map fun o => (o.1, f o.2))

def Block.rename (f : Nat → Nat) (b : Block) : Block :=
  ⟨b.insts.map (Inst.rename f), b.term.rename f⟩

theorem Jump.rename_targets (f : Nat → Nat) (j : Jump) : (j.rename f).targets = j.targets := by
  cases j <;> rfl

theorem rename_closed (p : Program) (f : Nat → Nat) :
    closedBlocks (p.blocks.map (Block.rename f)) = true := by
  have ok := p.closed
  simp only [closedBlocks, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_map,
    List.mem_map] at ok ⊢
  refine ⟨ok.1, ?_⟩
  rintro _ ⟨b, hb, rfl⟩ t ht
  exact ok.2 b hb t (by simpa only [Block.rename, Jump.rename_targets] using ht)

/-- The program with each register `r` replaced by `f r`. -/
def Program.rename (p : Program) (f : Nat → Nat) : Program :=
  ⟨p.blocks.map (Block.rename f), rename_closed p f⟩

/-- The register file that the first program has when the renamed one has `t`. -/
def Regs.pull (f : Nat → Nat) (t : Regs) : Regs := fun w i => t w (f i)

theorem Expr.traps_subst (σ : Sym) (inputs : ∀ w i, ∃ j, σ w i = .input j) (e : Env) :
    {w : Nat} → (x : Expr w) → (x.subst σ).traps e = x.traps (σ.env e)
  | w, .input i => by
    obtain ⟨j, h⟩ := inputs w i
    simp only [Expr.subst, h, Expr.traps]
  | _, .requireBit _ a => by
    simp only [Expr.subst, Expr.traps]
    exact Expr.traps_subst σ inputs e a
  | _, .division _ _ _ _ _ | _, .fix .. | _, .field .. => by simp only [Expr.subst, Expr.traps, Expr.eval_subst]
  | _, .lit _ | _, .within .. | _, .bin .. | _, .mulLow .. | _, .maskedField .. | _, .classMask ..
  | _, .frexpMant .. | _, .frexpExp .. | _, .ldexp ..
  | _, .fraction .. | _, .exponent .. | _, .scaledNibble .. | _, .orc .. | _, .rotateBy ..
  | _, .shlSat .. | _, .cmp3 .. | _, .shl .. | _, .lshr .. | _, .ashr .. | _, .fpSign ..
  | _, .copySign .. | _, .fpClass .. | _, .truth .. | _, .fcmp .. | _, .fpResize .. | _, .fromFPSat ..
  | _, .fromFP .. | _, .toFP .. | _, .sextInReg .. | _, .resize .. | _, .cmp .. | _, .abs ..
  | _, .select .. | _, .truncSat .. | _, .extract .. | _, .insert .. | _, .bfx .. | _, .fixRuns .. | _, .merge ..
  | _, .part .. | _, .count .. | _, .reverse .. | _, .funnelShift .. | _, .carryLow ..
  | _, .carryOut .. | _, .wrapped .. | _, .overflow .. => rfl

theorem Expr.eval_rename (f : Nat → Nat) (t : Regs) {w : Nat} (x : Expr w) :
    (x.subst fun _ r => .input (f r)).eval t.env = x.eval (t.pull f).env :=
  Expr.eval_subst _ _ x

theorem Expr.traps_rename (f : Nat → Nat) (t : Regs) {w : Nat} (x : Expr w) :
    (x.subst fun _ r => .input (f r)).traps t.env = x.traps (t.pull f).env :=
  Expr.traps_subst (fun _ r => .input (f r)) (fun _ r => ⟨f r, rfl⟩) t.env x

section
variable {f : Nat → Nat} (inj : ∀ i j, f i = f j → i = j)
include inj

theorem Regs.pull_set (t : Regs) (w d : Nat) (x : Value w) :
    (t.set w (f d) x).pull f = (t.pull f).set w d x := by
  funext v i
  by_cases e : v = w ∧ i = d
  · obtain ⟨rfl, rfl⟩ := e
    simp [Regs.pull]
  · rw [Regs.set_other _ _ _ _ _ _ e]
    exact Regs.set_other _ _ _ _ _ _ fun h => e ⟨h.1, inj _ _ h.2⟩

theorem execInsts_rename : ∀ (xs : List Inst) (t : Regs),
    (execInsts (xs.map (Inst.rename f)) t).map (Regs.pull f) = execInsts xs (t.pull f)
  | [], _ => rfl
  | i :: xs, t => by
    simp only [List.map_cons, execInsts, Inst.exec, Inst.rename, Expr.traps_rename, Expr.eval_rename]
    by_cases trap : i.e.traps (t.pull f).env = true
    · simp [trap]
    · simp only [trap, Bool.false_eq_true, ite_false]
      rw [← Regs.pull_set inj]
      exact execInsts_rename xs _

theorem transfer_rename (xs : List Inst) (t : Regs) :
    (transfer (xs.map (Inst.rename f)) t).pull f = transfer xs (t.pull f) := by
  unfold transfer
  suffices g : ∀ u : Regs,
      ((xs.map (Inst.rename f)).foldl (fun r i => r.set i.w i.dst (i.e.eval t.env)) u).pull f =
        xs.foldl (fun r i => r.set i.w i.dst (i.e.eval (t.pull f).env)) (u.pull f) from g t
  induction xs with
  | nil => exact fun _ => rfl
  | cons i xs ih =>
    intro u
    simp only [List.map_cons, List.foldl_cons]
    rw [ih]
    simp only [Inst.rename, Expr.eval_rename]
    rw [Regs.pull_set inj]

/-- One block of the first program, and the renamed block. -/
theorem Block.rename_exec (keep : ∀ i, place (f i) = place i) (b : Block) (t : Regs) :
    match b.exec (t.pull f) with
    | .undef => True
    | .done o => ∃ o', (b.rename f).exec t = .done o' ∧ ObsRefines o o'
    | .next c => ∃ c', (b.rename f).exec t = .next c' ∧ c = ⟨c'.pc, c'.regs.pull f⟩ := by
  obtain ⟨insts, j⟩ := b
  simp only [Block.exec, Block.rename]
  rw [← execInsts_rename inj insts t]
  cases execInsts (insts.map (Inst.rename f)) t with
  | none => trivial
  | some s =>
    simp only [Option.map_some]
    cases j with
    | br k phis => exact ⟨_, rfl, by rw [transfer_rename inj]⟩
    | brcond c k tp e ep =>
      simp only [Jump.exec, Jump.rename, Regs.pull]
      cases s 1 (f c) with
      | poison => trivial
      | val x =>
        by_cases one : x = 1
        · simp only [one, ite_true]
          exact ⟨_, rfl, by rw [transfer_rename inj]⟩
        · simp only [one, ite_false]
          exact ⟨_, rfl, by rw [transfer_rename inj]⟩
    | ret tag obs =>
      refine ⟨_, rfl, rfl, ?_⟩
      induction obs with
      | nil => trivial
      | cons o obs ih => exact ⟨⟨(keep o.2).symm, rfl, .refl _⟩, ih⟩

/-- The renamed program on `z` refines the first program on the state that `z` gives it. -/
theorem Program.rename_refines (keep : ∀ i, place (f i) = place i) (p : Program) :
    BehaviorRefines p.machine.nondet (p.rename f).machine.nondet
      (fun z : Regs => Program.init (z.pull f)) Program.init (fun _ => True) ObsRefines := by
  refine behaviorRefines_of_lockstep (Mo := p.machine) (Mn := (p.rename f).machine)
    (V := fun c c' => c = ⟨c'.pc, c'.regs.pull f⟩) (fun _ _ => rfl) ?_
  rintro _ c rfl
  simp only [Program.machine, Program.step, Program.rename, List.getElem?_map]
  cases p.blocks[c.pc]? with
  | none => trivial
  | some b =>
    simp only [Option.map_some]
    have h := Block.rename_exec inj keep b c.regs
    cases r : b.exec (c.regs.pull f) <;> rw [r] at h <;> exact h

end

/-! ## Reads of unwritten registers

GMIR/Reads.lean has the check `Program.readsOK` and its `Layout`. -/

/-- A program that reads no unwritten register below `lim` does not see a change of `z` there. -/
theorem Program.entry_irrelevant {p : Program} {x : Layout} (ok : p.readsOK x = true) (g : Regs → Regs)
    (same : ∀ z w i, x.lim ≤ i → z w i = g z w i) :
    BehaviorRefines p.machine.nondet p.machine.nondet Program.init (fun z => Program.init (g z))
      (fun _ => True) ObsRefines := by
  simp only [Program.readsOK, Bool.and_eq_true] at ok
  refine behaviorRefines_of_lockstep (Mo := p.machine) (Mn := p.machine)
    (V := fun c c' => c.pc = c'.pc ∧ Equal x (x.block.at c.pc).before (x.block.at c.pc).first
      (x.block.at c.pc).start (x.block.at c.pc).extra c.regs c'.regs) ?_ ?_
  · exact fun z _ => ⟨rfl, Layout.fresh_equal ok.1 (same z)⟩
  · rintro c c' ⟨pc, h⟩
    simp only [Program.machine, Program.step, ← pc]
    cases e : p.blocks[c.pc]? with
    | none => trivial
    | some b =>
      have r := readsBlocks_get ok.2 c.pc b e
      rw [Nat.zero_add] at r
      simp only
      have h := Block.reads_exec h r
      cases e : b.exec c.regs <;> rw [e] at h <;> exact h

/-! ## The table

A table of single numbers is as long as the function, and each look-up makes the
kernel copy it. The numbers of a real pair move in intervals: a changed region
shifts everything after it. So the table is a search tree of shifted intervals,
and its check costs one step for each interval. -/

/-- A map of numbers. `leaf a c` moves `a` to `c`, `a+1` to `c+1` and so on.
    `node m lo hi` uses `lo` below `m` and `hi` from `m`. -/
inductive Shifts where
  | leaf (a c : Nat)
  | node (m : Nat) (lo hi : Shifts)

def Shifts.at : Shifts → Nat → Nat
  | .leaf a c, i => i - a + c
  | .node m lo hi, i => if i < m then lo.at i else hi.at i

/-- The renaming of a table for the numbers below `N`. Other registers keep their number. -/
def tableMap (N : Nat) (T : Shifts) (i : Nat) : Nat := if i < N then T.at i else i

/-- The bit set `A` with the images of the numbers from `a` to `b - 1`. The result is `none` if an image
    is already in the set or is not below `N`. -/
def Shifts.fill (N : Nat) : Shifts → Nat → Nat → Nat → Option Nat
  | .leaf s c, a, b, A =>
    let images := (2 ^ (b - a) - 1) <<< c
    if s = a ∧ c + (b - a) ≤ N ∧ A &&& images = 0 then some (A ||| images) else none
  | .node m lo hi, a, b, A =>
    match lo.fill N a m A with
    | some B => hi.fill N m b B
    | none => none

theorem Shifts.fill_sound {N : Nat} : ∀ {t : Shifts} {a b A B : Nat}, t.fill N a b A = some B →
    (∀ i, a ≤ i → i < b → t.at i < N ∧ A.testBit (t.at i) = false ∧ B.testBit (t.at i) = true) ∧
    (∀ x, A.testBit x = true → B.testBit x = true) ∧
    (∀ i j, a ≤ i → i < b → a ≤ j → j < b → t.at i = t.at j → i = j)
  | .leaf s c, a, b, A, B, h => by
    simp only [fill] at h
    split at h
    · rename_i ok
      obtain ⟨rfl, top, free⟩ := ok
      cases h
      have hit : ∀ i, s ≤ i → i < b → ((2 ^ (b - s) - 1) <<< c).testBit (i - s + c) = true := by
        intro i l u
        rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        omega
      refine ⟨fun i l u => ⟨?_, ?_, ?_⟩, fun x k => ?_, fun i j li _ lj _ e => ?_⟩
      · simp only [Shifts.at]; omega
      · show A.testBit (i - s + c) = false
        have none := congrArg (fun n => n.testBit (i - s + c)) free
        simpa only [Nat.testBit_and, hit i l u, Bool.and_true, Nat.zero_testBit] using none
      · simp only [Shifts.at, Nat.testBit_or, hit i l u, Bool.or_true]
      · simp only [Nat.testBit_or, k, Bool.true_or]
      · simp only [Shifts.at] at e; omega
    · cases h
  | .node m lo hi, a, b, A, B, h => by
    simp only [fill] at h
    split at h
    · rename_i C hC
      obtain ⟨p, keep, inj⟩ := fill_sound hC
      obtain ⟨p', keep', inj'⟩ := fill_sound h
      have low : ∀ i, i < m → (node m lo hi).at i = lo.at i := fun i l => by simp only [Shifts.at, l, ite_true]
      have high : ∀ i, ¬ i < m → (node m lo hi).at i = hi.at i := fun i l => by simp only [Shifts.at, l, ite_false]
      refine ⟨fun i l u => ?_, fun x k => keep' x (keep x k), fun i j li ui lj uj e => ?_⟩
      · by_cases c : i < m
        · rw [low i c]
          have q := p i l c
          exact ⟨q.1, q.2.1, keep' _ q.2.2⟩
        · rw [high i c]
          have q := p' i (by omega) u
          refine ⟨q.1, ?_, q.2.2⟩
          cases f : A.testBit (hi.at i) with
          | false => rfl
          | true => rw [keep _ f] at q; exact q.2.1
      · by_cases ci : i < m <;> by_cases cj : j < m
        · rw [low i ci, low j cj] at e
          exact inj i j li ci lj cj e
        · rw [low i ci, high j cj] at e
          have x := (p i li ci).2.2
          rw [e, (p' j (by omega) uj).2.1] at x
          cases x
        · rw [high i ci, low j cj] at e
          have x := (p j lj cj).2.2
          rw [← e, (p' i (by omega) ui).2.1] at x
          cases x
        · rw [high i ci, high j cj] at e
          exact inj' i j (by omega) ui (by omega) uj e
    · cases h

/-- Two numbers below `N` have two images below `N`, and the table does not reach the physical locations. -/
def renamingOK (N : Nat) (T : Shifts) : Bool := decide (N ≤ firstLocation) && (T.fill N 0 N 0).isSome

theorem renamingOK_spec {N : Nat} {T : Shifts} (ok : renamingOK N T = true) :
    N ≤ firstLocation ∧ (∀ i, i < N → T.at i < N) ∧ ∀ i j, i < N → j < N → T.at i = T.at j → i = j := by
  simp only [renamingOK, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at ok
  obtain ⟨small, B, h⟩ := ok
  obtain ⟨p, _, inj⟩ := Shifts.fill_sound h
  exact ⟨small, fun i l => (p i (Nat.zero_le _) l).1,
    fun i j li lj => inj i j (Nat.zero_le _) li (Nat.zero_le _) lj⟩

theorem renaming_inj {N : Nat} {T : Shifts} (ok : renamingOK N T = true) (i j : Nat)
    (e : tableMap N T i = tableMap N T j) : i = j := by
  obtain ⟨_, below, inj⟩ := renamingOK_spec ok
  simp only [tableMap] at e
  split at e <;> split at e
  · rename_i a b
    exact inj i j a b e
  · rename_i a b
    have := below i a
    omega
  · rename_i a b
    have := below j b
    omega
  · exact e

theorem renaming_place {N : Nat} {T : Shifts} (ok : renamingOK N T = true) (i : Nat) :
    place (tableMap N T i) = place i := by
  obtain ⟨small, below, _⟩ := renamingOK_spec ok
  simp only [tableMap]
  split
  · rename_i a
    have := below i a
    simp only [place]
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  · rfl

/-- The default conclusion does not depend on the register numbers of the new side. -/
theorem Program.Refines.rename {old new : Program} {N : Nat} {T : Shifts} {x : Layout}
    (h : old.Refines new) (ok : renamingOK N T = true) (reads : old.readsOK x = true)
    (all : x.lim = N) : old.Refines (new.rename (tableMap N T)) := by
  subst all
  have first := Program.entry_irrelevant reads (fun z => z.pull (tableMap x.lim T)) fun z w i lt => by
    show z w i = z w (tableMap x.lim T i)
    simp only [tableMap, Nat.not_lt.mpr lt, ite_false]
  have middle : BehaviorRefines old.machine.nondet new.machine.nondet
      (fun z : Regs => Program.init (z.pull (tableMap x.lim T)))
      (fun z => Program.init (z.pull (tableMap x.lim T))) (fun _ => True) ObsRefines :=
    fun z _ => h (z.pull (tableMap x.lim T)) trivial
  have last := Program.rename_refines (renaming_inj ok) (renaming_place ok) new
  have c : ∀ a b c, ObsRefines a b → ObsRefines b c → ObsRefines a c := fun _ _ _ => .trans
  exact BehaviorRefines.trans (Ma := old.machine.nondet) (Mb := new.machine.nondet) c
    (BehaviorRefines.trans (Ma := old.machine.nondet) (Mb := old.machine.nondet) c first middle) last

end GMIR
