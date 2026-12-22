import GMIR.Relabel
import GMIR.Mono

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
  | _, .fraction .. | _, .exponent .. | _, .scaledNibble .. | _, .orc .. | _, .rotateBy ..
  | _, .shlSat .. | _, .cmp3 .. | _, .shl .. | _, .lshr .. | _, .ashr .. | _, .fpSign ..
  | _, .copySign .. | _, .fpClass .. | _, .fcmp .. | _, .fpResize .. | _, .fromFPSat ..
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

`lim` is the number of virtual registers: the entry states can differ below it.
`W` lists for each width a bit set of the virtual registers of that width, and
`M` is the bit set of the registers that each path wrote. -/

structure Widths where
  lim : Nat
  W : List (Nat × Nat)

/-- Register `i` of width `w` is equal in both executions. -/
def Widths.known (x : Widths) (M : Nat) (w i : Nat) : Bool :=
  decide (x.lim ≤ i) || (M.testBit i && x.W.any fun e => e.1 == w && e.2.testBit i)

/-- A write to register `i` of width `w` does not leave a stale claim for another width. -/
def Widths.only (x : Widths) (w i : Nat) : Bool :=
  decide (x.lim ≤ i) || x.W.all fun e => e.1 == w || !e.2.testBit i

def Widths.add (x : Widths) (M i : Nat) : Nat := if i < x.lim then M ||| 1 <<< i else M

def Agree (S : Nat → Nat → Bool) (s t : Regs) : Prop := ∀ w i, S w i = true → s w i = t w i

theorem Agree.eval {S : Nat → Nat → Bool} {s t : Regs} (h : Agree S s t) {w : Nat} (x : Expr w)
    (m : x.monoOn S = true) : x.eval s.env = x.eval t.env :=
  Refines.antisymm
    (Expr.eval_mono (fun w i k => by show Refines (s w i) (t w i); rw [h w i k]; exact .refl _) x m)
    (Expr.eval_mono (fun w i k => by show Refines (t w i) (s w i); rw [h w i k]; exact .refl _) x m)

theorem Agree.traps {S : Nat → Nat → Bool} {s t : Regs} (h : Agree S s t) {w : Nat} (x : Expr w)
    (m : x.monoOn S = true) : x.traps s.env = x.traps t.env := by
  have a := Expr.traps_mono (ok := S) (e := s.env) (e' := t.env)
    (fun w i k => by show Refines (s w i) (t w i); rw [h w i k]; exact .refl _) x m
  have b := Expr.traps_mono (ok := S) (e := t.env) (e' := s.env)
    (fun w i k => by show Refines (t w i) (s w i); rw [h w i k]; exact .refl _) x m
  cases p : x.traps s.env <;> cases q : x.traps t.env <;> simp_all

theorem Agree.set {x : Widths} {M : Nat} {u v : Regs} (h : Agree (x.known M) u v) {w d : Nat}
    (ok : x.only w d = true) (y : Value w) :
    Agree (x.known (x.add M d)) (u.set w d y) (v.set w d y) := by
  intro w' i k
  by_cases e : w' = w ∧ i = d
  · obtain ⟨rfl, rfl⟩ := e
    simp
  · rw [Regs.set_other _ _ _ _ _ _ e, Regs.set_other _ _ _ _ _ _ e]
    refine h w' i ?_
    simp only [Widths.known, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.any_eq_true,
      beq_iff_eq] at k ⊢
    rcases k with k | ⟨bit, y, my, ey, by_⟩
    · exact .inl k
    · by_cases far : x.lim ≤ i
      · exact .inl far
      · refine .inr ⟨?_, y, my, ey, by_⟩
        simp only [Widths.add] at bit
        split at bit
        · simp only [Nat.testBit_or, Bool.or_eq_true] at bit
          rcases bit with bit | bit
          · exact bit
          · have same : i = d := by
              simp only [Nat.one_shiftLeft, Nat.testBit_two_pow] at bit
              exact (of_decide_eq_true bit).symm
            subst same
            simp only [Widths.only, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
              Bool.not_eq_true'] at ok
            rcases ok with ok | ok
            · exact absurd ok far
            · rcases ok y my with q | q
              · exact absurd ⟨ey.symm.trans q, rfl⟩ e
              · rw [q] at by_; cases by_
        · exact bit

def Inst.readsOK (x : Widths) (M : Nat) (i : Inst) : Bool :=
  i.e.monoOn (x.known M) && x.only i.w i.dst

/-- The instructions in order, then `k` on the registers written so far. The
    `match` makes the kernel compute the new bit set before it goes on. -/
def readsInsts (x : Widths) (k : Nat → Bool) : List Inst → Nat → Bool
  | [], M => k M
  | i :: xs, M => i.readsOK x M &&
    match x.add M i.dst with
    | 0 => readsInsts x k xs 0
    | m+1 => readsInsts x k xs (m+1)

theorem readsInsts_cons {x : Widths} {k : Nat → Bool} {i : Inst} {xs : List Inst} {M : Nat} :
    readsInsts x k (i :: xs) M = (i.readsOK x M && readsInsts x k xs (x.add M i.dst)) := by
  simp only [readsInsts]
  cases x.add M i.dst <;> rfl

theorem Agree.insts {x : Widths} {k : Nat → Bool} : ∀ {xs : List Inst} {M : Nat} {s t s' : Regs},
    Agree (x.known M) s t → readsInsts x k xs M = true → execInsts xs s = some s' →
      ∃ t' M', execInsts xs t = some t' ∧ Agree (x.known M') s' t' ∧ k M' = true
  | [], M, _, t, _, h, ok, e => ⟨t, M, rfl, by cases e; exact h, ok⟩
  | i :: xs, M, s, t, s', h, ok, e => by
    rw [readsInsts_cons, Bool.and_eq_true] at ok
    have ok1 := ok.1
    simp only [Inst.readsOK, Bool.and_eq_true] at ok1
    simp only [execInsts, Inst.exec] at e ⊢
    rw [← h.traps i.e ok1.1, ← h.eval i.e ok1.1]
    by_cases trap : i.e.traps s.env = true
    · simp [trap] at e
    · simp only [trap, Bool.false_eq_true, ite_false] at e ⊢
      exact Agree.insts (h.set ok1.2 _) ok.2 e

theorem Agree.edge {x : Widths} {M : Nat} {s t : Regs} (h : Agree (x.known M) s t) {xs : List Inst}
    (ok : xs.all (Inst.readsOK x M) = true) :
    Agree (x.known (xs.foldl (fun m i => x.add m i.dst) M)) (transfer xs s) (transfer xs t) := by
  unfold transfer
  suffices g : ∀ E u v, Agree (x.known E) u v →
      Agree (x.known (xs.foldl (fun m i => x.add m i.dst) E))
        (xs.foldl (fun r i => r.set i.w i.dst (i.e.eval s.env)) u)
        (xs.foldl (fun r i => r.set i.w i.dst (i.e.eval t.env)) v) from g M s t h
  induction xs with
  | nil => exact fun _ _ _ g => g
  | cons i xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    have ok1 := ok.1
    simp only [Inst.readsOK, Bool.and_eq_true] at ok1
    intro E u v g
    simp only [List.foldl_cons]
    rw [← h.eval i.e ok1.1]
    exact ih ok.2 _ _ _ (g.set ok1.2 _)

theorem Agree.weaken {x : Widths} {M N : Nat} {s t : Regs} (h : Agree (x.known M) s t)
    (sub : (N &&& M == N) = true) : Agree (x.known N) s t := by
  intro w i k
  refine h w i ?_
  simp only [Widths.known, Bool.or_eq_true, Bool.and_eq_true] at k ⊢
  rcases k with k | ⟨bit, y⟩
  · exact .inl k
  · refine .inr ⟨?_, y⟩
    have e := Nat.testBit_and N M i
    rw [beq_iff_eq.mp sub, bit, Bool.true_and] at e
    exact e.symm

/-- `G` lists the registers that are written at the entry of each block. -/
def edgeReads (x : Widths) (G : List Nat) (M t : Nat) (phis : List Inst) : Bool :=
  phis.all (Inst.readsOK x M) &&
    G.getD t 0 &&& phis.foldl (fun m i => x.add m i.dst) M == G.getD t 0

def Jump.readsOK (x : Widths) (G : List Nat) (j : Jump) (M : Nat) : Bool :=
  match j with
  | .br t phis => edgeReads x G M t phis
  | .brcond c t tp e ep => x.known M 1 c && edgeReads x G M t tp && edgeReads x G M e ep
  | .ret _ obs => obs.all fun o => x.known M o.1 o.2

def readsBlocks (x : Widths) (G : List Nat) : Nat → List Block → Bool
  | _, [] => true
  | n, b :: bs => readsInsts x (b.term.readsOK x G) b.insts (G.getD n 0) && readsBlocks x G (n+1) bs

/-- Each execution writes a virtual register before it reads it. -/
def Program.readsOK (p : Program) (x : Widths) (G : List Nat) : Bool :=
  G.getD 0 0 == 0 && readsBlocks x G 0 p.blocks

theorem readsBlocks_get {x : Widths} {G : List Nat} : ∀ {bs : List Block} {n : Nat},
    readsBlocks x G n bs = true → ∀ k b, bs[k]? = some b →
      readsInsts x (b.term.readsOK x G) b.insts (G.getD (n+k) 0) = true
  | [], _, _, _, _, e => by simp at e
  | a :: bs, n, ok, k, b, e => by
    simp only [readsBlocks, Bool.and_eq_true] at ok
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at e
      subst e
      exact ok.1
    | succ k =>
      simp only [List.getElem?_cons_succ] at e
      have r := readsBlocks_get ok.2 k b e
      rwa [show n + 1 + k = n + (k + 1) by omega] at r

theorem edgeReads_sound {x : Widths} {G : List Nat} {M t : Nat} {phis : List Inst} {s u : Regs}
    (h : Agree (x.known M) s u) (ok : edgeReads x G M t phis = true) :
    Agree (x.known (G.getD t 0)) (transfer phis s) (transfer phis u) := by
  simp only [edgeReads, Bool.and_eq_true] at ok
  exact (h.edge ok.1).weaken ok.2

theorem Block.reads_exec {x : Widths} {G : List Nat} {M : Nat} {b : Block} {s t : Regs}
    (h : Agree (x.known M) s t) (ok : readsInsts x (b.term.readsOK x G) b.insts M = true) :
    match b.exec s with
    | .undef => True
    | .done o => ∃ o', b.exec t = .done o' ∧ ObsRefines o o'
    | .next c => ∃ c', b.exec t = .next c' ∧ c.pc = c'.pc ∧
        Agree (x.known (G.getD c.pc 0)) c.regs c'.regs := by
  obtain ⟨insts, j⟩ := b
  simp only [Block.exec]
  cases e : execInsts insts s with
  | none => trivial
  | some s' =>
    obtain ⟨t', M', e', h', okj⟩ := h.insts ok e
    rw [e']
    cases j with
    | br k phis => exact ⟨_, rfl, rfl, edgeReads_sound h' okj⟩
    | brcond c k tp f fp =>
      simp only [Jump.readsOK, Bool.and_eq_true] at okj
      simp only [Jump.exec]
      rw [← h' 1 c okj.1.1]
      cases s' 1 c with
      | poison => trivial
      | val y =>
        by_cases one : y = 1
        · simp only [one, ite_true]
          exact ⟨_, rfl, rfl, edgeReads_sound h' okj.1.2⟩
        · simp only [one, ite_false]
          exact ⟨_, rfl, rfl, edgeReads_sound h' okj.2⟩
    | ret tag obs =>
      simp only [Jump.readsOK] at okj
      refine ⟨_, rfl, rfl, ?_⟩
      clear ok e e'
      induction obs with
      | nil => trivial
      | cons o obs ih =>
        simp only [List.all_cons, Bool.and_eq_true] at okj
        exact ⟨⟨rfl, rfl, by show Refines (s' o.1 o.2) (t' o.1 o.2); rw [h' _ _ okj.1]; exact .refl _⟩,
          ih okj.2⟩

/-- A program that reads no unwritten register below `lim` does not see a change of `z` there. -/
theorem Program.entry_irrelevant {p : Program} {x : Widths} {G : List Nat}
    (ok : p.readsOK x G = true) (g : Regs → Regs) (same : ∀ z w i, x.lim ≤ i → z w i = g z w i) :
    BehaviorRefines p.machine.nondet p.machine.nondet Program.init (fun z => Program.init (g z))
      (fun _ => True) ObsRefines := by
  simp only [Program.readsOK, Bool.and_eq_true, beq_iff_eq] at ok
  refine behaviorRefines_of_lockstep (Mo := p.machine) (Mn := p.machine)
    (V := fun c c' => c.pc = c'.pc ∧ Agree (x.known (G.getD c.pc 0)) c.regs c'.regs) ?_ ?_
  · refine fun z _ => ⟨rfl, fun w i k => same z w i ?_⟩
    simp only [Program.init, ok.1, Widths.known, Nat.zero_testBit, Bool.false_and, Bool.or_false,
      decide_eq_true_eq] at k
    exact k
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

/-! ## The table -/

/-- Entry `i` of a table with `d` bits for each entry. The kernel reads it in one step. -/
def entryOf (d T i : Nat) : Nat := (T >>> (d * i)) % 2 ^ d

/-- The renaming of a table with `2^d` entries. Other registers keep their number. -/
def tableMap (d T : Nat) (i : Nat) : Nat := if i < 2 ^ d then entryOf d T i else i

/-- `p` holds on the `2^n` numbers from `lo`. The depth of the recursion is `n`. -/
def allFrom (p : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => p lo
  | n+1, lo => allFrom p n lo && allFrom p n (lo + 2 ^ n)

theorem allFrom_sound {p : Nat → Bool} : ∀ {n lo : Nat}, allFrom p n lo = true →
    ∀ i, lo ≤ i → i < lo + 2 ^ n → p i = true
  | 0, lo, h, i, a, b => by
    have : i = lo := by simp at b; omega
    exact this ▸ h
  | n+1, lo, h, i, a, b => by
    simp only [allFrom, Bool.and_eq_true] at h
    rw [Nat.pow_succ] at b
    by_cases c : i < lo + 2 ^ n
    · exact allFrom_sound h.1 i a c
    · exact allFrom_sound h.2 i (by omega) (by omega)

/-- `U` is the inverse of `T`, and the table does not reach the physical locations. -/
def renamingOK (d T U : Nat) : Bool :=
  decide (d ≤ 40) && allFrom (fun i => entryOf d U (entryOf d T i) == i) d 0

theorem entryOf_lt (d T i : Nat) : entryOf d T i < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)

theorem renaming_inj {d T U : Nat} (ok : renamingOK d T U = true) (i j : Nat)
    (e : tableMap d T i = tableMap d T j) : i = j := by
  simp only [renamingOK, Bool.and_eq_true] at ok
  have back : ∀ k, k < 2 ^ d → entryOf d U (entryOf d T k) = k := fun k lt =>
    beq_iff_eq.mp (allFrom_sound ok.2 k (Nat.zero_le _) (by omega))
  have li := entryOf_lt d T i
  have lj := entryOf_lt d T j
  simp only [tableMap] at e
  split at e <;> split at e
  · rename_i a b
    rw [← back i a, ← back j b, e]
  · omega
  · omega
  · exact e

theorem renaming_place {d T U : Nat} (ok : renamingOK d T U = true) (i : Nat) :
    place (tableMap d T i) = place i := by
  simp only [renamingOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  have small : 2 ^ d ≤ firstLocation := Nat.pow_le_pow_right (by decide) ok.1
  have l := entryOf_lt d T i
  simp only [tableMap]
  split
  · simp only [place]
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  · rfl

/-- The default conclusion does not depend on the register numbers of the new side. -/
theorem Program.Refines.rename {old new : Program} {d T U : Nat} {W : List (Nat × Nat)}
    {G : List Nat} (h : old.Refines new) (ok : renamingOK d T U = true)
    (reads : old.readsOK ⟨2 ^ d, W⟩ G = true) : old.Refines (new.rename (tableMap d T)) := by
  have first := Program.entry_irrelevant reads (fun z => z.pull (tableMap d T)) fun z w i lt => by
    show z w i = z w (tableMap d T i)
    simp only [tableMap, Nat.not_lt.mpr lt, ite_false]
  have middle : BehaviorRefines old.machine.nondet new.machine.nondet
      (fun z : Regs => Program.init (z.pull (tableMap d T)))
      (fun z => Program.init (z.pull (tableMap d T))) (fun _ => True) ObsRefines :=
    fun z _ => h (z.pull (tableMap d T)) trivial
  have last := Program.rename_refines (renaming_inj ok) (renaming_place ok) new
  have c : ∀ a b c, ObsRefines a b → ObsRefines b c → ObsRefines a c := fun _ _ _ => .trans
  exact BehaviorRefines.trans (Ma := old.machine.nondet) (Mb := new.machine.nondet) c
    (BehaviorRefines.trans (Ma := old.machine.nondet) (Mb := old.machine.nondet) c first middle) last

end GMIR
