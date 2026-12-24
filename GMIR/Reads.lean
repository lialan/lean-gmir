import GMIR.Mono

/-! # Reads of unwritten registers

The two sides of a claim can start with different values in the virtual registers. So a renaming of the new side needs
the fact that the old side writes each virtual register before it reads it. The kernel checks this here.

The numbers of a real program go up with the instruction positions, so each block writes one interval of them. The check
uses this: inside a block it has only the next number, and the blocks that ran before are a bit set of block numbers. A
set of registers would be as long as the function, and each instruction would make a new one. The numbers from `base` on
have no order, for example the second results of instructions. Only they are in a bit set. All tables are search trees. -/

namespace GMIR

/-! ## The test of an expression for the kernel

`Expr.monoOn` is a structural recursion, and its compiled form makes the kernel build a term with all constructors for
each node. The recursor itself has none of that, and the check uses less than half of the memory. -/

noncomputable def Expr.reads (ok : Nat → Nat → Bool) {w : Nat} (x : Expr w) : Bool := by
  induction x using Expr.rec (motive_2 := fun _ _ => Bool) with
  | input i => rename_i w; exact ok w i
  | lit _ => exact true
  | bin => rename_i a b; exact a && b
  | orc => rename_i a; exact a
  | division => rename_i a b; exact a && b
  | rotateBy => rename_i a b; exact a && b
  | shlSat => rename_i a b; exact a && b
  | cmp3 => rename_i a b; exact a && b
  | shl => rename_i a b; exact a && b
  | lshr => rename_i a b; exact a && b
  | ashr => rename_i a b; exact a && b
  | sextInReg => rename_i a; exact a
  | resize => rename_i a; exact a
  | truth => rename_i a; exact a
  | cmp => rename_i a b; exact a && b
  | abs => rename_i a; exact a
  | select => rename_i a b c; exact a && b && c
  | requireBit => rename_i a b; exact a && b
  | truncSat => rename_i a; exact a
  | bfx => rename_i a; exact a
  | extract => rename_i a; exact a
  | insert => rename_i a b; exact a && b
  | part => rename_i a; exact a
  | field => rename_i a b c; exact a && b && c
  | fix => rename_i a b c; exact a && b && c
  | fixRuns => rename_i a b c; exact a && b && c
  | merge => rename_i a; exact a
  | count => rename_i a; exact a
  | reverse => rename_i a; exact a
  | funnelShift => rename_i a b c; exact a && b && c
  | fromFPSat => rename_i a; exact a
  | fromFP => rename_i a; exact a
  | toFP => rename_i a; exact a
  | overflow => rename_i a b; exact a && b
  | wrapped => rename_i a b; exact a && b
  | carryLow => rename_i a b c; exact a && b && c
  | carryOut => rename_i a b c; exact a && b && c
  | copySign => rename_i a b; exact a && b
  | fpClass => rename_i a; exact a
  | fcmp => rename_i a b; exact a && b
  | last => rename_i a; exact a
  | more => rename_i a b; exact a && b
  | _ => exact false

noncomputable def Pieces.reads (ok : Nat → Nat → Bool) {v : Nat} (xs : Pieces v) : Bool := by
  induction xs using Pieces.rec (motive_1 := fun _ _ => Bool) with
  | input i => rename_i w; exact ok w i
  | lit _ => exact true
  | bin => rename_i a b; exact a && b
  | orc => rename_i a; exact a
  | division => rename_i a b; exact a && b
  | rotateBy => rename_i a b; exact a && b
  | shlSat => rename_i a b; exact a && b
  | cmp3 => rename_i a b; exact a && b
  | shl => rename_i a b; exact a && b
  | lshr => rename_i a b; exact a && b
  | ashr => rename_i a b; exact a && b
  | sextInReg => rename_i a; exact a
  | resize => rename_i a; exact a
  | truth => rename_i a; exact a
  | cmp => rename_i a b; exact a && b
  | abs => rename_i a; exact a
  | select => rename_i a b c; exact a && b && c
  | requireBit => rename_i a b; exact a && b
  | truncSat => rename_i a; exact a
  | bfx => rename_i a; exact a
  | extract => rename_i a; exact a
  | insert => rename_i a b; exact a && b
  | part => rename_i a; exact a
  | field => rename_i a b c; exact a && b && c
  | fix => rename_i a b c; exact a && b && c
  | fixRuns => rename_i a b c; exact a && b && c
  | merge => rename_i a; exact a
  | count => rename_i a; exact a
  | reverse => rename_i a; exact a
  | funnelShift => rename_i a b c; exact a && b && c
  | fromFPSat => rename_i a; exact a
  | fromFP => rename_i a; exact a
  | toFP => rename_i a; exact a
  | overflow => rename_i a b; exact a && b
  | wrapped => rename_i a b; exact a && b
  | carryLow => rename_i a b c; exact a && b && c
  | carryOut => rename_i a b c; exact a && b && c
  | copySign => rename_i a b; exact a && b
  | fpClass => rename_i a; exact a
  | fcmp => rename_i a b; exact a && b
  | last => rename_i a; exact a
  | more => rename_i a b; exact a && b
  | _ => exact false

theorem Expr.monoOn_eq_reads (ok : Nat → Nat → Bool) {w : Nat} (x : Expr w) : x.monoOn ok = x.reads ok := by
  induction x using Expr.rec (motive_2 := fun _ xs => xs.monoOn ok = xs.reads ok) <;>
    first
      | rfl
      | (simp only [Expr.monoOn, Pieces.monoOn, *]; rfl)

/-- Compiled code uses the recursion. -/
@[csimp] theorem Expr.reads_eq_monoOn : @Expr.reads = @Expr.monoOn := by
  funext ok w x
  exact (Expr.monoOn_eq_reads ok x).symm

/-! ## The layout -/

/-- A search tree. `node m lo hi` uses `lo` below `m` and `hi` from `m`. -/
inductive Index (α : Type) where
  | leaf (x : α)
  | node (m : Nat) (lo hi : Index α)

def Index.at {α : Type} : Index α → Nat → α
  | .leaf x, _ => x
  | .node m lo hi, i => if i < m then lo.at i else hi.at i

/-- One block. It writes the registers from `first` to `stop - 1`: its PHIs those before `start`.
    At its entry, all blocks of the bit set `before` ran, and `extra` has the written registers
    from `base` on. -/
structure Home where
  before : Nat
  first : Nat
  start : Nat
  stop : Nat
  extra : Nat

/-- `lim` is the number of virtual registers: the entry states can differ below it.
    `width` gives for a register its width plus one, and the block that writes it. The
    first number is 0 if no instruction writes the register. -/
structure Layout where
  lim : Nat
  base : Nat
  width : Index (Nat × Nat)
  block : Index Home

/-- Register `i` of width `w` is equal in both executions: at a point after the blocks `B`, where the
    present block wrote its registers from `f` to `n - 1`, and `M` has the others. -/
def Layout.known (x : Layout) (B f n M w i : Nat) : Bool :=
  decide (x.lim ≤ i) || ((x.width.at i).1 == w + 1 && bif decide (i < x.base) then
    decide (f ≤ i) && decide (i < n) || (B.testBit (x.width.at i).2 &&
      (decide ((x.block.at (x.width.at i).2).first ≤ i) && decide (i < (x.block.at (x.width.at i).2).stop)))
    else M.testBit (i - x.base))

/-- No instruction writes the `n` registers from `a` on. -/
def Layout.unused (x : Layout) (a : Nat) : Nat → Bool
  | 0 => true
  | n+1 => (x.width.at (a + n)).1 == 0 && x.unused a n

/-- The next number after a write of width `w` to register `d`. -/
def Layout.next (x : Layout) (w d n : Nat) : Nat :=
  if d < x.base ∧ (x.width.at d).1 = w + 1 ∧ n ≤ d ∧ x.unused n (d - n) = true then d + 1 else n

/-- The bit set of the other registers after that write. -/
def Layout.more (x : Layout) (w d M : Nat) : Nat :=
  if x.base ≤ d ∧ d < x.lim ∧ (x.width.at d).1 = w + 1 then M ||| 1 <<< (d - x.base) else M

def Agree (S : Nat → Nat → Bool) (s t : Regs) : Prop := ∀ w i, S w i = true → s w i = t w i

theorem Agree.eval {S : Nat → Nat → Bool} {s t : Regs} (h : Agree S s t) {w : Nat} (x : Expr w)
    (r : x.reads S = true) : x.eval s.env = x.eval t.env :=
  have m := (Expr.monoOn_eq_reads S x).trans r
  Refines.antisymm
    (Expr.eval_mono (fun w i k => by show Refines (s w i) (t w i); rw [h w i k]; exact .refl _) x m)
    (Expr.eval_mono (fun w i k => by show Refines (t w i) (s w i); rw [h w i k]; exact .refl _) x m)

theorem Agree.traps {S : Nat → Nat → Bool} {s t : Regs} (h : Agree S s t) {w : Nat} (x : Expr w)
    (r : x.reads S = true) : x.traps s.env = x.traps t.env := by
  have m := (Expr.monoOn_eq_reads S x).trans r
  have a := Expr.traps_mono (ok := S) (e := s.env) (e' := t.env)
    (fun w i k => by show Refines (s w i) (t w i); rw [h w i k]; exact .refl _) x m
  have b := Expr.traps_mono (ok := S) (e := t.env) (e' := s.env)
    (fun w i k => by show Refines (t w i) (s w i); rw [h w i k]; exact .refl _) x m
  cases p : x.traps s.env <;> cases q : x.traps t.env <;> simp_all

/-- Register `i` is equal at the width that the layout gives it. -/
def SameAt (x : Layout) (s t : Regs) (i : Nat) : Prop := ∀ w, (x.width.at i).1 = w + 1 → s w i = t w i

/-- The meaning of the numbers in `Layout.known`. -/
structure Equal (x : Layout) (B f n M : Nat) (s t : Regs) : Prop where
  far : ∀ w i, x.lim ≤ i → s w i = t w i
  own : ∀ i, f ≤ i → i < n → SameAt x s t i
  done : ∀ o, B.testBit o = true → ∀ i, (x.block.at o).first ≤ i → i < (x.block.at o).stop → SameAt x s t i
  rest : ∀ i, x.base ≤ i → M.testBit (i - x.base) = true → SameAt x s t i

theorem Equal.agree {x : Layout} {B f n M : Nat} {s t : Regs} (h : Equal x B f n M s t) :
    Agree (x.known B f n M) s t := by
  intro w i k
  simp only [Layout.known, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at k
  rcases k with k | ⟨e, k⟩
  · exact h.far w i k
  · by_cases low : i < x.base
    · simp only [low, decide_true, Bool.cond_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at k
      rcases k with k | k
      · exact h.own i k.1 k.2 w e
      · exact h.done _ k.1 i k.2.1 k.2.2 w e
    · simp only [low, decide_false, Bool.cond_false] at k
      exact h.rest i (Nat.le_of_not_lt low) k w e

theorem Regs.set_equal {s t : Regs} (w d : Nat) (y : Value w) {w' i : Nat}
    (h : ¬(w' = w ∧ i = d) → s w' i = t w' i) : s.set w d y w' i = t.set w d y w' i := by
  by_cases e : w' = w ∧ i = d
  · obtain ⟨rfl, rfl⟩ := e
    simp
  · rw [Regs.set_other _ _ _ _ _ _ e, Regs.set_other _ _ _ _ _ _ e]
    exact h e

theorem SameAt.set {x : Layout} {s t : Regs} {i : Nat} (h : SameAt x s t i) (w d : Nat) (y : Value w) :
    SameAt x (s.set w d y) (t.set w d y) i := fun w' e => Regs.set_equal w d y fun _ => h w' e

theorem SameAt.written {x : Layout} {w d : Nat} (e : (x.width.at d).1 = w + 1) (s t : Regs) (y : Value w) :
    SameAt x (s.set w d y) (t.set w d y) d := fun w' e' =>
  Regs.set_equal w d y fun no => absurd ⟨by omega, rfl⟩ no

theorem Layout.unused_get {x : Layout} {a : Nat} : ∀ {n : Nat}, x.unused a n = true →
    ∀ i, a ≤ i → i < a + n → (x.width.at i).1 = 0
  | 0, _, _, _, _ => by omega
  | n+1, h, i, l, u => by
    simp only [unused, Bool.and_eq_true, beq_iff_eq] at h
    by_cases e : i = a + n
    · exact e ▸ h.1
    · exact unused_get h.2 i l (by omega)

/-- One write of the same value on both sides. -/
theorem Equal.set {x : Layout} {B f n M : Nat} {s t : Regs} (h : Equal x B f n M s t) (w d : Nat)
    (y : Value w) : Equal x B f (x.next w d n) (x.more w d M) (s.set w d y) (t.set w d y) where
  far w' i k := Regs.set_equal w d y fun _ => h.far w' i k
  own i l u := by
    simp only [Layout.next] at u
    split at u
    · rename_i c
      by_cases old : i < n
      · exact (h.own i l old).set w d y
      · by_cases e : i = d
        · exact e ▸ SameAt.written c.2.1 s t y
        · intro w' e'
          rw [Layout.unused_get c.2.2.2 i (by omega) (by omega)] at e'
          cases e'
    · exact (h.own i l u).set w d y
  done o b i l u := (h.done o b i l u).set w d y
  rest i l k := by
    simp only [Layout.more] at k
    split at k
    · rename_i c
      simp only [Nat.testBit_or, Bool.or_eq_true] at k
      rcases k with k | k
      · exact (h.rest i l k).set w d y
      · have e : i = d := by
          simp only [Nat.one_shiftLeft, Nat.testBit_two_pow] at k
          have := of_decide_eq_true k
          omega
        exact e ▸ SameAt.written c.2.2 s t y
    · exact (h.rest i l k).set w d y

/-- `k n`. The `match` makes the kernel compute `n` before it goes on. -/
def force (n : Nat) (k : Nat → Bool) : Bool :=
  match n with
  | 0 => k 0
  | m+1 => k (m+1)

theorem force_eq (n : Nat) (k : Nat → Bool) : force n k = k n := by cases n <;> rfl

/-! ## Instructions -/

/-- The instructions in order, then `k` on the numbers of the last point. -/
def readsInsts (x : Layout) (B f : Nat) (k : Nat → Nat → Bool) : List Inst → Nat → Nat → Bool
  | [], n, M => k n M
  | i :: xs, n, M => i.e.reads (x.known B f n M) &&
    force (x.next i.w i.dst n) fun n => force (x.more i.w i.dst M) fun M => readsInsts x B f k xs n M

/-! A kernel check keeps all its terms until it ends. So the check of a long function has parts, and each
part is one theorem. A part ends at the numbers `ends n M`, and the next part starts there. -/

def ends (n M n' M' : Nat) : Bool := n' == n && M' == M

theorem ends_eq {n M n' M' : Nat} (h : ends n M n' M' = true) : n' = n ∧ M' = M := by
  simpa only [ends, Bool.and_eq_true, beq_iff_eq] using h

/-- `w` is `g` and then `r`. A block body is `a ++ (b ++ (c ++ []))`, and `g` has the first lists of it. -/
inductive Cut {α : Type} : (g r w : List α) → Prop
  | nil {r : List α} : Cut [] r r
  | cons {a g r w : List α} : Cut g r w → Cut (a ++ g) r (a ++ w)

theorem Cut.eq {α : Type} {g r w : List α} (h : Cut g r w) : w = g ++ r := by
  induction h with
  | nil => rfl
  | cons _ ih => rw [ih, List.append_assoc]

theorem readsInsts_cut {x : Layout} {B f n M n' M' : Nat} {k : Nat → Nat → Bool} {g r w : List Inst}
    (cut : Cut g r w) (part : readsInsts x B f (ends n' M') g n M = true)
    (rest : readsInsts x B f k r n' M' = true) : readsInsts x B f k w n M = true := by
  rw [cut.eq]
  clear cut
  induction g generalizing n M with
  | nil => obtain ⟨rfl, rfl⟩ := ends_eq part; exact rest
  | cons i g ih =>
    simp only [List.cons_append, readsInsts, force_eq, Bool.and_eq_true] at part ⊢
    exact ⟨part.1, ih part.2⟩

theorem Equal.insts {x : Layout} {B f : Nat} {k : Nat → Nat → Bool} : ∀ {xs : List Inst} {n M : Nat}
    {s t s' : Regs}, Equal x B f n M s t → readsInsts x B f k xs n M = true → execInsts xs s = some s' →
      ∃ t' n' M', execInsts xs t = some t' ∧ Equal x B f n' M' s' t' ∧ k n' M' = true
  | [], n, M, _, t, _, h, ok, e => ⟨t, n, M, rfl, by cases e; exact h, ok⟩
  | i :: xs, n, M, s, t, s', h, ok, e => by
    simp only [readsInsts, force_eq, Bool.and_eq_true] at ok
    simp only [execInsts, Inst.exec] at e ⊢
    rw [← h.agree.traps i.e ok.1, ← h.agree.eval i.e ok.1]
    by_cases trap : i.e.traps s.env = true
    · simp [trap] at e
    · simp only [trap, Bool.false_eq_true, ite_false] at e ⊢
      exact Equal.insts (h.set i.w i.dst _) ok.2 e

/-! ## Edges -/

/-- The PHIs of one edge write the same values. They can also complete the claims of another block. -/
theorem Equal.edge {x : Layout} {B f n M : Nat} {s t : Regs} (h : Equal x B f n M s t) {xs : List Inst}
    (ok : xs.all (fun i => i.e.reads (x.known B f n M)) = true) {B' f' n' M' : Nat}
    (g : Equal x B' f' n' M' s t) :
    Equal x B' f' (xs.foldl (fun n i => x.next i.w i.dst n) n') (xs.foldl (fun m i => x.more i.w i.dst m) M')
      (transfer xs s) (transfer xs t) := by
  unfold transfer
  suffices all : ∀ n' M' u v, Equal x B' f' n' M' u v →
      Equal x B' f' (xs.foldl (fun n i => x.next i.w i.dst n) n') (xs.foldl (fun m i => x.more i.w i.dst m) M')
        (xs.foldl (fun r i => r.set i.w i.dst (i.e.eval s.env)) u)
        (xs.foldl (fun r i => r.set i.w i.dst (i.e.eval t.env)) v) from all n' M' s t g
  clear g
  induction xs with
  | nil => exact fun _ _ _ _ g => g
  | cons i xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    intro n' M' u v g
    simp only [List.foldl_cons]
    rw [← h.agree.eval i.e ok.1]
    exact ih ok.2 _ _ _ _ (g.set i.w i.dst _)

/-- The edge from block `b` to block `t`: the PHIs read written registers, and the claims at the entry of
    `t` hold. `b` itself ran if it is past its last register. -/
def edgeReads (x : Layout) (b n M t : Nat) (phis : List Inst) : Bool :=
  let h := x.block.at b
  let g := x.block.at t
  phis.all (fun i => i.e.reads (x.known h.before h.first n M)) &&
    (decide (g.start ≤ phis.foldl (fun n i => x.next i.w i.dst n) g.first) &&
    (g.extra &&& phis.foldl (fun m i => x.more i.w i.dst m) M == g.extra &&
    g.before &&& (if h.stop ≤ n then h.before ||| 1 <<< b else h.before) == g.before))

theorem Layout.next_le {x : Layout} : ∀ (xs : List Inst) (n : Nat),
    n ≤ xs.foldl (fun n i => x.next i.w i.dst n) n
  | [], n => Nat.le_refl n
  | i :: xs, n => by
    refine Nat.le_trans ?_ (next_le xs _)
    simp only [next]
    split <;> omega

theorem testBit_of_sub {a b i : Nat} (sub : a &&& b = a) (h : a.testBit i = true) : b.testBit i = true := by
  have e := Nat.testBit_and a b i
  rw [sub, h, Bool.true_and] at e
  exact e.symm

theorem edgeReads_sound {x : Layout} {b n M t : Nat} {phis : List Inst} {s u : Regs}
    (h : Equal x (x.block.at b).before (x.block.at b).first n M s u) (ok : edgeReads x b n M t phis = true) :
    Equal x (x.block.at t).before (x.block.at t).first (x.block.at t).start (x.block.at t).extra
      (transfer phis s) (transfer phis u) := by
  simp only [edgeReads, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨reads, start, extra, before⟩ := ok
  have here := h.edge reads h
  have none : Equal x 0 (x.block.at t).first (x.block.at t).first M s u :=
    ⟨h.far, fun i l u => by omega, fun o k => by simp at k, h.rest⟩
  have there := h.edge reads none
  refine ⟨here.far, fun i l u => there.own i l (Nat.lt_of_lt_of_le u start), fun o k i l u => ?_,
    fun i l k => here.rest i l (testBit_of_sub extra k)⟩
  have k := testBit_of_sub before k
  split at k
  · rename_i past
    simp only [Nat.testBit_or, Bool.or_eq_true] at k
    rcases k with k | k
    · exact here.done o k i l u
    · have e : o = b := by
        simp only [Nat.one_shiftLeft, Nat.testBit_two_pow] at k
        exact (of_decide_eq_true k).symm
      subst e
      exact here.own i l (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le u past) (Layout.next_le phis n))
  · exact here.done o k i l u

/-! ## Programs -/

def Jump.readsOK (x : Layout) (b : Nat) (j : Jump) (n M : Nat) : Bool :=
  match j with
  | .br t phis => edgeReads x b n M t phis
  | .brcond c t tp e ep => x.known (x.block.at b).before (x.block.at b).first n M 1 c &&
      edgeReads x b n M t tp && edgeReads x b n M e ep
  | .ret _ obs => obs.all fun o => x.known (x.block.at b).before (x.block.at b).first n M o.1 o.2

def readsBlocks (x : Layout) : Nat → List Block → Bool
  | _, [] => true
  | b, c :: bs => readsInsts x (x.block.at b).before (x.block.at b).first (c.term.readsOK x b) c.insts
      (x.block.at b).start (x.block.at b).extra && readsBlocks x (b+1) bs

/-- `readsBlocks` from one theorem for each block. -/
inductive ReadsAll (x : Layout) : Nat → List Block → Prop
  | nil {b : Nat} : ReadsAll x b []
  | cons {b m : Nat} {c : Block} {bs : List Block} : readsInsts x (x.block.at b).before (x.block.at b).first
      (c.term.readsOK x b) c.insts (x.block.at b).start (x.block.at b).extra = true → b + 1 = m →
      ReadsAll x m bs → ReadsAll x b (c :: bs)

theorem ReadsAll.ok {x : Layout} {b : Nat} {bs : List Block} (h : ReadsAll x b bs) : readsBlocks x b bs = true := by
  induction h with
  | nil => rfl
  | cons h e _ ih => subst e; simp only [readsBlocks, h, ih, Bool.and_self]

/-- Nothing is written at the entry of the function. -/
def Layout.fresh (x : Layout) : Bool :=
  (x.block.at 0).before == 0 && ((x.block.at 0).extra == 0 && decide ((x.block.at 0).start ≤ (x.block.at 0).first))

/-- Each execution writes a virtual register before it reads it. -/
def Program.readsOK (p : Program) (x : Layout) : Bool := x.fresh && readsBlocks x 0 p.blocks

theorem Program.readsOK_of_blocks {p : Program} {x : Layout} (fresh : x.fresh = true)
    (all : ReadsAll x 0 p.blocks) : p.readsOK x = true := by
  simp only [Program.readsOK, fresh, all.ok, Bool.and_self]

theorem Layout.fresh_equal {x : Layout} (ok : x.fresh = true) {s t : Regs} (far : ∀ w i, x.lim ≤ i → s w i = t w i) :
    Equal x (x.block.at 0).before (x.block.at 0).first (x.block.at 0).start (x.block.at 0).extra s t := by
  simp only [fresh, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  exact ⟨far, fun i l u => by omega, fun o k => by simp [ok.1] at k, fun i _ k => by simp [ok.2.1] at k⟩

theorem readsBlocks_get {x : Layout} : ∀ {bs : List Block} {n : Nat}, readsBlocks x n bs = true →
    ∀ k b, bs[k]? = some b → readsInsts x (x.block.at (n+k)).before (x.block.at (n+k)).first
      (b.term.readsOK x (n+k)) b.insts (x.block.at (n+k)).start (x.block.at (n+k)).extra = true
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

theorem Block.reads_exec {x : Layout} {a n M : Nat} {b : Block} {s t : Regs}
    (h : Equal x (x.block.at a).before (x.block.at a).first n M s t)
    (ok : readsInsts x (x.block.at a).before (x.block.at a).first (b.term.readsOK x a) b.insts n M = true) :
    match b.exec s with
    | .undef => True
    | .done o => ∃ o', b.exec t = .done o' ∧ ObsRefines o o'
    | .next c => ∃ c', b.exec t = .next c' ∧ c.pc = c'.pc ∧
        Equal x (x.block.at c.pc).before (x.block.at c.pc).first (x.block.at c.pc).start (x.block.at c.pc).extra
          c.regs c'.regs := by
  obtain ⟨insts, j⟩ := b
  simp only [Block.exec]
  cases e : execInsts insts s with
  | none => trivial
  | some s' =>
    obtain ⟨t', n', M', e', h', okj⟩ := h.insts ok e
    rw [e']
    cases j with
    | br k phis => exact ⟨_, rfl, rfl, edgeReads_sound h' okj⟩
    | brcond c k tp f fp =>
      simp only [Jump.readsOK, Bool.and_eq_true] at okj
      simp only [Jump.exec]
      rw [← h'.agree 1 c okj.1.1]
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
        exact ⟨⟨rfl, rfl, by show Refines (s' o.1 o.2) (t' o.1 o.2); rw [h'.agree _ _ okj.1]; exact .refl _⟩,
          ih okj.2⟩

end GMIR
