import GMIR.FPCopy

/-!
The rewrite flags `contract`, `reassoc`, `arcp` and `afn` (Phase 2.9, C2, 29C11 to 29C15).

Model pin: LLVM 37a1706d0eac1774701a0a44d9fb4fa542f56fde, LangRef.md, "Rewrite-based flags". A rewrite flag changes no
result. It permits another expression, and "it is necessary that all of the instructions have the necessary
rewrite-based flag present on them". The new instructions have the intersection of the flags.

`Step` has the rewrites that the text states with their exact form:

* `contract`: `a * b + c` becomes a fused operation. Both instructions need `contract`.
* `reassoc`: `(a + b) + c` becomes `a + (b + c)`. Both instructions need `reassoc`.
* `arcp`: `a / b` becomes `a * (1 / b)`.

**Value flags.** `nnan` and `ninf` are poison conditions of the ORIGINAL instruction. The text of the pin: "Whether or not
a flag like `nnan` is present on any or all of the rewritten instructions is based on whether or not it is possible for
said instruction to have a NaN input or output, given the original flags." A new expression can give a NaN or an infinity
where the original one gives a number, so no test may read a rewritten value. A permitted program (`Allowed`) has that
property by its construction. It has three parts:

1. a copy of the computation (`GMIR/FPCopy.lean`) with new registers and without tests. Only the copy is rewritten.
2. the complete original function, without a change. It is the only source of poison.
3. `join`: the result is poison if the original result is poison, else it is the value of the copy.

`Steps.apart`: no sequence of rewrites writes a register that the original function reads or writes.
`Allowed.poison`: the result is poison exactly if the original result is poison, for each sequence of rewrites.
`copy_allowed`: the copy without a rewrite permits nothing new.

The claims are about functions with ONE observed register. With two of them, the tests of one result could go with the
value of another execution for the other result. There is no claim for a result that depends on another instruction than
a floating-point site, a constant or a COPY, because `copy` gives `none` there.

No rule exists for `afn`, because no text of the pin gives an accuracy. There is also no rule for the other
"algebraically equivalent transformations" of `reassoc`. Thus there are two claims, and a gap between them:

* `Permitted`: the old function or a permitted program of it, then an ordinary refinement. No flag of the new function
  permits more.
* `Forbidden`: the old function has no flag that permits something (`idle`), and the new function is wrong.

A pair with neither claim gets no verdict. `idle` is conservative: it is false for each `reassoc` and each `afn`.

WAITS FOR 2.6 C2: a production verdict, and functions with more than one block.
-/

namespace GMIR.Licence
open RegionCore

/-! ## Rewrites of the copy -/

/-- A new register. `A` is the original function, `Q` is the copy, `o` is the observed register and `q` its value in `Q`. -/
def fresh (o q : Nat × Nat) (A Q : Flagged) (r : Nat × Nat) : Bool :=
  decide (r ≠ o) && decide (r ≠ q) && A.all (fun x => clear r x.1) && Q.all fun x => clear r x.1

/-- Nothing after the rewritten instruction reads its choice register. -/
def unread (q : Nat × Nat) (post : Flagged) (r : Nat × Nat) : Bool := decide (r ≠ q) && post.all fun x => clear r x.1

/-- After `mid`, register `x` has the value that `m` had before it, or the choice of `nsz` for that value. -/
inductive Link (f : FPFormat) : Nat → Flagged → Nat → Prop where
  | here {m : Nat} {mid : Flagged} (same : keeps mid [(f.width, m)] = true) : Link f m mid m
  | flip {m y t x : Nat} {pre mid : Flagged} {F : Flags} (same : keeps pre [(f.width, m)] = true) (rest : Link f y mid x) :
    Link f m (pre ++ (.flip f y m t, F) :: mid) x

/-- One permitted rewrite of the copy. The first instruction stays, because it can have other uses. -/
inductive Step (o q : Nat × Nat) (A : Flagged) : Flagged → Flagged → Prop where
  /-- `a * b + c` with one rounding. The pin does not name the rounding of a fused operation in bf16. -/
  | contract {pre mid post Q : Flagged} {f : FPFormat} {m a b c d x t u v : Nat} {F G : Flags}
    (at_ : Q = pre ++ (.arith .mul f m a b t, F) :: (mid ++ (.arith .add f d x c u, G) :: post))
    (format : f ∈ [FPFormat.half, .single, .double]) (all : F.contract = true ∧ G.contract = true)
    (same : keeps ((.arith .mul f m a b t, F) :: mid) [(f.width, a), (f.width, b)] = true) (link : Link f m mid x)
    (last : unread q post (f.coins, u) = true) (new : fresh o q A Q (FPFused.fma.coins f, v) = true) :
    Step o q A Q (pre ++ (.arith .mul f m a b t, F) :: (mid ++ (.fused .fma f d a b c v, F.inter G) :: post))
  /-- `(a + b) + c` to `a + (b + c)`. -/
  | reassoc {pre mid post Q : Flagged} {f : FPFormat} {s a b c d x s' t u v v' : Nat} {F G : Flags}
    (at_ : Q = pre ++ (.arith .add f s a b t, F) :: (mid ++ (.arith .add f d x c u, G) :: post))
    (format : f ∈ FPFormat.all) (all : F.reassoc = true ∧ G.reassoc = true)
    (same : keeps ((.arith .add f s a b t, F) :: mid) [(f.width, a), (f.width, b)] = true) (link : Link f s mid x)
    (last : unread q post (f.coins, u) = true)
    (new : fresh o q A Q (f.width, s') = true ∧ fresh o q A Q (f.coins, v) = true ∧ fresh o q A Q (f.coins, v') = true) :
    Step o q A Q (pre ++ (.arith .add f s a b t, F) ::
      (mid ++ (.arith .add f s' b c v, F.inter G) :: (.arith .add f d a s' v', F.inter G) :: post))
  /-- `a / b` to `a * (1 / b)`. -/
  | reciprocal {pre post Q : Flagged} {f : FPFormat} {a b d k p u v v' : Nat} {F : Flags}
    (at_ : Q = pre ++ (.arith .div f d a b u, F) :: post)
    (format : f ∈ FPFormat.all) (all : F.arcp = true) (last : unread q post (f.coins, u) = true) (ne : k ≠ p)
    (new : fresh o q A Q (f.width, k) = true ∧ fresh o q A Q (f.width, p) = true ∧ fresh o q A Q (f.coins, v) = true ∧
      fresh o q A Q (f.coins, v') = true) :
    Step o q A Q (pre ++ (.base (.det ⟨f.width, k, .lit (BitVec.ofNat f.width f.oneBits)⟩), {}) ::
      (.arith .div f p k b v, F) :: (.arith .mul f d a p v', F) :: post)

inductive Steps (o q : Nat × Nat) (A : Flagged) : Flagged → Flagged → Prop where
  | refl (Q : Flagged) : Steps o q A Q Q
  | step {Q R S : Flagged} : Step o q A Q R → Steps o q A R S → Steps o q A Q S

/-! ## Permitted programs -/

/-- The result is poison if register `o` is poison, else it is the value of `q`. -/
def join (o : Nat × Nat) (q : Nat) : FPInst :=
  .base (.det ⟨o.1, o.2, .select (.cmp .eq (.input o.2 : Expr o.1) (.input o.2)) (.input q) (.input q)⟩)

/-- First the copy, then the original function. The copy reads the registers of the entry. -/
def joined (Q A : Flagged) (o : Nat × Nat) (q : Nat) : List FPInst := erase Q ++ (erase A ++ [join o q])

/-- The original function reads and writes no register of the copy, and it does not write the result of the copy. -/
def apart (o : Nat × Nat) (q : Nat) (A Q : Flagged) : Bool :=
  Q.all (fun x => x.1.defs.all fun d => decide (d ≠ o) && A.all fun y => clear d y.1) &&
    (decide ((o.1, q) ≠ o) && keeps A [(o.1, q)])

/-- The programs that the flags of `A` permit. -/
inductive Allowed (o : Nat × Nat) (A : Flagged) : List FPInst → Prop where
  | same : Allowed o A (erase A)
  /-- `sites`: no operation of the copy has its choice register as an operand. -/
  | rewritten {k q : Nat} {Q R S : Flagged} (copied : copy k A o = some (Q, q)) (sep : apart o q A Q = true)
    (sites : (erase S).all FPInst.separate = true) (first : Step o (o.1, q) A Q R) (rest : Steps o (o.1, q) A R S) :
    Allowed o A (joined S A o q)

/-! ## The rewrites do not reach the original function -/

theorem fresh_apart {o q r : Nat × Nat} {A Q : Flagged} (h : fresh o q A Q r = true) :
    r ≠ o ∧ r ≠ q ∧ (∀ x ∈ A, clear r x.1 = true) ∧ ∀ x ∈ Q, clear r x.1 = true := by
  simpa only [fresh, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] using h

/-- Each register that a rewrite writes is a register of the copy or a new one. -/
theorem Step.defs {o q : Nat × Nat} {A Q R : Flagged} (h : Step o q A Q R) :
    ∀ x ∈ R, ∀ d ∈ x.1.defs, (∃ y ∈ Q, d ∈ y.1.defs) ∨ fresh o q A Q d = true := by
  cases h with
  | contract at_ _ _ _ _ _ new =>
    intro x m d e
    rw [at_]
    simp only [List.mem_append, List.mem_cons] at m
    rcases m with m | rfl | m | rfl | m
    · exact .inl ⟨x, by simp [m], e⟩
    · exact .inl ⟨_, by simp, e⟩
    · exact .inl ⟨x, by simp [m], e⟩
    · simp only [FPInst.defs, List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with rfl | rfl
      · exact .inr (at_ ▸ new)
      · exact .inl ⟨(.arith .add _ _ _ _ _, _), List.mem_append_right _ (.tail _ (List.mem_append_right _ (.head _))),
          .tail _ (.head _)⟩
    · exact .inl ⟨x, by simp [m], e⟩
  | reassoc at_ _ _ _ _ _ new =>
    intro x m d e
    rw [at_]
    simp only [List.mem_append, List.mem_cons] at m
    rcases m with m | rfl | m | rfl | rfl | m
    · exact .inl ⟨x, by simp [m], e⟩
    · exact .inl ⟨_, by simp, e⟩
    · exact .inl ⟨x, by simp [m], e⟩
    · simp only [FPInst.defs, List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with rfl | rfl
      · exact .inr (at_ ▸ new.2.1)
      · exact .inr (at_ ▸ new.1)
    · simp only [FPInst.defs, List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with rfl | rfl
      · exact .inr (at_ ▸ new.2.2)
      · exact .inl ⟨(.arith .add _ _ _ _ _, _), List.mem_append_right _ (.tail _ (List.mem_append_right _ (.head _))),
          .tail _ (.head _)⟩
    · exact .inl ⟨x, by simp [m], e⟩
  | reciprocal at_ _ _ _ _ new =>
    intro x m d e
    rw [at_]
    simp only [List.mem_append, List.mem_cons] at m
    rcases m with m | rfl | rfl | rfl | m
    · exact .inl ⟨x, by simp [m], e⟩
    · simp only [FPInst.defs, ChoiceInst.def, List.mem_singleton] at e
      subst e; exact .inr (at_ ▸ new.1)
    · simp only [FPInst.defs, List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with rfl | rfl
      · exact .inr (at_ ▸ new.2.2.1)
      · exact .inr (at_ ▸ new.2.1)
    · simp only [FPInst.defs, List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with rfl | rfl
      · exact .inr (at_ ▸ new.2.2.2)
      · exact .inl ⟨(.arith .div _ _ _ _ _, _), List.mem_append_right _ (.head _), .tail _ (.head _)⟩
    · exact .inl ⟨x, by simp [m], e⟩

theorem Step.apart {o : Nat × Nat} {q : Nat} {A Q R : Flagged} (h : Step o (o.1, q) A Q R)
    (sep : Licence.apart o q A Q = true) : Licence.apart o q A R = true := by
  simp only [Licence.apart, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at sep ⊢
  refine ⟨fun x m d e => ?_, sep.2⟩
  rcases h.defs x m d e with ⟨y, my, ey⟩ | new
  · exact sep.1 y my d ey
  · have := fresh_apart new; exact ⟨this.1, this.2.2.1⟩

/-- No sequence of rewrites writes a register of the original function. -/
theorem Steps.apart {o : Nat × Nat} {q : Nat} {A Q R : Flagged} (h : Steps o (o.1, q) A Q R)
    (sep : Licence.apart o q A Q = true) : Licence.apart o q A R = true := by
  induction h with
  | refl => exact sep
  | step s _ ih => exact ih (s.apart sep)

/-! ## The rewrites do not change the poison of the copy -/

theorem Step.pure {o q : Nat × Nat} {A Q R : Flagged} (h : Step o q A Q R) (p : ∀ x ∈ Q, Licence.pure x.1 = true) :
    ∀ x ∈ R, Licence.pure x.1 = true := by
  cases h with
  | contract at_ =>
    subst at_
    simp only [List.forall_mem_append, List.forall_mem_cons] at p ⊢
    exact ⟨p.1, rfl, p.2.2.1, rfl, p.2.2.2.2⟩
  | reassoc at_ =>
    subst at_
    simp only [List.forall_mem_append, List.forall_mem_cons] at p ⊢
    exact ⟨p.1, rfl, p.2.2.1, rfl, rfl, p.2.2.2.2⟩
  | reciprocal at_ =>
    subst at_
    simp only [List.forall_mem_append, List.forall_mem_cons] at p ⊢
    exact ⟨p.1, rfl, rfl, rfl, p.2.2⟩

/-- Registers that no instruction names have no effect on the poison of the other registers. -/
theorem taints_same {D : List (Nat × Nat)} : ∀ {Q : Flagged} {T T' : Taint}, (∀ w r, (w, r) ∉ D → T' w r = T w r) →
    (∀ d ∈ D, ∀ x ∈ Q, clear d x.1 = true) → ∀ w r, (w, r) ∉ D → taints T' Q w r = taints T Q w r
  | [], _, _, h, _ => h
  | x :: Q, T, T', h, c => by
    refine taints_same (Q := Q) (fun w r no => ?_) fun d m y my => c d m y (.tail _ my)
    have read : (uses x.1).any (fun u => T' u.1 u.2) = (uses x.1).any fun u => T u.1 u.2 := by
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      have (u) (m : u ∈ uses x.1) : T' u.1 u.2 = T u.1 u.2 := h _ _ fun d => clear_uses (c _ d x (.head _)) m
      exact ⟨fun ⟨u, m, e⟩ => ⟨u, m, this u m ▸ e⟩, fun ⟨u, m, e⟩ => ⟨u, m, (this u m).trans e⟩⟩
    simp only [taint, Taint.put, read, h w r no]

theorem taints_keeps {A : Flagged} {rs : List (Nat × Nat)} (h : keeps A rs = true) (T : Taint) {w r : Nat}
    (m : (w, r) ∈ rs) : taints T A w r = T w r := taints_other fun _ mem => keeps_defs h mem m

theorem taint_out (T : Taint) (i : FPInst) : taint T i (out i).1 (out i).2 = (uses i).any fun u => T u.1 u.2 :=
  Taint.put_same ..

theorem Link.taints {f : FPFormat} {m x : Nat} {mid : Flagged} (h : Link f m mid x) :
    ∀ T : Taint, Licence.taints T mid f.width x = T f.width m := by
  induction h with
  | here same => exact fun T => taints_keeps same T (.head _)
  | flip same _ ih =>
    intro T
    rw [taints_append, taints_cons, ih, ← taints_keeps same T (.head _)]
    exact (taint_out _ (.flip f _ _ _)).trans (by simp only [uses, List.any_cons, List.any_nil, Bool.or_false])

/-- After the first instruction and `mid`, `x` is poison exactly if `a` or `b` is poison. -/
theorem pair_taints {op : FPOp} {f : FPFormat} {m a b t x : Nat} {F : Flags} {mid : Flagged}
    (same : keeps ((.arith op f m a b t, F) :: mid) [(f.width, a), (f.width, b)] = true) (link : Link f m mid x) (T : Taint) :
    let U := taints (taint T (.arith op f m a b t)) mid
    U f.width x = (U f.width a || U f.width b) := by
  have ha := taints_keeps same T (w := f.width) (r := a) (.head _)
  have hb := taints_keeps same T (w := f.width) (r := b) (.tail _ (.head _))
  rw [taints_cons] at ha hb
  show taints _ mid f.width x = (taints _ mid f.width a || taints _ mid f.width b)
  rw [link.taints, ha, hb]
  exact (taint_out T (.arith op f m a b t)).trans (by simp only [uses, List.any_cons, List.any_nil, Bool.or_false])

theorem unread_apart {q r : Nat × Nat} {post : Flagged} (h : unread q post r = true) :
    r ≠ q ∧ ∀ x ∈ post, clear r x.1 = true := by
  simpa only [unread, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using h

/-- Two states before `post` that differ only on registers which `post` does not name. -/
theorem post_taints {q : Nat × Nat} {post : Flagged} {T T' : Taint} {D : List (Nat × Nat)}
    (h : ∀ w r, (w, r) ∉ D → T' w r = T w r) (free : ∀ d ∈ D, d ≠ q ∧ ∀ x ∈ post, clear d x.1 = true) :
    taints T' post q.1 q.2 = taints T post q.1 q.2 :=
  taints_same h (fun d m => (free d m).2) _ _ fun m => (free _ m).1 rfl

/-- One rewrite does not change the poison of the result. -/
theorem Step.taints {o q : Nat × Nat} {A Q R : Flagged} (h : Step o q A Q R) (T : Taint) :
    Licence.taints T R q.1 q.2 = Licence.taints T Q q.1 q.2 := by
  cases h with
  | @contract pre mid post _ f m a b c d x t u v F G at_ _ _ same link last new =>
    have fv := fresh_apart new
    subst at_
    simp only [taints_append, taints_cons]
    have val := pair_taints same link (Licence.taints T pre)
    revert val
    generalize Licence.taints (taint (Licence.taints T pre) (.arith .mul f m a b t)) mid = U
    intro val
    refine post_taints (D := [(f.coins, u), (FPFused.fma.coins f, v)]) (fun w r no => ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at no
      simp only [taint, Taint.put, out, coin, uses, List.any_cons, List.any_nil, Bool.or_false, no.1, no.2, ite_false, val,
        Bool.or_assoc]
    · simp only [List.forall_mem_cons]
      exact ⟨unread_apart last, ⟨fv.2.1, fun y my => fv.2.2.2 y (by simp [my])⟩, by simp⟩
  | @reassoc pre mid post _ f s a b c d x s' t u v v' F G at_ _ _ same link last new =>
    have fs := fresh_apart new.1
    have fv := fresh_apart new.2.1
    have fw := fresh_apart new.2.2
    subst at_
    simp only [taints_append, taints_cons]
    have val := pair_taints same link (Licence.taints T pre)
    revert val
    generalize Licence.taints (taint (Licence.taints T pre) (.arith .add f s a b t)) mid = U
    intro val
    have na : (f.width, a) ≠ (f.width, s') ∧ (f.width, a) ≠ (f.coins, v) := by
      constructor <;> intro e
      · exact clear_uses (fs.2.2.2 (.arith .add f s a b t, F) (by simp)) (by simp [uses, e.symm])
      · exact clear_uses (fv.2.2.2 (.arith .add f s a b t, F) (by simp)) (by simp [uses, e.symm])
    refine post_taints (D := [(f.coins, u), (f.width, s'), (f.coins, v), (f.coins, v')]) (fun w r no => ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at no
      simp only [taint, Taint.put, out, coin, uses, List.any_cons, List.any_nil, Bool.or_false, no.1, no.2.1, no.2.2.1,
        no.2.2.2, na.1, na.2, ite_false, ite_true, val, Bool.or_assoc]
    · simp only [List.forall_mem_cons]
      exact ⟨unread_apart last, ⟨fs.2.1, fun y my => fs.2.2.2 y (by simp [my])⟩, ⟨fv.2.1, fun y my => fv.2.2.2 y (by simp [my])⟩,
        ⟨fw.2.1, fun y my => fw.2.2.2 y (by simp [my])⟩, by simp⟩
  | @reciprocal pre post _ f a b d k p u v v' F at_ _ _ last ne new =>
    have fk := fresh_apart new.1
    have fp := fresh_apart new.2.1
    have fv := fresh_apart new.2.2.1
    have fw := fresh_apart new.2.2.2
    subst at_
    simp only [taints_append, taints_cons]
    generalize Licence.taints T pre = U
    have read {r y : Nat × Nat} (c : clear r (.arith .div f d a b u) = true) (m : y ∈ [(f.width, a), (f.width, b)]) : y ≠ r :=
      fun e => clear_uses c (e ▸ m)
    have ck := fk.2.2.2 (.arith .div f d a b u, F) (by simp)
    have cp := fp.2.2.2 (.arith .div f d a b u, F) (by simp)
    have cv := fv.2.2.2 (.arith .div f d a b u, F) (by simp)
    have ak := read ck (.head _); have bk := read ck (.tail _ (.head _))
    have ap := read cp (.head _); have av := read cv (.head _)
    have kp : (f.width, k) ≠ (f.width, p) := fun e => ne (Prod.mk.inj e).2
    refine post_taints (D := [(f.coins, u), (f.width, k), (f.width, p), (f.coins, v), (f.coins, v')]) (fun w r no => ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at no
      simp only [taint, Taint.put, out, coin, uses, ChoiceInst.def, List.any_cons, List.any_nil, Bool.or_false, Bool.false_or,
        no.1, no.2.1, no.2.2.1, no.2.2.2.1, no.2.2.2.2, ak, bk, ap, av, ite_false, ite_true]
    · simp only [List.forall_mem_cons]
      exact ⟨unread_apart last, ⟨fk.2.1, fun y my => fk.2.2.2 y (by simp [my])⟩, ⟨fp.2.1, fun y my => fp.2.2.2 y (by simp [my])⟩,
        ⟨fv.2.1, fun y my => fv.2.2.2 y (by simp [my])⟩, ⟨fw.2.1, fun y my => fw.2.2.2 y (by simp [my])⟩, by simp⟩

/-- No sequence of rewrites changes the poison of the result. -/
theorem Steps.taints {o q : Nat × Nat} {A Q R : Flagged} (h : Steps o q A Q R) (T : Taint) :
    Licence.taints T R q.1 q.2 = Licence.taints T Q q.1 q.2 := by
  induction h with
  | refl => rfl
  | step s _ ih => exact ih.trans (s.taints T)

theorem Steps.pure {o q : Nat × Nat} {A Q R : Flagged} (h : Steps o q A Q R) (p : ∀ x ∈ Q, Licence.pure x.1 = true) :
    ∀ x ∈ R, Licence.pure x.1 = true := by
  induction h with
  | refl => exact p
  | step s _ ih => exact ih (s.pure p)

/-! ## The result of a permitted program -/

/-- The value of `join`. -/
def joinValue {w : Nat} (x y : Value w) : Value w := choose (compareVal .eq x x) y y

theorem joinValue_poison {w : Nat} {y : Value w} : joinValue .poison y = .poison := rfl
theorem joinValue_val {w : Nat} {b : BitVec w} {y : Value w} : joinValue (.val b) y = y := by
  simp [joinValue, compareVal, choose]
theorem joinValue_refines {w : Nat} (x y : Value w) : GMIR.Refines (joinValue x y) y := by
  cases x with
  | poison => exact True.intro
  | val b => rw [joinValue_val]; exact .refl _

/-- The execution of a permitted program: the copy, then the original function from the same registers. -/
theorem joined_run {env : FPEnv} {A Q : Flagged} {o : Nat × Nat} {q : Nat} (p : ∀ x ∈ Q, pure x.1 = true)
    (sep : apart o q A Q = true) (ms ns : List Nat) (s : Regs) :
    ∃ m, fpRun env (erase Q) ms s = some m ∧
      ((fpRun env (erase A) ns s = none ∧ fpRun env (erase A ++ [join o q]) ns m = none) ∨
        ∃ a t, fpRun env (erase A) ns s = some a ∧ fpRun env (erase A ++ [join o q]) ns m = some t ∧
          t o.1 o.2 = joinValue (a o.1 o.2) (m o.1 q)) := by
  obtain ⟨T, tr⟩ := tracks_exists s
  obtain ⟨m, run, _⟩ := run_tracks (env := env) ms p tr
  refine ⟨m, run, ?_⟩
  simp only [apart, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at sep
  let D := (erase Q).flatMap FPInst.defs
  have mem {d : Nat × Nat} (h : d ∈ D) : ∃ x ∈ Q, d ∈ x.1.defs := by
    obtain ⟨i, mi, e⟩ := List.mem_flatMap.1 h
    obtain ⟨x, mx, rfl⟩ := List.mem_map.1 mi
    exact ⟨x, mx, e⟩
  have same : Same D s m := fun w r no => run_other run fun i mi e => no (List.mem_flatMap.2 ⟨i, mi, e⟩)
  have c : ∀ i ∈ erase A, ∀ d ∈ D, clear d i = true := fun i mi d md => by
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 mi
    obtain ⟨x, mx, e⟩ := mem md
    exact (sep.1 x mx d e).2 y my
  rw [fpRun_append]
  rcases run_same (env := env) (ns := ns) same c with ⟨a, b⟩ | ⟨a, b, ra, rb, same'⟩
  · rw [b]; exact .inl ⟨a, rfl⟩
  · rw [rb]
    refine .inr ⟨a, _, ra, rfl, ?_⟩
    show Regs.set b o.1 o.2 (joinValue (b o.1 o.2) (b o.1 q)) o.1 o.2 = _
    rw [Regs.set_same, same' _ _ fun h => by obtain ⟨x, mx, e⟩ := mem h; exact (sep.1 x mx _ e).1 rfl]
    rw [run_other (w := o.1) (r := q) rb fun i mi => by
      obtain ⟨y, my, rfl⟩ := List.mem_map.1 mi
      exact keeps_defs sep.2.2 my (.head _)]

/-- If the copy is poison before the rewrites, each execution of the original function gives poison. -/
theorem copy_poison {env : FPEnv} {A Q : Flagged} {o : Nat × Nat} {k q : Nat} (copied : copy k A o = some (Q, q)) {T : Taint}
    {s a : Regs} {ns : List Nat} (tr : Tracks T s) (run : fpRun env (erase A) ns s = some a)
    (bad : taints T Q o.1 q = true) : a o.1 o.2 = .poison := by
  simp only [copy, Option.map_eq_some_iff, Prod.mk.injEq] at copied
  obtain ⟨_, name, rfl, rfl⟩ := copied
  obtain ⟨ms, t, k', r, h⟩ := copy_of_run (Names.entry_holds k s) run
  obtain ⟨t', r', tr'⟩ := run_tracks (env := env) ms copyAll_pure tr
  cases r.symm.trans r'
  have ok := (h _ _ _ name).2
  rw [(tr' _ _).1 bad] at ok
  cases e : a o.1 o.2 with
  | poison => rfl
  | val b => rw [e] at ok; exact ok.elim

theorem copy_pures {A Q : Flagged} {o : Nat × Nat} {k q : Nat} (copied : copy k A o = some (Q, q)) :
    ∀ x ∈ Q, pure x.1 = true := by
  simp only [copy, Option.map_eq_some_iff, Prod.mk.injEq] at copied
  obtain ⟨_, _, rfl, _⟩ := copied
  exact copyAll_pure

/-- The original execution decides the poison: `ns` are its choices, and `ms` are the choices of the rewritten copy. -/
theorem rewritten_poison {env : FPEnv} {A Q S : Flagged} {o : Nat × Nat} {k q : Nat} (copied : copy k A o = some (Q, q))
    (sep : apart o q A Q = true) (steps : Steps o (o.1, q) A Q S) (ms ns : List Nat) (s : Regs) :
    ∃ m, fpRun env (erase S) ms s = some m ∧
      ((fpRun env (erase A) ns s = none ∧ fpRun env (erase A ++ [join o q]) ns m = none) ∨
        ∃ a t, fpRun env (erase A) ns s = some a ∧ fpRun env (erase A ++ [join o q]) ns m = some t ∧
          (t o.1 o.2 = .poison ↔ a o.1 o.2 = .poison)) := by
  have p := steps.pure (copy_pures copied)
  obtain ⟨m, run, h⟩ := joined_run (env := env) p (steps.apart sep) ms ns s
  refine ⟨m, run, h.imp_right fun ⟨a, t, ra, rt, e⟩ => ⟨a, t, ra, rt, ?_⟩⟩
  rw [e]
  cases v : a o.1 o.2 with
  | poison => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | val b =>
    rw [joinValue_val]
    refine ⟨fun bad => ?_, fun h => by cases h⟩
    obtain ⟨T, tr⟩ := tracks_exists s
    obtain ⟨m', run', tr'⟩ := run_tracks (env := env) ms p tr
    cases run.symm.trans run'
    have := copy_poison copied tr ra ((steps.taints T).symm.trans ((tr' _ _).2 bad))
    rw [v] at this; exact this

/-- Each execution of a permitted program belongs to an execution of the original function: both have undefined behavior, or
    their results are poison in the same case. -/
theorem Allowed.result {o : Nat × Nat} {A : Flagged} {P : List FPInst} (h : Allowed o A P) (env : FPEnv) (ns : List Nat)
    (s : Regs) : ∃ ns', (fpRun env (erase A) ns' s = none ∧ fpRun env P ns s = none) ∨
      ∃ a t, fpRun env (erase A) ns' s = some a ∧ fpRun env P ns s = some t ∧ (t o.1 o.2 = .poison ↔ a o.1 o.2 = .poison) := by
  cases h with
  | same =>
    refine ⟨ns, ?_⟩
    cases fpRun env (erase A) ns s with
    | none => exact .inl ⟨rfl, rfl⟩
    | some a => exact .inr ⟨a, a, rfl, rfl, .rfl⟩
  | @rewritten k q Q R S copied sep _ first rest =>
    obtain ⟨m, rm, h⟩ := rewritten_poison (env := env) copied sep (.step first rest) ns (ns.drop (erase S).length) s
    refine ⟨ns.drop (erase S).length, ?_⟩
    rw [joined, fpRun_append, rm]
    exact h

/-- Each execution of a permitted program is poison exactly where an execution of the original function is poison. -/
theorem Allowed.poison {o : Nat × Nat} {A : Flagged} {P : List FPInst} (h : Allowed o A P) {env : FPEnv} {ns : List Nat}
    {s t : Regs} (run : fpRun env P ns s = some t) :
    ∃ ns' a, fpRun env (erase A) ns' s = some a ∧ (t o.1 o.2 = .poison ↔ a o.1 o.2 = .poison) := by
  obtain ⟨ns', ⟨_, b⟩ | ⟨a, t', ra, rt, e⟩⟩ := h.result env ns s
  · cases b.symm.trans run
  · cases rt.symm.trans run; exact ⟨ns', a, ra, e⟩

/-- Each execution of the original function has an execution of the permitted program that is poison in the same case. -/
theorem Allowed.keeps_poison {o : Nat × Nat} {A : Flagged} {P : List FPInst} (h : Allowed o A P) {env : FPEnv}
    {ns : List Nat} {s a : Regs} (run : fpRun env (erase A) ns s = some a) :
    ∃ ns' t, fpRun env P ns' s = some t ∧ (t o.1 o.2 = .poison ↔ a o.1 o.2 = .poison) := by
  cases h with
  | same => exact ⟨ns, a, run, .rfl⟩
  | @rewritten k q Q R S copied sep _ first rest =>
    obtain ⟨m, rm, h⟩ := rewritten_poison (env := env) copied sep (.step first rest)
      (List.replicate (erase S).length 0 ++ ns) ns s
    rcases h with ⟨b, _⟩ | ⟨a', t, ra, rt, e⟩
    · cases b.symm.trans run
    · cases ra.symm.trans run
      refine ⟨List.replicate (erase S).length 0 ++ ns, t, ?_, e⟩
      rw [joined, fpRun_append, rm]
      simpa using rt

/-- The copy without a rewrite permits nothing new: each result is a result of the original function. -/
theorem copy_allowed {env : FPEnv} {A Q : Flagged} {o : Nat × Nat} {k q : Nat} (copied : copy k A o = some (Q, q))
    (sep : apart o q A Q = true) {ns : List Nat} {s t : Regs} (run : fpRun env (joined Q A o q) ns s = some t) :
    ∃ ns', fpRun env (erase A) ns' s = none ∨
      ∃ a, fpRun env (erase A) ns' s = some a ∧ GMIR.Refines (a o.1 o.2) (t o.1 o.2) := by
  obtain ⟨m, rm, h⟩ := joined_run (env := env) (copy_pures copied) sep ns (ns.drop (erase Q).length) s
  rw [joined, fpRun_append, rm] at run
  rcases h with ⟨_, b⟩ | ⟨a, t', ra, rt, e⟩
  · cases b.symm.trans run
  · cases rt.symm.trans run
    cases v : a o.1 o.2 with
    | poison => exact ⟨_, .inr ⟨a, ra, by rw [v]; exact True.intro⟩⟩
    | val b =>
      simp only [copy, Option.map_eq_some_iff, Prod.mk.injEq] at copied
      obtain ⟨_, name, rfl, rfl⟩ := copied
      obtain ⟨ns', r⟩ := run_of_copy (Names.entry_holds k s) rm
      refine ⟨ns', r.imp_right fun ⟨a', k', ra', holds⟩ => ⟨a', ra', ?_⟩⟩
      rw [e, v, joinValue_val]; exact (holds _ _ _ name).2

/-! ## Functions without a permission -/

def product : FPInst → Bool
  | .arith .mul .. | .fused .. => true
  | _ => false
def sum : FPInst → Bool
  | .arith .add .. | .arith .sub .. | .fused .. => true
  | _ => false
def quotient : FPInst → Bool
  | .arith .div .. => true
  | _ => false

def marked (A : Flagged) : Flagged := A.filter fun x => x.2.contract

/-- Two instructions with `contract` that one operation could replace. -/
def pairs (A : Flagged) : Bool :=
  decide (2 ≤ (marked A).length) && (marked A).any (fun x => product x.1) && (marked A).any (fun x => sum x.1)

/-- The instruction has a flag that permits something without a second instruction. -/
def active (x : FPInst × Flags) : Bool := x.2.reassoc || x.2.afn || (x.2.arcp && quotient x.1)

/-- No flag permits anything. `contract` needs a product and a sum, and `arcp` needs a division. -/
def idle (A : Flagged) : Bool := !A.any active && !pairs A

theorem pairs_of {pre mid post : Flagged} {x y : FPInst × Flags} (hx : x.2.contract = true) (hy : y.2.contract = true)
    (p : product x.1 = true) (s : sum y.1 = true) : pairs (pre ++ x :: (mid ++ y :: post)) = true := by
  have e : marked (pre ++ x :: (mid ++ y :: post)) = marked pre ++ x :: (marked mid ++ y :: marked post) := by
    simp only [marked, List.filter_append, List.filter_cons, hx, hy, ite_true]
  simp only [pairs, e, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  refine ⟨⟨by simp only [List.length_append, List.length_cons]; omega, x, by simp, p⟩, y, by simp, s⟩

theorem not_idle {A : Flagged} {x : FPInst × Flags} (mem : x ∈ A) (bad : active x = true) : idle A = false := by
  rw [idle, List.any_eq_true.2 ⟨x, mem, bad⟩]; rfl

theorem Step.not_idle {o q : Nat × Nat} {A Q R : Flagged} (h : Step o q A Q R) : idle Q = false := by
  cases h with
  | contract at_ _ all => subst at_; rw [idle, pairs_of all.1 all.2 rfl rfl, Bool.not_true, Bool.and_false]
  | reassoc at_ _ all => subst at_; exact Licence.not_idle (List.mem_append_right _ (.head _)) (by simp [active, all.1])
  | reciprocal at_ _ all =>
    subst at_; exact Licence.not_idle (List.mem_append_right _ (.head _)) (by simp [active, all, quotient])

theorem copyInst_kind {M : Names} {k : Nat} {i j : FPInst} (e : copyInst M k i = some j) :
    product j = product i ∧ sum j = sum i ∧ quotient j = quotient i := by
  cases i with
  | base i =>
    cases i with
    | det i => obtain ⟨w, d, x⟩ := i; cases x <;> cases e; exact ⟨rfl, rfl, rfl⟩
    | _ => cases e
  | arith op =>
    simp only [copyInst, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨_, _, _, _, rfl⟩ := e; cases op <;> exact ⟨rfl, rfl, rfl⟩
  | _ =>
    simp only [copyInst, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    first
      | (obtain ⟨_, _, rfl⟩ := e; exact ⟨rfl, rfl, rfl⟩)
      | (obtain ⟨_, _, _, _, rfl⟩ := e; exact ⟨rfl, rfl, rfl⟩)
      | (obtain ⟨_, _, _, _, _, _, rfl⟩ := e; exact ⟨rfl, rfl, rfl⟩)

/-- A copy has no permission that the function does not have. -/
theorem copyAll_marks : ∀ {A : Flagged} {M : Names} {k : Nat}, let Q := (copyAll M k A).1
    (Q.any active = true → A.any active = true) ∧ (marked Q).length ≤ (marked A).length ∧
      ((marked Q).any (fun x => product x.1) = true → (marked A).any (fun x => product x.1) = true) ∧
      ((marked Q).any (fun x => sum x.1) = true → (marked A).any (fun x => sum x.1) = true)
  | [], _, _ => ⟨id, Nat.le_refl _, id, id⟩
  | x :: A, M, k => by
    cases c : copyInst M k x.1 with
    | some j =>
      obtain ⟨h1, h2, h3, h4⟩ := copyAll_marks (A := A) (M := M.next x.1 (some k)) (k := k + 2)
      obtain ⟨kp, ks, kq⟩ := copyInst_kind c
      simp only [copyAll, c, marked, List.filter_cons, List.any_cons, Bool.or_eq_true]
      refine ⟨fun h => h.imp (fun h => by simpa only [active, kq] using h) h1, ?_⟩
      simp only [marked] at h2 h3 h4
      split
      · simp only [List.length_cons, List.any_cons, Bool.or_eq_true, kp, ks]
        exact ⟨Nat.succ_le_succ h2, fun h => h.imp_right h3, fun h => h.imp_right h4⟩
      · exact ⟨h2, h3, h4⟩
    | none =>
      obtain ⟨h1, h2, h3, h4⟩ := copyAll_marks (A := A) (M := M.next x.1 (alias M x.1)) (k := k)
      simp only [copyAll, c, marked, List.filter_cons, List.any_cons, Bool.or_eq_true]
      simp only [marked] at h2 h3 h4
      refine ⟨fun h => .inr (h1 h), ?_⟩
      split
      · simp only [List.length_cons, List.any_cons, Bool.or_eq_true]
        exact ⟨Nat.le_succ_of_le h2, fun h => .inr (h3 h), fun h => .inr (h4 h)⟩
      · exact ⟨h2, h3, h4⟩

theorem copy_idle {k q : Nat} {A Q : Flagged} {o : Nat × Nat} (copied : copy k A o = some (Q, q)) (i : idle A = true) :
    idle Q = true := by
  simp only [copy, Option.map_eq_some_iff, Prod.mk.injEq] at copied
  obtain ⟨_, _, rfl, _⟩ := copied
  obtain ⟨h1, h2, h3, h4⟩ := copyAll_marks (A := A) (M := .entry k) (k := k)
  simp only [idle, pairs, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, ← Bool.not_eq_true] at i ⊢
  exact ⟨fun h => i.1 (h1 h), fun ⟨⟨l, p⟩, s⟩ => i.2 ⟨⟨Nat.le_trans l h2, h3 p⟩, h4 s⟩⟩

theorem Allowed.of_idle {o : Nat × Nat} {A : Flagged} {P : List FPInst} (h : Allowed o A P) (i : idle A = true) :
    P = erase A := by
  cases h with
  | same => rfl
  | rewritten copied _ _ first _ => cases (copy_idle copied i).symm.trans first.not_idle

/-! ## Claims -/

/-- The flags of the old function permit the new function. -/
def Permitted (tag : String) (o : Nat × Nat) (A B : Flagged) : Prop :=
  idle B = true ∧ ∃ P, Allowed o A P ∧ (oneBlock tag [o] P).Refines (oneBlock tag [o] (erase B))

/-- The flags of the old function permit nothing, and a function that the new flags permit is wrong. -/
def Forbidden (tag : String) (o : Nat × Nat) (A B : Flagged) : Prop :=
  idle A = true ∧ ∃ P, Allowed o B P ∧ (oneBlock tag [o] (erase A)).Refuted (oneBlock tag [o] P)

theorem Permitted.not_forbidden {tag : String} {o : Nat × Nat} {A B : Flagged} (h : Permitted tag o A B) :
    ¬ Forbidden tag o A B := by
  rintro ⟨ia, Q, sb, no⟩
  obtain ⟨ib, P, sa, yes⟩ := h
  rw [sa.of_idle ia] at yes
  rw [sb.of_idle ib] at no
  exact no.not_refines yes

/-- A flag is not an obligation: the same operations are permitted without a flag that permits more. -/
theorem Permitted.ignore (tag : String) (o : Nat × Nat) {A B : Flagged} (same : erase A = erase B)
    (i : idle B = true) : Permitted tag o A B :=
  ⟨i, _, .same, by rw [same]; exact fun _ => ChoiceProgram.Refines.refl _⟩

/-- `S` is a rewritten copy. It is sufficient to compare the VALUE of the copy with the new function: the original function
    only adds poison to it. -/
theorem Permitted.of_copy {tag : String} {o : Nat × Nat} {A B Q R S : Flagged} {k q : Nat}
    (i : idle B = true) (copied : copy k A o = some (Q, q)) (sep : apart o q A Q = true)
    (sites : (erase S).all FPInst.separate = true) (first : Step o (o.1, q) A Q R) (rest : Steps o (o.1, q) A R S)
    (sa : (erase A).all FPInst.separate = true) (sb : (erase B).all FPInst.separate = true)
    (H : ∀ env (s : Regs) (ns : List Nat), ∃ ms m t, fpRun env (erase S) ms s = some m ∧ fpRun env (erase B) ns s = some t ∧
      GMIR.Refines (m o.1 q) (t o.1 o.2)) : Permitted tag o A B := by
  refine ⟨i, _, .rewritten copied sep sites first rest, refines_of_entry ?_ sb fun env s ns => ?_⟩
  · simp only [joined, List.all_append, sites, sa]; rfl
  · obtain ⟨ms, m, tn, rm, rn, r⟩ := H env s ns
    have steps := Steps.step first rest
    obtain ⟨m', rm', j⟩ := joined_run (env := env) (steps.pure (copy_pures copied)) (steps.apart sep) ms
      (ms.drop (erase S).length) s
    cases rm.symm.trans rm'
    refine ⟨ms, ?_⟩
    rw [joined, fpRun_append, rm]
    rcases j with ⟨_, b⟩ | ⟨a, t, _, rt, e⟩
    · exact .inl b
    · refine .inr ⟨t, tn, rt, rn, fun o' mem => ?_⟩
      cases List.mem_singleton.1 mem
      rw [e]; exact (joinValue_refines _ _).trans r

/-- For an entry state without poison in the old result, no permitted program allows a new function with a poison result.
    This holds for each sequence of rewrites. -/
theorem Allowed.not_refines_of_poison {tag : String} {o : Nat × Nat} {A : Flagged} {P B : List FPInst}
    (allowed : Allowed o A P) (z : Regs) (env : FPEnv) (ms : List Nat)
    (sa : (erase A).all FPInst.separate = true) (sb : B.all FPInst.separate = true)
    (old : ∀ ns, ∃ a, fpRun env (erase A) ns z = some a ∧ a o.1 o.2 ≠ .poison)
    (new : ∃ b, fpRun env B ms z = some b ∧ b o.1 o.2 = .poison) :
    ¬ (oneBlock tag [o] P).Refines (oneBlock tag [o] B) := by
  intro yes
  have sp : P.all FPInst.separate = true := by
    cases allowed with
    | same => exact sa
    | rewritten _ _ sites => simp only [joined, List.all_append, sites, sa]; rfl
  obtain ⟨b, rb, eb⟩ := new
  refine FPProgram.not_refines_of_block z sp sb ⟨ms, b, _, rb, rfl, fun ns => ?_⟩ (yes env)
  obtain ⟨ns', ⟨a, _⟩ | ⟨a, t, ra, rt, e⟩⟩ := allowed.result env ns z
  · obtain ⟨_, r, _⟩ := old ns'
    cases a.symm.trans r
  · obtain ⟨a', r, no⟩ := old ns'
    cases ra.symm.trans r
    refine ⟨t, _, rt, rfl, fun h => ?_⟩
    have ok := seen_related h.2 o (.head _)
    rw [eb] at ok
    cases v : t o.1 o.2 with
    | poison => exact no (e.1 v)
    | val x => rw [v] at ok; exact ok

theorem not_permitted_of_poison {tag : String} {o : Nat × Nat} {A B : Flagged} (z : Regs) (env : FPEnv) (ms : List Nat)
    (sa : (erase A).all FPInst.separate = true) (sb : (erase B).all FPInst.separate = true)
    (old : ∀ ns, ∃ a, fpRun env (erase A) ns z = some a ∧ a o.1 o.2 ≠ .poison)
    (new : ∃ b, fpRun env (erase B) ms z = some b ∧ b o.1 o.2 = .poison) : ¬ Permitted tag o A B :=
  fun ⟨_, _, allowed, yes⟩ => allowed.not_refines_of_poison z env ms sa sb old new yes

end GMIR.Licence
