import GMIR.Match

/-!
Rewrites that the flag `reassoc` permits.

Model pin: LLVM 37a1706d0eac1774701a0a44d9fb4fa542f56fde, LangRef.md:

* `reassoc`: "Allow algebraically equivalent transformations for floating-point instructions such as reassociation
  transformations. This may dramatically change results in floating-point."
* "Rewrite-based flags": "it is necessary that all of the instructions have the necessary rewrite-based flag present on them, and
  the rewritten instructions will generally have the intersection of the flags present on the input instruction".

`Steps` is the relation that this model permits: a finite sequence of the algebraic identities in `Step`, in the two
directions and at each position. `Steps.value` shows that each sequence is an algebraic equivalence. The set is
smaller than the one of LangRef, for example it has no distribution. So a pair without a certificate is not a wrong one.

`GMIR/Permit.lean` reads the two expressions from the instructions of the old function.
-/

namespace GMIR.Reassoc
open RegionCore

/-! ## Permitted steps -/

/-- An expression in which each operation has the flag. A leaf is a register. `G_FSUB x, y` is `x + -y`. -/
inductive Term where
  | leaf (r : Nat)
  | neg (a : Term)
  | add (a b : Term)
  | mul (a b : Term)

inductive Step : Term → Term → Prop
  | addComm (a b) : Step (.add a b) (.add b a)
  | addAssoc (a b c) : Step (.add (.add a b) c) (.add a (.add b c))
  | mulComm (a b) : Step (.mul a b) (.mul b a)
  | mulAssoc (a b c) : Step (.mul (.mul a b) c) (.mul a (.mul b c))
  | negAdd (a b) : Step (.neg (.add a b)) (.add (.neg a) (.neg b))
  | negNeg (a) : Step (.neg (.neg a)) a
  | inNeg {a b} : Step a b → Step (.neg a) (.neg b)
  | addLeft {a b} (c) : Step a b → Step (.add a c) (.add b c)
  | addRight {a b} (c) : Step a b → Step (.add c a) (.add c b)
  | mulLeft {a b} (c) : Step a b → Step (.mul a c) (.mul b c)
  | mulRight {a b} (c) : Step a b → Step (.mul c a) (.mul c b)

/-- A finite sequence of steps in the two directions. -/
inductive Steps : Term → Term → Prop
  | refl (a) : Steps a a
  | step {a b c} : Step a b → Steps b c → Steps a c
  | back {a b c} : Step b a → Steps b c → Steps a c

/-- The exact value over the rational numbers. -/
def Term.value (v : Nat → Rat) : Term → Rat
  | .leaf r => v r
  | .neg a => -a.value v
  | .add a b => a.value v + b.value v
  | .mul a b => a.value v * b.value v

theorem Step.value {a b : Term} (h : Step a b) (v : Nat → Rat) : a.value v = b.value v := by
  induction h with
  | addComm => exact Rat.add_comm _ _
  | addAssoc => exact Rat.add_assoc _ _ _
  | mulComm => exact Rat.mul_comm _ _
  | mulAssoc => exact Rat.mul_assoc _ _ _
  | negAdd => exact Rat.neg_add
  | negNeg => exact Rat.neg_neg _
  | inNeg _ ih | addLeft _ _ ih | addRight _ _ ih | mulLeft _ _ ih | mulRight _ _ ih => simp only [Term.value, ih]

/-- **Each permitted rewrite is algebraically equivalent.** -/
theorem Steps.value {a b : Term} (h : Steps a b) (v : Nat → Rat) : a.value v = b.value v := by
  induction h with
  | refl => rfl
  | step h _ ih => exact (h.value v).trans ih
  | back h _ ih => exact (h.value v).symm.trans ih

namespace Steps

theorem trans {a b c : Term} (h : Steps a b) (g : Steps b c) : Steps a c := by
  induction h with
  | refl => exact g
  | step s _ ih => exact .step s (ih g)
  | back s _ ih => exact .back s (ih g)

theorem one {a b : Term} (h : Step a b) : Steps a b := .step h (.refl _)

theorem symm {a b : Term} (h : Steps a b) : Steps b a := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact ih.trans (.back s (.refl _))
  | back s _ ih => exact ih.trans (.step s (.refl _))

theorem map {f : Term → Term} (hf : ∀ {a b}, Step a b → Step (f a) (f b)) {a b : Term} (h : Steps a b) :
    Steps (f a) (f b) := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact .step (hf s) ih
  | back s _ ih => exact .back (hf s) ih

theorem add {a b c d : Term} (h : Steps a b) (g : Steps c d) : Steps (.add a c) (.add b d) :=
  (h.map (f := (.add · c)) (.addLeft c)).trans (g.map (f := .add b) (.addRight b))

theorem mul {a b c d : Term} (h : Steps a b) (g : Steps c d) : Steps (.mul a c) (.mul b d) :=
  (h.map (f := (.mul · c)) (.mulLeft c)).trans (g.map (f := .mul b) (.mulRight b))

theorem neg {a b : Term} (h : Steps a b) : Steps (.neg a) (.neg b) := h.map .inNeg

end Steps

/-! ## A list of leaves for a sum or a product -/

/-- The operation of a chain. `true` is a sum. -/
def join (sum : Bool) (a b : Term) : Term := if sum then .add a b else .mul a b

theorem join_steps {s : Bool} {a b c d : Term} (h : Steps a b) (g : Steps c d) : Steps (join s a c) (join s b d) := by
  cases s
  · exact h.mul g
  · exact h.add g

theorem join_comm (s : Bool) (a b : Term) : Steps (join s a b) (join s b a) := by
  cases s
  · exact .one (.mulComm _ _)
  · exact .one (.addComm _ _)

theorem join_assoc (s : Bool) (a b c : Term) : Steps (join s (join s a b) c) (join s a (join s b c)) := by
  cases s
  · exact .one (.mulAssoc _ _ _)
  · exact .one (.addAssoc _ _ _)

/-- A leaf and its sign. `true` is negative. -/
def atom : Bool × Nat → Term
  | (false, r) => .leaf r
  | (true, r) => .neg (.leaf r)

def ofLeaves (s : Bool) : List (Bool × Nat) → Term
  | [] => .leaf 0
  | [x] => atom x
  | x :: xs => join s (atom x) (ofLeaves s xs)

theorem ofLeaves_cons (s : Bool) (x : Bool × Nat) {xs : List (Bool × Nat)} (h : xs ≠ []) :
    ofLeaves s (x :: xs) = join s (atom x) (ofLeaves s xs) := by
  cases xs with
  | nil => exact absurd rfl h
  | cons => rfl

theorem ofLeaves_append (s : Bool) : ∀ {xs ys : List (Bool × Nat)}, xs ≠ [] → ys ≠ [] →
    Steps (join s (ofLeaves s xs) (ofLeaves s ys)) (ofLeaves s (xs ++ ys))
  | [], _, h, _ => absurd rfl h
  | [x], ys, _, h => by rw [List.singleton_append, ofLeaves_cons s x h]; exact .refl _
  | x :: y :: xs, ys, _, h => by
    rw [ofLeaves_cons s x (by simp), List.cons_append, ofLeaves_cons s x (by simp)]
    exact (join_assoc ..).trans (join_steps (.refl _) (ofLeaves_append s (by simp) h))

theorem ofLeaves_perm (s : Bool) {xs ys : List (Bool × Nat)} (h : xs.Perm ys) :
    Steps (ofLeaves s xs) (ofLeaves s ys) := by
  induction h with
  | nil => exact .refl _
  | @cons x l₁ l₂ p ih =>
    by_cases e : l₁ = []
    · subst e; rw [List.nil_perm.1 p]; exact .refl _
    · have e' : l₂ ≠ [] := fun q => e (List.perm_nil.1 (q ▸ p))
      rw [ofLeaves_cons s x e, ofLeaves_cons s x e']
      exact join_steps (.refl _) ih
  | swap x y l =>
    by_cases e : l = []
    · subst e; exact join_comm ..
    · rw [ofLeaves_cons s y (by simp), ofLeaves_cons s x e, ofLeaves_cons s x (by simp), ofLeaves_cons s y e]
      exact (join_assoc ..).symm.trans ((join_steps (join_comm ..) (.refl _)).trans (join_assoc ..))
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The leaves of a chain. A term with a different operation has none. -/
def leaves (s : Bool) : Term → Option (List (Bool × Nat))
  | .leaf r => some [(false, r)]
  | .neg a => if s then (leaves s a).map (·.map fun x => (!x.1, x.2)) else none
  | .add a b => if s then do return (← leaves s a) ++ (← leaves s b) else none
  | .mul a b => if s then none else do return (← leaves s a) ++ (← leaves s b)

theorem neg_ofLeaves : ∀ {xs : List (Bool × Nat)}, xs ≠ [] →
    Steps (.neg (ofLeaves true xs)) (ofLeaves true (xs.map fun x => (!x.1, x.2)))
  | [], h => absurd rfl h
  | [(false, _)], _ => .refl _
  | [(true, _)], _ => .one (.negNeg _)
  | x :: y :: xs, _ => by
    have rest : Steps (.neg (ofLeaves true (y :: xs))) (ofLeaves true ((y :: xs).map fun x => (!x.1, x.2))) :=
      neg_ofLeaves (List.cons_ne_nil _ _)
    have first : Steps (.neg (atom x)) (atom (!x.1, x.2)) := by
      obtain ⟨_ | _, r⟩ := x
      · exact .refl _
      · exact .one (.negNeg _)
    rw [ofLeaves_cons true x (List.cons_ne_nil _ _), List.map_cons,
      ofLeaves_cons true (!x.1, x.2) (by simp only [List.map_cons]; exact List.cons_ne_nil _ _)]
    exact .step (.negAdd _ _) (first.add rest)

theorem leaves_steps (s : Bool) : ∀ {t : Term} {xs : List (Bool × Nat)}, leaves s t = some xs →
    xs ≠ [] ∧ Steps t (ofLeaves s xs)
  | .leaf r, xs, h => by cases h; exact ⟨by simp, .refl _⟩
  | .neg a, xs, h => by
    simp only [leaves] at h
    split at h
    · next e =>
      subst e
      obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨ne, st⟩ := leaves_steps true hy
      exact ⟨by simpa using ne, st.neg.trans (neg_ofLeaves ne)⟩
    · cases h
  | .add a b, xs, h => by
    simp only [leaves] at h
    split at h
    · next e =>
      subst e
      obtain ⟨ys, hy, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨zs, hz, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      obtain ⟨n₁, s₁⟩ := leaves_steps true hy
      obtain ⟨n₂, s₂⟩ := leaves_steps true hz
      exact ⟨by simp [n₁], (s₁.add s₂).trans (ofLeaves_append true n₁ n₂)⟩
    · cases h
  | .mul a b, xs, h => by
    simp only [leaves] at h
    split at h
    · cases h
    · next e =>
      have e : s = false := by simpa using e
      subst e
      obtain ⟨ys, hy, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨zs, hz, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      obtain ⟨n₁, s₁⟩ := leaves_steps false hy
      obtain ⟨n₂, s₂⟩ := leaves_steps false hz
      exact ⟨by simp [n₁], (s₁.mul s₂).trans (ofLeaves_append false n₁ n₂)⟩

/-- The two terms are chains of one operation with the same leaves. -/
def sameLeaves (s : Bool) (a b : Term) : Bool :=
  match leaves s a, leaves s b with
  | some xs, some ys => xs.isPerm ys
  | _, _ => false

theorem sameLeaves_steps {s : Bool} {a b : Term} (h : sameLeaves s a b = true) : Steps a b := by
  unfold sameLeaves at h
  split at h
  · next hx hy =>
    exact (leaves_steps s hx).2.trans ((ofLeaves_perm s (List.isPerm_iff.1 h)).trans (leaves_steps s hy).2.symm)
  · cases h

end GMIR.Reassoc
