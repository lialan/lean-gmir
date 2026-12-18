import GMIR.WordSymGuard

namespace GMIR.WordSym

variable {w : Nat} {e : Env} {g : Guard}

theorem findFact_sound {f : Guard → Option α} {x : α} (hg : g.holds e)
    (h : findFact? f g = some x) : ∃ a, a.holds e ∧ f a = some x := by
  induction g using findFact?.induct with
  | case1 a b ha hb =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp hg
    rw [findFact?] at h
    cases hl : findFact? f a with
    | none => exact hb r (by simpa [hl] using h)
    | some y =>
      rw [hl] at h
      exact ha l (hl.trans h)
  | case2 a hne => exact ⟨a, hg, by simpa [findFact?, hne] using h⟩

private theorem defined_sound {i : Nat} (hg : g.holds e)
    (h : findFact? (definedAt w i) g = some ()) : e.read w i ≠ .poison := by
  obtain ⟨a, ha, h⟩ := findFact_sound hg h
  unfold definedAt at h
  split at h
  next v j =>
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    simpa [Guard.holds] using ha
  · contradiction

private theorem add_sound {i j : Nat} (he : e.Sound) (hg : g.holds e)
    (h : findFact? (disjointAt w i j) g = some ()) :
    add (e.read w i) (e.read w j) = bor (e.read w i) (e.read w j) := by
  obtain ⟨a, ha, h⟩ := findFact_sound hg h
  unfold disjointAt at h
  split at h
  next v k l =>
    simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hi := he w i
    have hj := he w j
    cases hx : e.read w i with
    | poison => rfl
    | val x =>
      cases hy : e.read w j with
      | poison => rfl
      | val y =>
        rw [hx] at hi
        rw [hy] at hj
        exact congrArg Value.val (BitVec.add_eq_or_of_and_eq_zero x y
          (disjoint hi hj (eq_of_beq ha)))
  · contradiction

private theorem masked_sound {i : Nat} {m c : BitVec w} (he : e.Sound) (hg : g.holds e)
    (hd : findFact? (definedAt w i) g = some ())
    (h : findFact? (maskedAt i m) g = some c) :
    band (e.read w i) (.val m) = .val c := by
  have hn := defined_sound hg hd
  obtain ⟨a, ha, h⟩ := findFact_sound hg h
  unfold maskedAt at h
  split at h
  next v j z o =>
    split at h
    next hv =>
      subst v
      split at h
      next hc =>
        obtain ⟨rfl, hm⟩ := hc
        have hr := knownAnd e w i z o m c (he w i) ha hm (Option.some.inj h)
        cases hx : e.read w i with
        | poison => contradiction
        | val x =>
          rw [hx] at hr
          exact congrArg Value.val hr
      · contradiction
    · contradiction
  · contradiction

theorem guardedBin_sound (he : e.Sound) (hg : g.holds e) (op : Op)
    (a b : Expr w) (x y : NF w) (hx : a.eval e = x.eval e) (hy : b.eval e = y.eval e) :
    op.eval (a.eval e) (b.eval e) = (guardedBin g op a b x y).eval e := by
  unfold guardedBin
  dsimp only
  split
  all_goals try split
  all_goals try split
  all_goals try rw [mkBin_sound, ← hx, ← hy]
  · exact add_sound he hg (by assumption)
  · rename_i i j h
    obtain ⟨rfl, hd⟩ := h
    have hn := defined_sound hg hd
    cases hv : e.read w i with
    | poison => contradiction
    | val _ => simp [Op.eval, Expr.eval, NF.eval, bxor, strict, hv]
  · rename_i hm hd
    exact masked_sound he hg hd hm
  · rename_i m i _ c hm hd
    have h := masked_sound he hg hd hm
    simp only [Op.eval, Expr.eval, NF.eval, band] at h ⊢
    rw [← h]
    cases e.read w i <;> simp [strict, BitVec.and_comm]

theorem guardNorm_sound (he : e.Sound) (hg : g.holds e) (a : Expr w) (n : NF w) :
    guardNorm? g a = some n → a.eval e = n.eval e := by
  induction a using guardNorm?.induct <;> intro h
  case case1 | case2 => simp [guardNorm?] at h; subst n; rfl
  case case3 op a b ha hb =>
    simp [guardNorm?, Option.bind_eq_some_iff] at h
    obtain ⟨_, x, hx, y, hy, rfl⟩ := h
    exact guardedBin_sound he hg op a b x y (ha x hx) (hb y hy)
  all_goals simp [guardNorm?] at h

theorem guardOutput_sound (he : e.Sound) (hg : g.holds e) (o : Output) :
    guardOutput g o = true → o.src.eval e = o.dst.eval e := by
  unfold guardOutput
  split
  next a b ha hb =>
    intro h
    have hab := of_decide_eq_true h
    subst b
    exact (guardNorm_sound he hg _ _ ha).trans (guardNorm_sound he hg _ _ hb).symm
  · simp

theorem checkGuard_sound (r : Rule) (h : checkGuard r = true) : r.Valid := by
  intro e he hg o ho
  exact refineEq (guardOutput_sound he hg o (List.all_eq_true.mp h o ho))

end GMIR.WordSym
