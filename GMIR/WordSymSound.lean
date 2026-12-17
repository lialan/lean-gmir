import GMIR.WordSym

namespace GMIR.WordSym

variable {w : Nat}

private theorem antisymm {x y : Value w} (h : Refines x y) (k : Refines y x) : x = y := by
  cases x <;> cases y <;> simp_all [Refines]

private theorem mask_sound (x : NF w) (m : BitVec w) (e : Env) :
    (mask x m).eval e = Op.and.eval (x.eval e) (.val m) := by
  unfold mask
  split
  next h => exact antisymm (introduceNeutralRight _ _ _ h) (neutralRight _ _ _ h)
  · rfl

theorem mkBin_sound (op : Op) (a b : NF w) (e : Env) :
    (mkBin op a b).eval e = op.eval (a.eval e) (b.eval e) := by
  unfold mkBin
  split
  · simp only [NF.eval]
    split <;> simp_all [NF.eval]
  · rw [mask_sound]
    simp only [NF.eval, Op.eval, band]
    cases ‹NF w›.eval e <;> simp [strict, BitVec.and_assoc]
  · split
    next h => exact antisymm (introduceNeutralRight _ _ _ h) (neutralRight _ _ _ h)
    · rfl
  · split
    next h => exact antisymm (introduceNeutralLeft _ _ _ h) (neutralLeft _ _ _ h)
    · rfl
  · rfl

theorem norm_sound (x : Expr w) (n : NF w) (e : Env) :
    norm? x = some n → x.eval e = n.eval e := by
  induction x using norm?.induct <;> intro h
  case case1 | case2 => simp [norm?] at h; subst n; rfl
  case case3 op a b ha hb =>
    simp [norm?, Option.bind_eq_some_iff] at h
    obtain ⟨_, x, hx, y, hy, rfl⟩ := h
    rw [Expr.eval, ha x hx, hb y hy, mkBin_sound]
  all_goals simp [norm?] at h

theorem same_sound (o : Output) (e : Env) :
    same o = true → Refines (o.src.eval e) (o.dst.eval e) := by
  unfold same
  split
  next a b ha hb =>
    intro h
    have hab := of_decide_eq_true h
    subst b
    exact refineEq ((norm_sound _ _ e ha).trans (norm_sound _ _ e hb).symm)
  · simp

theorem check_sound (r : Rule) (h : check r = true) : r.Valid := by
  intro e _ _ o ho
  exact same_sound o e (List.all_eq_true.mp h o ho)

end GMIR.WordSym
