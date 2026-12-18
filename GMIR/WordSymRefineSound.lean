import GMIR.WordSymRefine

namespace GMIR.WordSym

variable {w : Nat}

theorem reduceBin_sound (op : Op) (a b : NF w) (e : Env) :
    Refines (op.eval (a.eval e) (b.eval e)) ((reduceBin op a b).eval e) := by
  unfold reduceBin
  split
  next h =>
    obtain ⟨rfl, rfl⟩ := h
    cases a.eval e <;> simp [NF.eval, Op.eval, bxor, strict, Refines]
  split
  next h =>
    rcases h with ⟨rfl | rfl, rfl | rfl⟩ <;>
      simp only [NF.eval, Op.eval, band] <;>
      first | cases a.eval e <;> simp [strict, Refines]
            | cases b.eval e <;> simp [strict, Refines]
  rw [mkBin_sound]
  exact sameValue _

theorem reduceSrc_sound (s : NF w) (e : Env) :
    Refines (s.eval e) ((reduceSrc s).eval e) := by
  induction s with
  | bin op a b ha hb =>
    exact (refineBin op ha hb).trans (reduceBin_sound op _ _ e)
  | _ => exact sameValue _

theorem refinesOutput_sound (o : Output) (e : Env) :
    refinesOutput o = true → Refines (o.src.eval e) (o.dst.eval e) := by
  unfold refinesOutput
  split
  next a b ha hb =>
    rw [norm_sound _ _ e ha, norm_sound _ _ e hb]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rintro (rfl | rfl)
    · exact sameValue _
    · exact reduceSrc_sound a e
  · simp

theorem checkRefine_sound (r : Rule) (h : checkRefine r = true) : r.Valid := by
  intro e _ _ o ho
  exact refinesOutput_sound o e (List.all_eq_true.mp h o ho)

end GMIR.WordSym
