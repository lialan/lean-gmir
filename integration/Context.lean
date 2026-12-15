import GMIR.Quote

namespace GMIR

variable {w : Nat} {s t : Env}

theorem Refines.trans {a b c : Value w} (ab : Refines a b) (bc : Refines b c) :
    Refines a c := by
  cases a <;> cases b <;> cases c <;> simp_all [Refines]

/-- Each live-in has a single binding shared by every read in the context. -/
def Env.Refines (s t : Env) := ∀ w i, GMIR.Refines (s.read w i) (t.read w i)

theorem Env.Refines.refl (e : Env) : e.Refines e := fun _ _ => sameValue _

theorem Env.Refines.trans {u : Env} (st : s.Refines t) (tu : t.Refines u) :
    s.Refines u := fun w i => (st w i).trans (tu w i)

private theorem splitValue {x y : Value w} (h : Refines x y) :
    x = .poison ∨ ∃ b, x = .val b ∧ y = .val b := by
  cases x <;> cases y <;> simp_all [Refines]

private theorem truncatePoison {v : Nat} (signed : Bool) :
    truncateFP signed (.poison : Value v) = (.poison : Value w) := by
  unfold truncateFP
  split
  · subst v
    split
    · subst w
      rfl
    · rfl
  · rfl

/-- Substituting refined bindings preserves every pure scalar observation.
    The unselected arm of SELECT need not be defined. -/
theorem Expr.evalRefines (h : s.Refines t) (x : Expr w) :
    Refines (x.eval s) (x.eval t) := by
  induction x using Expr.rec (motive_2 := fun _ xs => ∀ v,
      Refines (xs.eval (w := v) s) (xs.eval t))
  case input => exact h _ _
  case lit => exact sameValue _
  case select c a b hc ha hb =>
    simp only [Expr.eval]
    rcases splitValue hc with hp | ⟨v, hs, ht⟩
    · rw [hp]
      trivial
    · rw [hs, ht]
      simp only [choose]
      split <;> assumption
  case merge xs ih => exact ih _
  case' more ih v => specialize ih v
  case' last v => skip
  case' bin op _ _ _ _ => cases op
  case' funnelShift _ _ _ _ ha _ _ | carryLow _ _ _ _ ha _ _ | carryOut _ _ _ _ ha _ _ =>
    rcases splitValue ha with hp | ⟨x, hs, ht⟩ <;> simp only [Expr.eval, *]
  all_goals
    try simp only [Expr.eval, Pieces.eval]
    repeat' (rename_i ih; have hsplit := splitValue ih; clear ih
             rcases hsplit with hp | ⟨b, hs, ht⟩ <;>
               first | (rw [hp]; clear hp) | (rw [hs, ht]; clear hs ht))
  all_goals
    try simp only [truncatePoison, Overflow.poison]
    first | exact sameValue _ | trivial

/-- A flag violation can only make the result poison. Its test can depend on
    any operand. This model excludes immediate UB and changes to defined bits. -/
structure Definition where
  width : Nat
  id : Nat
  rhs : Expr width
  violation : Env → Bool

def Definition.bind (d : Definition) (flags : Bool) (e : Env) : Env where
  read v i :=
    if i = d.id then
      if hw : d.width = v then
        if flags && d.violation e then .poison else hw ▸ d.rhs.eval e
      else e.read v i
    else e.read v i
  facts _ _ := ⟨0, 0⟩

theorem Definition.dropFlags (d : Definition) (h : s.Refines t) :
    (d.bind true s).Refines (d.bind false t) := by
  intro v i
  simp only [bind, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false]
  split
  · split
    · subst v
      split
      · trivial
      · exact d.rhs.evalRefines h
    · exact h _ _
  · exact h _ _

def runDefs (ds : List Definition) (flags : Bool) (e : Env) :=
  ds.foldl (fun env d => d.bind flags env) e

/-- Drop poison flags on the source side only. All observations share the
    same sequence of bindings, including when one flagged node uses another. -/
theorem dropSourceFlags (ds : List Definition) (e : Env) :
    (runDefs ds true e).Refines (runDefs ds false e) := by
  suffices ∀ s t : Env, s.Refines t → (runDefs ds true s).Refines (runDefs ds false t)
    from this e e (.refl e)
  induction ds with
  | nil => exact fun _ _ h => h
  | cons d ds ih => exact fun _ _ h => ih _ _ (d.dropFlags h)

theorem flaggedSource {ds : List Definition} {e : Env} {target : Value w}
    (ctx : Expr w) (p : Refines (ctx.eval (runDefs ds false e)) target) :
    Refines (ctx.eval (runDefs ds true e)) target :=
  (ctx.evalRefines (dropSourceFlags ds e)).trans p

/-- Adding the flag to the target can turn a defined result into poison. -/
example (e : Env) :
    let d : Definition := ⟨8, 0, .lit 0, fun _ => true⟩
    ¬ (d.bind false e).Refines (d.bind true e) := by
  intro d h
  exact h 8 0

/-- Bind live-outs by position. All other reads come from the same frame.
    Value substitution carries no analysis facts to the new bindings. -/
def Rule.bindOutputs (r : Rule) (e frame : Env) (target : Bool) : Env where
  read w i := match r.outputs[i]? with
    | none => frame.read w i
    | some o =>
      if hw : o.width = w then
        hw ▸ (if target then o.dst else o.src).eval e
      else frame.read w i
  facts _ _ := ⟨0, 0⟩

theorem Rule.bindOutputs_sound (r : Rule) (e frame : Env) (target : Bool) :
    (r.bindOutputs e frame target).Sound := by
  intro v i
  change Facts.Contains ⟨0, 0⟩ ((r.bindOutputs e frame target).read v i)
  cases (r.bindOutputs e frame target).read v i <;> simp [Facts.Contains]

theorem Rule.Valid.bindRefines {r : Rule} (p : r.Valid) {e : Env}
    (sound : e.Sound) (guard : r.guard.holds e) (frame : Env) :
    (r.bindOutputs e frame false).Refines (r.bindOutputs e frame true) := by
  intro v i
  simp only [Rule.bindOutputs]
  cases h : r.outputs[i]? with
  | none => exact sameValue _
  | some o =>
    by_cases hw : o.width = v
    · subst v
      simpa using p e sound guard o (List.mem_of_getElem? h)
    · simp only [dite_eq_right hw]
      exact sameValue _

theorem Rule.Valid.substitute {r : Rule} (p : r.Valid) {e : Env}
    (sound : e.Sound) (guard : r.guard.holds e) (frame : Env) (ctx : Expr w) :
    Refines (ctx.eval (r.bindOutputs e frame false))
            (ctx.eval (r.bindOutputs e frame true)) :=
  ctx.evalRefines (p.bindRefines sound guard frame)

#print axioms flaggedSource
#print axioms Env.Refines.refl
#print axioms Env.Refines.trans
#print axioms Rule.bindOutputs_sound
#print axioms Rule.Valid.substitute

end GMIR
