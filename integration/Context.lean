import GMIR.Quote

namespace GMIR

variable {w : Nat} {s t : Env}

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

-- For unequal addresses a poison bound gives a defined false result.
-- Refining that bound can change the result to true.
example : within (.val 1 : Value 8) (.val 2) .poison (.val 3) = .val 0 ∧
          within (.val 1 : Value 8) (.val 2) (.val 1) (.val 3) = .val 1 := by decide

mutual
def Expr.noWithin : {w : Nat} → Expr w → Bool
  | _, .input _ => true
  | _, .lit _ => true
  | _, .requireBit a b => Expr.noWithin a && Expr.noWithin b
  | _, .within .. => false
  | _, .mulLow _ _ _ a b | _, .classMask _ a b => Expr.noWithin a && Expr.noWithin b
  | _, .maskedField _ _ a b c => Expr.noWithin a && Expr.noWithin b && Expr.noWithin c
  | _, .frexpMant _ a | _, .frexpExp a
  | _, .orc a | _, .fraction _ a | _, .exponent _ a | _, .scaledNibble _ a
  | _, .fpSign _ a | _, .fpClass _ a | _, .truth a | _, .fpResize a
  | _, .fromFPSat _ a | _, .fromFP _ a | _, .toFP _ a | _, .sextInReg _ a
  | _, .resize _ a | _, .abs a | _, .truncSat _ a | _, .extract _ a
  | _, .bfx _ a _ _ | _, .part a _ | _, .count _ a | _, .reverse _ a => Expr.noWithin a
  | _, .ldexp a b
  | _, .division _ _ _ a b | _, .bin _ a b | _, .rotateBy _ a b | _, .shlSat _ a b | _, .cmp3 _ a b
  | _, .shl a b | _, .lshr a b | _, .ashr a b | _, .copySign a b
  | _, .fcmp _ a b | _, .cmp _ a b | _, .insert _ a b | _, .wrapped _ a b
  | _, .overflow _ a b => Expr.noWithin a && Expr.noWithin b
  | _, .select a b c | _, .funnelShift _ a b c | _, .field _ _ a b c | _, .fix _ _ _ _ a b c | _, .fixRuns _ _ _ a b c | _, .carryLow _ a b c
  | _, .carryOut _ a b c => Expr.noWithin a && Expr.noWithin b && Expr.noWithin c
  | _, .merge xs => Pieces.noWithin xs

def Pieces.noWithin : {w : Nat} → Pieces w → Bool
  | _, .last a => Expr.noWithin a
  | _, .more a rest => Expr.noWithin a && Pieces.noWithin rest
end

/-- Substituting refined bindings preserves scalar observations without within.
    The unselected arm of SELECT need not be defined. -/
theorem Expr.evalRefines (h : s.Refines t) (x : Expr w) (hx : x.noWithin) :
    Refines (x.eval s) (x.eval t) := by
  induction x using Expr.rec (motive_2 := fun _ xs => xs.noWithin → ∀ v,
      Refines (xs.eval (w := v) s) (xs.eval t)) <;>
    simp only [noWithin, Pieces.noWithin, Bool.and_eq_true] at *
  all_goals
    try first | obtain ⟨⟨h1,h2⟩,h3⟩ := hx | obtain ⟨h1,h2⟩ := hx
  all_goals
    try simp_all only [forall_const]
  case input => exact h _ _
  case lit => exact sameValue _
  case' mulLow _ _ high _ _ _ _ => cases high
  case' maskedField _ _ _ _ _ ha _ _ =>
    rcases splitValue ha with hp | ⟨x, hs, ht⟩ <;> simp only [Expr.eval, *]
  case requireBit c a hc ha =>
    simp only [Expr.eval, GMIR.requireBit]
    rcases splitValue hc with hp | ⟨v, hs, ht⟩
    · rw [hp]
      trivial
    · rw [hs, ht]
      simp only [choose]
      split
      · exact ha
      · exact sameValue _
  case select c a b hc ha hb =>
    simp only [Expr.eval]
    rcases splitValue hc with hp | ⟨v, hs, ht⟩
    · rw [hp]
      trivial
    · rw [hs, ht]
      simp only [choose]
      split <;> assumption
  case merge xs ih => exact ih _
  -- An operand outside the range gives poison. So these cases use the monotonicity lemmas of the operations.
  case field _ _ _ _ _ ha ho hk =>
    simp only [Expr.eval]
    exact mono3 (dynamicField_source _) (fun u v => dynamicField_offset _ u v) (fun u v => dynamicField_size _ u v) ha ho hk
  case fix op n g _ _ _ _ ha hb hu =>
    simp only [Expr.eval]
    exact mono3 (op.value_left n g) (op.value_right n g) (op.value_choice n g) ha hb hu
  case fixRuns op n g _ _ _ ha hb hu =>
    simp only [Expr.eval]
    exact op.runs_mono n g ha hb hu
  case' more v _ ih hx => clear hx; specialize ih v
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
  safe : rhs.noWithin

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
      · exact d.rhs.evalRefines h d.safe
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
    (ctx : Expr w) (safe : ctx.noWithin) (p : Refines (ctx.eval (runDefs ds false e)) target) :
    Refines (ctx.eval (runDefs ds true e)) target :=
  (ctx.evalRefines (dropSourceFlags ds e) safe).trans p

/-- Adding the flag to the target can turn a defined result into poison. -/
example (e : Env) :
    let d : Definition := ⟨8, 0, .lit 0, fun _ => true, rfl⟩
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
    (sound : e.Sound) (guard : r.guard.holds e) (frame : Env) (ctx : Expr w) (safe : ctx.noWithin) :
    Refines (ctx.eval (r.bindOutputs e frame false))
            (ctx.eval (r.bindOutputs e frame true)) :=
  ctx.evalRefines (p.bindRefines sound guard frame) safe

#print axioms flaggedSource
#print axioms Env.Refines.refl
#print axioms Env.Refines.trans
#print axioms Rule.bindOutputs_sound
#print axioms Rule.Valid.substitute

end GMIR
