import GMIR.Facts

/-!
Facts about the PHIs of an edge (27A11 and 27A12).

A PHI ends each fact about its old value. A new fact about its result needs a reason on each edge into the
block. `FactFlow.deduce` gives this reason from a local statement: under the facts before the edge and the
condition of the edge, the fact holds for the values that the edge assigns.

* At a join, each predecessor has its own statement about its own incoming value.
* At a loop header, the edge from outside is the entry case. The backedge is the induction step. Its statement
  can use the fact itself, because the fact holds at the start of the iteration (`Jump.Carries`).

A fact of this file is an ordinary fact (`Inst.On`), for example `y = y &&& 15`. It holds also for poison, so it
does not say that `y` is defined.
-/

namespace GMIR
open RegionCore

theorem FactFlow.append {fs A : List Inst} {x : Option Inst} {phis gs hs : List Inst}
    (h : FactFlow fs A x phis gs) (k : FactFlow fs A x phis hs) : FactFlow fs A x phis (gs ++ hs) :=
  fun s m hf run hx => (h s m hf run hx).append (k s m hf run hx)

/-- The symbolic registers after the parallel assignment of an edge (`transfer`). -/
def symTransfer (xs : List Inst) (σ : Sym) : Sym :=
  xs.foldl (fun τ i => τ.set i.w i.dst (i.e.subst σ)) σ

theorem Sym.Describes.put {σ τ : Sym} {read : (w i : Nat) → Value w} {s t : Regs} (h : σ.Describes read s)
    (k : τ.Describes read t) (x : Inst) :
    (τ.set x.w x.dst (x.e.subst σ)).Describes read (t.set x.w x.dst (x.e.eval s.env)) := by
  intro w i
  unfold Sym.set Regs.set
  by_cases hw : w = x.w
  · subst hw
    by_cases hi : i = x.dst
    · simp only [hi, dite_true, ite_true]
      rw [Expr.eval_subst, h.env]
    · simp only [hi, dite_true, ite_false]
      exact k _ i
  · simp only [hw, dite_false]
    exact k w i

theorem Sym.Describes.transfer {σ : Sym} {read : (w i : Nat) → Value w} {s : Regs} (h : σ.Describes read s)
    (xs : List Inst) : (symTransfer xs σ).Describes read (GMIR.transfer xs s) := by
  have go : ∀ (ys : List Inst) (τ : Sym) (t : Regs), τ.Describes read t →
      (ys.foldl (fun τ i => τ.set i.w i.dst (i.e.subst σ)) τ).Describes read
        (ys.foldl (fun t i => t.set i.w i.dst (i.e.eval s.env)) t) := by
    intro ys
    induction ys with
    | nil => intro τ t k; exact k
    | cons y ys ih => intro τ t k; exact ih _ _ (h.put k y)
  exact go xs σ s h

/-- The value of a register and the value of its fact after the PHIs, over the inputs of the context. -/
def Context.after (C : Context) (phis : List Inst) : Sym := symTransfer phis (C.sym [])

/-- The local statement of a fact on an edge: the two sides of its equation refine each other. -/
def Context.factRule (C : Context) (phis : List Inst) (g : Inst) : Rule where
  inputs := C.base.map (·.1)
  guard := .always
  outputs := [⟨g.w, g.e.subst (C.after phis), C.after phis g.w g.dst⟩,
              ⟨g.w, C.after phis g.w g.dst, g.e.subst (C.after phis)⟩]

/-- The equation of the fact holds after the edge, where the conditions of the context hold. -/
def Context.Gives (C : Context) (phis : List Inst) (g : Inst) : Prop :=
  ∀ e : Env, e.Sound → Holds e (C.given []) →
    (C.after phis g.w g.dst).eval e = (g.e.subst (C.after phis)).eval e

theorem Context.Gives.of_rule {C : Context} {phis : List Inst} {g : Inst}
    (v : TrapValid (C.given []) [] (C.factRule phis g)) : C.Gives phis g := by
  intro e sound given
  obtain ⟨_, vals⟩ := v e sound rfl given
  exact Refines.antisymm (vals _ (.tail _ (.head _))) (vals _ (.head _))

/-- A fact about the result of a PHI, on one edge. `qs` names the facts of the context: facts before the jump, and
    then the condition of the edge. -/
theorem FactFlow.deduce {fs phis : List Inst} {x : Option Inst} {C : Context} {g : Inst} (qs : List Nat)
    (facts : pickFacts (fs ++ x.toList) qs = C.facts) (gives : C.Gives phis g) : FactFlow fs [] x phis [g] := by
  intro s m hf run hx f mf
  cases run
  have mf : f = g := List.mem_singleton.1 mf
  subst mf
  have all : FactsOn s (fs ++ x.toList) := hf.append fun k mk => hx k (Option.mem_toList.1 mk)
  have here : FactsOn s C.facts := facts ▸ all.pick qs
  have none : ∀ w i n, (w, i, n) ∈ ([] : List (Nat × Nat × Nat)) → s w i = constVal w n := fun _ _ _ c => by cases c
  have after := (C.sym_describes here none).transfer phis
  have eq := gives (C.env s) (plainEnv_sound _) (C.given_holds here none)
  rw [Expr.eval_subst] at eq
  show GMIR.transfer phis s f.w f.dst = f.e.eval (GMIR.transfer phis s).env
  rw [← after.env]
  exact (after f.w f.dst).symm.trans eq

end GMIR
