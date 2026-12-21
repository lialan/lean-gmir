import GMIR.Traps

/-!
Contextual facts for the composition of regions (A01).

A fact is an equation about the old program at one program point: register `dst` holds the value of
the expression `e`. The type is `Inst`, and `Expr.eval` is the only owner of the meaning. The equation
includes poison. Thus `y = y &&& 255` says nothing about definedness, and `c = 1` says that `c` is a
defined 1.

* A definition gives the equation of its instruction, while no instruction writes one of the registers.
* A conditional branch gives `c = 1` on the first edge and `c = 0` on the second edge, because a branch
  on poison is undefined behavior.

The parts of this file:

* `FactsOn.append`, `FactsOn.subset`, `Implies`  combination, weakening and derivation
* `Inst.clear`, `FactFlow`  the scope: which facts hold after instructions, on an edge and after its PHIs.
  `Origin` names the reason for each fact, and `FactFlow.mk` checks the reasons.
* `Context`, `InstsSimUnder.context`  a changed region with facts as premises of its local statement
* `Program.refines_of_factBlocks`  the function result

The facts are about the old side, and `FactFlow` does not mention the new program. So a transformation
cannot justify itself. An old poison value lets the new value be anything, so an old fact says nothing
about the new register. The local statement is used at the old values:
`src(old) ⊑ dst(old) ⊑ dst(new)`. The first step is the local statement with its premises. The second
step is monotonicity of the new region.
-/

namespace GMIR
open RegionCore

/-! ## Facts -/

/-- The register of `f` holds the value of its expression. Both can be poison. -/
def Inst.On (s : Regs) (f : Inst) : Prop := s f.w f.dst = f.e.eval s.env

/-- All facts of the list hold together. -/
def FactsOn (s : Regs) (fs : List Inst) : Prop := ∀ f ∈ fs, f.On s

theorem FactsOn.nil (s : Regs) : FactsOn s [] := fun _ m => by cases m

theorem FactsOn.append {s : Regs} {fs gs : List Inst} (h : FactsOn s fs) (g : FactsOn s gs) :
    FactsOn s (fs ++ gs) := fun f m => (List.mem_append.1 m).elim (h f) (g f)

theorem FactsOn.subset {s : Regs} {fs gs : List Inst} (h : FactsOn s fs) (sub : ∀ g ∈ gs, g ∈ fs) :
    FactsOn s gs := fun g m => h g (sub g m)

/-- `g` follows from `fs` in each register file. -/
def Implies (fs : List Inst) (g : Inst) : Prop := ∀ s : Regs, FactsOn s fs → g.On s

theorem FactsOn.derive {s : Regs} {fs gs : List Inst} (h : FactsOn s fs) (imp : ∀ g ∈ gs, Implies fs g) :
    FactsOn s gs := fun g m => imp g m s h

/-- The condition register of an edge holds a defined bit. -/
def Inst.edge (c : Nat) (taken : Bool) : Inst := ⟨1, c, .lit (BitVec.ofBool taken)⟩

theorem Inst.edge_on {s : Regs} {c : Nat} {b : Bool} : (Inst.edge c b).On s ↔ s 1 c = .val (BitVec.ofBool b) :=
  Iff.rfl

/-! ## Scope -/

/-- An expression has one value in two register files that agree on the registers that it can read. -/
theorem Expr.eval_agree {ok : Nat → Nat → Bool} {s t : Regs} (h : ∀ w i, ok w i = true → s w i = t w i)
    {w : Nat} (x : Expr w) (m : x.monoOn ok = true) : x.eval s.env = x.eval t.env :=
  Refines.antisymm
    (Expr.eval_mono (e := s.env) (e' := t.env) (fun w i o => by show Refines (s w i) (t w i); rw [h w i o]; exact .refl _) x m)
    (Expr.eval_mono (e := t.env) (e' := s.env) (fun w i o => by show Refines (t w i) (s w i); rw [h w i o]; exact .refl _) x m)

/-- The expression reads none of the registers. -/
def Expr.avoids {w : Nat} (x : Expr w) (ds : List (Nat × Nat)) : Bool := x.monoOn fun w i => !decide ((w, i) ∈ ds)

/-- The fact mentions none of the registers. -/
def Inst.clear (f : Inst) (ds : List (Nat × Nat)) : Bool := !decide (f.def ∈ ds) && f.e.avoids ds

theorem Expr.avoids_eval {w : Nat} {x : Expr w} {ds : List (Nat × Nat)} (h : x.avoids ds = true) {s t : Regs}
    (same : ∀ w i, (w, i) ∉ ds → t w i = s w i) : x.eval t.env = x.eval s.env :=
  Expr.eval_agree (fun w i o => same w i (by simpa using o)) x h

theorem Inst.On.keep {f : Inst} {s t : Regs} {ds : List (Nat × Nat)} (h : f.On s) (c : f.clear ds = true)
    (same : ∀ w i, (w, i) ∉ ds → t w i = s w i) : f.On t := by
  simp only [Inst.clear, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at c
  show t f.w f.dst = f.e.eval t.env
  rw [same f.w f.dst c.1, Expr.avoids_eval c.2 same]
  exact h

/-- After an instruction its equation holds, if it does not read its own result. -/
theorem Inst.on_set (i : Inst) (s : Regs) (own : i.e.avoids [i.def] = true) :
    i.On (s.set i.w i.dst (i.e.eval s.env)) := by
  show s.set i.w i.dst (i.e.eval s.env) i.w i.dst = _
  rw [Regs.set_same]
  exact (Expr.avoids_eval own fun w r h => Inst.keep i s _ w r h).symm

theorem made_on {A : List Inst} {k : Nat} {i : Inst} {s m : Regs} (at_ : A[k]? = some i)
    (run : execInsts A s = some m) (own : i.e.avoids [i.def] = true)
    (rest : i.clear ((A.drop (k+1)).map Inst.def) = true) : i.On m := by
  induction A generalizing k s with
  | nil => simp at at_
  | cons a A ih =>
    simp only [execInsts, Inst.exec] at run
    by_cases t : a.e.traps s.env = true
    · simp [t] at run
    · simp only [t] at run
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at at_
        subst at_
        have run := execInsts_pure run
        subst run
        exact (a.on_set s own).keep (by simpa using rest) (pureExec_keep A _)
      | succ k => exact ih (by simpa using at_) run (by simpa using rest)

/-- The reason for a fact after some instructions, an edge and its PHIs: it holds before them, one of
    them defines it, or the edge gives it. -/
inductive Origin where
  | before (k : Nat)
  | made (k : Nat)
  | edge

/-- The fact that a reason names. -/
def Origin.fact (fs A : List Inst) (x : Option Inst) : Origin → Option Inst
  | .before k => fs[k]?
  | .made k => A[k]?
  | .edge => x

/-- No instruction or PHI after the reason writes a register that the fact mentions. -/
def Origin.ok (fs A : List Inst) (x : Option Inst) (phis : List Inst) : Origin → Bool
  | .before k => fs[k]?.all fun f => f.clear (A.map Inst.def) && f.clear (phis.map Inst.def)
  | .made k => A[k]?.all fun f =>
      f.e.avoids [f.def] && f.clear ((A.drop (k+1)).map Inst.def) && f.clear (phis.map Inst.def)
  | .edge => x.all fun f => f.clear (phis.map Inst.def)

/-- The facts `fs` before the instructions `A` of the old side give the facts `gs` after them and after
    the PHIs of an edge. `x` is the fact of the edge. -/
def FactFlow (fs A : List Inst) (x : Option Inst) (phis gs : List Inst) : Prop :=
  ∀ s m, FactsOn s fs → execInsts A s = some m → (∀ f, x = some f → f.On m) → FactsOn (transfer phis m) gs

theorem FactFlow.mk {fs A : List Inst} {x : Option Inst} {phis gs : List Inst} (os : List Origin)
    (ok : os.all (Origin.ok fs A x phis) = true) (facts : os.filterMap (Origin.fact fs A x) = gs) :
    FactFlow fs A x phis gs := by
  subst facts
  intro s m hf run hx f mf
  obtain ⟨o, mo, at_⟩ := List.mem_filterMap.1 mf
  have good := List.all_eq_true.1 ok o mo
  have over : ∀ {g : Inst}, g.On m → g.clear (phis.map Inst.def) = true → g.On (transfer phis m) :=
    fun h c => h.keep c (transfer_keep phis m)
  cases o with
  | before k =>
    simp only [Origin.fact] at at_
    simp only [Origin.ok, at_, Option.all_some, Bool.and_eq_true] at good
    have p := execInsts_pure run
    subst p
    exact over ((hf f (List.mem_of_getElem? at_)).keep good.1 (pureExec_keep A s)) good.2
  | made k =>
    simp only [Origin.fact] at at_
    simp only [Origin.ok, at_, Option.all_some, Bool.and_eq_true] at good
    exact over (made_on at_ run good.1.1 good.1.2) good.2
  | edge =>
    simp only [Origin.fact] at at_
    simp only [Origin.ok, at_, Option.all_some] at good
    exact over (hx f at_) good

/-- Facts that follow from carried facts are carried too. `Implies` needs its own proof. -/
theorem FactFlow.derive {fs A : List Inst} {x : Option Inst} {phis gs ks : List Inst} (h : FactFlow fs A x phis gs)
    (imp : ∀ g ∈ ks, Implies gs g) : FactFlow fs A x phis ks :=
  fun s m hf run hx => (h s m hf run hx).derive imp

/-- The facts at the start of each block, `Φ`, follow at each jump from the facts before the jump. -/
def Jump.Carries (Φ : Nat → List Inst) (fs : List Inst) : Jump → Prop
  | .br t phis => FactFlow fs [] none phis (Φ t)
  | .brcond c t tp f fp =>
    FactFlow fs [] (some (.edge c true)) tp (Φ t) ∧ FactFlow fs [] (some (.edge c false)) fp (Φ f)
  | .ret _ _ => True

theorem bit_cases (x : BitVec 1) : x = 1 ∨ x = 0 := by revert x; decide

theorem Jump.Carries.next {Φ : Nat → List Inst} {fs : List Inst} {x : Jump} (h : x.Carries Φ fs) {s : Regs}
    {d : Config} (hs : FactsOn s fs) (run : x.exec s = .next d) : FactsOn d.regs (Φ d.pc) := by
  cases x with
  | ret tag obs => cases run
  | br t phis =>
    cases run
    exact h s s hs rfl (fun _ e => by cases e)
  | brcond c t tp f fp =>
    cases v : s 1 c with
    | poison => simp [Jump.exec, v] at run
    | val y =>
      rcases bit_cases y with rfl | rfl
      · simp [Jump.exec, v] at run
        subst run
        exact h.1 s s hs rfl (fun _ e => by cases e; exact v)
      · simp [Jump.exec, v] at run
        subst run
        exact h.2 s s hs rfl (fun _ e => by cases e; exact v)

/-! ## Regions with premises -/

/-- `InstsSim` for the old states that satisfy the facts. -/
def InstsSimUnder (fs : List Inst) (D : Rel) (A B : List Inst) (D' : Rel) : Prop :=
  ∀ so sn, FactsOn so fs → D.Holds so sn → ∀ to, execInsts A so = some to →
    ∃ tn, execInsts B sn = some tn ∧ D'.Holds to tn

theorem InstsSim.under {D D' : Rel} {A B : List Inst} (h : InstsSim D A B D') (fs : List Inst) :
    InstsSimUnder fs D A B D' := fun so sn _ => h so sn

/-- Without premises the statement is the ordinary one. -/
theorem InstsSimUnder.free {D D' : Rel} {A B : List Inst} (h : InstsSimUnder [] D A B D') : InstsSim D A B D' :=
  fun so sn => h so sn (.nil so)

/-- What a changed region uses from the facts at its start: definitions before it (`defs`, each one after
    the definitions that it reads) and branch conditions (`conds`). `base` lists the registers that the
    definitions and the region read. They are the inputs of the local statement. -/
structure Context where
  defs : List Inst
  conds : List (Nat × Bool)
  base : List (Nat × Nat)

/-- The facts of the context. -/
def Context.facts (C : Context) : List Inst := C.defs ++ C.conds.map fun c => .edge c.1 c.2

/-- The old registers at the start of the region, over the inputs of the local statement. -/
def Context.sym (C : Context) (ca : List (Nat × Nat × Nat)) : Sym := symExec C.defs (initSym C.base ca)

def Context.env (C : Context) (so : Regs) : Env := plainEnv (initRead C.base so)

/-- To execute an equation that holds changes nothing. -/
theorem pureExec_facts {P : List Inst} {s : Regs} (h : FactsOn s P) : pureExec P s = s := by
  induction P with
  | nil => rfl
  | cons f P ih =>
    have here : s.set f.w f.dst (f.e.eval s.env) = s := by
      funext w i
      by_cases e : w = f.w ∧ i = f.dst
      · obtain ⟨rfl, rfl⟩ := e
        rw [Regs.set_same]
        exact (h f (.head _)).symm
      · exact Regs.set_other _ _ _ _ _ _ e
    rw [pureExec, here]
    exact ih fun g m => h g (.tail _ m)

theorem Context.sym_describes {C : Context} {ca : List (Nat × Nat × Nat)} {so : Regs} (h : FactsOn so C.facts)
    (hc : ∀ w i n, (w, i, n) ∈ ca → so w i = constVal w n) : (C.sym ca).Describes (initRead C.base so) so := by
  intro w i
  have e := symExec_eval C.defs _ so _ (initSym_eval C.base ca so hc) w i
  rw [pureExec_facts (h.subset fun g m => List.mem_append.2 (.inl m))] at e
  exact e

/-- The branch conditions as conditions of the local statement. -/
def Context.given (C : Context) (ca : List (Nat × Nat × Nat)) : List (Expr 1) :=
  C.conds.map fun c => if c.2 then C.sym ca 1 c.1 else .cmp .eq (C.sym ca 1 c.1) (.lit 0)

theorem Context.given_holds {C : Context} {ca : List (Nat × Nat × Nat)} {so : Regs} (h : FactsOn so C.facts)
    (hc : ∀ w i n, (w, i, n) ∈ ca → so w i = constVal w n) : Holds (C.env so) (C.given ca) := by
  intro x m
  obtain ⟨⟨c, b⟩, mc, rfl⟩ := List.mem_map.1 m
  have v : so 1 c = .val (BitVec.ofBool b) := h (.edge c b) (List.mem_append.2 (.inr (List.mem_map.2 ⟨_, mc, rfl⟩)))
  have d : (C.sym ca 1 c).eval (C.env so) = so 1 c := C.sym_describes h hc 1 c
  cases b with
  | true => exact d.trans v
  | false =>
    show compareVal .eq ((C.sym ca 1 c).eval (C.env so)) (.val 0) = .val 1
    rw [d, v]
    rfl

/-- The value of input `j` of the region on the old side. -/
def slotSym (ins : List (Nat × Nat × Nat)) (σ : Sym) : Sym := fun w j =>
  match ins[j]? with
  | some x => σ w x.2.1
  | none => σ w (j - ins.length)

theorem slotSym_env {ins : List (Nat × Nat × Nat)} {σ : Sym} {read : (w i : Nat) → Value w} {so : Regs}
    (h : σ.Describes read so) : Sym.env (slotSym ins σ) (plainEnv read) = oldEnv ins so := by
  simp only [Sym.env, oldEnv, plainEnv]
  congr
  funext w j
  simp only [slotSym, initRead, List.getElem?_map, List.length_map]
  cases ins[j]? with
  | none => exact h w _
  | some x => exact h w _

/-- An expression over the region inputs, at the old values. -/
def Context.old (C : Context) (ins ca : List (Nat × Nat × Nat)) {w : Nat} (x : Expr w) : Expr w :=
  x.subst (slotSym ins (C.sym ca))

/-- The local statement of a region in its context. Both sides are functions of the old registers `base`. -/
def Context.rule (C : Context) (A B : List Inst) (ins ca cb : List (Nat × Nat × Nat))
    (outs : List (Bool × Nat × Nat × Nat)) : Rule where
  inputs := C.base.map (·.1)
  guard := .always
  outputs := outs.map (flipOutput (symExec A (C.sym ca))
    fun w b => C.old ins ca (symExec B (initSym (ins.map fun x => (x.1, x.2.2)) cb) w b))

/-- The conditions of the divisions of each side. -/
def Context.oldConds (C : Context) (A : List Inst) (ca : List (Nat × Nat × Nat)) : List (Expr 1) :=
  trapConds A (C.sym ca)
def Context.newConds (C : Context) (B : List Inst) (ins ca cb : List (Nat × Nat × Nat)) : List (Expr 1) :=
  (GMIR.newConds B ins cb).map (C.old ins ca)

/-- One more output that both sides compute by the same expression (`TrapValid.flipKeep`). -/
theorem TrapValid.contextKeep {cs ct : List (Expr 1)} {C : Context} {A B : List Inst}
    {ins ca cb : List (Nat × Nat × Nat)} {o : Nat × Nat × Nat} {os : List (Bool × Nat × Nat × Nat)}
    (h : symExec A (C.sym ca) o.1 o.2.1 = C.old ins ca (symExec B (initSym (ins.map fun x => (x.1, x.2.2)) cb) o.1 o.2.2))
    (v : TrapValid cs ct (C.rule A B ins ca cb os)) : TrapValid cs ct (C.rule A B ins ca cb ((false, o) :: os)) := by
  intro e sound guard hs
  obtain ⟨ht, vals⟩ := v e sound guard hs
  refine ⟨ht, fun x hx => ?_⟩
  simp only [Context.rule, List.map_cons, List.mem_cons] at hx
  rcases hx with hx | hx
  · subst hx
    show Refines ((symExec A (C.sym ca) o.1 o.2.1).eval e) ((C.old ins ca _).eval e)
    rw [h]
    exact .refl _
  · exact vals x hx

/-- The facts at the given positions. -/
def pickFacts (fs : List Inst) (ks : List Nat) : List Inst := ks.filterMap fun k => fs[k]?

theorem FactsOn.pick {s : Regs} {fs : List Inst} (h : FactsOn s fs) (ks : List Nat) : FactsOn s (pickFacts fs ks) := by
  intro f m
  obtain ⟨k, _, g⟩ := List.mem_filterMap.1 m
  exact h f (List.mem_of_getElem? g)

/-- `flipTrapRegionOK` with monotonicity of the new region in place of the old region. -/
def contextOK (D : Rel) (A B : List Inst) (ins ca cb : List (Nat × Nat × Nat))
    (outs : List (Bool × Nat × Nat × Nat)) (D' : Rel) : Bool :=
  ins.all (fun x => D.related x.1 x.2.1 x.2.2) &&
  subsetOf ca D.oldConst && subsetOf cb D.newConst &&
  (newConds B ins cb).all (Expr.monoOn (inputOK ins)) &&
  outs.all (fun o => (symExec B (initSym (ins.map fun x => (x.1, x.2.2)) cb)
    (if o.1 then 1 else o.2.1) o.2.2.2).monoOn (inputOK ins)) &&
  frameOK D (A.map Inst.def) (B.map Inst.def) (plainOuts outs) (litsOf A) (litsOf B) D' (flipOuts outs)

theorem plainEnv_sound (read : (w i : Nat) → Value w) : (plainEnv read).Sound := by
  intro w i
  refine ⟨by simp [plainEnv], ?_⟩
  cases (plainEnv read).read w i <;> simp [plainEnv]

/-- A changed region under the facts at its start. `qs` names the facts of the context. `is`, `us`, `ks`
    and `ct` are those of `InstsSim.flipTraps`: each condition of a new division is a conclusion of the
    local statement or a condition of an old division. -/
theorem InstsSimUnder.context {fs : List Inst} {D D' : Rel} {C : Context} {A B : List Inst}
    {ins ca cb : List (Nat × Nat × Nat)} {outs : List (Bool × Nat × Nat × Nat)} {qs is us ks : List Nat}
    {ct : List (Expr 1)} (facts : pickFacts fs qs = C.facts)
    (valid : TrapValid (C.given ca ++ pick (C.oldConds A ca) is) ct (C.rule A B ins ca cb outs))
    (new : C.newConds B ins ca cb = pick (ct ++ pick (C.oldConds A ca) us) ks)
    (ok : contextOK D A B ins ca cb outs D' = true) : InstsSimUnder fs D A B D' := by
  simp only [contextOK, Bool.and_eq_true, List.all_eq_true, subsetOf, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hin, hca⟩, hcb⟩, hconds⟩, hmono⟩, hframe⟩ := ok
  intro so sn hf hd to run
  have eo := execInsts_pure run
  subst eo
  have here : FactsOn so C.facts := facts ▸ hf.pick qs
  have so_init := C.sym_describes here fun w i n c => hd.oldConst w i n (hca _ c)
  have sn_init := initSym_eval (ins.map fun x => (x.1, x.2.2)) cb sn fun w i n c => hd.newConst w i n (hcb _ c)
  have at_old : ∀ {w : Nat} (x : Expr w), (C.old ins ca x).eval (C.env so) = x.eval (oldEnv ins so) := by
    intro w x
    show (x.subst _).eval (plainEnv _) = _
    rw [Expr.eval_subst, slotSym_env so_init]
  have old : Holds (C.env so) (C.oldConds A ca) := (execInsts_conds so_init).1 run
  have given := C.given_holds here fun w i n c => hd.oldConst w i n (hca _ c)
  obtain ⟨ht, vals⟩ := valid (C.env so) (plainEnv_sound _) rfl (given.append (pick_holds old is))
  have runs : execInsts B sn = some (pureExec B sn) := by
    refine (execInsts_conds sn_init).2 fun c m => ?_
    have all := pick_holds (ht.append (pick_holds old us)) ks
    rw [← new] at all
    have v := all _ (List.mem_map.2 ⟨c, m, rfl⟩)
    rw [at_old c] at v
    have r := Expr.eval_mono (region_envs hd hin) c (hconds c m)
    rw [v] at r
    exact r.eq_of_val
  -- An output of the new region: its value at the old inputs is refined by its value.
  have high : ∀ w b, (symExec B (initSym (ins.map fun x => (x.1, x.2.2)) cb) w b).monoOn (inputOK ins) = true →
      Refines ((C.old ins ca (symExec B (initSym (ins.map fun x => (x.1, x.2.2)) cb) w b)).eval (C.env so))
        (pureExec B sn w b) := by
    intro w b mono
    rw [at_old, ← symExec_eval B _ sn _ sn_init w b]
    exact Expr.eval_mono (region_envs hd hin) _ mono
  have low := symExec_eval A _ so _ so_init
  refine ⟨pureExec B sn, runs, hd.frame hframe (pureExec_keep A so) (pureExec_keep B sn) ?_
    (pureExec_lits A so) (pureExec_lits B sn) ?_⟩
  · intro w a b m
    simp only [plainOuts, List.mem_filterMap] at m
    obtain ⟨⟨c, x⟩, m, h⟩ := m
    cases c with
    | true => simp at h
    | false =>
      simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h
      subst h
      rw [← low w a]
      exact (vals _ (List.mem_map.2 ⟨_, m, rfl⟩)).trans (high w b (hmono _ m))
  · intro a b m
    simp only [flipOuts, List.mem_filterMap] at m
    obtain ⟨⟨c, v, x⟩, m, h⟩ := m
    cases c with
    | false => simp at h
    | true =>
      simp only [ite_true, Option.some.injEq] at h
      subst h
      rw [← low 1 a]
      exact (vals _ (List.mem_map.2 ⟨_, m, rfl⟩)).trans (high 1 b (hmono _ m))

/-! ## Blocks and programs -/

/-- A step from the facts `fs` to the facts `gs`. -/
def InstsSimOn (fs : List Inst) (D : Rel) (A B : List Inst) (D' : Rel) (gs : List Inst) : Prop :=
  InstsSimUnder fs D A B D' ∧ FactFlow fs A none [] gs

theorem InstsSimOn.step {fs gs : List Inst} {D D' : Rel} {A B : List Inst} (sim : InstsSimUnder fs D A B D')
    (flow : FactFlow fs A none [] gs) : InstsSimOn fs D A B D' gs := ⟨sim, flow⟩

theorem InstsSimOn.nil (fs : List Inst) (D : Rel) : InstsSimOn fs D [] [] D fs :=
  ⟨(InstsSim.nil D).under fs, fun s m h e _ => by cases e; exact h⟩

theorem InstsSimOn.append {fs gs hs : List Inst} {D D₁ D₂ : Rel} {A B A' B' : List Inst}
    (h : InstsSimOn fs D A B D₁ gs) (k : InstsSimOn gs D₁ A' B' D₂ hs) :
    InstsSimOn fs D (A ++ A') (B ++ B') D₂ hs := by
  have cut : ∀ {s t : Regs}, execInsts (A ++ A') s = some t → ∃ m, execInsts A s = some m ∧ execInsts A' m = some t := by
    intro s t e
    rw [execInsts_append] at e
    cases ea : execInsts A s with
    | none => rw [ea] at e; cases e
    | some m => rw [ea] at e; exact ⟨m, rfl, e⟩
  have mid : ∀ {s m : Regs}, FactsOn s fs → execInsts A s = some m → FactsOn m gs :=
    fun hf e => h.2 _ _ hf e (fun _ x => by cases x)
  constructor
  · intro so sn hf hd to e
    obtain ⟨mo, ea, e⟩ := cut e
    obtain ⟨mn, eb, hm⟩ := h.1 so sn hf hd mo ea
    obtain ⟨tn, eb', ht⟩ := k.1 mo mn (mid hf ea) hm to e
    exact ⟨tn, by rw [execInsts_append, eb]; exact eb', ht⟩
  · intro s t hf e x
    obtain ⟨m, ea, e⟩ := cut e
    exact k.2 m t (mid hf ea) e x

/-- `BlockSim` for the old states that satisfy the facts at the start of the block. The next state
    satisfies the facts at the start of its block. -/
def BlockSimOn (Φ : Nat → List Inst) (Γ : Nat → Rel) (fs : List Inst) (D : Rel) (bo bn : Block) : Prop :=
  ∀ so sn, FactsOn so fs → D.Holds so sn →
    match bo.exec so with
    | .undef => True
    | .done o => ∃ o', bn.exec sn = .done o' ∧ ObsRefines o o'
    | .next c => ∃ c', bn.exec sn = .next c' ∧ c'.pc = c.pc ∧ (Γ c.pc).Holds c.regs c'.regs ∧ FactsOn c.regs (Φ c.pc)

theorem BlockSimOn.mk {Φ : Nat → List Inst} {Γ : Nat → Rel} {fs gs : List Inst} {D D' : Rel} {io inw : List Inst}
    {xo xn : Jump} (insts : InstsSimOn fs D io inw D' gs) (jump : xo.Carries Φ gs)
    (term : termOK Γ D' xo xn = true) : BlockSimOn Φ Γ fs D ⟨io, xo⟩ ⟨inw, xn⟩ := by
  intro so sn hf h
  simp only [Block.exec]
  cases e : execInsts io so with
  | none => trivial
  | some to =>
    obtain ⟨tn, en, ht⟩ := insts.1 so sn hf h to e
    have facts : FactsOn to gs := insts.2 so to hf e fun _ x => by cases x
    have sim := term_sound ht term
    simp only [en]
    cases r : xo.exec to with
    | undef => trivial
    | done o => simpa only [r] using sim
    | next c =>
      simp only [r] at sim
      obtain ⟨c', x, y, z⟩ := sim
      exact ⟨c', x, y, z, jump.next facts r⟩

/-- Block `i` of the old program faces block `i` of the new one, with the facts at its start. -/
inductive FactBlocks (Φ : Nat → List Inst) (Γ : Nat → Rel) : Nat → List Block → List Block → Prop where
  | nil (i : Nat) : FactBlocks Φ Γ i [] []
  | cons {i : Nat} {bo bn : Block} {os ns : List Block} :
    BlockSimOn Φ Γ (Φ i) (Γ i) bo bn → FactBlocks Φ Γ (i+1) os ns → FactBlocks Φ Γ i (bo :: os) (bn :: ns)

theorem FactBlocks.get {Φ : Nat → List Inst} {Γ : Nat → Rel} {i : Nat} {os ns : List Block}
    (h : FactBlocks Φ Γ i os ns) :
    ∀ k bo, os[k]? = some bo → ∃ bn, ns[k]? = some bn ∧ BlockSimOn Φ Γ (Φ (i+k)) (Γ (i+k)) bo bn := by
  induction h with
  | nil => intro k bo e; simp at e
  | @cons j _ _ _ _ b _ ih =>
    intro k bo e
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at e
      subst e
      exact ⟨_, rfl, b⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at e
      obtain ⟨bn, g, s⟩ := ih k bo e
      refine ⟨bn, by simpa using g, ?_⟩
      have : j + 1 + k = j + (k + 1) := by omega
      rw [this] at s
      exact s

/-- The function theorem with facts. The entry block has no fact, so the inputs stay unrestricted. -/
theorem Program.refines_of_factBlocks {old new : Program} (Φ : Nat → List Inst) (Γ : Nat → Rel)
    (start : Φ 0 = []) (entry : (Γ 0).entryOK = true)
    (blocks : FactBlocks Φ Γ 0 old.blocks new.blocks) : old.Refines new := by
  refine behaviorRefines_of_lockstep (Mo := old.machine) (Mn := new.machine)
    (V := fun c c' => c'.pc = c.pc ∧ (Γ c.pc).Holds c.regs c'.regs ∧ FactsOn c.regs (Φ c.pc))
    (fun z _ => ⟨rfl, Rel.holds_entry entry z, ?_⟩) ?_
  · show FactsOn z (Φ 0)
    rw [start]
    exact .nil _
  intro c c' ⟨pc, h, hf⟩
  simp only [Program.machine, Program.step]
  cases e : old.blocks[c.pc]? with
  | none => trivial
  | some bo =>
    obtain ⟨bn, g, sim⟩ := blocks.get c.pc bo e
    have s := sim c.regs c'.regs (by simpa using hf) (by simpa using h)
    have stepn : new.step c' = bn.exec c'.regs := by simp [Program.step, pc, g]
    simp only
    cases r : bo.exec c.regs with
    | undef => trivial
    | done o =>
      rw [r] at s
      obtain ⟨o', x, y⟩ := s
      exact ⟨o', stepn.trans x, y⟩
    | next to =>
      rw [r] at s
      obtain ⟨tn, x, y, z⟩ := s
      exact ⟨tn, stepn.trans x, y, z⟩

end GMIR
