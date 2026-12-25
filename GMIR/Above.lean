import GMIR.Refute

/-!
A counterexample that does not select each register.

A refutation shows one entry state. Some registers have a value that the hardware fixes and that no capture states,
for example the aperture of local memory. A counterexample with a selected value of such a register can be a
state that the machine never has. So a lower bound leaves the register as poison. Only a defined completion is a
legal physical entry. If both programs return, the
target returns defined values only and the observations are different, then the same difference exists for each value of
the register (`Program.refutesAbove_sound`). The reason is that each operation is monotone: a result that does not
need the poison stays the same.
-/

namespace GMIR

open RegionCore

/-- Each instruction and each PHI of the program is monotone. -/
def Inst.mono (i : Inst) : Bool := i.e.monoOn fun _ _ => true

def Jump.mono : Jump → Bool
  | .br _ phis => phis.all Inst.mono
  | .brcond _ _ tp _ fp => tp.all Inst.mono && fp.all Inst.mono
  | .ret _ _ => true

def Program.mono (p : Program) : Bool := p.blocks.all fun b => b.insts.all Inst.mono && b.term.mono

/-- `t` has each defined value of `s`. A register that is poison in `s` has any value in `t`. -/
def Regs.Above (s t : Regs) : Prop := ∀ w i, Refines (s w i) (t w i)

theorem Regs.Above.refl (s : Regs) : s.Above s := fun _ _ => .refl _

/-- Supplying the hardware parameters preserves every value of the partial witness. -/
theorem entryRegs_append_above (xs ys : List (Nat × Nat × Nat)) :
    (entryRegs xs).Above (entryRegs (xs ++ ys)) := by
  intro w i
  unfold entryRegs
  rw [List.find?_append]
  cases xs.find? (fun x => x.1 == w && x.2.1 == i) with
  | none => exact trivial
  | some x => exact Refines.refl _

theorem Regs.Above.env {s t : Regs} (h : s.Above t) : EnvRefines (fun _ _ => true) s.env t.env :=
  fun w i _ => h w i

theorem Regs.Above.set {s t u v : Regs} (h : s.Above t) (g : u.Above v) {i : Inst} (m : i.mono = true) :
    (u.set i.w i.dst (i.e.eval s.env)).Above (v.set i.w i.dst (i.e.eval t.env)) := by
  intro w r
  by_cases e : w = i.w ∧ r = i.dst
  · obtain ⟨rfl, rfl⟩ := e
    simp only [Regs.set_same]
    exact Expr.eval_mono h.env i.e m
  · rw [Regs.set_other _ _ _ _ _ _ e, Regs.set_other _ _ _ _ _ _ e]
    exact g w r

theorem Regs.Above.insts : ∀ {A : List Inst} {s t s' : Regs}, s.Above t → A.all Inst.mono = true →
    execInsts A s = some s' → ∃ t', execInsts A t = some t' ∧ s'.Above t'
  | [], _, t, _, h, _, e => ⟨t, rfl, by cases e; exact h⟩
  | i :: A, s, t, s', h, ok, e => by
    simp only [List.all_cons, Bool.and_eq_true] at ok
    simp only [execInsts, Inst.exec] at e ⊢
    by_cases trap : i.e.traps s.env = true
    · simp [trap] at e
    · have trap' := Expr.traps_mono h.env i.e ok.1 (by simpa using trap)
      simp only [trap, trap', Bool.false_eq_true, ite_false] at e ⊢
      exact Regs.Above.insts (h.set h ok.1) ok.2 e

theorem Regs.Above.transfer {s t : Regs} (h : s.Above t) {xs : List Inst} (ok : xs.all Inst.mono = true) :
    (transfer xs s).Above (transfer xs t) := by
  unfold GMIR.transfer
  suffices g : ∀ u v : Regs, u.Above v →
      Regs.Above (xs.foldl (fun r i => r.set i.w i.dst (i.e.eval s.env)) u)
        (xs.foldl (fun r i => r.set i.w i.dst (i.e.eval t.env)) v) from g s t h
  induction xs with
  | nil => exact fun _ _ g => g
  | cons i xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    exact fun u v g => ih ok.2 _ _ (h.set g ok.1)

/-- The two results of a step from related states, if the first one is not undefined. -/
def Step.Above : Step Config Obs → Step Config Obs → Prop
  | .next c, .next d => c.pc = d.pc ∧ c.regs.Above d.regs
  | .done o, .done o' => ObsRefines o o'
  | .undef, _ => True
  | _, _ => False

theorem seenAll_above {s t : Regs} (h : s.Above t) : ∀ obs : List (Nat × Nat),
    SeenAll (obs.map fun (w, r) => ⟨w, r, s w r⟩) (obs.map fun (w, r) => ⟨w, r, t w r⟩)
  | [] => trivial
  | (w, r) :: rest => ⟨⟨rfl, rfl, h w r⟩, seenAll_above h rest⟩

theorem Jump.exec_above {s t : Regs} (h : s.Above t) {j : Jump} (m : j.mono = true) :
    Step.Above (j.exec s) (j.exec t) := by
  cases j with
  | br l phis => exact ⟨rfl, h.transfer m⟩
  | ret tag obs => exact ⟨rfl, seenAll_above h obs⟩
  | brcond k l tp f fp =>
    simp only [Jump.mono, Bool.and_eq_true] at m
    have r := h 1 k
    simp only [Jump.exec]
    cases v : s 1 k with
    | poison => trivial
    | val x =>
      cases v' : t 1 k with
      | poison => rw [v, v'] at r; exact r.elim
      | val y =>
        rw [v, v'] at r
        have r : x = y := r
        subst r
        by_cases one : x = 1
        · simp only [one, ite_true]
          exact ⟨rfl, h.transfer m.1⟩
        · simp only [one, ite_false]
          exact ⟨rfl, h.transfer m.2⟩

theorem Program.step_above {p : Program} (m : p.mono = true) {c d : Config} (pc : c.pc = d.pc)
    (h : c.regs.Above d.regs) : Step.Above (p.step c) (p.step d) := by
  simp only [Program.step, ← pc]
  cases hb : p.blocks[c.pc]? with
  | none => trivial
  | some b =>
    have ok := List.all_eq_true.mp m b (List.mem_of_getElem? hb)
    simp only [Bool.and_eq_true] at ok
    simp only [Block.exec]
    cases r : execInsts b.insts c.regs with
    | none => trivial
    | some s' =>
      obtain ⟨t', r', h'⟩ := h.insts ok.1 r
      rw [r']
      exact Jump.exec_above h' ok.2

/-- A run that returns also returns from each state above, and its defined results stay. -/
theorem Program.run_above {p : Program} (m : p.mono = true) : ∀ {n : Nat} {c d : Config} {o : Obs},
    c.pc = d.pc → c.regs.Above d.regs → p.machine.run n c = .done o →
      ∃ o', p.machine.run n d = .done o' ∧ ObsRefines o o'
  | 0, _, _, _, _, _, e => by cases e
  | n + 1, c, d, o, pc, h, e => by
    have st : Step.Above (p.machine.step c) (p.machine.step d) := Program.step_above m pc h
    have e := (Machine.run_succ (M := p.machine) n c).symm.trans e
    cases a : p.machine.step c with
    | undef => rw [a] at e; cases e
    | done x =>
      rw [a] at e st
      cases e
      cases b : p.machine.step d with
      | done y =>
        rw [b] at st
        exact ⟨y, (Machine.run_succ (M := p.machine) n d).trans (by rw [b]), st⟩
      | undef => rw [b] at st; exact st.elim
      | next y => rw [b] at st; exact st.elim
    | next x =>
      rw [a] at e st
      cases b : p.machine.step d with
      | next y =>
        rw [b] at st
        obtain ⟨o', r, q⟩ := Program.run_above m st.1 st.2 e
        exact ⟨o', (Machine.run_succ (M := p.machine) n d).trans (by rw [b]; exact r), q⟩
      | undef => rw [b] at st; exact st.elim
      | done y => rw [b] at st; exact st.elim

def Seen.defined (a : Seen) : Bool := match a.value with
  | .poison => false
  | .val _ => true

theorem SeenRefines.eq_of_defined {a b : Seen} (h : SeenRefines a b) (d : a.defined = true) : SeenRefines b a := by
  obtain ⟨w, l, x⟩ := a
  obtain ⟨w', l', y⟩ := b
  obtain ⟨p, e, r⟩ := h
  dsimp only at p e r
  subst e
  refine ⟨p.symm, rfl, ?_⟩
  dsimp only at r ⊢
  cases x with
  | poison => cases d
  | val x =>
    cases y with
    | poison => exact r.elim
    | val y => exact Eq.symm r

theorem SeenAll.eq_of_defined : ∀ {as bs : List Seen}, SeenAll as bs → as.all Seen.defined = true → SeenAll bs as
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, h, d => by
    simp only [List.all_cons, Bool.and_eq_true] at d
    exact ⟨h.1.eq_of_defined d.1, SeenAll.eq_of_defined h.2 d.2⟩
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

/-- Both programs return from `z`, the target returns defined values only, and they do not refine those of the source. -/
def Program.refutesAbove (old new : Program) (z : Regs) (n m : Nat) : Bool :=
  old.mono && new.mono &&
    match old.machine.run n (Program.init z), new.machine.run m (Program.init z) with
    | .done o, .done o' => !o.refinesB o' && o'.values.all Seen.defined
    | _, _ => false

/-- The counterexample holds from each state above `z`: for each value of the registers that are poison in `z`. -/
theorem Program.refutesAbove_sound {old new : Program} {z : Regs} {n m : Nat}
    (h : old.refutesAbove new z n m = true) {t : Regs} (above : z.Above t) {A : Regs → Prop} (at_ : A t) :
    ¬ old.RefinesOn new A := by
  simp only [Program.refutesAbove, Bool.and_eq_true] at h
  obtain ⟨⟨mo, mn⟩, h⟩ := h
  cases a : old.machine.run n (Program.init z) with
  | undef => rw [a] at h; cases h
  | next _ => rw [a] at h; cases h
  | done o =>
    cases b : new.machine.run m (Program.init z) with
    | undef => rw [a, b] at h; cases h
    | next _ => rw [a, b] at h; cases h
    | done o' =>
      rw [a, b] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨p, hp, rp⟩ := Program.run_above mo (c := Program.init z) (d := Program.init t) rfl above a
      obtain ⟨q, hq, rq⟩ := Program.run_above mn (c := Program.init z) (d := Program.init t) rfl above b
      refine Program.not_refinesOn_of_fates (f := .returns p) (g := .returns q) at_ ⟨n, hp⟩ ⟨m, hq⟩ ?_
      cases c : p.refinesB q with
      | false => simp [Fate.clash, c]
      | true =>
        have back : ObsRefines q o' := ⟨rq.1.symm, rq.2.eq_of_defined h.2⟩
        have all := Obs.refinesB_of ((rp.trans (Obs.refinesB_iff.mp c)).trans back)
        rw [h.1] at all
        cases all

/-- The claim of a refutation follows from the counterexample for each state above `z`. -/
theorem Program.not_refines_of_each {old new : Program} {z : Regs}
    (h : ∀ t, z.Above t → ¬ old.RefinesOn new (· = t)) : ¬ old.Refines new := by
  intro r
  refine h z (.refl z) (Program.refinesOn_iff.mpr ?_)
  obtain ⟨a, b⟩ := Program.refinesOn_iff.mp r
  exact ⟨fun x _ => a x trivial, fun x _ => b x trivial⟩

end GMIR
