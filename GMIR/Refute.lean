import GMIR.Simulation

/-!
A function-level counterexample that the kernel confirms.

`Program.refutes` examines both programs on one entry state. Each side has
evidence for how its run ends (`Ending`): a number of steps within which it
returns or is undefined, or a cycle. It is `true` in these cases:

| Source | Target |
|---|---|
| returns | returns an observation that does not refine the source, is undefined, or diverges |
| diverges | returns, or is undefined |

Source UB allows each target, so it never gives a counterexample. A run that
uses all its steps has no ending (`Program.fate` is `none`), so it never gives
a counterexample either. The kernel evaluates the check by `decide`.
-/

namespace GMIR

open RegionCore

/-- The entry state that holds the listed defined values `(w, id, n)`. Every
    other register is poison. -/
def entryRegs (xs : List (Nat × Nat × Nat)) : Regs := fun w i =>
  match xs.find? (fun x => x.1 == w && x.2.1 == i) with
  | some x => .val (BitVec.ofNat w x.2.2)
  | none => .poison

def Value.refinesB : {w : Nat} → Value w → Value w → Bool
  | _, .poison, _ => true
  | _, .val a, .val b => a == b
  | _, .val _, .poison => false

theorem Value.refinesB_of {w : Nat} {a b : Value w} (h : Refines a b) : a.refinesB b = true := by
  cases a <;> cases b <;> simp_all [Refines, Value.refinesB]

def Seen.refinesB (a b : Seen) : Bool :=
  place a.loc == place b.loc && (if h : a.w = b.w then (h ▸ a.value).refinesB b.value else false)

theorem Seen.refinesB_of {a b : Seen} (h : SeenRefines a b) : a.refinesB b = true := by
  obtain ⟨l, w, r⟩ := h
  simp [Seen.refinesB, l, w, Value.refinesB_of r]

def seenAllB : List Seen → List Seen → Bool
  | [], [] => true
  | a :: as, b :: bs => a.refinesB b && seenAllB as bs
  | _, _ => false

theorem seenAllB_of : {as bs : List Seen} → SeenAll as bs → seenAllB as bs = true
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [seenAllB, Seen.refinesB_of h.1, seenAllB_of h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

def Obs.refinesB (a b : Obs) : Bool := a.tag == b.tag && seenAllB a.values b.values

theorem Obs.refinesB_of {a b : Obs} (h : ObsRefines a b) : a.refinesB b = true := by
  simp [Obs.refinesB, h.1, seenAllB_of h.2]

theorem Value.refinesB_sound {w : Nat} {a b : Value w} (h : a.refinesB b = true) : Refines a b := by
  cases a <;> cases b <;> simp_all [Refines, Value.refinesB]

theorem Seen.refinesB_sound {a b : Seen} (h : a.refinesB b = true) : SeenRefines a b := by
  simp only [Seen.refinesB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨l, h⟩ := h
  split at h
  · rename_i w
    exact ⟨l, w, Value.refinesB_sound h⟩
  · cases h

theorem seenAllB_sound : {as bs : List Seen} → seenAllB as bs = true → SeenAll as bs
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => by
    simp only [seenAllB, Bool.and_eq_true] at h
    exact ⟨Seen.refinesB_sound h.1, seenAllB_sound h.2⟩
  | [], _ :: _, h => by simp [seenAllB] at h
  | _ :: _, [], h => by simp [seenAllB] at h

/-- The test decides the observation relation. -/
theorem Obs.refinesB_iff {a b : Obs} : a.refinesB b = true ↔ ObsRefines a b :=
  ⟨fun h => by
    simp only [Obs.refinesB, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, seenAllB_sound h.2⟩, Obs.refinesB_of⟩

/-! ## Divergence

A loop can repeat its control flow while another register, such as an
accumulator, takes new values. Thus the evidence lists the registers `K` that
control the run. Along the cycle, each instruction that writes a register of
`K`, each instruction that can trap and each branch condition reads registers
of `K` only. If the run comes back to the same block with the same values in
`K`, it repeats without end. -/

def inSlice (K : List (Nat × Nat)) : Nat → Nat → Bool := fun w i => decide ((w, i) ∈ K)

def SliceEq (K : List (Nat × Nat)) (s t : Regs) : Prop := ∀ w i, (w, i) ∈ K → s w i = t w i

theorem SliceEq.env {K : List (Nat × Nat)} {s t : Regs} (h : SliceEq K s t) :
    EnvRefines (inSlice K) s.env t.env := by
  intro w i k
  show Refines (s w i) (t w i)
  rw [h w i (of_decide_eq_true k)]
  exact .refl _

theorem SliceEq.symm {K : List (Nat × Nat)} {s t : Regs} (h : SliceEq K s t) : SliceEq K t s :=
  fun w i m => (h w i m).symm

theorem SliceEq.eval {K : List (Nat × Nat)} {s t : Regs} (h : SliceEq K s t) {w : Nat}
    (x : Expr w) (m : x.monoOn (inSlice K) = true) : x.eval s.env = x.eval t.env :=
  Refines.antisymm (Expr.eval_mono h.env x m) (Expr.eval_mono h.symm.env x m)

/-- The instruction cannot trap and cannot change `K`, or it reads `K` only. -/
def Inst.sliceOK (K : List (Nat × Nat)) (i : Inst) : Bool :=
  (!i.e.canTrap && !inSlice K i.w i.dst) || i.e.monoOn (inSlice K)

def Jump.sliceOK (K : List (Nat × Nat)) : Jump → Bool
  | .br _ phis => phis.all (Inst.sliceOK K)
  | .brcond c _ tp _ fp =>
    inSlice K 1 c && tp.all (Inst.sliceOK K) && fp.all (Inst.sliceOK K)
  | .ret _ _ => false

def Block.sliceOK (K : List (Nat × Nat)) (b : Block) : Bool :=
  b.insts.all (Inst.sliceOK K) && b.term.sliceOK K

theorem SliceEq.set {K : List (Nat × Nat)} {s t u v : Regs} (h : SliceEq K s t)
    (g : SliceEq K u v) {i : Inst} (ok : i.sliceOK K = true) :
    SliceEq K (u.set i.w i.dst (i.e.eval s.env)) (v.set i.w i.dst (i.e.eval t.env)) := by
  intro w r m
  by_cases e : w = i.w ∧ r = i.dst
  · obtain ⟨rfl, rfl⟩ := e
    simp only [Regs.set_same]
    simp only [Inst.sliceOK, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at ok
    rcases ok with ⟨_, no⟩ | mono
    · exact absurd m (of_decide_eq_false no)
    · exact h.eval i.e mono
  · rw [Regs.set_other _ _ _ _ _ _ e, Regs.set_other _ _ _ _ _ _ e]
    exact g w r m

theorem SliceEq.insts {K : List (Nat × Nat)} : ∀ {A : List Inst} {s t s' : Regs},
    SliceEq K s t → A.all (Inst.sliceOK K) = true → execInsts A s = some s' →
      ∃ t', execInsts A t = some t' ∧ SliceEq K s' t'
  | [], _, t, _, h, _, e => ⟨t, rfl, by cases e; exact h⟩
  | i :: A, s, t, s', h, ok, e => by
    simp only [List.all_cons, Bool.and_eq_true] at ok
    simp only [execInsts, Inst.exec] at e ⊢
    by_cases trap : i.e.traps s.env = true
    · simp [trap] at e
    · have trap' : i.e.traps t.env = false := by
        have ok1 := ok.1
        simp only [Inst.sliceOK, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at ok1
        rcases ok1 with ⟨no, _⟩ | mono
        · exact Expr.traps_of_not_canTrap i.e t.env no
        · exact Expr.traps_mono h.env i.e mono (by simpa using trap)
      simp only [trap, trap', Bool.false_eq_true, ite_false] at e ⊢
      exact SliceEq.insts (h.set h ok.1) ok.2 e

theorem SliceEq.edge {K : List (Nat × Nat)} {s t : Regs} (h : SliceEq K s t) {xs : List Inst}
    (ok : xs.all (Inst.sliceOK K) = true) : SliceEq K (transfer xs s) (transfer xs t) := by
  unfold transfer
  suffices g : ∀ u v, SliceEq K u v →
      SliceEq K (xs.foldl (fun r i => r.set i.w i.dst (i.e.eval s.env)) u)
        (xs.foldl (fun r i => r.set i.w i.dst (i.e.eval t.env)) v) from g s t h
  induction xs with
  | nil => exact fun _ _ g => g
  | cons i xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    exact fun u v g => ih ok.2 _ _ (h.set g ok.1)

/-- Both configurations are at one block and agree on `K`. -/
def Config.Agree (K : List (Nat × Nat)) (c d : Config) : Prop :=
  c.pc = d.pc ∧ SliceEq K c.regs d.regs

theorem Block.agree_next {K : List (Nat × Nat)} {b : Block} {s t : Regs} {c : Config}
    (ok : b.sliceOK K = true) (h : SliceEq K s t) (e : b.exec s = .next c) :
    ∃ d, b.exec t = .next d ∧ c.Agree K d := by
  obtain ⟨insts, j⟩ := b
  simp only [Block.sliceOK, Bool.and_eq_true] at ok
  simp only [Block.exec] at e ⊢
  cases r : execInsts insts s with
  | none => rw [r] at e; cases e
  | some s' =>
    rw [r] at e
    obtain ⟨t', r', h'⟩ := h.insts ok.1 r
    rw [r']
    obtain ⟨_, okj⟩ := ok
    cases j with
    | ret tag obs => cases e
    | br t phis =>
      cases e
      exact ⟨_, rfl, rfl, h'.edge okj⟩
    | brcond k t tp f fp =>
      simp only [Jump.sliceOK, Bool.and_eq_true] at okj
      simp only [Jump.exec] at e ⊢
      rw [← h' 1 k (of_decide_eq_true okj.1.1)]
      cases v : s' 1 k with
      | poison => rw [v] at e; cases e
      | val x =>
        rw [v] at e
        by_cases one : x = 1
        · simp only [one, ite_true] at e ⊢
          cases e
          exact ⟨_, rfl, rfl, h'.edge okj.1.2⟩
        · simp only [one, ite_false] at e ⊢
          cases e
          exact ⟨_, rfl, rfl, h'.edge okj.2⟩

/-- `n` steps through blocks that `K` controls. -/
def Program.sliceRun (p : Program) (K : List (Nat × Nat)) : Nat → Config → Option Config
  | 0, c => some c
  | n+1, c =>
    match p.blocks[c.pc]? with
    | none => none
    | some b =>
      if b.sliceOK K then
        match b.exec c.regs with
        | .next d => p.sliceRun K n d
        | _ => none
      else none

theorem Program.sliceRun_agree {p : Program} {K : List (Nat × Nat)} :
    ∀ {n : Nat} {c c' d : Config}, p.sliceRun K n c = some c' → c.Agree K d →
      ∃ d', p.machine.run n d = .next d' ∧ c'.Agree K d'
  | 0, _, _, d, e, h => ⟨d, rfl, by cases e; exact h⟩
  | n+1, c, c', d, e, h => by
    simp only [Program.sliceRun] at e
    cases hb : p.blocks[c.pc]? with
    | none => rw [hb] at e; cases e
    | some b =>
      rw [hb] at e
      by_cases ok : b.sliceOK K = true
      · simp only [ok, ite_true] at e
        cases r : b.exec c.regs with
        | done o => rw [r] at e; cases e
        | undef => rw [r] at e; cases e
        | next c1 =>
          rw [r] at e
          obtain ⟨d1, r1, h1⟩ := Block.agree_next ok h.2 r
          have st : p.machine.step d = .next d1 := by
            show p.step d = .next d1
            rw [Program.step, ← h.1, hb]
            exact r1
          obtain ⟨d', rest, h'⟩ := Program.sliceRun_agree e h1
          exact ⟨d', (Machine.run_succ (M := p.machine) n d).trans (by rw [st]; exact rest), h'⟩
      · simp [ok] at e

def Value.same : {w : Nat} → Value w → Value w → Bool
  | _, .poison, .poison => true
  | _, .val a, .val b => a == b
  | _, _, _ => false

theorem Value.same_eq {w : Nat} {a b : Value w} (h : a.same b = true) : a = b := by
  cases a <;> cases b <;> simp_all [Value.same]

/-- `period` steps from `c` lead back to the block of `c` with the same values in `K`. -/
def Program.cycles (p : Program) (K : List (Nat × Nat)) (period : Nat) (c : Config) : Bool :=
  decide (0 < period) &&
    match p.sliceRun K period c with
    | some d => c.pc == d.pc && K.all fun k => (c.regs k.1 k.2).same (d.regs k.1 k.2)
    | none => false

theorem Program.diverges_of_cycles {p : Program} {K : List (Nat × Nat)} {period : Nat}
    {c : Config} (h : p.cycles K period c = true) : p.machine.Diverges c := by
  simp only [Program.cycles, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨pos, h⟩ := h
  cases e : p.sliceRun K period c with
  | none => rw [e] at h; cases h
  | some d =>
    rw [e] at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    refine Machine.diverges_of_legs (M := p.machine) (fun a => c.Agree K a) ?_ c
      ⟨rfl, fun _ _ _ => rfl⟩
    intro a ha
    obtain ⟨a', run, ha'⟩ := Program.sliceRun_agree e ha
    exact ⟨period, a', pos, run, h.1.trans ha'.1,
      fun w i m => (Value.same_eq (h.2 (w, i) m)).trans (ha'.2 w i m)⟩

/-! ## Refutation -/

/-- Evidence for how the run from one entry state ends. -/
inductive Ending where
  /-- The run ends within `fuel` steps. -/
  | stop (fuel : Nat)
  /-- After `lead` steps the run repeats each `period` steps. `keep` controls it. -/
  | cycle (lead period : Nat) (keep : List (Nat × Nat))

/-- The three behaviors of one deterministic execution. -/
inductive Fate where
  | returns (o : Obs)
  | undefined
  | diverges

inductive Fate.Kind where
  | returns
  | undefined
  | diverges
  deriving DecidableEq

def Fate.kind : Fate → Fate.Kind
  | .returns _ => .returns
  | .undefined => .undefined
  | .diverges => .diverges

def Fate.Holds (p : Program) (z : Regs) : Fate → Prop
  | .returns o => p.machine.Returns (Program.init z) o
  | .undefined => p.machine.Undefined (Program.init z)
  | .diverges => p.machine.Diverges (Program.init z)

/-- `none` means that the evidence shows no ending. Exhausted fuel is such a case. -/
def Program.fate (p : Program) (z : Regs) : Ending → Option Fate
  | .stop n =>
    match p.machine.run n (Program.init z) with
    | .done o => some (.returns o)
    | .undef => some .undefined
    | .next _ => none
  | .cycle lead period K =>
    match p.machine.run lead (Program.init z) with
    | .next c => if p.cycles K period c then some .diverges else none
    | _ => none

theorem Program.fate_sound {p : Program} {z : Regs} {e : Ending} {f : Fate}
    (h : p.fate z e = some f) : f.Holds p z := by
  cases e with
  | stop n =>
    simp only [Program.fate] at h
    cases r : p.machine.run n (Program.init z) with
    | next _ => rw [r] at h; cases h
    | done o => rw [r] at h; cases h; exact ⟨n, r⟩
    | undef => rw [r] at h; cases h; exact ⟨n, r⟩
  | cycle lead period K =>
    simp only [Program.fate] at h
    cases r : p.machine.run lead (Program.init z) with
    | done _ => rw [r] at h; cases h
    | undef => rw [r] at h; cases h
    | next c =>
      rw [r] at h
      by_cases k : p.cycles K period c = true
      · simp only [k, ite_true, Option.some.injEq] at h
        subst h
        exact Machine.Diverges.of_reaches ⟨lead, r⟩ (Program.diverges_of_cycles k)
      · simp [k] at h

/-- The contract does not allow the target behavior on the right. -/
def Fate.clash : Fate → Fate → Bool
  | .undefined, _ => false
  | .returns o, .returns o' => !o.refinesB o'
  | .diverges, .diverges => false
  | _, _ => true

theorem Program.not_refinesOn_of_fates {old new : Program} {A : Regs → Prop} {z : Regs}
    (az : A z) {f g : Fate} (hf : f.Holds old z) (hg : g.Holds new z)
    (c : f.clash g = true) : ¬ old.RefinesOn new A := by
  intro r
  obtain ⟨ret, dv⟩ := Program.refinesOn_iff.mp r
  cases f with
  | undefined => cases c
  | returns o =>
    obtain ⟨o', hn, rel⟩ := ret z az o hf
    cases g with
    | undefined => exact Machine.not_returns_of_undefined hg hn
    | diverges => exact Machine.not_returns_of_diverges hg hn
    | returns o'' =>
      have e := Machine.Returns.unique hn hg
      subst e
      simp [Fate.clash, Obs.refinesB_of rel] at c
  | diverges =>
    have hn := dv z az hf
    cases g with
    | diverges => cases c
    | returns o => exact Machine.not_returns_of_diverges hn hg
    | undefined =>
      obtain ⟨n, e⟩ := hg
      obtain ⟨t, e'⟩ := hn n
      rw [e] at e'
      cases e'

/-- One entry state and one ending for each side separate the two programs. -/
def Program.refutes (old new : Program) (z : Regs) (eo en : Ending) : Bool :=
  match old.fate z eo, new.fate z en with
  | some f, some g => f.clash g
  | _, _ => false

/-- The ending has the given kind. Evidence files name the kinds, and the kernel
    checks them. -/
def Program.endsAs (p : Program) (z : Regs) (e : Ending) (k : Fate.Kind) : Bool :=
  match p.fate z e with
  | some f => decide (f.kind = k)
  | none => false

theorem Program.not_refinesOn_of_refutes {old new : Program} {A : Regs → Prop} {z : Regs}
    {eo en : Ending} (az : A z) (h : old.refutes new z eo en = true) :
    ¬ old.RefinesOn new A := by
  unfold Program.refutes at h
  cases ho : old.fate z eo with
  | none => simp [ho] at h
  | some f =>
    cases hn : new.fate z en with
    | none => simp [ho, hn] at h
    | some g =>
      rw [ho, hn] at h
      exact Program.not_refinesOn_of_fates az (Program.fate_sound ho) (Program.fate_sound hn) h

/-- Soundness of the function refutation. -/
theorem Program.not_refines_of_refutes {old new : Program} {z : Regs} {eo en : Ending}
    (h : old.refutes new z eo en = true) : ¬ old.Refines new :=
  Program.not_refinesOn_of_refutes trivial h

end GMIR
