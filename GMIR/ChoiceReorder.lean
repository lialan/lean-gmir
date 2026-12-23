import GMIR.ChoiceMove
import GMIR.Reorder

/-!
The order of independent instructions in a block with choice sites carries no meaning.

`Reorder.lean` states this for a program without a choice. A choice site reads registers and writes one
register, like an instruction, and it takes its own choice number. Two independent instructions keep their
numbers when they change places. So both orders have the same set of results (`Runs.swap`), and both programs
are the same machine. No choice becomes two choices, and two choices do not become one.

A vector needs this: `G_FREEZE` of a vector is one site for each lane, and the lanes of the operations around
it are interleaved with these sites.
-/

namespace GMIR
open RegionCore

/-- The registers that a site reads. A deterministic instruction has its expression instead. -/
def ChoiceInst.sources : ChoiceInst → List (Nat × Nat)
  | .det _ | .pick .. => []
  | .freeze w _ src => [(w, src)]
  | .anyext v _ _ src => [(v, src)]
  | .use w _ src flag => [(w, src), (1, flag)]
  | .call _ v _ _ _ _ src => [(v, src)]
  | .call₂ _ v _ _ _ _ a b => [(v, a), (v, b)]
  | .call₃ _ v _ _ _ _ a b d => [(v, a), (v, b), (v, d)]

/-- `i` does not read the register `d`. -/
def ChoiceInst.ignores (i : ChoiceInst) (d : Nat × Nat) : Bool :=
  match i with
  | .det j => j.e.monoOn fun w r => !decide ((w, r) = d)
  | i => !decide (d ∈ i.sources)

/-- The two instructions write different registers, and neither reads the result of the other. -/
def ChoiceInst.independent (i j : ChoiceInst) : Bool :=
  !decide (i.def = j.def) && i.ignores j.def && j.ignores i.def

/-- The value that a site writes, if it does not trap. -/
def ChoiceInst.value (s : Regs) (n : Nat) : (i : ChoiceInst) → Value i.def.1
  | .det i => i.e.eval s.env
  | .pick w _ => .val (BitVec.ofNat w n)
  | .freeze w _ src => GMIR.freeze (s w src) (BitVec.ofNat w n)
  | .anyext v w _ src => GMIR.anyext (s v src) (BitVec.ofNat w n)
  | .use w _ src flag => useValue (s 1 flag) (s w src) (BitVec.ofNat w n)
  | .call _ v w c run _ src => siteValue w run (n % 2 ^ c) (s v src)
  | .call₂ _ v w c run _ a b => siteValue₂ w run (n % 2 ^ c) (s v a) (s v b)
  | .call₃ _ v w c run _ a b d => siteValue₃ w run (n % 2 ^ c) (s v a) (s v b) (s v d)

def ChoiceInst.stops (s : Regs) : ChoiceInst → Bool
  | .det i => i.e.traps s.env
  | _ => false

theorem ChoiceInst.run_eq (i : ChoiceInst) (s : Regs) (n : Nat) :
    i.run s n = if i.stops s then none else some (s.set i.def.1 i.def.2 (i.value s n)) := by
  cases i <;> rfl

theorem Expr.eval_traps_agree {ok : Nat → Nat → Bool} {s t : Regs} (h : ∀ w r, ok w r = true → s w r = t w r)
    {w : Nat} (x : Expr w) (m : x.monoOn ok = true) :
    x.eval s.env = x.eval t.env ∧ x.traps s.env = x.traps t.env := by
  have there : ∀ w r, ok w r = true → Refines (s.env.read w r) (t.env.read w r) := fun w r o => by
    show Refines (s w r) (t w r)
    rw [h w r o]; exact Refines.refl _
  have back : ∀ w r, ok w r = true → Refines (t.env.read w r) (s.env.read w r) := fun w r o => by
    show Refines (t w r) (s w r)
    rw [h w r o]; exact Refines.refl _
  refine ⟨Refines.antisymm (Expr.eval_mono there _ m) (Expr.eval_mono back _ m), ?_⟩
  cases a : x.traps s.env with
  | false => exact (Expr.traps_mono there _ m a).symm
  | true =>
    cases b : x.traps t.env with
    | true => rfl
    | false => rw [Expr.traps_mono back _ m b] at a; cases a

/-- A write of a register that `i` does not read changes neither its value nor its traps. -/
theorem ChoiceInst.ignores_set {i : ChoiceInst} {d : Nat × Nat} (h : i.ignores d = true) (s : Regs)
    (x : Value d.1) (n : Nat) :
    i.value (s.set d.1 d.2 x) n = i.value s n ∧ i.stops (s.set d.1 d.2 x) = i.stops s := by
  have other : ∀ w r, (w, r) ≠ d → (s.set d.1 d.2 x) w r = s w r := fun w r ne =>
    Regs.set_other _ _ _ _ _ _ fun ⟨a, b⟩ => ne (Prod.ext a b)
  cases i with
  | det j =>
    exact Expr.eval_traps_agree (fun w r o => other w r (by simpa using o)) j.e h
  | pick w a => exact ⟨rfl, rfl⟩
  | freeze w a src =>
    have ne : (w, src) ≠ d := by
      intro e; simp [ChoiceInst.ignores, ChoiceInst.sources, e] at h
    exact ⟨by simp only [ChoiceInst.value, other w src ne], rfl⟩
  | anyext v w a src =>
    have ne : (v, src) ≠ d := by
      intro e; simp [ChoiceInst.ignores, ChoiceInst.sources, e] at h
    exact ⟨by simp only [ChoiceInst.value, other v src ne], rfl⟩
  | use w a src flag =>
    have ne : (w, src) ≠ d ∧ (1, flag) ≠ d := by
      constructor <;> intro e <;> simp [ChoiceInst.ignores, ChoiceInst.sources, e] at h
    exact ⟨by simp only [ChoiceInst.value, other w src ne.1, other 1 flag ne.2], rfl⟩
  | call _ v w c run a src =>
    have ne : (v, src) ≠ d := by
      intro e; simp [ChoiceInst.ignores, ChoiceInst.sources, e] at h
    exact ⟨by simp only [ChoiceInst.value, other v src ne]; rfl, rfl⟩
  | call₂ _ v w c run r a b =>
    have ne : (v, a) ≠ d ∧ (v, b) ≠ d := by
      constructor <;> intro e <;> simp [ChoiceInst.ignores, ChoiceInst.sources, e] at h
    exact ⟨by simp only [ChoiceInst.value, other v a ne.1, other v b ne.2]; rfl, rfl⟩
  | call₃ k v w c run dst a b e =>
    have ne : (v, a) ≠ d ∧ (v, b) ≠ d ∧ (v, e) ≠ d := by
      refine ⟨?_, ?_, ?_⟩ <;> intro q <;> simp [ChoiceInst.ignores, ChoiceInst.sources, q] at h
    exact ⟨by simp only [ChoiceInst.value, other v a ne.1, other v b ne.2.1, other v e ne.2.2]; rfl, rfl⟩

/-- The two orders of independent instructions have the same results, with the same choice numbers. -/
theorem Runs.swap {i j : ChoiceInst} (h : i.independent j = true) {rest : List ChoiceInst} {s : Regs}
    {r : Option Regs} (run : Runs (i :: j :: rest) s r) : Runs (j :: i :: rest) s r := by
  simp only [ChoiceInst.independent, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨apart, ij⟩, ji⟩ := h
  have ne : ¬ (i.def.1 = j.def.1 ∧ i.def.2 = j.def.2) := fun ⟨a, b⟩ => apart (Prod.ext a b)
  cases run with
  | @trap _ _ _ n e =>
    -- The first instruction traps. In the other order `j` traps, or `i` still does.
    have si : i.stops s = true := by
      rw [ChoiceInst.run_eq] at e
      cases st : i.stops s with
      | true => rfl
      | false => simp [st] at e
    cases sj : j.stops s with
    | true => exact .trap (n := 0) (by rw [ChoiceInst.run_eq, sj]; rfl)
    | false =>
      refine .cons (n := 0) (t := s.set j.def.1 j.def.2 (j.value s 0)) (by rw [ChoiceInst.run_eq, sj]; rfl) ?_
      exact .trap (n := n) (by rw [ChoiceInst.run_eq, (ChoiceInst.ignores_set ij s _ n).2, si]; rfl)
  | @cons _ _ _ t n _ e more =>
    have si : i.stops s = false := by
      rw [ChoiceInst.run_eq] at e
      cases st : i.stops s with
      | false => rfl
      | true => simp [st] at e
    have te : t = s.set i.def.1 i.def.2 (i.value s n) := by
      rw [ChoiceInst.run_eq, si] at e
      exact (Option.some.inj e).symm
    subst te
    cases more with
    | @trap _ _ _ m e' =>
      have sj : j.stops s = true := by
        rw [ChoiceInst.run_eq, (ChoiceInst.ignores_set ji s _ m).2] at e'
        cases st : j.stops s with
        | true => rfl
        | false => simp [st] at e'
      exact .trap (n := m) (by rw [ChoiceInst.run_eq, sj]; rfl)
    | @cons _ _ _ u m _ e' last =>
      obtain ⟨vj, tj⟩ := ChoiceInst.ignores_set ji s (i.value s n) m
      rw [ChoiceInst.run_eq, vj, tj] at e'
      have sj : j.stops s = false := by
        cases st : j.stops s with
        | false => rfl
        | true => simp [st] at e'
      rw [sj] at e'
      have ue := (Option.some.inj e').symm
      refine .cons (n := m) (t := s.set j.def.1 j.def.2 (j.value s m)) (by rw [ChoiceInst.run_eq, sj]; rfl) ?_
      obtain ⟨vi, ti⟩ := ChoiceInst.ignores_set ij s (j.value s m) n
      refine .cons (n := n) (t := u) ?_ last
      rw [ChoiceInst.run_eq, vi, ti, si, ue, Regs.set_comm s _ _ ne]
      rfl

theorem ChoiceInst.independent_symm {i j : ChoiceInst} (h : i.independent j = true) : j.independent i = true := by
  simp only [ChoiceInst.independent, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
  exact ⟨⟨fun e => h.1.1 e.symm, h.2⟩, h.1.2⟩

/-- The same first instruction keeps an equivalence of the rest. -/
theorem Runs.under {A B : List ChoiceInst} (h : ∀ s r, Runs A s r → Runs B s r) (i : ChoiceInst) {s : Regs}
    {r : Option Regs} (run : Runs (i :: A) s r) : Runs (i :: B) s r := by
  cases run with
  | trap e => exact .trap e
  | cons e rest => exact .cons e (h _ _ rest)

theorem Runs.front {x : ChoiceInst} : ∀ (before after : List ChoiceInst),
    before.all (·.independent x) = true → ∀ (s : Regs) (r : Option Regs),
    Runs (before ++ x :: after) s r ↔ Runs (x :: (before ++ after)) s r
  | [], _, _, _, _ => Iff.rfl
  | i :: before, after, ok, s, r => by
    simp only [List.all_cons, Bool.and_eq_true] at ok
    have ih := Runs.front before after ok.2
    constructor
    · intro h
      exact Runs.swap ok.1 (Runs.under (fun s r => (ih s r).1) i h)
    · intro h
      exact Runs.under (fun s r => (ih s r).2) i (Runs.swap (ChoiceInst.independent_symm ok.1) h)

/-- As `pullInsts`, for a list with choice sites. -/
def pullChoices : List ChoiceInst → List Nat → List ChoiceInst
  | a, [] => a
  | a, k :: ks =>
    match a.drop k with
    | [] => a
    | x :: after => x :: pullChoices (a.take k ++ after) ks

def pullChoicesOK : List ChoiceInst → List Nat → Bool
  | _, [] => true
  | a, k :: ks =>
    match a.drop k with
    | [] => true
    | x :: after => (a.take k).all (·.independent x) && pullChoicesOK (a.take k ++ after) ks

theorem runs_pull : ∀ (ks : List Nat) (a : List ChoiceInst), pullChoicesOK a ks = true →
    ∀ (s : Regs) (r : Option Regs), Runs (pullChoices a ks) s r ↔ Runs a s r
  | [], _, _, _, _ => Iff.rfl
  | k :: ks, a, ok, s, r => by
    unfold pullChoicesOK at ok
    unfold pullChoices
    cases h : a.drop k with
    | nil => exact Iff.rfl
    | cons x after =>
      simp only [h, Bool.and_eq_true] at ok
      have whole : a = a.take k ++ x :: after := by rw [← h, List.take_append_drop]
      have front := Runs.front (a.take k) after ok.1 s r
      rw [← whole] at front
      have ih := runs_pull ks _ ok.2
      rw [front]
      exact ⟨Runs.under (fun s r => (ih s r).1) x, Runs.under (fun s r => (ih s r).2) x⟩

def ChoiceBlock.pull (b : ChoiceBlock) (ks : List Nat) : ChoiceBlock := ⟨pullChoices b.insts ks, b.term⟩

def pullChoiceBlocks : List ChoiceBlock → List (List Nat) → List ChoiceBlock
  | [], _ => []
  | b :: bs, [] => b :: bs
  | b :: bs, ks :: rest => b.pull ks :: pullChoiceBlocks bs rest

def pullChoiceBlocksOK : List ChoiceBlock → List (List Nat) → Bool
  | b :: bs, ks :: rest => pullChoicesOK b.insts ks && pullChoiceBlocksOK bs rest
  | _, _ => true

theorem pullChoiceBlocks_terms : ∀ (bs : List ChoiceBlock) (kss : List (List Nat)),
    (pullChoiceBlocks bs kss).map ChoiceBlock.term = bs.map ChoiceBlock.term
  | [], _ => rfl
  | _ :: _, [] => rfl
  | b :: bs, ks :: rest => by simp [pullChoiceBlocks, ChoiceBlock.pull, pullChoiceBlocks_terms bs rest]

/-- Block `k` of both lists exists or not, and has the same end and the same results. -/
theorem pullChoiceBlocks_get : ∀ (bs : List ChoiceBlock) (kss : List (List Nat)) (k : Nat),
    pullChoiceBlocksOK bs kss = true →
    (bs[k]? = none ∧ (pullChoiceBlocks bs kss)[k]? = none) ∨
      ∃ b c, bs[k]? = some b ∧ (pullChoiceBlocks bs kss)[k]? = some c ∧ c.term = b.term ∧
        ∀ s r, Runs c.insts s r ↔ Runs b.insts s r
  | [], _, _, _ => .inl ⟨by simp, by simp [pullChoiceBlocks]⟩
  | b :: bs, [], k, _ => by
    show ((b :: bs)[k]? = none ∧ (b :: bs)[k]? = none) ∨ _
    cases h : (b :: bs)[k]? with
    | none => exact .inl ⟨rfl, rfl⟩
    | some c => exact .inr ⟨c, c, rfl, h, rfl, fun _ _ => Iff.rfl⟩
  | b :: bs, ks :: rest, k, ok => by
    simp only [pullChoiceBlocksOK, Bool.and_eq_true] at ok
    cases k with
    | zero => exact .inr ⟨b, b.pull ks, rfl, rfl, rfl, runs_pull ks b.insts ok.1⟩
    | succ k => simpa [pullChoiceBlocks] using pullChoiceBlocks_get bs rest k ok.2

/-- The program with the instructions of each block in another order. -/
def ChoiceProgram.reorder (p : ChoiceProgram) (kss : List (List Nat)) : ChoiceProgram :=
  ⟨pullChoiceBlocks p.blocks kss, by rw [pullChoiceBlocks_terms]; exact p.closed⟩

/-- Both programs have the same steps. -/
theorem ChoiceProgram.reorder_step {p : ChoiceProgram} {kss : List (List Nat)}
    (ok : pullChoiceBlocksOK p.blocks kss = true) : (p.reorder kss).StepTo = p.StepTo := by
  funext c r
  apply propext
  rcases pullChoiceBlocks_get p.blocks kss c.pc ok with ⟨a, b⟩ | ⟨b, d, hb, hd, term, runs⟩
  · constructor
    · rintro (⟨_, e⟩ | ⟨x, _, h, _⟩)
      · exact .inl ⟨a, e⟩
      · exact absurd (b.symm.trans h) (by simp)
    · rintro (⟨_, e⟩ | ⟨x, _, h, _⟩)
      · exact .inl ⟨b, e⟩
      · exact absurd (a.symm.trans h) (by simp)
  · constructor
    · rintro (⟨h, _⟩ | ⟨x, m, h, run, e⟩)
      · exact absurd (hd.symm.trans h) (by simp)
      · cases Option.some.inj (hd.symm.trans h)
        exact .inr ⟨b, m, hb, (runs _ _).1 run, by rw [e, term]⟩
    · rintro (⟨h, _⟩ | ⟨x, m, h, run, e⟩)
      · exact absurd (hb.symm.trans h) (by simp)
      · cases Option.some.inj (hb.symm.trans h)
        exact .inr ⟨d, m, hd, (runs _ _).2 run, by rw [e, term]⟩

/-- The conclusion does not depend on the order of independent instructions and choice sites on either side. -/
theorem ChoiceProgram.Refines.reorder {old new : ChoiceProgram} {ko kn : List (List Nat)} (h : old.Refines new)
    (okOld : pullChoiceBlocksOK old.blocks ko = true) (okNew : pullChoiceBlocksOK new.blocks kn = true) :
    (old.reorder ko).Refines (new.reorder kn) := by
  have key : ∀ (S S' T T' : Config → Step Config Obs → Prop) (_ : S' = S) (_ : T' = T)
      (h1 : ∀ c, ∃ r, S c r) (h2 : ∀ c, ∃ r, S' c r) (h3 : ∀ c, ∃ r, T c r) (h4 : ∀ c, ∃ r, T' c r),
      BehaviorRefines (choiceMachine S h1) (choiceMachine T h3) Program.init Program.init (fun _ => True) ObsRefines →
      BehaviorRefines (choiceMachine S' h2) (choiceMachine T' h4) Program.init Program.init (fun _ => True)
        ObsRefines := by
    intro S S' T T' e f h1 h2 h3 h4 k
    subst e
    subst f
    exact k
  exact key _ _ _ _ (ChoiceProgram.reorder_step okOld) (ChoiceProgram.reorder_step okNew) _ _ _ _ h

end GMIR
