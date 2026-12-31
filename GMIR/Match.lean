import GMIR.Licence

/-!
A checker for two instruction lists with equal expressions.

`matchRun` reads one `Link` for each old instruction. A link states which new register the result refines. A wrong link
gives `none`, so the links are only a proposal. The new list can have another order and more or fewer instructions.

| Link | Condition |
|---|---|
| `skip` | none. The old result has no claim |
| `same k f` | the new instruction `k` is the old one with the registers `f`, and the operands are related |
| `copy y` | the old instruction is a copy, or a G_SELECT with a known condition, of a register that `y` refines |
| `test y` | the old instruction gives poison or the value of a register that `y` refines. This is a test of `nnan` or `ninf` that the new side does not have |
| `fold n k` | the old operation on constants gives the literal of the new instruction `k` with the choice `n` |

The instructions of `same` are compared by `rfl` in the generated file (`matchedOld`, `matchedNew`).
-/

namespace GMIR
open RegionCore

/-! ## One instruction with related operands -/

/-- The value that the instruction writes. `none` is undefined behavior. -/
def ChoiceInst.outcome (s : Regs) (n : Nat) : (i : ChoiceInst) → Option (Value i.def.1)
  | .det i => if i.e.traps s.env then none else some (i.e.eval s.env)
  | .pick w _ => some (.val (BitVec.ofNat w n))
  | .freeze w _ src => some (GMIR.freeze (s w src) (BitVec.ofNat w n))
  | .anyext v w _ src => some (GMIR.anyext (s v src) (BitVec.ofNat w n))
  | .use w _ src flag => some (useValue (s 1 flag) (s w src) (BitVec.ofNat w n))
  | .call _ v w c run _ src => some (siteValue w run (n % 2 ^ c) (s v src))
  | .call₂ _ v w c run _ a b => some (siteValue₂ w run (n % 2 ^ c) (s v a) (s v b))
  | .call₃ _ v w c run _ a b d => some (siteValue₃ w run (n % 2 ^ c) (s v a) (s v b) (s v d))

theorem ChoiceInst.run_outcome (i : ChoiceInst) (s : Regs) (n : Nat) :
    i.run s n = (i.outcome s n).map (s.set i.def.1 i.def.2) := by
  cases i with
  | det i =>
    simp only [ChoiceInst.run, ChoiceInst.outcome, Inst.exec, ChoiceInst.def]
    split <;> rfl
  | _ => rfl

/-- `ok w r` for each register that the instruction reads. -/
def ChoiceInst.readsOn (ok : Nat → Nat → Bool) : ChoiceInst → Bool
  | .det i => i.e.monoOn ok
  | .pick .. => true
  | .freeze w _ s => ok w s
  | .anyext v _ _ s => ok v s
  | .use .. => false
  | .call _ v _ _ _ _ s => ok v s
  | .call₂ _ v _ _ _ _ a b => ok v a && ok v b
  | .call₃ _ v _ _ _ _ a b c => ok v a && ok v b && ok v c

/-- The renamed instruction gives a value on `t`. Then the first one gives a value on `s` that it refines, or it has
undefined behavior. -/
theorem ChoiceInst.outcome_rename {i : ChoiceInst} {f : Nat → Nat} {ok : Nat → Nat → Bool} {s t : Regs}
    (h : i.readsOn ok = true) (rel : ∀ w r, ok w r = true → Refines (s w r) (t w (f r))) (n : Nat)
    {y : Value i.def.1} (e : ∃ y' : Value (i.rename f).def.1, (i.rename f).outcome t n = some y' ∧ HEq y' y) :
    ∃ m, i.outcome s m = none ∨ ∃ x, i.outcome s m = some x ∧ Refines x y := by
  obtain ⟨y', e, q⟩ := e
  cases i with
  | det i =>
    cases q
    have env : EnvRefines ok s.env (t.pull f).env := rel
    simp only [ChoiceInst.readsOn] at h
    simp only [ChoiceInst.rename, ChoiceInst.outcome, Inst.rename, Expr.traps_rename, Expr.eval_rename] at e
    split at e
    · cases e
    · next nt =>
      cases e
      by_cases trap : i.e.traps s.env = true
      · exact ⟨0, .inl (ite_eq_left trap)⟩
      · exact ⟨0, .inr ⟨_, ite_eq_right trap, Expr.eval_mono env i.e h⟩⟩
  | pick w d => cases q; cases e; exact ⟨n, .inr ⟨_, rfl, .refl _⟩⟩
  | freeze w d a =>
    cases q; cases e
    obtain ⟨m, r⟩ := freeze_match (rel _ _ h) n
    exact ⟨m, .inr ⟨_, rfl, r⟩⟩
  | anyext v w d a =>
    cases q; cases e
    refine ⟨n, .inr ⟨_, rfl, ?_⟩⟩
    rcases refines_iff.1 (rel _ _ h) with p | p
    · show Refines (GMIR.anyext (s v a) _) _
      rw [p]; exact True.intro
    · show Refines (GMIR.anyext (s v a) _) (GMIR.anyext (t v (f a)) _)
      rw [p]; exact .refl _
  | use => cases h
  | call => cases q; cases e; exact ⟨n, .inr ⟨_, rfl, siteValue_refines _ (rel _ _ h)⟩⟩
  | call₂ =>
    simp only [ChoiceInst.readsOn, Bool.and_eq_true] at h
    cases q; cases e; exact ⟨n, .inr ⟨_, rfl, siteValue₂_refines _ (rel _ _ h.1) (rel _ _ h.2)⟩⟩
  | call₃ =>
    simp only [ChoiceInst.readsOn, Bool.and_eq_true] at h
    cases q; cases e; exact ⟨n, .inr ⟨_, rfl, siteValue₃_refines _ (rel _ _ h.1.1) (rel _ _ h.1.2) (rel _ _ h.2)⟩⟩

/-! ## The new list -/

/-- The definitions of the list, from the instruction `k`. -/
def laterDefs (B : List FPInst) (k : Nat) : List (Nat × Nat) := (B.drop k).map FPInst.def

/-- The instruction cannot have undefined behavior. -/
def FPInst.safe : FPInst → Bool
  | .base (.det i) => !i.e.canTrap
  | _ => true

/-- Each register has one definition, and no instruction has undefined behavior. -/
def singleDefs : List FPInst → Bool
  | [] => true
  | i :: B => i.safe && !(B.map FPInst.def).contains i.def && singleDefs B

/-- What the final registers `t` say about the instruction `k`: `s` were the registers before it. -/
def Ran (env : FPEnv) (B : List FPInst) (z t : Regs) : Prop :=
  (∀ w r, (w, r) ∉ B.map FPInst.def → t w r = z w r) ∧
  ∀ k i, B[k]? = some i → ∃ s n y, (∀ w r, (w, r) ∉ laterDefs B k → t w r = s w r) ∧
    (i.compile env).outcome s n = some y ∧ t (i.compile env).def.1 (i.compile env).def.2 = y

theorem ran {env : FPEnv} : ∀ {B : List FPInst} {z : Regs} {r : Option Regs}, singleDefs B = true →
    Runs (compileAll env B) z r → ∃ t, r = some t ∧ Ran env B z t
  | [], z, r, _, run => by
    cases run
    exact ⟨z, rfl, fun _ _ _ => rfl, fun k i h => by simp at h⟩
  | i :: B, z, r, ok, run => by
    simp only [singleDefs, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at ok
    obtain ⟨⟨safe, fresh⟩, rest⟩ := ok
    have run : Runs (i.compile env :: compileAll env B) z r := run
    cases run with
    | @trap _ _ _ n e =>
      rw [ChoiceInst.run_outcome, Option.map_eq_none_iff] at e
      cases i with
      | base j =>
        cases j with
        | det j =>
          simp only [FPInst.safe, Bool.not_eq_true'] at safe
          simp only [FPInst.compile, ChoiceInst.outcome, Expr.traps_of_not_canTrap _ _ safe] at e
          cases e
        | _ => cases e
      | _ => cases e
    | @cons _ _ _ u n _ e run =>
      obtain ⟨t, rfl, keep, all⟩ := ran rest run
      rw [ChoiceInst.run_outcome, Option.map_eq_some_iff] at e
      obtain ⟨y, e, rfl⟩ := e
      have d := compile_def env i
      refine ⟨t, rfl, fun w r m => ?_, fun k j h => ?_⟩
      · simp only [List.map_cons, List.mem_cons, not_or] at m
        rw [keep w r m.2, Regs.set_other]
        intro q; exact m.1 (by rw [← d, q.1, q.2])
      · cases k with
        | zero =>
          cases h
          refine ⟨z, n, y, fun w r m => ?_, e, ?_⟩
          · simp only [laterDefs, List.drop_zero, List.map_cons, List.mem_cons, not_or] at m
            rw [keep w r m.2, Regs.set_other]
            intro q; exact m.1 (by rw [← d, q.1, q.2])
          · rw [keep _ _ (by rw [← d] at fresh; exact fresh), Regs.set_same]
        | succ k => exact all k j h

/-! ## Links -/

inductive Link where
  | skip
  /-- `f` has a pair of registers for each operand and for the result. -/
  | same (k : Nat) (f : List (Nat × Nat))
  | copy (y : Nat)
  | test (y : Nat)
  | fold (n k : Nat)

/-- The register that the list gives for `r`. -/
def mapped (f : List (Nat × Nat)) (r : Nat) : Nat := (f.lookup r).getD r

structure Linked where
  /-- `(w, a, b)`: the old register `a` is refined by the final value of the new register `b`. -/
  pairs : List (Nat × Nat × Nat) := []
  /-- The old register has this value. -/
  consts : List (Nat × Nat × Nat) := []

def FPInst.literal : FPInst → Option (Nat × Nat × Nat)
  | .base (.det ⟨w, d, .lit x⟩) => some (w, d, x.toNat)
  | _ => none

/-- The known value of the register. -/
def constOf (cs : List (Nat × Nat × Nat)) (w r : Nat) : Option Nat :=
  (cs.find? fun c => c.1 == w && c.2.1 == r).map (·.2.2)

/-- The value of the operation on known constants, with the choice `k`, for each environment. -/
def FPInst.folded (cs : List (Nat × Nat × Nat)) (k : Nat) : FPInst → Option Nat
  | .arith op f _ a b =>
    match constOf cs f.width a, constOf cs f.width b with
    | some x, some y =>
      if x < 2 ^ f.width ∧ y < 2 ^ f.width then nanFixed f (f.arithExact op x y) [x, y] (k % 2 ^ f.coins) else none
    | _, _ => none
  | .wide o _ a b c =>
    match constOf cs o.format.width a, constOf cs o.format.width b, constOf cs o.format.width c with
    | some x, some y, some z =>
      if x < 2 ^ o.format.width ∧ y < 2 ^ o.format.width ∧ z < 2 ^ o.format.width then o.fixed x y z k else none
    | _, _, _ => none
  | _ => none

/-- The one register that a deterministic instruction copies. -/
def FPInst.source (cs : List (Nat × Nat × Nat)) : FPInst → Option Nat
  | .base (.det ⟨_, _, .input x⟩) => some x
  | .base (.det ⟨_, _, .select (.input c) (.input a) (.input b)⟩) =>
    (constOf cs 1 c).map fun k => if k % 2 = 1 then a else b
  | _ => none

/-- The register whose value the tests return. -/
def testedInput : Expr n → Option Nat
  | .requireBit _ e => testedInput e
  | .input x => some x
  | _ => none

/-- The register whose value the instruction gives if each of its tests is true. -/
def FPInst.tested : FPInst → Option Nat
  | .base (.det ⟨_, _, e⟩) => testedInput e
  | _ => none

/-- The operands of the instruction, in one environment. The list does not depend on the environment. -/
def FPInst.readsOn (ok : Nat → Nat → Bool) (i : FPInst) : Bool := (i.compile .none).readsOn ok

/-- The registers of the literals. They have their value after each definition. -/
def literals (B : List FPInst) : List (Nat × Nat × Nat) := B.filterMap FPInst.literal

/-- The new copies, as pairs of a register and the register that it copies. Equal literals have one register. -/
def roots (B : List FPInst) : List Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [], R => R
  | k :: ks, R => match B[k]? with
    | some i =>
      let precedes := fun w r => !(laterDefs B k).contains (w, r)
      match i.source ((literals B).filter fun c => precedes c.1 c.2.1) with
      | some x => if precedes i.def.1 x then roots B ks ((i.def.1, i.def.2, (constOf R i.def.1 x).getD x) :: R)
        else roots B ks R
      | none => match i.literal with
        | some (w, d, c) => match (literals B).find? fun l => l.1 == w && l.2.2 == c with
          | some (_, d', _) => roots B ks ((w, d, d') :: R)
          | none => roots B ks R
        | none => roots B ks R
    | none => roots B ks R

def rootOf (R : List (Nat × Nat × Nat)) (w r : Nat) : Nat := (constOf R w r).getD r

structure Table where
  /-- The old definitions. -/
  old : List (Nat × Nat)
  new : List FPInst
  root : List (Nat × Nat × Nat)
  /-- Both lists start from one register file. -/
  shared : Bool := true

def Table.of (A B : List FPInst) : Table := { old := A.map FPInst.def, new := B, root := roots B (List.range B.length) [] }

/-- With one entry state, a register without a definition has its entry value on both sides. -/
def Linked.related (S : Linked) (T : Table) (w a b : Nat) : Bool :=
  let b := rootOf T.root w b
  S.pairs.contains (w, a, b) ||
    (T.shared && (a == b && !T.old.contains (w, a) && !(T.new.map FPInst.def).contains (w, a)))

/-- The new register that the link claims, and the value of the old one. -/
def Link.claim (T : Table) (S : Linked) (i : FPInst) : Link → Option (Option Nat × Option Nat)
  | .skip => some (none, i.literal.map (·.2.2))
  | .same k f =>
    if i.readsOn (fun w r => S.related T w r (mapped f r) && !(laterDefs T.new k).contains (w, mapped f r)) then
      some (some (mapped f i.def.2), i.literal.map (·.2.2)) else none
  | .copy y =>
    match i.source S.consts with
    | some x => if S.related T i.def.1 x y then some (some y, constOf S.consts i.def.1 x) else none
    | none => none
  | .test y =>
    match i.tested with
    | some x => if S.related T i.def.1 x y then some (some y, none) else none
    | none => none
  | .fold n k =>
    match i.folded S.consts n, T.new[k]?.bind FPInst.literal with
    | some c, some (w, y, c') => if w = i.def.1 ∧ c = c' then some (some y, some c) else none
    | _, _ => none

def matchRun (T : Table) : List FPInst → List Link → Linked → Option Linked
  | [], _, S => some S
  | i :: A, ls, S =>
    if S.pairs.any (fun p => p.1 == i.def.1 && p.2.1 == i.def.2) || S.consts.any (fun p => p.1 == i.def.1 && p.2.1 == i.def.2)
    then none else
    match (ls.headD .skip).claim T S i with
    | none => none
    | some (y, c) => matchRun T A ls.tail
      ⟨(y.map fun y => (i.def.1, i.def.2, rootOf T.root i.def.1 y)).toList ++ S.pairs,
       (c.map fun c => (i.def.1, i.def.2, c)).toList ++ S.consts⟩

/-- The old instructions of the links `same`, with the new registers. -/
def matchedOld : List FPInst → List Link → List (Option FPInst)
  | i :: A, .same _ f :: ls => some (i.rename (mapped f)) :: matchedOld A ls
  | _ :: A, _ :: ls => matchedOld A ls
  | _, _ => []

/-- The new instructions of the links `same`. -/
def matchedNew (B : List FPInst) : List FPInst → List Link → List (Option FPInst)
  | _ :: A, .same k _ :: ls => B[k]? :: matchedNew B A ls
  | _ :: A, _ :: ls => matchedNew B A ls
  | _, _ => []

/-- The complete check. -/
def matchOK (obs : List (Nat × Nat)) (A B : List FPInst) (ls : List Link) : Bool :=
  singleDefs B && match matchRun (.of A B) A ls {} with
    | some S => obs.all fun o => S.related (.of A B) o.1 o.2 o.2
    | none => false

/-! ## Soundness -/

theorem constOf_mem {cs : List (Nat × Nat × Nat)} {w r n : Nat} (h : constOf cs w r = some n) : (w, r, n) ∈ cs := by
  simp only [constOf, Option.map_eq_some_iff] at h
  obtain ⟨⟨a, b, c⟩, f, rfl⟩ := h
  have p := List.find?_some f
  simp only [Bool.and_eq_true, beq_iff_eq] at p
  obtain ⟨rfl, rfl⟩ := p
  exact List.mem_of_find?_eq_some f

theorem readsOn_env {ok : Nat → Nat → Bool} {i : FPInst} (h : i.readsOn ok = true) (env : FPEnv) :
    (i.compile env).readsOn ok = true := by cases i <;> exact h

/-- What the old registers say about the value of a copy. -/
def ConstsAt (cs : List (Nat × Nat × Nat)) (s : Regs) : Prop := ∀ w r n, (w, r, n) ∈ cs → s w r = constVal w n

theorem source_value {cs : List (Nat × Nat × Nat)} {i : FPInst} {x : Nat} (h : i.source cs = some x) {s : Regs}
    (hc : ConstsAt cs s) (env : FPEnv) (n : Nat) :
    (i.compile env).outcome s n = some (s (i.compile env).def.1 x) := by
  unfold FPInst.source at h
  split at h
  · cases h; rfl
  · next w d c a b =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨k, m, rfl⟩ := h
    have v := hc _ _ _ (constOf_mem m)
    show some (choose (s 1 c) (s w a) (s w b)) = some (s w _)
    rw [v]
    by_cases o : k % 2 = 1
    · have e : BitVec.ofNat 1 k = 1#1 := by apply BitVec.eq_of_toNat_eq; simp [o]
      simp only [constVal, choose, e, o, ite_true]; rfl
    · have e : BitVec.ofNat 1 k = 0#1 := by apply BitVec.eq_of_toNat_eq; simp; omega
      simp only [constVal, choose, e, o, ite_false]; rfl
  · cases h

theorem testedInput_refines : ∀ {n : Nat} {e : Expr n} {x : Nat}, testedInput e = some x → ∀ s : Regs,
    Refines (e.eval s.env) (s n x)
  | _, .requireBit c e, x, h, s => by
    have r := testedInput_refines (e := e) h s
    show Refines (choose (c.eval s.env) (e.eval s.env) .poison) _
    cases c.eval s.env with
    | poison => trivial
    | val b =>
      by_cases one : b = 1
      · simpa only [choose, one, ite_true] using r
      · simp only [choose, one, ite_false]; trivial
  | _, .input _, _, h, _ => by cases h; exact .refl _

/-- A register and the register that it copies have one final value. -/
def RootsAt (R : List (Nat × Nat × Nat)) (t : Regs) : Prop := ∀ w r x, (w, r, x) ∈ R → t w r = t w x

theorem RootsAt.root {R : List (Nat × Nat × Nat)} {t : Regs} (h : RootsAt R t) (w r : Nat) : t w (rootOf R w r) = t w r := by
  unfold rootOf
  cases e : constOf R w r with
  | none => rfl
  | some x => exact (h _ _ _ (constOf_mem e)).symm

theorem literal_value {i : FPInst} {w d c : Nat} (h : i.literal = some (w, d, c)) (env : FPEnv) (s : Regs) (n : Nat) :
    i.def = (w, d) ∧ ∀ y, (i.compile env).outcome s n = some y → y = constVal _ c := by
  unfold FPInst.literal at h
  split at h
  · next w d x =>
    cases h
    refine ⟨rfl, fun y e => ?_⟩
    cases e
    show Value.val x = .val (BitVec.ofNat w x.toNat)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · cases h

theorem literals_hold {env : FPEnv} {B : List FPInst} {z t : Regs} (h : Ran env B z t) : ConstsAt (literals B) t := by
  intro w r n m
  obtain ⟨i, mi, lit⟩ := List.mem_filterMap.1 m
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 mi
  obtain ⟨s, n', y, _, v, e⟩ := h.2 k i hk
  obtain ⟨d, val⟩ := literal_value lit env s n'
  have y' := val y v
  subst y'
  have d := (compile_def env i).trans d
  rw [d] at e
  exact e

theorem roots_hold {env : FPEnv} {B : List FPInst} {z t : Regs} (h : Ran env B z t) : ∀ {ks : List Nat}
    {R : List (Nat × Nat × Nat)}, RootsAt R t → RootsAt (roots B ks R) t
  | [], _, r => r
  | k :: ks, R, r => by
    unfold roots
    split
    · next i hi =>
      dsimp only
      split
      · next x src =>
        split
        · next later =>
          refine roots_hold h fun w a b m => ?_
          rcases List.mem_cons.1 m with e | m
          · cases e
            obtain ⟨s, n, y, keep, v, e⟩ := h.2 k i hi
            have cs : ConstsAt ((literals B).filter fun c => !(laterDefs B k).contains (c.1, c.2.1)) s := by
              intro w a n m
              simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at m
              rw [← keep _ _ m.2]
              exact literals_hold h _ _ _ m.1
            rw [source_value src cs env n] at v
            cases v
            have d := compile_def env i
            rw [d] at e
            rw [e]
            show s i.def.1 x = t i.def.1 (rootOf R i.def.1 x)
            rw [r.root, keep _ _ (by simpa using later)]
          · exact r _ _ _ m
        · exact roots_hold h r
      · split
        · next w d c lit =>
          split
          · next w' d' c' f =>
            refine roots_hold h fun w a b m => ?_
            rcases List.mem_cons.1 m with e | m
            · cases e
              have p := List.find?_some f
              simp only [Bool.and_eq_true, beq_iff_eq] at p
              obtain ⟨rfl, rfl⟩ := p
              rw [literals_hold h _ _ _ (List.mem_of_find?_eq_some f),
                literals_hold h _ _ _ (List.mem_filterMap.2 ⟨i, List.mem_iff_getElem?.2 ⟨k, hi⟩, lit⟩)]
            · exact r _ _ _ m
          · exact roots_hold h r
        · exact roots_hold h r
    · exact roots_hold h r

theorem folded_value {cs : List (Nat × Nat × Nat)} {i : FPInst} {k c : Nat} (h : i.folded cs k = some c) {s : Regs}
    (hc : ConstsAt cs s) (env : FPEnv) : (i.compile env).outcome s k = some (constVal _ c) := by
  have small : ∀ {w r n}, constOf cs w r = some n → s w r = constVal w n := fun m => hc _ _ _ (constOf_mem m)
  unfold FPInst.folded at h
  split at h
  · next op f d a b =>
    split at h
    · next x y hx hy =>
      split at h
      · next lt =>
        show some (siteValue₂ f.width (arithRun env op f) (k % 2 ^ f.coins) (s f.width a) (s f.width b)) = _
        rw [small hx, small hy]
        simp only [siteValue₂, constVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt.1, Nat.mod_eq_of_lt lt.2]
        exact congrArg (fun z => some (Value.val (BitVec.ofNat f.width z))) (nanFixed_run h _)
      · cases h
    · cases h
  · next o d a b e =>
    split at h
    · next x y z hx hy hz =>
      split at h
      · next lt =>
        show some (siteValue₃ o.format.width (o.run env) (k % 2 ^ o.coins) (s o.format.width a) (s o.format.width b)
          (s o.format.width e)) = _
        rw [small hx, small hy, small hz]
        simp only [siteValue₃, constVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt.1, Nat.mod_eq_of_lt lt.2.1,
          Nat.mod_eq_of_lt lt.2.2, FPWide.fixed_run h env]
        rfl
      · cases h
    · cases h
  · cases h

/-- The state of the check. `s` are the registers of the old list now, and `t` the final ones of the new list. -/
structure Linked.Holds (S : Linked) (T : Table) (z s t : Regs) : Prop where
  pairs : ∀ w a b, (w, a, b) ∈ S.pairs → Refines (s w a) (t w b)
  consts : ConstsAt S.consts s
  entry : T.shared = true → ∀ w a, (w, a) ∉ T.old → s w a = z w a

theorem Linked.Holds.related {env : FPEnv} {S : Linked} {T : Table} {z s t : Regs} (h : S.Holds T z s t)
    (hr : Ran env T.new z t) (hroot : RootsAt T.root t) {w a b : Nat} (r : S.related T w a b = true) :
    Refines (s w a) (t w b) := by
  rw [← hroot.root w b]
  simp only [Linked.related, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', decide_eq_false_iff_not] at r
  rcases r with m | ⟨one, ⟨e, o⟩, n⟩
  · exact h.pairs _ _ _ m
  · rw [← e, h.entry one _ _ o, hr.1 _ _ n]; exact .refl _

theorem rename_def (f : Nat → Nat) (i : FPInst) : (i.rename f).def = (i.def.1, f i.def.2) := by
  cases i with
  | base i => cases i <;> rfl
  | _ => rfl

/-- The old instruction has a result for the claim of its link, or it has undefined behavior. -/
theorem claim_sound {env : FPEnv} {S : Linked} {T : Table} {z s t : Regs} (h : S.Holds T z s t)
    (hr : Ran env T.new z t) (hroot : RootsAt T.root t) {i : FPInst} {l : Link} {y c : Option Nat}
    (e : l.claim T S i = some (y, c))
    (same : ∀ k f, l = .same k f → T.new[k]? = some (i.rename (mapped f))) :
    ∃ n, (i.compile env).outcome s n = none ∨ ∃ x, (i.compile env).outcome s n = some x ∧
      (∀ b, y = some b → Refines x (t (i.compile env).def.1 b)) ∧ (∀ k, c = some k → x = constVal _ k) := by
  have lit : ∀ n x, (i.compile env).outcome s n = some x → ∀ k, i.literal.map (·.2.2) = some k → x = constVal _ k := by
    intro n x v k m
    simp only [Option.map_eq_some_iff] at m
    obtain ⟨⟨w, d, c⟩, m, rfl⟩ := m
    exact (literal_value m env s n).2 x v
  cases l with
  | skip =>
    cases e
    refine ⟨0, ?_⟩
    cases v : (i.compile env).outcome s 0 with
    | none => exact .inl rfl
    | some x => exact .inr ⟨x, rfl, fun _ m => (by cases m), lit 0 x v⟩
  | same k f =>
    simp only [Link.claim] at e
    split at e
    · next ok =>
      cases e
      obtain ⟨u, n, y, keep, v, e⟩ := hr.2 k _ (same k f rfl)
      have reads : ∀ w r, (S.related T w r (mapped f r) && !(laterDefs T.new k).contains (w, mapped f r)) = true →
          Refines (s w r) (u w (mapped f r)) := by
        intro w r m
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at m
        rw [← keep _ _ m.2]
        exact h.related hr hroot m.1
      have ren := FPInst.compile_rename env (mapped f) i
      have w : ((i.rename (mapped f)).compile env).def = ((i.compile env).def.1, mapped f i.def.2) := by
        rw [compile_def, rename_def, compile_def]
      -- The value of the new instruction at the width of the old one.
      have v' : ∃ y' : Value ((i.compile env).rename (mapped f)).def.1,
          ((i.compile env).rename (mapped f)).outcome u n = some y' ∧ HEq y' (t (i.compile env).def.1 (mapped f i.def.2)) := by
        rw [← ren]
        refine ⟨y, v, ?_⟩
        rw [← e, w]
      obtain ⟨m, trap | ⟨x, vx, r⟩⟩ := ChoiceInst.outcome_rename (readsOn_env ok env) reads n v'
      · exact ⟨m, .inl trap⟩
      exact ⟨m, .inr ⟨x, vx, fun b q => (by cases q; exact r), lit m x vx⟩⟩
    · cases e
  | copy b =>
    simp only [Link.claim] at e
    split at e
    · next x src =>
      split at e
      · next rel =>
        cases e
        have d := compile_def env i
        refine ⟨0, .inr ⟨_, source_value src h.consts env 0, fun b q => ?_, fun k q => ?_⟩⟩
        · cases q; rw [d]; exact h.related hr hroot rel
        · rw [d]; exact h.consts _ _ _ (constOf_mem q)
      · cases e
    · cases e
  | test b =>
    simp only [Link.claim] at e
    split at e
    · next x src =>
      split at e
      · next rel =>
        cases e
        have d := compile_def env i
        have lift := h.related hr hroot rel
        unfold FPInst.tested at src
        split at src
        · next w a e' =>
          refine ⟨0, ?_⟩
          by_cases trap : e'.traps s.env = true
          · exact .inl (ite_eq_left trap)
          · refine .inr ⟨e'.eval s.env, ite_eq_right trap, fun b q => ?_, fun _ q => (by cases q)⟩
            cases q
            exact .trans (testedInput_refines src s) lift
        · cases src
      · cases e
    · cases e
  | fold n k =>
    simp only [Link.claim] at e
    split at e
    · next c w b c' fold lit' =>
      split at e
      · next q =>
        obtain ⟨rfl, rfl⟩ := q
        cases e
        obtain ⟨j, hj, lj⟩ := Option.bind_eq_some_iff.1 lit'
        obtain ⟨u, m, y, keep, v, e⟩ := hr.2 k j hj
        obtain ⟨dj, val⟩ := literal_value lj env u m
        refine ⟨n, .inr ⟨_, folded_value fold h.consts env, fun b q => ?_, fun k q => (by cases q; rfl)⟩⟩
        cases q
        have y' := val y v
        subst y'
        have d := compile_def env i
        have dj' := (compile_def env j).trans dj
        rw [dj'] at e
        rw [d, e]
        exact .refl _
      · cases e
    · cases e

theorem cast_set {q q' : Nat × Nat} (d : q = q') (x : Value q.1) (s : Regs) :
    s.set q.1 q.2 x = s.set q'.1 q'.2 (d ▸ x) := by cases d; rfl

theorem cast_refines {q q' : Nat × Nat} (d : q = q') (x : Value q.1) {t : Regs} {b : Nat} (h : Refines x (t q.1 b)) :
    Refines (d ▸ x : Value q'.1) (t q'.1 b) := by cases d; exact h

theorem cast_const {q q' : Nat × Nat} (d : q = q') (x : Value q.1) {k : Nat} (h : x = constVal q.1 k) :
    (d ▸ x : Value q'.1) = constVal q'.1 k := by cases d; exact h

theorem matchRun_sound {env : FPEnv} {T : Table} {z t : Regs} (hr : Ran env T.new z t) (hroot : RootsAt T.root t) :
    ∀ {A : List FPInst} {ls : List Link} {S S' : Linked} {s : Regs}, (∀ i ∈ A, i.def ∈ T.old) → S.Holds T z s t →
      matchRun T A ls S = some S' → matchedOld A ls = matchedNew T.new A ls →
      Runs (compileAll env A) s none ∨ ∃ s', Runs (compileAll env A) s (some s') ∧ S'.Holds T z s' t
  | [], _, _, _, s, _, h, e, _ => by cases e; exact .inr ⟨s, .nil s, h⟩
  | i :: A, ls, S, S', s, mem, h, e, same => by
    simp only [matchRun] at e
    split at e
    · cases e
    · next fresh =>
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, not_or, not_exists, not_and] at fresh
      split at e
      · cases e
      · next y c claim =>
        have here : ∀ k f, ls.headD .skip = .same k f → T.new[k]? = some (i.rename (mapped f)) := by
          intro k f q
          cases ls with
          | nil => cases q
          | cons l ls =>
            have q : l = .same k f := q
            subst q
            simp only [matchedOld, matchedNew, List.cons.injEq] at same
            exact same.1.symm
        have rest : matchedOld A ls.tail = matchedNew T.new A ls.tail := by
          cases ls with
          | nil => cases A <;> rfl
          | cons l ls => cases l <;> first | exact same | exact (List.cons.inj same).2
        have d := compile_def env i
        obtain ⟨n, trap | ⟨x, v, hy, hc⟩⟩ := claim_sound h hr hroot claim here
        · exact .inl (.trap (n := n) (by rw [ChoiceInst.run_outcome, trap]; rfl))
        · have step : (i.compile env).run s n = some (s.set i.def.1 i.def.2 (d ▸ x)) := by
            rw [ChoiceInst.run_outcome, v]; exact congrArg some (cast_set d x s)
          have next : (Linked.mk ((y.map fun y => (i.def.1, i.def.2, rootOf T.root i.def.1 y)).toList ++ S.pairs)
              ((c.map fun c => (i.def.1, i.def.2, c)).toList ++ S.consts)).Holds T z (s.set i.def.1 i.def.2 (d ▸ x)) t := by
            refine ⟨fun w a b m => ?_, fun w a k m => ?_, fun one w a m => ?_⟩
            · rcases List.mem_append.1 m with m | m
              · simp only [Option.mem_toList, Option.map_eq_some_iff] at m
                obtain ⟨b, e', q⟩ := m
                cases e'
                cases q
                rw [Regs.set_same, hroot.root]
                exact cast_refines d x (hy b rfl)
              · rw [Regs.set_other]
                · exact h.pairs _ _ _ m
                · rintro ⟨rfl, rfl⟩; exact fresh.1 _ m rfl rfl
            · rcases List.mem_append.1 m with m | m
              · simp only [Option.mem_toList, Option.map_eq_some_iff] at m
                obtain ⟨b, e', q⟩ := m
                cases e'
                cases q
                rw [Regs.set_same]
                exact cast_const d x (hc _ rfl)
              · rw [Regs.set_other]
                · exact h.consts _ _ _ m
                · rintro ⟨rfl, rfl⟩; exact fresh.2 _ m rfl rfl
            · rw [Regs.set_other]
              · exact h.entry one _ _ m
              · rintro ⟨rfl, rfl⟩; exact m (mem i (.head _))
          rcases matchRun_sound hr hroot (fun j m => mem j (.tail _ m)) next e rest with u | ⟨s', run, done⟩
          · exact .inl (.cons step u)
          · exact .inr ⟨s', .cons step run, done⟩

/-- **Equal expressions.** The old function permits the new one, if each observed register has equal expressions. -/
theorem refines_of_match {tag : String} {obs : List (Nat × Nat)} {A B : List FPInst}
    {da : A.all FPInst.direct = true} {db : B.all FPInst.direct = true} (ls : List Link)
    (ok : matchOK obs A B ls = true) (same : matchedOld A ls = matchedNew B A ls) :
    (oneBlock tag obs A da).Refines (oneBlock tag obs B db) := by
  simp only [matchOK, Bool.and_eq_true] at ok
  obtain ⟨single, ok⟩ := ok
  split at ok
  · next S run =>
    refine refines_of_entry fun env s ns => ?_
    obtain ⟨t, et, hr⟩ := ran single (runs_fpRun.2 ⟨ns, rfl⟩ : Runs (compileAll env B) s (fpRun env B ns s))
    have hroot : RootsAt (Table.of A B).root t := roots_hold hr fun _ _ _ m => by cases m
    have start : Linked.Holds {} (Table.of A B) s s t :=
      ⟨fun _ _ _ m => (by cases m), fun _ _ _ m => (by cases m), fun _ _ _ _ => rfl⟩
    rcases matchRun_sound (T := .of A B) hr hroot (fun i m => List.mem_map.2 ⟨i, m, rfl⟩) start run same with
      u | ⟨s', r, done⟩
    · obtain ⟨ms, e⟩ := runs_fpRun.1 u
      exact ⟨ms, .inl e⟩
    · obtain ⟨ms, e⟩ := runs_fpRun.1 r
      exact ⟨ms, .inr ⟨s', t, e, et, fun o m => done.related hr hroot (List.all_eq_true.1 ok o m)⟩⟩
  · cases ok

/-! ## All variants of the new function -/

/-- One selection of the old side and the links, for each variant of the new side. -/
abbrev Certificates := List (List FPFix × List Link)

def matchesOK (obs : List (Nat × Nat)) (A : List FPInst) : List (List FPInst) → Certificates → Bool
  | [], [] => true
  | B :: Bs, (cs, ls) :: C => matchOK obs (fixInsts A cs) B ls && (fixInsts A cs).all FPInst.direct && B.all FPInst.direct &&
      matchesOK obs A Bs C
  | _, _ => false

def allOld (A : List FPInst) (C : Certificates) : List (List (Option FPInst)) :=
  C.map fun c => matchedOld (fixInsts A c.1) c.2

def allNew (A : List FPInst) : List (List FPInst) → Certificates → List (List (Option FPInst))
  | B :: Bs, (cs, ls) :: C => matchedNew B (fixInsts A cs) ls :: allNew A Bs C
  | _, _ => []

theorem permitted_of_matches {tag : String} {obs : List (Nat × Nat)} {A : List FPInst} : ∀ {Bs : List (List FPInst)}
    {C : Certificates}, matchesOK obs A Bs C = true → allOld A C = allNew A Bs C →
    Permitted (fun _ => True) tag obs A Bs
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by cases h
  | B :: Bs, (cs, ls) :: C, h, same => by
    simp only [matchesOK, Bool.and_eq_true] at h
    simp only [allOld, List.map_cons, allNew, List.cons.injEq] at same
    exact .cons cs rfl (da := h.1.1.2) (db := h.1.2) (refines_of_match ls h.1.1.1 same.1) (permitted_of_matches h.2 same.2)

/-- **The claim of a generated file.** `C` has the selections and the links. `GMIR/Permit.lean` shows that a flag
permits each rewrite of the old function. -/
theorem refines_of_matches {tag : String} {obs : List (Nat × Nat)} {A B : List FPInst}
    {da : A.all FPInst.direct = true} {db : B.all FPInst.direct = true} (bs : List Bool) (C : Certificates)
    (ok : matchesOK obs A (variants B bs) C = true) (same : allOld A C = allNew A (variants B bs) C) :
    (oneBlock tag obs A da).Refines (oneBlock tag obs B db) :=
  refines_of_variants bs (permitted_of_matches ok same)

theorem FPProgram.Refines.transOn {P : Regs → Prop} {a b c : FPProgram} (h : a.Refines b) (g : b.RefinesOn c P) :
    a.RefinesOn c P := fun env =>
  BehaviorRefines.trans (Ma := (a.at env).machine) (Mb := (b.at env).machine) (Mc := (c.at env).machine)
    (R := ObsRefines) (R' := ObsRefines) (Q := ObsRefines) (fun _ _ _ => ObsRefines.trans)
    (fun z _ => h env z trivial) (g env)

end GMIR
