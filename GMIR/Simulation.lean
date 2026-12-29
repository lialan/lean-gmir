import GMIR.Mono

/-!
Composition of a function-level result for two block-aligned GMIR programs.

Each program point has a relation `Rel` between the two register files. A
proof is a tree of the lemmas below. Each lemma has a side condition that the
kernel decides (`... = true`), so no step trusts the search that proposed it.

* `InstsSim.same`    the same monotone instructions on both sides
* `InstsSim.oldOnly`, `InstsSim.newOnly`  an instruction on one side only
* `InstsSim.region`  a changed region, from one local `Rule.Valid`
* `InstsSim.flipRegion`  a changed region that also gives the complement of a branch condition
* `InstsSim.append`, `InstsSim.weaken`  sequence and relation implication
* `BlockSim.mk`      terminator, branch agreement and the PHIs of each edge
* `Program.refines_of_blocks`  the function result, by `behaviorRefines_of_lockstep`

A relation is used only on the pairs that it lists. `Refines` is not an
equivalence and is never closed transitively.
-/

namespace GMIR
open RegionCore

/-- The relation between both register files at one program point.
    * `kill`: a bit set of register ids without a claim, as a number: the kernel
      tests a bit in constant time, so a check does not grow with the function. Every other register of the
      old side is refined by the register of the same name on the new side.
    * `pairs`: `(w, old, new)`, the old register is refined by the new one.
    * `oldConst`, `newConst`: `(w, id, n)`, the register holds the defined value `n`.
    * `flips`: `(old, new)`, the new `i1` register refines the complement of the old one.
      Only a branch with exchanged successors reads such a claim. -/
structure Rel where
  kill : Nat := 0
  pairs : List (Nat × Nat × Nat) := []
  oldConst : List (Nat × Nat × Nat) := []
  newConst : List (Nat × Nat × Nat) := []
  flips : List (Nat × Nat) := []

/-- The complement of an `i1` value. The complement of poison is poison. -/
def flip (x : Value 1) : Value 1 := Op.xor.eval x (.val 1)

theorem flip_mono {x y : Value 1} (h : Refines x y) : Refines (flip x) (flip y) := by
  cases x with
  | poison => trivial
  | val a => rw [h.eq_of_val]; exact .refl _

/-- The kill set that holds the listed register ids. -/
def killSet (ids : List Nat) : Nat := ids.foldl (fun m i => m ||| 1 <<< i) 0

def constVal (w n : Nat) : Value w := .val (BitVec.ofNat w n)

structure Rel.Holds (D : Rel) (so sn : Regs) : Prop where
  free : ∀ w i, D.kill.testBit i = false → Refines (so w i) (sn w i)
  pairs : ∀ w a b, (w, a, b) ∈ D.pairs → Refines (so w a) (sn w b)
  oldConst : ∀ w i n, (w, i, n) ∈ D.oldConst → so w i = constVal w n
  newConst : ∀ w i n, (w, i, n) ∈ D.newConst → sn w i = constVal w n
  flips : ∀ a b, (a, b) ∈ D.flips → Refines (flip (so 1 a)) (sn 1 b)

/-- The old register `a` is refined by the new register `b`: a listed pair, or
    one name that is not killed. -/
def Rel.related (D : Rel) (w a b : Nat) : Bool :=
  decide ((w, a, b) ∈ D.pairs) || (a == b && !D.kill.testBit a)

theorem Rel.Holds.related {D : Rel} {so sn : Regs} (h : D.Holds so sn) {w a b : Nat}
    (r : D.related w a b = true) : Refines (so w a) (sn w b) := by
  simp only [Rel.related, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at r
  rcases r with p | ⟨rfl, k⟩
  · exact h.pairs w a b p
  · exact h.free w a k

/-- Register pairs normally retain their order across a step. When the
survivors form a sublist, avoid searching the old relation for each pair. -/
def Rel.keeps (D : Rel) (ps : List (Nat × Nat × Nat)) : Bool :=
  ps.isSublist D.pairs || ps.all fun p => D.related p.1 p.2.1 p.2.2

theorem Rel.keeps_eq (D : Rel) (ps : List (Nat × Nat × Nat)) :
    D.keeps ps = ps.all (fun p => D.related p.1 p.2.1 p.2.2) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Rel.keeps, Bool.or_eq_true, List.isSublist_iff_sublist, List.all_eq_true]
  refine ⟨fun h => h.elim ?_ id, Or.inr⟩
  intro sub p m
  simp [Rel.related, sub.subset m]

/-- The frame condition of one step. `wo` and `wn` are the registers that the
    old and the new side can write. `outs`, `co` and `cn` are the claims that
    the step itself establishes, and `fs` are its complements. Every other claim
    of `D'` must come from `D` and must not mention a written register. -/
def frameOK (D : Rel) (wo wn : List (Nat × Nat)) (outs : List (Nat × Nat × Nat))
    (co cn : List (Nat × Nat × Nat)) (D' : Rel) (fs : List (Nat × Nat) := []) : Bool :=
  (D.kill &&& D'.kill == D.kill) &&
  (wo ++ wn).all (fun k => D'.kill.testBit k.2 || decide ((k.1, k.2, k.2) ∈ outs)) &&
  (let kept := D'.pairs.filter fun p => !outs.contains p
   D.keeps kept && kept.all fun p => !wo.contains (p.1, p.2.1) && !wn.contains (p.1, p.2.2)) &&
  D'.oldConst.all (fun c => decide (c ∈ co) ||
    (decide (c ∈ D.oldConst) && !decide ((c.1, c.2.1) ∈ wo))) &&
  D'.newConst.all (fun c => decide (c ∈ cn) ||
    (decide (c ∈ D.newConst) && !decide ((c.1, c.2.1) ∈ wn))) &&
  D'.flips.all (fun p => decide (p ∈ fs) ||
    (decide (p ∈ D.flips) && !decide ((1, p.1) ∈ wo) && !decide ((1, p.2) ∈ wn)))

theorem Rel.Holds.frame {D D' : Rel} {so sn to tn : Regs} {wo wn : List (Nat × Nat)}
    {outs co cn : List (Nat × Nat × Nat)} {fs : List (Nat × Nat)} (h : D.Holds so sn)
    (ok : frameOK D wo wn outs co cn D' fs = true)
    (keepO : ∀ w i, (w, i) ∉ wo → to w i = so w i)
    (keepN : ∀ w i, (w, i) ∉ wn → tn w i = sn w i)
    (hout : ∀ w a b, (w, a, b) ∈ outs → Refines (to w a) (tn w b))
    (hco : ∀ w i n, (w, i, n) ∈ co → to w i = constVal w n)
    (hcn : ∀ w i n, (w, i, n) ∈ cn → tn w i = constVal w n)
    (hf : ∀ a b, (a, b) ∈ fs → Refines (flip (to 1 a)) (tn 1 b) := by simp) : D'.Holds to tn := by
  simp only [frameOK, Rel.keeps_eq, List.mem_filter, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, List.mem_append] at ok
  obtain ⟨⟨⟨⟨⟨hs, hk⟩, hp⟩, ho⟩, hn⟩, hfl⟩ := ok
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w i nk
    by_cases o : (w, i, i) ∈ outs
    · exact hout w i i o
    · have a : D.kill.testBit i = false := by
        have t := Nat.testBit_and D.kill D'.kill i
        rw [beq_iff_eq.mp hs, nk, Bool.and_false] at t
        exact t
      have b : (w, i) ∉ wo := fun m => (hk (w, i) (.inl m)).elim (by simp [nk]) o
      have c : (w, i) ∉ wn := fun m => (hk (w, i) (.inr m)).elim (by simp [nk]) o
      rw [keepO w i b, keepN w i c]
      exact h.free w i a
  · intro w a b m
    by_cases o : (w, a, b) ∈ outs
    · exact hout w a b o
    · have r := hp.1 (w, a, b) (by simp [m, o])
      obtain ⟨x, y⟩ := hp.2 (w, a, b) (by simp [m, o])
      rw [keepO w a (by simpa using x), keepN w b (by simpa using y)]
      exact h.related r
  · intro w i n m
    rcases ho (w, i, n) m with o | ⟨r, x⟩
    · exact hco w i n o
    · rw [keepO w i x]
      exact h.oldConst w i n r
  · intro w i n m
    rcases hn (w, i, n) m with o | ⟨r, x⟩
    · exact hcn w i n o
    · rw [keepN w i x]
      exact h.newConst w i n r
  · intro a b m
    rcases hfl (a, b) m with o | ⟨⟨r, x⟩, y⟩
    · exact hf a b o
    · rw [keepO 1 a x, keepN 1 b y]
      exact h.flips a b r

/-- `D` implies `D'`. -/
def Rel.implies (D D' : Rel) : Bool := frameOK D [] [] [] [] [] D'

theorem Rel.Holds.weaken {D D' : Rel} {so sn : Regs} (h : D.Holds so sn)
    (ok : D.implies D' = true) : D'.Holds so sn :=
  h.frame ok (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by simp) (by simp) (by simp)

/-- The relation at the function entry. Both sides start from one register file. -/
def Rel.entryOK (D : Rel) : Bool :=
  D.pairs.all (fun p => p.2.1 == p.2.2) && D.oldConst.isEmpty && D.newConst.isEmpty && D.flips.isEmpty

theorem Rel.holds_entry {D : Rel} (ok : D.entryOK = true) (z : Regs) : D.Holds z z := by
  simp only [Rel.entryOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.isEmpty_iff] at ok
  obtain ⟨⟨⟨p, o⟩, n⟩, f⟩ := ok
  refine ⟨fun _ _ _ => .refl _, ?_, ?_, ?_, ?_⟩
  · intro w a b m
    have := p (w, a, b) m
    simp only at this
    subst this
    exact .refl _
  · intro w i n m; rw [o] at m; cases m
  · intro w i k m; rw [n] at m; cases m
  · intro a b m; rw [f] at m; cases m

/-! Instruction sequences -/

/-- If the old instructions finish, the new instructions finish and `D'` holds. -/
def InstsSim (D : Rel) (A B : List Inst) (D' : Rel) : Prop :=
  ∀ so sn, D.Holds so sn → ∀ to, execInsts A so = some to →
    ∃ tn, execInsts B sn = some tn ∧ D'.Holds to tn

theorem execInsts_append (A B : List Inst) (s : Regs) :
    execInsts (A ++ B) s = (execInsts A s).bind (execInsts B) := by
  induction A generalizing s with
  | nil => rfl
  | cons i A ih =>
    simp only [List.cons_append, execInsts]
    cases i.exec s with
    | none => rfl
    | some t => exact ih t

theorem InstsSim.nil (D : Rel) : InstsSim D [] [] D :=
  fun _ sn h _ e => ⟨sn, rfl, by cases e; exact h⟩

theorem InstsSim.append {D D₁ D₂ : Rel} {A B A' B' : List Inst}
    (h : InstsSim D A B D₁) (g : InstsSim D₁ A' B' D₂) : InstsSim D (A ++ A') (B ++ B') D₂ := by
  intro so sn hd to e
  rw [execInsts_append] at e
  cases ea : execInsts A so with
  | none => rw [ea] at e; cases e
  | some mo =>
    rw [ea] at e
    obtain ⟨mn, eb, hm⟩ := h so sn hd mo ea
    obtain ⟨tn, eb', ht⟩ := g mo mn hm to e
    exact ⟨tn, by rw [execInsts_append, eb]; exact eb', ht⟩

theorem InstsSim.weaken {D D₁ D₂ : Rel} {A B : List Inst} (h : InstsSim D A B D₁)
    (ok : D₁.implies D₂ = true) : InstsSim D A B D₂ := by
  intro so sn hd to e
  obtain ⟨tn, eb, ht⟩ := h so sn hd to e
  exact ⟨tn, eb, ht.weaken ok⟩

theorem InstsSim.strengthen {D D₀ D₁ : Rel} {A B : List Inst} (ok : D.implies D₀ = true)
    (h : InstsSim D₀ A B D₁) : InstsSim D A B D₁ :=
  fun so sn hd to e => h so sn (hd.weaken ok) to e

/-- An instruction that loads a literal establishes a constant fact. -/
def Inst.lit (i : Inst) : List (Nat × Nat × Nat) :=
  match i.e with
  | .lit x => [(i.w, i.dst, x.toNat)]
  | _ => []

theorem Inst.lit_spec (i : Inst) (s : Regs) (e : Env) :
    ∀ w r n, (w, r, n) ∈ i.lit → (s.set i.w i.dst (i.e.eval e)) w r = constVal w n := by
  intro w r n m
  obtain ⟨iw, dst, x⟩ := i
  cases x <;> simp only [Inst.lit, List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at m
  obtain ⟨rfl, rfl, rfl⟩ := m
  simp [Expr.eval, constVal]

def Inst.def (i : Inst) : Nat × Nat := (i.w, i.dst)

theorem Inst.keep (i : Inst) (s : Regs) (x : Value i.w) (w r : Nat) (h : (w, r) ∉ [i.def]) :
    s.set i.w i.dst x w r = s w r := by
  apply Regs.set_other
  intro ⟨a, b⟩
  apply h
  simp [Inst.def, a, b]

/-- The registers that `D` relates under one name. -/
def Rel.ok (D : Rel) : Nat → Nat → Bool := fun w r => D.related w r r

theorem Rel.Holds.env {D : Rel} {so sn : Regs} (h : D.Holds so sn) :
    EnvRefines D.ok so.env sn.env := fun _ _ r => h.related r

/-- One instruction that both sides execute. -/
def sameOK (D : Rel) (i : Inst) (D' : Rel) : Bool :=
  i.e.monoOn D.ok && frameOK D [i.def] [i.def] [(i.w, i.dst, i.dst)] i.lit i.lit D'

theorem InstsSim.step {D D' : Rel} {i : Inst} (ok : sameOK D i D' = true) :
    InstsSim D [i] [i] D' := by
  simp only [sameOK, Bool.and_eq_true] at ok
  intro so sn hd to e
  simp only [execInsts, Inst.exec] at e ⊢
  by_cases t : i.e.traps so.env = true
  · simp [t] at e
  · simp only [t] at e
    have t' := Expr.traps_mono hd.env i.e ok.1 (by simpa using t)
    simp only [t', Bool.false_eq_true, ite_false]
    cases e
    refine ⟨_, rfl, hd.frame ok.2 (Inst.keep i so _) (Inst.keep i sn _) ?_
      (Inst.lit_spec i so _) (Inst.lit_spec i sn _)⟩
    intro w a b m
    simp only [List.mem_singleton, Prod.mk.injEq] at m
    obtain ⟨rfl, rfl, rfl⟩ := m
    simp only [Regs.set_same]
    exact Expr.eval_mono hd.env i.e ok.1

/-- A chunk of shared instructions that leaves the relation unchanged. This is
    the check of the common context: linear in the chunk, for a fixed `D`. -/
def chunkOK (D : Rel) (c : List Inst) : Bool := c.all fun i => sameOK D i D

theorem InstsSim.same {D : Rel} {c : List Inst} (ok : chunkOK D c = true) : InstsSim D c c D := by
  induction c with
  | nil => exact .nil D
  | cons i c ih =>
    simp only [chunkOK, List.all_cons, Bool.and_eq_true] at ok
    exact (InstsSim.step ok.1).append (ih ok.2)

/-- Only an instruction that can trap needs the old side as a witness. -/
def Expr.canTrap : {w : Nat} → Expr w → Bool
  | _, .division .. => true
  | _, .fix op _ _ ub .. => op.div || ub
  | _, .field _ ub .. => ub
  | _, .requireBit _ a => a.canTrap
  | _, _ => false

theorem Expr.traps_of_not_canTrap {w : Nat} (x : Expr w) (e : Env) (h : x.canTrap = false) :
    x.traps e = false := by
  cases x
  case requireBit c a =>
    simp only [Expr.canTrap] at h
    simp only [Expr.traps]
    exact Expr.traps_of_not_canTrap a e h
  case fix | field =>
    simp only [Expr.canTrap] at h
    simp only [Expr.traps, h, Bool.false_and]
  all_goals first | rfl | simp [Expr.canTrap] at h

/-- An instruction of the old side only. The new side waits. -/
def oldOnlyOK (D : Rel) (i : Inst) (D' : Rel) : Bool :=
  frameOK D [i.def] [] [] i.lit [] D'

theorem InstsSim.oldOnly {D D' : Rel} {i : Inst} (ok : oldOnlyOK D i D' = true) :
    InstsSim D [i] [] D' := by
  intro so sn hd to e
  simp only [execInsts, Inst.exec] at e ⊢
  by_cases t : i.e.traps so.env = true
  · simp [t] at e
  · simp only [t] at e
    cases e
    exact ⟨sn, rfl, hd.frame ok (Inst.keep i so _) (fun _ _ _ => rfl) (by simp)
      (Inst.lit_spec i so _) (by simp)⟩

/-- An instruction of the new side only. It must not be able to trap. -/
def newOnlyOK (D : Rel) (i : Inst) (D' : Rel) : Bool :=
  !i.e.canTrap && frameOK D [] [i.def] [] [] i.lit D'

theorem InstsSim.newOnly {D D' : Rel} {i : Inst} (ok : newOnlyOK D i D' = true) :
    InstsSim D [] [i] D' := by
  simp only [newOnlyOK, Bool.and_eq_true, Bool.not_eq_true'] at ok
  intro so sn hd to e
  cases e
  simp only [execInsts, Inst.exec, Expr.traps_of_not_canTrap i.e sn.env ok.1,
    Bool.false_eq_true, ite_false]
  exact ⟨_, rfl, hd.frame ok.2 (fun _ _ _ => rfl) (Inst.keep i sn _) (by simp) (by simp)
    (Inst.lit_spec i sn _)⟩

/-! Changed regions -/

def Sym.set (σ : Sym) (w id : Nat) (x : Expr w) : Sym := fun w' i =>
  if h : w' = w then (if i = id then h ▸ x else σ w' i) else σ w' i

/-- Symbolic execution: the expression of each register after the instructions. -/
def symExec : List Inst → Sym → Sym
  | [], σ => σ
  | i :: rest, σ => symExec rest (σ.set i.w i.dst (i.e.subst σ))

/-- Execution without the trap test. -/
def pureExec : List Inst → Regs → Regs
  | [], s => s
  | i :: rest, s => pureExec rest (s.set i.w i.dst (i.e.eval s.env))

theorem execInsts_pure {A : List Inst} {s t : Regs} (h : execInsts A s = some t) :
    t = pureExec A s := by
  induction A generalizing s with
  | nil => cases h; rfl
  | cons i A ih =>
    simp only [execInsts, Inst.exec] at h
    by_cases c : i.e.traps s.env = true
    · simp [c] at h
    · simp only [c] at h
      exact ih h

theorem execInsts_of_noTrap {A : List Inst} (s : Regs)
    (h : A.all (fun i => !i.e.canTrap) = true) : execInsts A s = some (pureExec A s) := by
  induction A generalizing s with
  | nil => rfl
  | cons i A ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [execInsts, Inst.exec, Expr.traps_of_not_canTrap i.e s.env h.1, Bool.false_eq_true,
      ite_false, pureExec]
    exact ih _ (by simpa using h.2)

theorem pureExec_keep (A : List Inst) (s : Regs) (w r : Nat) (h : (w, r) ∉ A.map Inst.def) :
    pureExec A s w r = s w r := by
  induction A generalizing s with
  | nil => rfl
  | cons i A ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [pureExec, ih _ h.2]
    apply Regs.set_other
    intro ⟨a, b⟩
    exact h.1 (by simp [Inst.def, a, b])

theorem Inst.lit_def (i : Inst) {w r n : Nat} (m : (w, r, n) ∈ i.lit) : (w, r) = i.def := by
  obtain ⟨iw, dst, x⟩ := i
  cases x <;> simp only [Inst.lit, List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at m
  simp [Inst.def, m.1, m.2.1]

/-- The constant facts that a list of instructions establishes: each literal
    load whose register no later instruction of the list writes. -/
def litsOf : List Inst → List (Nat × Nat × Nat)
  | [] => []
  | i :: rest => (if decide (i.def ∈ rest.map Inst.def) then [] else i.lit) ++ litsOf rest

theorem pureExec_lits (A : List Inst) (s : Regs) :
    ∀ w r n, (w, r, n) ∈ litsOf A → pureExec A s w r = constVal w n := by
  induction A generalizing s with
  | nil => intro w r n m; cases m
  | cons i A ih =>
    intro w r n m
    simp only [litsOf, List.mem_append] at m
    rcases m with m | m
    · by_cases c : i.def ∈ A.map Inst.def
      · simp [c] at m
      · simp only [c, decide_false, Bool.false_eq_true, ite_false] at m
        have d := i.lit_def m
        rw [pureExec, pureExec_keep A _ w r (d ▸ c)]
        exact i.lit_spec s s.env w r n m
    · exact ih _ w r n m

/-- The environment whose facts carry no information. -/
def plainEnv (read : (w i : Nat) → Value w) : Env := ⟨read, fun _ _ => ⟨0, 0⟩⟩

/-- `σ` describes the register file `s` over the inputs `read`. -/
def Sym.Describes (σ : Sym) (read : (w i : Nat) → Value w) (s : Regs) : Prop :=
  ∀ w i, (σ w i).eval (plainEnv read) = s w i

theorem Sym.Describes.env {σ : Sym} {read : (w i : Nat) → Value w} {s : Regs}
    (h : σ.Describes read s) : Sym.env σ (plainEnv read) = s.env := by
  simp only [Sym.env, Regs.env, plainEnv]
  congr
  funext w i
  exact h w i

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

theorem Sym.Describes.set {σ : Sym} {read : (w i : Nat) → Value w} {s : Regs}
    (h : σ.Describes read s) (x : Inst) :
    (σ.set x.w x.dst (x.e.subst σ)).Describes read (s.set x.w x.dst (x.e.eval s.env)) :=
  h.put h x

theorem symExec_eval (A : List Inst) (σ : Sym) (s : Regs) (read : (w i : Nat) → Value w)
    (h : ∀ w i, (σ w i).eval (plainEnv read) = s w i) :
    ∀ w i, ((symExec A σ) w i).eval (plainEnv read) = pureExec A s w i := by
  induction A generalizing σ s with
  | nil => exact h
  | cons x A ih => exact ih _ _ (Sym.Describes.set h x)

/-- The value of a literal. Each other expression has no known value. -/
def Expr.known : {w : Nat} → Expr w → Value w
  | _, .lit x => .val x
  | _, _ => .poison

theorem Expr.known_refines {w : Nat} (x : Expr w) (e : Env) : Refines x.known (x.eval e) := by
  cases x <;> first | exact Refines.refl (.val _) | trivial

/-- The instruction traps for no input. Its divisor, if it has one, is a known
    literal that is not zero, and not minus one for a signed division. A `false`
    says nothing: a divisor that is not a literal needs the old side as a witness. -/
def Expr.safeAt (σ : Sym) : {w : Nat} → Expr w → Bool
  | w, .division signed _ _ _ b =>
    match b.subst σ with
    | .lit y => y != 0 && !(signed && y == BitVec.allOnes w)
    | _ => false
  | _, .fix op scale edge ub a b up => !(op.div || ub) ||
    (op.runs scale edge (a.subst σ).known (b.subst σ).known (up.subst σ).known).isOne
  | w, .field _ ub _ o k => !ub || fieldRuns w (o.subst σ).known (k.subst σ).known
  | _, .requireBit _ a => a.safeAt σ
  | _, _ => true

theorem Expr.safeAt_spec {σ : Sym} {read : (w i : Nat) → Value w} {s : Regs}
    (h : σ.Describes read s) {w : Nat} (x : Expr w) (ok : x.safeAt σ = true) :
    x.traps s.env = false := by
  cases x
  case requireBit c a =>
    simp only [Expr.safeAt] at ok
    simp only [Expr.traps]
    exact Expr.safeAt_spec h a ok
  case fix op scale edge ub up a b =>
    have known : ∀ {v : Nat} (x : Expr v), Refines (x.subst σ).known (x.eval s.env) := fun x => by
      rw [← h.env, ← Expr.eval_subst]; exact Expr.known_refines _ _
    simp only [Expr.safeAt, Bool.or_eq_true, Bool.not_eq_true'] at ok
    simp only [Expr.traps, Bool.and_eq_false_iff, Bool.not_eq_false']
    exact ok.imp id (Value.isOne_mono (op.runs_mono scale edge (known a) (known b) (known up)))
  case field signed ub a o k =>
    have known : ∀ {v : Nat} (x : Expr v), Refines (x.subst σ).known (x.eval s.env) := fun x => by
      rw [← h.env, ← Expr.eval_subst]; exact Expr.known_refines _ _
    simp only [Expr.safeAt, Bool.or_eq_true, Bool.not_eq_true'] at ok
    simp only [Expr.traps, Bool.and_eq_false_iff, Bool.not_eq_false']
    exact ok.imp id (fieldRuns_mono (known _) (known _))
  case division signed paired rem a b =>
    have v := Expr.eval_subst σ (plainEnv read) b
    rw [h.env] at v
    simp only [Expr.safeAt] at ok
    split at ok
    · rename_i y e
      rw [e] at v
      simp only [Expr.eval] at v
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at ok
      have nz : (y == 0) = false := by simpa using ok.1
      simp only [Expr.traps, ← v, nz, ok.2, Bool.false_and, Bool.or_false]
    · cases ok
  all_goals rfl

/-- No instruction of the list traps, from the symbolic state `σ`. -/
def instsSafe : List Inst → Sym → Bool
  | [], _ => true
  | i :: rest, σ => i.e.safeAt σ && instsSafe rest (σ.set i.w i.dst (i.e.subst σ))

theorem execInsts_of_safe {A : List Inst} {σ : Sym} {read : (w i : Nat) → Value w} {s : Regs}
    (h : σ.Describes read s) (ok : instsSafe A σ = true) : execInsts A s = some (pureExec A s) := by
  induction A generalizing σ s with
  | nil => rfl
  | cons i A ih =>
    simp only [instsSafe, Bool.and_eq_true] at ok
    simp only [execInsts, Inst.exec, Expr.safeAt_spec h i.e ok.1, Bool.false_eq_true, ite_false,
      pureExec]
    exact ih (h.set i) ok.2

/-- The position of a register among the region inputs. -/
def findSlot (key : Nat × Nat) : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | r :: rs, k => if r = key then some k else findSlot key rs (k+1)

theorem findSlot_get {key : Nat × Nat} {rs : List (Nat × Nat)} {k j : Nat}
    (h : findSlot key rs k = some j) : k ≤ j ∧ rs[j-k]? = some key := by
  induction rs generalizing k with
  | nil => cases h
  | cons r rs ih =>
    simp only [findSlot] at h
    by_cases e : r = key
    · simp only [e, ite_true, Option.some.injEq] at h
      subst h
      simp [e]
    · simp only [e, ite_false] at h
      obtain ⟨le, g⟩ := ih h
      refine ⟨by omega, ?_⟩
      have : j - k = (j - (k+1)) + 1 := by omega
      rw [this, List.getElem?_cons_succ]
      exact g

def findConst (w i : Nat) : List (Nat × Nat × Nat) → Option Nat
  | [] => none
  | c :: cs => if c.1 = w ∧ c.2.1 = i then some c.2.2 else findConst w i cs

theorem findConst_mem {w i n : Nat} {cs : List (Nat × Nat × Nat)}
    (h : findConst w i cs = some n) : (w, i, n) ∈ cs := by
  induction cs with
  | nil => cases h
  | cons c cs ih =>
    simp only [findConst] at h
    by_cases e : c.1 = w ∧ c.2.1 = i
    · simp only [e, and_self, ite_true, Option.some.injEq] at h
      obtain ⟨a, b⟩ := e
      subst a b h
      simp
    · simp only [e, ite_false] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- The symbolic state at the region entry. A register with a constant fact is
    its literal. A region input is the input of its position. Any other
    register is an input beyond the declared ones. -/
def initSym (regs : List (Nat × Nat)) (consts : List (Nat × Nat × Nat)) : Sym := fun w i =>
  match findConst w i consts with
  | some n => .lit (BitVec.ofNat w n)
  | none =>
    match findSlot (w, i) regs 0 with
    | some k => .input k
    | none => .input (regs.length + i)

/-- The rule environment of one side: input `k` is the register at position `k`. -/
def initRead (regs : List (Nat × Nat)) (s : Regs) : (w j : Nat) → Value w := fun w j =>
  match regs[j]? with
  | some r => s w r.2
  | none => s w (j - regs.length)

theorem initSym_eval (regs : List (Nat × Nat)) (consts : List (Nat × Nat × Nat)) (s : Regs)
    (hc : ∀ w i n, (w, i, n) ∈ consts → s w i = constVal w n) :
    ∀ w i, (initSym regs consts w i).eval (plainEnv (initRead regs s)) = s w i := by
  intro w i
  unfold initSym
  cases c : findConst w i consts with
  | some n =>
    simp only [Expr.eval]
    exact (hc w i n (findConst_mem c)).symm
  | none =>
    cases f : findSlot (w, i) regs 0 with
    | some k =>
      simp only [Expr.eval, plainEnv, initRead]
      have := (findSlot_get f).2
      simp only [Nat.sub_zero] at this
      rw [this]
    | none =>
      simp only [Expr.eval, plainEnv, initRead]
      have : regs[regs.length + i]? = none := by simp
      rw [this]
      simp

/-- The local statement of a changed region, built from the instructions of
    the two programs. `ins` lists width, old register and new register of each
    input. `outs` does the same for each output. -/
def regionRule (A B : List Inst) (ins : List (Nat × Nat × Nat))
    (ca cb : List (Nat × Nat × Nat)) (outs : List (Nat × Nat × Nat)) : Rule where
  inputs := ins.map (·.1)
  guard := .always
  outputs := outs.map fun o =>
    ⟨o.1, symExec A (initSym (ins.map fun x => (x.1, x.2.1)) ca) o.1 o.2.1,
          symExec B (initSym (ins.map fun x => (x.1, x.2.2)) cb) o.1 o.2.2⟩

def subsetOf (a b : List (Nat × Nat × Nat)) : Bool := a.all fun x => decide (x ∈ b)

/-- Input `j` may be read at the width that `ins` declares. -/
def inputOK (ins : List (Nat × Nat × Nat)) : Nat → Nat → Bool := fun w j =>
  match ins[j]? with
  | some x => x.1 == w
  | none => false

def regionOK (D : Rel) (A B : List Inst) (ins ca cb outs : List (Nat × Nat × Nat))
    (D' : Rel) : Bool :=
  ins.all (fun x => D.related x.1 x.2.1 x.2.2) &&
  subsetOf ca D.oldConst && subsetOf cb D.newConst &&
  instsSafe B (initSym (ins.map fun x => (x.1, x.2.2)) cb) &&
  outs.all (fun o =>
    (symExec A (initSym (ins.map fun x => (x.1, x.2.1)) ca) o.1 o.2.1).monoOn (inputOK ins)) &&
  frameOK D (A.map Inst.def) (B.map Inst.def) outs (litsOf A) (litsOf B) D'

/-- The environments of the local statement of a region: its inputs on the old and on the new side. -/
def oldEnv (ins : List (Nat × Nat × Nat)) (so : Regs) : Env := plainEnv (initRead (ins.map fun x => (x.1, x.2.1)) so)
def newEnv (ins : List (Nat × Nat × Nat)) (sn : Regs) : Env := plainEnv (initRead (ins.map fun x => (x.1, x.2.2)) sn)

theorem newEnv_sound (ins : List (Nat × Nat × Nat)) (sn : Regs) : (newEnv ins sn).Sound := by
  intro w i
  refine ⟨by simp [newEnv, plainEnv], ?_⟩
  cases (newEnv ins sn).read w i <;> simp [newEnv, plainEnv]

theorem region_envs {D : Rel} {ins : List (Nat × Nat × Nat)} {so sn : Regs} (hd : D.Holds so sn)
    (hin : ∀ x ∈ ins, D.related x.1 x.2.1 x.2.2 = true) :
    EnvRefines (inputOK ins) (oldEnv ins so) (newEnv ins sn) := by
  intro w j okj
  simp only [inputOK] at okj
  simp only [oldEnv, newEnv, plainEnv, initRead, List.getElem?_map]
  cases g : ins[j]? with
  | none => simp [g] at okj
  | some x =>
    simp only [g, beq_iff_eq] at okj
    subst okj
    simp only [Option.map_some]
    exact hd.related (hin x (List.mem_of_getElem? g))

/-- The values of a region in the new environment of its local statement. The new expressions
    give the new values exactly. The old values are refined by the old expressions, because the
    old region is monotone. -/
theorem region_values {D : Rel} {A B : List Inst} {ins ca cb : List (Nat × Nat × Nat)} {so sn : Regs}
    (hd : D.Holds so sn) (hin : ∀ x ∈ ins, D.related x.1 x.2.1 x.2.2 = true)
    (hca : ∀ x ∈ ca, x ∈ D.oldConst) (hcb : ∀ x ∈ cb, x ∈ D.newConst) :
    (∀ w a, (symExec A (initSym (ins.map fun x => (x.1, x.2.1)) ca) w a).monoOn (inputOK ins) = true →
      Refines (pureExec A so w a)
        ((symExec A (initSym (ins.map fun x => (x.1, x.2.1)) ca) w a).eval (newEnv ins sn))) ∧
    ∀ w b, (symExec B (initSym (ins.map fun x => (x.1, x.2.2)) cb) w b).eval (newEnv ins sn) = pureExec B sn w b := by
  constructor
  · intro w a mono
    rw [← symExec_eval A _ so _ (initSym_eval _ ca so fun w i n c => hd.oldConst w i n (hca _ c)) w a]
    exact Expr.eval_mono (region_envs hd hin) _ mono
  · exact symExec_eval B _ sn _ (initSym_eval _ cb sn fun w i n c => hd.newConst w i n (hcb _ c))

/-- A changed region. The local theorem is used at the new environment:
    `src(old) ⊑ src(new) ⊑ dst(new)`. The first step is monotonicity of the old
    region, the second is the local `Rule.Valid`. -/
theorem InstsSim.region {D D' : Rel} {A B : List Inst} {ins ca cb outs : List (Nat × Nat × Nat)}
    (valid : (regionRule A B ins ca cb outs).Valid)
    (ok : regionOK D A B ins ca cb outs D' = true) : InstsSim D A B D' := by
  simp only [regionOK, Bool.and_eq_true, List.all_eq_true, subsetOf, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hin, hca⟩, hcb⟩, hB⟩, hmono⟩, hframe⟩ := ok
  intro so sn hd to e
  have eo := execInsts_pure e
  subst eo
  refine ⟨pureExec B sn, execInsts_of_safe (initSym_eval (ins.map fun x => (x.1, x.2.2)) cb sn
    fun w i n c => hd.newConst w i n (hcb _ c)) hB, ?_⟩
  refine hd.frame hframe (pureExec_keep A so) (pureExec_keep B sn) ?_ (pureExec_lits A so) (pureExec_lits B sn)
  intro w a b m
  obtain ⟨low, high⟩ := region_values (A := A) (B := B) hd hin hca hcb
  rw [← high w b]
  exact (low w a (hmono (w, a, b) m)).trans (valid _ (newEnv_sound ins sn) rfl
    ⟨w, symExec A (initSym (ins.map fun x => (x.1, x.2.1)) ca) w a,
        symExec B (initSym (ins.map fun x => (x.1, x.2.2)) cb) w b⟩ (List.mem_map.2 ⟨(w, a, b), m, rfl⟩))

/-! A region can also give the complement of a branch condition. An output with the mark `true`
    states that the new `i1` register refines the complement of the old one. -/

def flipOutput (σo σn : Sym) (o : Bool × Nat × Nat × Nat) : Output :=
  if o.1 then ⟨1, .bin .xor (σo 1 o.2.2.1) (.lit 1#1), σn 1 o.2.2.2⟩
  else ⟨o.2.1, σo o.2.1 o.2.2.1, σn o.2.1 o.2.2.2⟩

/-- `regionRule` with marked outputs. The order is the order of the local certificate. -/
def flipRule (A B : List Inst) (ins : List (Nat × Nat × Nat))
    (ca cb : List (Nat × Nat × Nat)) (outs : List (Bool × Nat × Nat × Nat)) : Rule where
  inputs := ins.map (·.1)
  guard := .always
  outputs := outs.map (flipOutput (symExec A (initSym (ins.map fun x => (x.1, x.2.1)) ca))
    (symExec B (initSym (ins.map fun x => (x.1, x.2.2)) cb)))

def plainOuts (outs : List (Bool × Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  outs.filterMap fun o => if o.1 then none else some o.2

def flipOuts (outs : List (Bool × Nat × Nat × Nat)) : List (Nat × Nat) :=
  outs.filterMap fun o => if o.1 then some o.2.2 else none

theorem of_plainOuts {outs : List (Bool × Nat × Nat × Nat)} {x : Nat × Nat × Nat}
    (m : x ∈ plainOuts outs) : (false, x) ∈ outs := by
  obtain ⟨⟨flag, y⟩, mem, h⟩ := List.mem_filterMap.1 m
  cases flag <;> simp at h
  subst h
  exact mem

theorem of_flipOuts {outs : List (Bool × Nat × Nat × Nat)} {x : Nat × Nat}
    (m : x ∈ flipOuts outs) : ∃ w, (true, w, x) ∈ outs := by
  obtain ⟨⟨flag, w, y⟩, mem, h⟩ := List.mem_filterMap.1 m
  cases flag <;> simp at h
  subst h
  exact ⟨w, mem⟩

def flipRegionOK (D : Rel) (A B : List Inst) (ins ca cb : List (Nat × Nat × Nat))
    (outs : List (Bool × Nat × Nat × Nat)) (D' : Rel) : Bool :=
  ins.all (fun x => D.related x.1 x.2.1 x.2.2) &&
  subsetOf ca D.oldConst && subsetOf cb D.newConst &&
  instsSafe B (initSym (ins.map fun x => (x.1, x.2.2)) cb) &&
  outs.all (fun o => (symExec A (initSym (ins.map fun x => (x.1, x.2.1)) ca)
    (if o.1 then 1 else o.2.1) o.2.2.1).monoOn (inputOK ins)) &&
  frameOK D (A.map Inst.def) (B.map Inst.def) (plainOuts outs) (litsOf A) (litsOf B) D' (flipOuts outs)

/-- The marked outputs of a region step, from the outputs of its local statement in one environment. -/
theorem flip_outputs {A B : List Inst} {ins ca cb : List (Nat × Nat × Nat)}
    {outs : List (Bool × Nat × Nat × Nat)} {to tn : Regs} {e : Env}
    (low : ∀ o ∈ outs, Refines (to (if o.1 then 1 else o.2.1) o.2.2.1)
      ((symExec A (initSym (ins.map fun x => (x.1, x.2.1)) ca) (if o.1 then 1 else o.2.1) o.2.2.1).eval e))
    (high : ∀ w b, (symExec B (initSym (ins.map fun x => (x.1, x.2.2)) cb) w b).eval e = tn w b)
    (vals : ∀ o ∈ (flipRule A B ins ca cb outs).outputs, Refines (o.src.eval e) (o.dst.eval e)) :
    (∀ w a b, (w, a, b) ∈ plainOuts outs → Refines (to w a) (tn w b)) ∧
    ∀ a b, (a, b) ∈ flipOuts outs → Refines (flip (to 1 a)) (tn 1 b) := by
  constructor
  · intro w a b m
    have m := of_plainOuts m
    rw [← high w b]
    exact (low _ m).trans (vals _ (List.mem_map.2 ⟨_, m, rfl⟩))
  · intro a b m
    obtain ⟨_, m⟩ := of_flipOuts m
    rw [← high 1 b]
    exact (flip_mono (low _ m)).trans (vals _ (List.mem_map.2 ⟨_, m, rfl⟩))

theorem InstsSim.flipRegion {D D' : Rel} {A B : List Inst} {ins ca cb : List (Nat × Nat × Nat)}
    {outs : List (Bool × Nat × Nat × Nat)} (valid : (flipRule A B ins ca cb outs).Valid)
    (ok : flipRegionOK D A B ins ca cb outs D' = true) : InstsSim D A B D' := by
  simp only [flipRegionOK, Bool.and_eq_true, List.all_eq_true, subsetOf, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hin, hca⟩, hcb⟩, hB⟩, hmono⟩, hframe⟩ := ok
  intro so sn hd to e
  have eo := execInsts_pure e
  subst eo
  obtain ⟨low, high⟩ := region_values (A := A) (B := B) hd hin hca hcb
  obtain ⟨plain, flipped⟩ := flip_outputs (fun o m => low _ _ (hmono o m)) high
    (valid _ (newEnv_sound ins sn) rfl)
  refine ⟨pureExec B sn, execInsts_of_safe (initSym_eval (ins.map fun x => (x.1, x.2.2)) cb sn
    fun w i n c => hd.newConst w i n (hcb _ c)) hB, ?_⟩
  exact hd.frame hframe (pureExec_keep A so) (pureExec_keep B sn) plain (pureExec_lits A so) (pureExec_lits B sn)
    flipped

/-- A region without a complement is the ordinary rule. -/
theorem flipRule_plain (A B : List Inst) (ins ca cb outs : List (Nat × Nat × Nat)) :
    flipRule A B ins ca cb (outs.map fun o => (false, o)) = regionRule A B ins ca cb outs := by
  simp [flipRule, regionRule, flipOutput, Function.comp_def]

/-- `regionRule_keep` for a rule with marked outputs. -/
theorem flipRule_keep {A B : List Inst} {ins ca cb : List (Nat × Nat × Nat)} {o : Nat × Nat × Nat}
    {os : List (Bool × Nat × Nat × Nat)}
    (h : symExec A (initSym (ins.map fun x => (x.1, x.2.1)) ca) o.1 o.2.1 =
         symExec B (initSym (ins.map fun x => (x.1, x.2.2)) cb) o.1 o.2.2)
    (v : (flipRule A B ins ca cb os).Valid) : (flipRule A B ins ca cb ((false, o) :: os)).Valid := by
  intro e s g x hx
  simp only [flipRule, List.map_cons, List.mem_cons] at hx
  rcases hx with hx | hx
  · subst hx
    show Refines ((symExec A (initSym (ins.map fun x => (x.1, x.2.1)) ca) o.1 o.2.1).eval e)
      ((symExec B (initSym (ins.map fun x => (x.1, x.2.2)) cb) o.1 o.2.2).eval e)
    rw [h]
    exact .refl _
  · exact v e s g x hx

/-- A context instruction whose operands have different names on the two
    sides: both sides compute the same expression of the inputs. -/
theorem regionRule_refl {A B : List Inst} {ins ca cb : List (Nat × Nat × Nat)} {o : Nat × Nat × Nat}
    (h : symExec A (initSym (ins.map fun x => (x.1, x.2.1)) ca) o.1 o.2.1 =
         symExec B (initSym (ins.map fun x => (x.1, x.2.2)) cb) o.1 o.2.2) :
    (regionRule A B ins ca cb [o]).Valid := by
  intro e _ _ x hx
  simp only [regionRule, List.map_cons, List.map_nil, List.mem_singleton] at hx
  subst hx
  simp only [h]
  exact .refl _

/-- One more output that both sides compute by the same expression. The local
    certificate of a region stays valid when a shared producer joins the region. -/
theorem regionRule_keep {A B : List Inst} {ins ca cb : List (Nat × Nat × Nat)} {o : Nat × Nat × Nat}
    {os : List (Nat × Nat × Nat)}
    (h : symExec A (initSym (ins.map fun x => (x.1, x.2.1)) ca) o.1 o.2.1 =
         symExec B (initSym (ins.map fun x => (x.1, x.2.2)) cb) o.1 o.2.2)
    (v : (regionRule A B ins ca cb os).Valid) : (regionRule A B ins ca cb (o :: os)).Valid := by
  intro e s g x hx
  simp only [regionRule, List.map_cons, List.mem_cons] at hx
  rcases hx with hx | hx
  · subst hx
    simp only [h]
    exact .refl _
  · exact v e s g x hx

/-- The outputs of a certificate at the positions `ks`. Two ports of a region can have one output there. -/
theorem Rule.Valid.at {r r' : Rule} (ks : List Nat) (v : r.Valid) (guard : r'.guard = r.guard)
    (outs : r'.outputs = ks.filterMap (r.outputs[·]?)) : r'.Valid := by
  intro e s g o m
  rw [outs] at m
  obtain ⟨k, _, h⟩ := List.mem_filterMap.1 m
  exact v e s (guard ▸ g) o (List.mem_of_getElem? h)

/-! Edges, terminators and blocks -/

/-- The value that a PHI takes on one edge: a register or a literal. -/
def phiValue (D : Rel) (a b : Inst) : Bool :=
  match a.e, b.e with
  | .input x, .input y => D.related a.w x y
  | .lit x, .lit y => x.toNat == y.toNat
  | .input x, .lit y => decide ((a.w, x, y.toNat) ∈ D.oldConst)
  | .lit x, .input y => decide ((b.w, y, x.toNat) ∈ D.newConst)
  | _, _ => false

theorem phiValue_spec {D : Rel} {w : Nat} {x y : Expr w} {d d' : Nat} {so sn : Regs}
    (h : D.Holds so sn) (ok : phiValue D ⟨w, d, x⟩ ⟨w, d', y⟩ = true) :
    Refines (x.eval so.env) (y.eval sn.env) := by
  cases x <;> cases y <;> simp only [phiValue, Bool.false_eq_true] at ok
  · exact h.related ok
  · simp only [decide_eq_true_eq] at ok
    simp only [Expr.eval, Regs.env]
    rw [h.oldConst _ _ _ ok]
    simp [constVal, Refines]
  · simp only [decide_eq_true_eq] at ok
    simp only [Expr.eval, Regs.env]
    rw [h.newConst _ _ _ ok]
    simp [constVal, Refines]
  · simp only [beq_iff_eq] at ok
    simp only [Expr.eval, Refines]
    exact BitVec.eq_of_toNat_eq ok

def phisOK (D : Rel) : List Inst → List Inst → Bool
  | [], [] => true
  | a :: as, b :: bs => a.w == b.w && a.dst == b.dst && phiValue D a b && phisOK D as bs
  | _, _ => false

theorem transfer_keep (xs : List Inst) (s : Regs) (w r : Nat) (h : (w, r) ∉ xs.map Inst.def) :
    transfer xs s w r = s w r := by
  unfold transfer
  suffices g : ∀ t : Regs, (xs.foldl (fun t i => t.set i.w i.dst (i.e.eval s.env)) t) w r = t w r
    from g s
  induction xs with
  | nil => intro t; rfl
  | cons i xs ih =>
    intro t
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, ih h.2]
    apply Regs.set_other
    intro ⟨a, b⟩
    exact h.1 (by simp [Inst.def, a, b])

theorem transfer_related {D : Rel} {so sn : Regs} (h : D.Holds so sn) :
    ∀ (xs ys : List Inst), phisOK D xs ys = true → ∀ (to tn : Regs) (S : Nat → Nat → Prop),
      (∀ w r, S w r → Refines (to w r) (tn w r)) →
      ∀ w r, S w r ∨ (w, r) ∈ xs.map Inst.def →
        Refines ((xs.foldl (fun t i => t.set i.w i.dst (i.e.eval so.env)) to) w r)
                ((ys.foldl (fun t i => t.set i.w i.dst (i.e.eval sn.env)) tn) w r)
  | [], [], _, to, tn, S, hS, w, r, m => by
    rcases m with m | m
    · exact hS w r m
    · cases m
  | a :: as, b :: bs, ok, to, tn, S, hS, w, r, m => by
    simp only [phisOK, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨hw, hdst⟩, hv⟩, rest⟩ := ok
    obtain ⟨aw, ad, ae⟩ := a
    obtain ⟨bw, bd, be⟩ := b
    simp only at hw hdst
    subst hw hdst
    have v := phiValue_spec h hv
    simp only [List.foldl_cons]
    apply transfer_related h as bs rest _ _ (fun w r => S w r ∨ (w, r) = (aw, ad))
    · intro w' r' s'
      by_cases e : w' = aw ∧ r' = ad
      · obtain ⟨rfl, rfl⟩ := e
        simpa using v
      · rw [Regs.set_other _ _ _ _ _ _ e, Regs.set_other _ _ _ _ _ _ e]
        rcases s' with s' | s'
        · exact hS w' r' s'
        · simp only [Prod.mk.injEq] at s'
          exact absurd s' e
    · rcases m with m | m
      · exact .inl (.inl m)
      · simp only [List.map_cons, List.mem_cons] at m
        rcases m with m | m
        · exact .inl (.inr (by simpa [Inst.def] using m))
        · exact .inr m
  | [], _ :: _, ok, _, _, _, _, _, _, _ => by simp [phisOK] at ok
  | _ :: _, [], ok, _, _, _, _, _, _, _ => by simp [phisOK] at ok

theorem phisOK_defs {D : Rel} : ∀ {xs ys : List Inst}, phisOK D xs ys = true →
    ys.map Inst.def = xs.map Inst.def
  | [], [], _ => rfl
  | a :: as, b :: bs, ok => by
    simp only [phisOK, Bool.and_eq_true, beq_iff_eq] at ok
    simp only [List.map_cons, Inst.def, ok.1.1.1, ok.1.1.2, phisOK_defs ok.2]
  | [], _ :: _, ok => by simp [phisOK] at ok
  | _ :: _, [], ok => by simp [phisOK] at ok

/-- A parallel assignment gives each register the value of its own operand in the state before
    the edge. The order of the PHIs does not count. -/
theorem transfer_get {xs : List Inst} (s : Regs) (once : (xs.map Inst.def).Nodup) {i : Inst} (m : i ∈ xs) :
    transfer xs s i.w i.dst = i.e.eval s.env := by
  have keep : ∀ (ys : List Inst) (t : Regs) (w r : Nat), (w, r) ∉ ys.map Inst.def →
      (ys.foldl (fun t i => t.set i.w i.dst (i.e.eval s.env)) t) w r = t w r := by
    intro ys
    induction ys with
    | nil => intro t w r _; rfl
    | cons y ys ih =>
      intro t w r h
      simp only [List.map_cons, List.mem_cons, not_or] at h
      rw [List.foldl_cons, ih _ _ _ h.2, Regs.set_other]
      rintro ⟨rfl, rfl⟩
      exact h.1 rfl
  have go : ∀ (ys : List Inst) (t : Regs), (ys.map Inst.def).Nodup → i ∈ ys →
      (ys.foldl (fun t i => t.set i.w i.dst (i.e.eval s.env)) t) i.w i.dst = i.e.eval s.env := by
    intro ys
    induction ys with
    | nil => intro t _ m; cases m
    | cons y ys ih =>
      intro t once m
      simp only [List.map_cons, List.nodup_cons] at once
      rw [List.foldl_cons]
      rcases List.mem_cons.1 m with rfl | m
      · rw [keep ys _ _ _ once.1, Regs.set_same]
      · exact ih _ once.2 m
  exact go xs s once m

/-- Each pair of PHI operands related before the edge establishes a pair of
    destinations after its parallel assignment. The registers and the order
    of definitions can differ between the snapshots. -/
def phiPairs (D : Rel) (po pn : List Inst) : List (Nat × Nat × Nat) :=
  po.flatMap fun a =>
    (pn.filter fun b => a.w == b.w && phiValue D a b).map fun b => (a.w, a.dst, b.dst)

def edgeAnyOK (D : Rel) (po pn : List Inst) (D' : Rel) : Bool :=
  decide (po.map Inst.def).Nodup && decide (pn.map Inst.def).Nodup &&
  frameOK D (po.map Inst.def) (pn.map Inst.def) (phiPairs D po pn) [] [] D'

theorem edgeAny_sound {D D' : Rel} {po pn : List Inst} {so sn : Regs} (h : D.Holds so sn)
    (ok : edgeAnyOK D po pn D' = true) : D'.Holds (transfer po so) (transfer pn sn) := by
  simp only [edgeAnyOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  refine h.frame ok.2 (transfer_keep po so) (transfer_keep pn sn) ?_ (by simp) (by simp)
  intro w a b m
  simp only [phiPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
    beq_iff_eq, Prod.mk.injEq] at m
  obtain ⟨⟨iw, id, ie⟩, mi, ⟨jw, jd, je⟩, ⟨mj, rfl, v⟩, rfl, rfl, rfl⟩ := m
  have x := transfer_get so ok.1.1 mi
  have y := transfer_get sn ok.1.2 mj
  simp only at x y
  rw [x, y]
  exact phiValue_spec h v

/-- One edge: the parallel PHI assignment takes `D` to `D'`. The first test is linear and
    covers PHI lists in one order. -/
def edgeOK (D : Rel) (po pn : List Inst) (D' : Rel) : Bool :=
  (phisOK D po pn &&
    frameOK D (po.map Inst.def) (po.map Inst.def) (po.map fun i => (i.w, i.dst, i.dst)) [] [] D') ||
  edgeAnyOK D po pn D'

theorem edge_sound {D D' : Rel} {po pn : List Inst} {so sn : Regs} (h : D.Holds so sn)
    (ok : edgeOK D po pn D' = true) : D'.Holds (transfer po so) (transfer pn sn) := by
  simp only [edgeOK, Bool.or_eq_true, Bool.and_eq_true] at ok
  rcases ok with ok | ok
  rotate_left
  · exact edgeAny_sound h ok
  refine h.frame ok.2 (transfer_keep po so) ?_ ?_ (by simp) (by simp)
  · rw [← phisOK_defs ok.1]
    exact transfer_keep pn sn
  · intro w a b m
    simp only [List.mem_map, Prod.mk.injEq] at m
    obtain ⟨i, mi, rfl, rfl, rfl⟩ := m
    exact transfer_related h po pn ok.1 so sn (fun _ _ => False) (fun _ _ f => f.elim) _ _
      (.inr (List.mem_map.2 ⟨i, mi, rfl⟩))

/-- The observed registers agree in width and place, and the old one is refined by the new one. -/
def seenOK (D : Rel) : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | a :: as, b :: bs =>
    a.1 == b.1 && place a.2 == place b.2 && D.related a.1 a.2 b.2 && seenOK D as bs
  | _, _ => false

/-- `Γ` gives the relation at the entry of each block. The successors of a conditional branch can
    change places if the new condition is the complement of the old one. -/
def termOK (Γ : Nat → Rel) (D : Rel) : Jump → Jump → Bool
  | .br t po, .br t' pn => t == t' && edgeOK D po pn (Γ t)
  | .brcond c t tp f fp, .brcond c' t' tp' f' fp' =>
    (D.related 1 c c' && t == t' && f == f' && edgeOK D tp tp' (Γ t) && edgeOK D fp fp' (Γ f)) ||
    (decide ((c, c') ∈ D.flips) && t == f' && f == t' && edgeOK D tp fp' (Γ t) && edgeOK D fp tp' (Γ f))
  | .ret tag obs, .ret tag' obs' =>
    tag == tag' && seenOK D obs obs'
  | _, _ => false

/-- One block: the old result is matched by the new block. -/
def BlockSim (Γ : Nat → Rel) (D : Rel) (bo bn : Block) : Prop :=
  ∀ so sn, D.Holds so sn →
    match bo.exec so with
    | .undef => True
    | .done o => ∃ o', bn.exec sn = .done o' ∧ ObsRefines o o'
    | .next c => ∃ c', bn.exec sn = .next c' ∧ c'.pc = c.pc ∧ (Γ c.pc).Holds c.regs c'.regs

theorem seenAll_of {D : Rel} {so sn : Regs} (h : D.Holds so sn) :
    ∀ as bs : List (Nat × Nat), seenOK D as bs = true →
      SeenAll (as.map fun (w, r) => ⟨w, r, so w r⟩) (bs.map fun (w, r) => ⟨w, r, sn w r⟩)
  | [], [], _ => trivial
  | (w, a) :: as, (w', b) :: bs, ok => by
    simp only [seenOK, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨rfl, p⟩, r⟩, rest⟩ := ok
    exact ⟨⟨p, rfl, h.related r⟩, seenAll_of h as bs rest⟩
  | [], _ :: _, ok => by simp [seenOK] at ok
  | _ :: _, [], ok => by simp [seenOK] at ok

theorem term_sound {Γ : Nat → Rel} {D : Rel} {xo xn : Jump} {so sn : Regs} (h : D.Holds so sn)
    (ok : termOK Γ D xo xn = true) :
    match xo.exec so with
    | .undef => True
    | .done o => ∃ o', xn.exec sn = .done o' ∧ ObsRefines o o'
    | .next c => ∃ c', xn.exec sn = .next c' ∧ c'.pc = c.pc ∧ (Γ c.pc).Holds c.regs c'.regs := by
  cases xo <;> cases xn <;> simp only [termOK, Bool.false_eq_true] at ok
  · simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨rfl, e⟩ := ok
    exact ⟨_, rfl, rfl, edge_sound h e⟩
  · rename_i c t tp f fp c' t' tp' f' fp'
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    simp only [Jump.exec]
    rcases ok with ⟨⟨⟨⟨rc, rfl⟩, rfl⟩, et⟩, ef⟩ | ⟨⟨⟨⟨rc, rfl⟩, rfl⟩, et⟩, ef⟩
    · have r := h.related rc
      cases v : so 1 c with
      | poison => trivial
      | val x =>
        rw [v] at r
        rw [r.eq_of_val]
        by_cases one : x = 1
        · simp only [one, ite_true]
          exact ⟨_, rfl, rfl, edge_sound h et⟩
        · simp only [one, ite_false]
          exact ⟨_, rfl, rfl, edge_sound h ef⟩
    · have r := h.flips c c' rc
      cases v : so 1 c with
      | poison => trivial
      | val x =>
        rw [v] at r
        have r : Refines (.val (x ^^^ 1)) (sn 1 c') := r
        rw [r.eq_of_val]
        have two : ∀ y : BitVec 1, y = 1 ∨ y = 0 := by decide
        rcases two x with rfl | rfl
        · exact ⟨_, rfl, rfl, edge_sound h et⟩
        · exact ⟨_, rfl, rfl, edge_sound h ef⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨rfl, r⟩ := ok
    exact ⟨_, rfl, rfl, seenAll_of h _ _ r⟩

theorem BlockSim.mk {Γ : Nat → Rel} {D D' : Rel} {io inw : List Inst} {xo xn : Jump}
    (insts : InstsSim D io inw D') (term : termOK Γ D' xo xn = true) :
    BlockSim Γ D ⟨io, xo⟩ ⟨inw, xn⟩ := by
  intro so sn h
  simp only [Block.exec]
  cases e : execInsts io so with
  | none => trivial
  | some to =>
    obtain ⟨tn, en, ht⟩ := insts so sn h to e
    simp only [en]
    exact term_sound ht term

/-- All blocks, in order. Block `i` of the old program faces block `i` of the new one. -/
inductive BlocksSim (Γ : Nat → Rel) : Nat → List Block → List Block → Prop where
  | nil (i : Nat) : BlocksSim Γ i [] []
  | cons {i : Nat} {bo bn : Block} {os ns : List Block} :
    BlockSim Γ (Γ i) bo bn → BlocksSim Γ (i+1) os ns → BlocksSim Γ i (bo :: os) (bn :: ns)

/-- The head covers block `i`; the tail covers the remaining blocks starting at `i+1`.
    The invariant at each index is specific to the simulation. -/
theorem block_get_cons {α : Type} (R : Nat → α → α → Prop) {i : Nat} {o n : α} {os ns : List α}
    (head : R i o n)
    (tail : ∀ k bo, os[k]? = some bo → ∃ bn, ns[k]? = some bn ∧ R (i+1+k) bo bn) :
    ∀ k bo, (o :: os)[k]? = some bo → ∃ bn, (n :: ns)[k]? = some bn ∧ R (i+k) bo bn := by
  intro k bo e
  cases k with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at e
    subst bo
    exact ⟨_, rfl, head⟩
  | succ k =>
    rw [List.getElem?_cons_succ] at e
    rw [List.getElem?_cons_succ, show i + k.succ = i + 1 + k by omega]
    exact tail k bo e

theorem BlocksSim.get {Γ : Nat → Rel} {i : Nat} {os ns : List Block} (h : BlocksSim Γ i os ns) :
    ∀ k bo, os[k]? = some bo → ∃ bn, ns[k]? = some bn ∧ BlockSim Γ (Γ (i+k)) bo bn := by
  induction h with
  | nil => intro k bo e; simp at e
  | cons b _ ih => exact block_get_cons (fun i => BlockSim Γ (Γ i)) b ih

/-- Blocks of two lists join. Separate modules can check the parts. -/
theorem BlocksSim.append {Γ : Nat → Rel} {i : Nat} {os ns os' ns' : List Block}
    (h : BlocksSim Γ i os ns) (g : BlocksSim Γ (i + os.length) os' ns') :
    BlocksSim Γ i (os ++ os') (ns ++ ns') := by
  induction h with
  | nil => simpa using g
  | @cons j _ _ xs _ b _ ih =>
    refine .cons b (ih ?_)
    simp only [List.length_cons] at g
    have : j + 1 + xs.length = j + (xs.length + 1) := by omega
    rw [this]
    exact g

/-- The function-level theorem for the default conclusion. -/
theorem Program.refines_of_blocks {old new : Program} (Γ : Nat → Rel)
    (entry : (Γ 0).entryOK = true) (blocks : BlocksSim Γ 0 old.blocks new.blocks) :
    old.Refines new := by
  refine behaviorRefines_of_lockstep (Mo := old.machine) (Mn := new.machine)
    (V := fun c c' => c'.pc = c.pc ∧ (Γ c.pc).Holds c.regs c'.regs)
    (fun z _ => ⟨rfl, Rel.holds_entry entry z⟩) ?_
  intro c c' ⟨pc, h⟩
  simp only [Program.machine, Program.step]
  cases e : old.blocks[c.pc]? with
  | none => trivial
  | some bo =>
    obtain ⟨bn, g, sim⟩ := blocks.get c.pc bo e
    have s := sim c.regs c'.regs (by simpa using h)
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
