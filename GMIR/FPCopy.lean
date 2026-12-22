import GMIR.Facts
import GMIR.FPBlock

/-!
A separate copy of the floating-point computation of a function (Phase 2.9, C2).

`GMIR/FPLicence.lean` applies the rewrites of the flags `contract`, `reassoc` and `arcp` to this copy. The original
function stays complete, so its value flags can only test original values.

* `copy k A o` gives the operations that register `o` depends on, with new registers from number `k`. It keeps the rewrite
  flags of each operation. It removes the tests of `nnan`, `ninf` and `nneg`: the G_SELECT at the end of the tests becomes
  another name of the operation. It gives `none` if `o` depends on another integer instruction or on a choice of 2.6.
* `taint` computes which registers of a copy are poison. The choices have no effect on that (`run_tracks`).
* `copy_of_run` and `run_of_copy`: the copy has the value of the original function, or the original value is poison.
-/

namespace GMIR.Licence
open RegionCore

/-- The rewrite flags of one instruction. -/
structure Flags where
  contract : Bool := false
  reassoc : Bool := false
  arcp : Bool := false
  afn : Bool := false
  deriving DecidableEq, Repr

/-- The flags of a new instruction. -/
def Flags.inter (F G : Flags) : Flags :=
  ⟨F.contract && G.contract, F.reassoc && G.reassoc, F.arcp && G.arcp, F.afn && G.afn⟩

/-- The instructions of a function with one block, each one with its flags. -/
abbrev Flagged := List (FPInst × Flags)

def erase (A : Flagged) : List FPInst := A.map Prod.fst

/-! ## Registers -/

/-- The registers that a floating-point site reads. -/
def uses : FPInst → List (Nat × Nat)
  | .base _ => []
  | .cast a _ _ src _ | .castIn _ _ a _ _ src _ => [(a.width, src)]
  | .canonIn _ _ f _ src _ => [(f.width, src)]
  | .canon f _ src _ | .root f _ src _ | .flip f _ src _ => [(f.width, src)]
  | .arith _ f _ a b _ | .extreme _ f _ a b _ => [(f.width, a), (f.width, b)]
  | .fused _ f _ a b c _ => [(f.width, a), (f.width, b), (f.width, c)]

/-- The result register. -/
def out : FPInst → Nat × Nat
  | .base i => i.def
  | .cast _ b d _ _ | .castIn _ _ _ b d _ _ => (b.width, d)
  | .canonIn _ _ f d _ _ => (f.width, d)
  | .canon f d _ _ | .root f d _ _ | .flip f d _ _ | .arith _ f d _ _ _ | .extreme _ f d _ _ _
  | .fused _ f d _ _ _ _ => (f.width, d)

/-- The choice register of a site. For another instruction it is the result register. -/
def coin : FPInst → Nat × Nat
  | .base i => i.def
  | .cast _ b _ _ t | .castIn _ _ _ b _ _ t => (b.coins, t)
  | .canonIn _ _ f _ _ t => (f.coins, t)
  | .canon f _ _ t | .root f _ _ t | .arith _ f _ _ _ t => (f.coins, t)
  | .flip _ _ _ t => (1, t)
  | .extreme _ f _ _ _ t => (FPExtreme.coins f, t)
  | .fused op f _ _ _ _ t => (op.coins f, t)

theorem mem_defs {i : FPInst} {r : Nat × Nat} : r ∈ i.defs ↔ r = coin i ∨ r = out i := by
  cases i <;> simp [FPInst.defs, coin, out]

/-- The instruction does not read or write the register. A choice site of 2.6 has no reading here. -/
def clear (r : Nat × Nat) : FPInst → Bool
  | .base (.det i) => i.clear [r]
  | .base _ => false
  | i => !decide (r ∈ i.defs) && !decide (r ∈ uses i)

theorem clear_defs {r : Nat × Nat} {i : FPInst} (h : clear r i = true) : r ∉ i.defs := by
  cases i with
  | base i =>
    cases i with
    | det i =>
      simp only [clear, Inst.clear, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_singleton] at h
      simp only [FPInst.defs, ChoiceInst.def, List.mem_singleton]
      exact fun e => h.1 e.symm
    | _ => cases h
  | _ =>
    simp only [clear, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact h.1

theorem clear_uses {r : Nat × Nat} {i : FPInst} (h : clear r i = true) : r ∉ uses i := by
  cases i with
  | base i => exact List.not_mem_nil
  | _ =>
    simp only [clear, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact h.2

/-- The instructions write none of the registers. -/
def keeps (A : Flagged) (rs : List (Nat × Nat)) : Bool := A.all fun x => x.1.defs.all fun d => !decide (d ∈ rs)

theorem keeps_defs {A : Flagged} {rs : List (Nat × Nat)} (h : keeps A rs = true) {x : FPInst × Flags} (mem : x ∈ A)
    {r : Nat × Nat} (m : r ∈ rs) : r ∉ x.1.defs := fun d => by
  simp only [keeps, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact h x mem r d m

/-! ## Execution -/

theorem fpRun_append (env : FPEnv) : ∀ (X Y : List FPInst) (ns : List Nat) (s : Regs),
    fpRun env (X ++ Y) ns s = match fpRun env X ns s with
      | none => none
      | some t => fpRun env Y (ns.drop X.length) t
  | [], _, _, _ => rfl
  | i :: X, Y, ns, s => by
    simp only [List.cons_append, fpRun]
    cases i.step env s (ns.headD 0) with
    | none => rfl
    | some t =>
      simp only [fpRun_append env X Y ns.tail t, List.length_cons]
      cases ns <;> simp

theorem step_other {env : FPEnv} {i : FPInst} {s t : Regs} {n : Nat} (h : i.step env s n = some t) {w r : Nat}
    (no : (w, r) ∉ i.defs) : t w r = s w r := by
  cases i with
  | base i =>
    simp only [FPInst.defs, List.mem_singleton] at no
    cases i with
    | det i =>
      simp only [FPInst.step, ChoiceInst.run, Inst.exec] at h
      split at h
      · cases h
      · cases h; exact Regs.set_other _ _ _ _ _ _ fun e => no (by simp [ChoiceInst.def, e.1, e.2])
    | _ =>
      cases h
      exact Regs.set_other _ _ _ _ _ _ fun e => no (by simp [ChoiceInst.def, e.1, e.2])
  | _ =>
    cases h
    simp only [FPInst.defs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, not_or] at no
    simp only [siteRegs, siteRegs₂, siteRegs₃]
    rw [Regs.set_other _ _ _ _ _ _ no.2, Regs.set_other _ _ _ _ _ _ no.1]

theorem run_other {env : FPEnv} {w r : Nat} : ∀ {A : List FPInst} {ns : List Nat} {s t : Regs},
    fpRun env A ns s = some t → (∀ i ∈ A, (w, r) ∉ i.defs) → t w r = s w r
  | [], _, _, _, h, _ => by cases h; rfl
  | i :: A, ns, s, t, h, no => by
    simp only [fpRun] at h
    cases e : i.step env s (ns.headD 0) with
    | none => rw [e] at h; cases h
    | some m =>
      rw [e] at h
      rw [run_other h fun j m => no j (.tail _ m), step_other e (no i (.head _))]

/-- The two register files differ only on `D`. -/
def Same (D : List (Nat × Nat)) (s s' : Regs) : Prop := ∀ w r, (w, r) ∉ D → s' w r = s w r

/-- A reading that no single register of `D` changes does not change if all of them change. -/
theorem Same.each {α : Type} {P : Regs → α} : ∀ {D : List (Nat × Nat)} {s s' : Regs}, Same D s s' →
    (∀ d ∈ D, ∀ t t', Same [d] t t' → P t' = P t) → P s' = P s
  | [], s, s', h, _ => congrArg P (funext fun w => funext fun r => h w r List.not_mem_nil)
  | d :: D, s, s', h, one => by
    let m : Regs := fun w r => if (w, r) ∈ D then s' w r else s w r
    have a : P m = P s := Same.each (D := D) (fun w r no => ite_eq_right no) fun d mem => one d (.tail _ mem)
    refine (one d (.head _) m s' fun w r no => ?_).trans a
    show s' w r = if (w, r) ∈ D then s' w r else s w r
    split
    · rfl
    · next no' => exact h w r fun mem => (List.mem_cons.1 mem).elim (fun e => no (e ▸ .head _)) no'

theorem traps_same {w : Nat} {D : List (Nat × Nat)} {s s' : Regs} (h : Same D s s') :
    {e : Expr w} → e.avoids D = true → e.traps s'.env = e.traps s.env
  | .division signed _ _ a b, m => by
    simp only [Expr.avoids, Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.traps, Expr.avoids_eval (x := a) m.1 h, Expr.avoids_eval (x := b) m.2 h]
  | .requireBit c a, m => by
    simp only [Expr.avoids, Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.traps]
    exact traps_same h (e := a) m.2
  | .fix _ _ _ _ a b up, m => by
    simp only [Expr.avoids, Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.traps, Expr.avoids_eval (x := a) m.1.1 h, Expr.avoids_eval (x := b) m.1.2 h,
      Expr.avoids_eval (x := up) m.2 h]
  | .field _ _ _ o k, m => by
    simp only [Expr.avoids, Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.traps, Expr.avoids_eval (x := o) m.1.2 h, Expr.avoids_eval (x := k) m.2 h]
  | .input _, _ | .lit _, _ | .within .., _ | .bin .., _ | .mulLow .., _ | .maskedField .., _ | .classMask .., _
  | .fraction .., _ | .exponent .., _ | .scaledNibble .., _ | .orc _, _ | .rotateBy .., _ | .shlSat .., _ | .cmp3 .., _
  | .shl .., _ | .lshr .., _ | .ashr .., _ | .fpSign .., _ | .copySign .., _ | .fpClass .., _ | .fcmp .., _ | .fpResize _, _
  | .fromFPSat .., _ | .fromFP .., _ | .toFP .., _ | .sextInReg .., _ | .resize .., _ | .cmp .., _ | .abs _, _
  | .select .., _ | .truncSat .., _ | .extract .., _ | .insert .., _ | .bfx .., _ | .fixRuns .., _ | .merge _, _
  | .part .., _ | .count .., _ | .reverse .., _ | .funnelShift .., _ | .carryLow .., _ | .carryOut .., _ | .wrapped .., _ | .overflow .., _ => rfl

/-- Registers that an instruction does not name have no effect on it. -/
theorem step_same {env : FPEnv} {i : FPInst} {D : List (Nat × Nat)} {s s' : Regs} {n : Nat} (h : Same D s s')
    (c : ∀ d ∈ D, clear d i = true) :
    (i.step env s n = none ∧ i.step env s' n = none) ∨
      ∃ t t', i.step env s n = some t ∧ i.step env s' n = some t' ∧ Same D t t' := by
  have put {s s' : Regs} (h : Same D s s') {w r : Nat} {x y : Value w} (e : y = x) :
      Same D (s.set w r x) (s'.set w r y) := fun w' r' no => by
    subst e
    by_cases q : w' = w ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := q; simp
    · rw [Regs.set_other _ _ _ _ _ _ q, Regs.set_other _ _ _ _ _ _ q, h _ _ no]
  have read {w r : Nat} (m : (w, r) ∈ uses i) : s' w r = s w r := h w r fun mem => clear_uses (c _ mem) m
  cases i with
  | base i =>
    cases i with
    | det i =>
      have value : i.e.eval s'.env = i.e.eval s.env := h.each fun d mem t t' one => by
        have := c d mem
        simp only [clear, Inst.clear, Bool.and_eq_true] at this
        exact Expr.avoids_eval this.2 one
      have trap : i.e.traps s'.env = i.e.traps s.env := h.each fun d mem t t' one => by
        have := c d mem
        simp only [clear, Inst.clear, Bool.and_eq_true] at this
        exact traps_same one this.2
      simp only [FPInst.step, ChoiceInst.run, Inst.exec, trap]
      split
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨_, _, rfl, rfl, put h value⟩
    | _ =>
      cases D with
      | nil =>
        have e : s' = s := funext fun w => funext fun r => h w r List.not_mem_nil
        subst e
        exact .inr ⟨_, _, rfl, rfl, fun _ _ _ => rfl⟩
      | cons d D => exact absurd (c d (.head _)) (by simp [clear])
  | cast | castIn | canon | canonIn | root | flip =>
    exact .inr ⟨_, _, rfl, rfl, put (put h rfl) (congrArg _ (read (.head _)))⟩
  | arith | extreme =>
    exact .inr ⟨_, _, rfl, rfl, put (put h rfl) (congr (congrArg _ (read (.head _))) (read (.tail _ (.head _))))⟩
  | fused =>
    exact .inr ⟨_, _, rfl, rfl, put (put h rfl) (congr (congr (congrArg _ (read (.head _))) (read (.tail _ (.head _))))
      (read (.tail _ (.tail _ (.head _)))))⟩

theorem run_same {env : FPEnv} {D : List (Nat × Nat)} : ∀ {A : List FPInst} {ns : List Nat} {s s' : Regs}, Same D s s' →
    (∀ i ∈ A, ∀ d ∈ D, clear d i = true) → (fpRun env A ns s = none ∧ fpRun env A ns s' = none) ∨
      ∃ t t', fpRun env A ns s = some t ∧ fpRun env A ns s' = some t' ∧ Same D t t'
  | [], _, s, s', h, _ => .inr ⟨s, s', rfl, rfl, h⟩
  | i :: A, ns, s, s', h, c => by
    simp only [fpRun]
    rcases step_same (env := env) (n := ns.headD 0) h (c i (.head _)) with ⟨a, b⟩ | ⟨t, t', a, b, h'⟩
    · rw [a, b]; exact .inl ⟨rfl, rfl⟩
    · rw [a, b]; exact run_same h' fun j m => c j (.tail _ m)

/-! ## Poison in a copy -/

/-- An instruction that a copy can have: a floating-point site or a constant. -/
def pure : FPInst → Bool
  | .base (.det ⟨_, _, .lit _⟩) => true
  | .base _ => false
  | _ => true

/-- For each register: is it poison? -/
abbrev Taint := Nat → Nat → Bool

def Taint.put (T : Taint) (r : Nat × Nat) (v : Bool) : Taint := fun w' r' => if (w', r') = r then v else T w' r'

theorem Taint.put_same (T : Taint) (r : Nat × Nat) (v : Bool) : T.put r v r.1 r.2 = v := ite_eq_left rfl
theorem Taint.put_other (T : Taint) {r : Nat × Nat} (v : Bool) {w' r' : Nat} (ne : (w', r') ≠ r) :
    T.put r v w' r' = T w' r' := ite_eq_right ne

/-- The result is poison exactly if an operand is poison. A choice is never poison. -/
def taint (T : Taint) (i : FPInst) : Taint := (T.put (coin i) false).put (out i) ((uses i).any fun u => T u.1 u.2)

def taints (T : Taint) (Q : Flagged) : Taint := Q.foldl (fun T x => taint T x.1) T

theorem taints_append (T : Taint) (X Y : Flagged) : taints T (X ++ Y) = taints (taints T X) Y := List.foldl_append ..
theorem taints_cons (T : Taint) (x : FPInst × Flags) (Y : Flagged) : taints T (x :: Y) = taints (taint T x.1) Y := rfl

theorem taint_other {T : Taint} {i : FPInst} {w r : Nat} (no : (w, r) ∉ i.defs) : taint T i w r = T w r := by
  rw [mem_defs, not_or] at no
  rw [taint, Taint.put_other _ _ no.2, Taint.put_other _ _ no.1]

theorem taints_other {w r : Nat} : ∀ {Q : Flagged} {T : Taint}, (∀ x ∈ Q, (w, r) ∉ x.1.defs) → taints T Q w r = T w r
  | [], _, _ => rfl
  | x :: Q, T, no => by
    rw [taints_cons, taints_other fun y m => no y (.tail _ m), taint_other (no x (.head _))]

/-- `T` says which registers of `s` are poison. -/
def Tracks (T : Taint) (s : Regs) : Prop := ∀ w r, T w r = true ↔ s w r = .poison

theorem tracks_exists (s : Regs) : ∃ T, Tracks T s :=
  ⟨fun w r => match s w r with | .poison => true | .val _ => false, fun w r => by
    show (match s w r with | .poison => true | .val _ => false) = true ↔ _
    cases s w r <;> simp⟩

theorem Tracks.put {T : Taint} {s : Regs} (h : Tracks T s) {w r : Nat} {b : Bool} {x : Value w}
    (e : b = true ↔ x = .poison) : Tracks (T.put (w, r) b) (s.set w r x) := fun w' r' => by
  by_cases q : w' = w ∧ r' = r
  · obtain ⟨rfl, rfl⟩ := q
    rw [Regs.set_same]; exact (iff_of_eq (congrArg (· = true) (Taint.put_same T (w', r') b))).trans e
  · rw [Regs.set_other _ _ _ _ _ _ q, Taint.put_other _ _ fun e => q (Prod.mk.inj e)]; exact h w' r'

theorem siteValue_poison {v w n : Nat} {run : Nat → Nat → Nat} {x : Value v} :
    siteValue w run n x = .poison ↔ x = .poison := by cases x <;> simp [siteValue]
theorem siteValue₂_poison {v w n : Nat} {run : Nat → Nat → Nat → Nat} {x y : Value v} :
    siteValue₂ w run n x y = .poison ↔ x = .poison ∨ y = .poison := by cases x <;> cases y <;> simp [siteValue₂]
theorem siteValue₃_poison {v w n : Nat} {run : Nat → Nat → Nat → Nat → Nat} {x y z : Value v} :
    siteValue₃ w run n x y z = .poison ↔ x = .poison ∨ y = .poison ∨ z = .poison := by
  cases x <;> cases y <;> cases z <;> simp [siteValue₃]

/-- An instruction of a copy has a result for each choice, and the choice has no effect on poison. -/
theorem step_tracks {env : FPEnv} {i : FPInst} {T : Taint} {s : Regs} (n : Nat) (p : pure i = true) (h : Tracks T s) :
    ∃ t, i.step env s n = some t ∧ Tracks (taint T i) t := by
  have number {c x : Nat} : (false = true) ↔ (Value.val (BitVec.ofNat c x) = .poison) := by simp
  cases i with
  | base i =>
    cases i with
    | det i =>
      obtain ⟨w, d, e⟩ := i
      cases e with
      | lit c =>
        refine ⟨_, rfl, ?_⟩
        have : taint T (.base (.det ⟨w, d, .lit c⟩)) = T.put (w, d) false := by
          funext w' r'
          simp only [taint, coin, out, ChoiceInst.def, uses, Taint.put, List.any_nil]
          by_cases q : (w', r') = (w, d) <;> simp only [q, ite_true, ite_false]
        rw [this]
        exact h.put (by simp [Expr.eval])
      | _ => cases p
    | _ => cases p
  | cast | castIn | canon | canonIn | root | flip =>
    refine ⟨_, rfl, (h.put number).put ?_⟩
    simp only [uses, List.any_cons, List.any_nil, Bool.or_false]
    rw [siteValue_poison]; exact h _ _
  | arith | extreme =>
    refine ⟨_, rfl, (h.put number).put ?_⟩
    simp only [uses, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
    rw [siteValue₂_poison]; exact or_congr (h _ _) (h _ _)
  | fused =>
    refine ⟨_, rfl, (h.put number).put ?_⟩
    simp only [uses, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
    rw [siteValue₃_poison]; exact or_congr (h _ _) (or_congr (h _ _) (h _ _))

/-- A copy has a result for each list of choices, and `taints` gives its poison. -/
theorem run_tracks {env : FPEnv} : ∀ {Q : Flagged} {T : Taint} {s : Regs} (ns : List Nat), (∀ x ∈ Q, pure x.1 = true) →
    Tracks T s → ∃ t, fpRun env (erase Q) ns s = some t ∧ Tracks (taints T Q) t
  | [], _, s, _, _, h => ⟨s, rfl, h⟩
  | x :: Q, T, s, ns, p, h => by
    obtain ⟨m, e, h'⟩ := step_tracks (env := env) (ns.headD 0) (p x (.head _)) h
    obtain ⟨t, e', h''⟩ := run_tracks (Q := Q) ns.tail (fun y mem => p y (.tail _ mem)) h'
    refine ⟨t, ?_, h''⟩
    show fpRun env (x.1 :: erase Q) ns s = _
    simp only [fpRun, e]; exact e'

/-! ## The copy -/

/-- The name in the copy of each register of the function. `none`: the copy does not have the value. -/
abbrev Names := Nat → Nat → Option Nat

/-- At the entry the copy reads the registers below `k`, and the new registers start at `k`. -/
def Names.entry (k : Nat) : Names := fun _ r => if r < k then some r else none

/-- The names after instruction `i`. `v` is the name of its result. -/
def Names.next (M : Names) (i : FPInst) (v : Option Nat) : Names := fun w r =>
  if (w, r) = out i then v else if (w, r) = coin i then none else M w r

/-- The operation with result register `k` and choice register `k + 1`. -/
def copyInst (M : Names) (k : Nat) : FPInst → Option FPInst
  | .base (.det ⟨w, _, .lit c⟩) => some (.base (.det ⟨w, k, .lit c⟩))
  | .base _ => none
  | .cast a b _ x _ => (M a.width x).map fun x => .cast a b k x (k + 1)
  | .canon f _ x _ => (M f.width x).map fun x => .canon f k x (k + 1)
  | .castIn i o a b _ x _ => (M a.width x).map fun x => .castIn i o a b k x (k + 1)
  | .canonIn i o f _ x _ => (M f.width x).map fun x => .canonIn i o f k x (k + 1)
  | .root f _ x _ => (M f.width x).map fun x => .root f k x (k + 1)
  | .flip f _ x _ => (M f.width x).map fun x => .flip f k x (k + 1)
  | .arith op f _ a b _ => (M f.width a).bind fun a => (M f.width b).map fun b => .arith op f k a b (k + 1)
  | .extreme op f _ a b _ => (M f.width a).bind fun a => (M f.width b).map fun b => .extreme op f k a b (k + 1)
  | .fused op f _ a b c _ => (M f.width a).bind fun a => (M f.width b).bind fun b => (M f.width c).map fun c =>
      .fused op f k a b c (k + 1)

/-- A COPY, and a G_SELECT with one register at both inputs. The last instruction of a value flag has that form. -/
def alias (M : Names) : FPInst → Option Nat
  | .base (.det ⟨w, _, .input x⟩) => M w x
  | .base (.det ⟨w, _, .select _ (.input x) (.input y)⟩) => if x = y then M w x else none
  | _ => none

def copyAll (M : Names) (k : Nat) : Flagged → Flagged × Names
  | [] => ([], M)
  | x :: A => match copyInst M k x.1 with
    | some i => let r := copyAll (M.next x.1 (some k)) (k + 2) A
      ((i, x.2) :: r.1, r.2)
    | none => copyAll (M.next x.1 (alias M x.1)) k A

/-- The copy for register `o`, and the register with its value. -/
def copy (k : Nat) (A : Flagged) (o : Nat × Nat) : Option (Flagged × Nat) :=
  let r := copyAll (.entry k) k A
  (r.2 o.1 o.2).map fun q => (r.1, q)

/-- A copied register has the original value, or the original value is poison. -/
def Names.Holds (M : Names) (k : Nat) (s t : Regs) : Prop := ∀ w r v, M w r = some v → v < k ∧ GMIR.Refines (s w r) (t w v)

theorem Names.entry_holds (k : Nat) (s : Regs) : (Names.entry k).Holds k s s := fun w r v e => by
  simp only [Names.entry] at e
  split at e
  · next lt => cases e; exact ⟨lt, .refl _⟩
  · cases e

theorem Names.Holds.next {M : Names} {k k' : Nat} {env : FPEnv} {i : FPInst} {s t s' t' : Regs} {n : Nat} {v : Option Nat}
    (h : M.Holds k s t) (le : k ≤ k') (run : i.step env s n = some s') (old : ∀ w r, r < k → t' w r = t w r)
    (new : ∀ x, v = some x → x < k' ∧ GMIR.Refines (s' (out i).1 (out i).2) (t' (out i).1 x)) :
    (M.next i v).Holds k' s' t' := fun w r x e => by
  simp only [Names.next] at e
  split at e
  · next q =>
    have e1 : w = (out i).1 := congrArg Prod.fst q
    have e2 : r = (out i).2 := congrArg Prod.snd q
    subst e1 e2; exact new x e
  · next no =>
    split at e
    · cases e
    · next no' =>
      obtain ⟨lt, ok⟩ := h w r x e
      refine ⟨Nat.lt_of_lt_of_le lt le, ?_⟩
      rw [step_other run (by rw [mem_defs]; exact fun m => m.elim no' no), old _ _ lt]
      exact ok

theorem copyInst_defs {M : Names} {k : Nat} {i j : FPInst} (e : copyInst M k i = some j) : ∀ d ∈ j.defs, k ≤ d.2 := by
  cases i with
  | base i =>
    cases i with
    | det i => obtain ⟨w, d, x⟩ := i; cases x <;> cases e; simp [FPInst.defs, ChoiceInst.def]
    | _ => cases e
  | _ =>
    simp only [copyInst, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    first
      | (obtain ⟨_, _, rfl⟩ := e; simp [FPInst.defs])
      | (obtain ⟨_, _, _, _, rfl⟩ := e; simp [FPInst.defs])
      | (obtain ⟨_, _, _, _, _, _, rfl⟩ := e; simp [FPInst.defs])

/-- The operation and its copy have the same result for the same choice. -/
theorem copyInst_step {M : Names} {k : Nat} {i j : FPInst} (e : copyInst M k i = some j) {env : FPEnv} {s t : Regs}
    (h : M.Holds k s t) (n : Nat) : ∃ s' t', i.step env s n = some s' ∧ j.step env t n = some t' ∧
      (∀ w r, r < k → t' w r = t w r) ∧ GMIR.Refines (s' (out i).1 (out i).2) (t' (out i).1 k) := by
  suffices H : ∃ s' t', i.step env s n = some s' ∧ j.step env t n = some t' ∧
      GMIR.Refines (s' (out i).1 (out i).2) (t' (out i).1 k) by
    obtain ⟨s', t', a, b, ok⟩ := H
    exact ⟨s', t', a, b, fun w r lt => step_other b fun m => absurd (copyInst_defs e _ m) (Nat.not_le.2 lt), ok⟩
  have at_new {s t : Regs} {w d : Nat} {x y : Value w} (r : GMIR.Refines x y) :
      GMIR.Refines (s.set w d x w d) (t.set w k y w k) := by rw [Regs.set_same, Regs.set_same]; exact r
  cases i with
  | base i =>
    cases i with
    | det i =>
      obtain ⟨w, d, x⟩ := i
      cases x with
      | lit c =>
        cases e
        exact ⟨_, _, rfl, rfl, at_new (.refl (.val c))⟩
      | _ => cases e
    | _ => cases e
  | cast | castIn | canon | canonIn | root | flip =>
    simp only [copyInst, Option.map_eq_some_iff] at e
    obtain ⟨x, ex, rfl⟩ := e
    refine ⟨_, _, rfl, rfl, ?_⟩
    exact at_new (siteValue_refines _ (h _ _ _ ex).2)
  | arith | extreme =>
    simp only [copyInst, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨x, ex, y, ey, rfl⟩ := e
    refine ⟨_, _, rfl, rfl, ?_⟩
    exact at_new (siteValue₂_refines _ (h _ _ _ ex).2 (h _ _ _ ey).2)
  | fused =>
    simp only [copyInst, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨x, ex, y, ey, z, ez, rfl⟩ := e
    refine ⟨_, _, rfl, rfl, ?_⟩
    refine at_new ?_
    have r := (h _ _ _ ex).2
    have r' := (h _ _ _ ey).2
    have r'' := (h _ _ _ ez).2
    revert r r' r''
    generalize s _ _ = a; generalize s _ _ = b; generalize s _ _ = c
    generalize t _ _ = a'; generalize t _ _ = b'; generalize t _ _ = c'
    intro r r' r''
    rcases refines_iff.1 r with rfl | rfl
    · exact True.intro
    · rcases refines_iff.1 r' with rfl | rfl
      · cases a <;> exact True.intro
      · rcases refines_iff.1 r'' with rfl | rfl
        · cases a <;> cases b <;> exact True.intro
        · exact .refl _

/-- Another name has the original value, or the original value is poison. -/
theorem alias_step {M : Names} {k x : Nat} {i : FPInst} (e : alias M i = some x) {env : FPEnv} {s s' t : Regs}
    (h : M.Holds k s t) {n : Nat} (run : i.step env s n = some s') :
    x < k ∧ GMIR.Refines (s' (out i).1 (out i).2) (t (out i).1 x) := by
  unfold alias at e
  split at e
  · next w d y =>
    cases run
    obtain ⟨lt, ok⟩ := h _ _ _ e
    refine ⟨lt, ?_⟩
    show GMIR.Refines (Regs.set s w d (s w y) w d) (t w x)
    rw [Regs.set_same]; exact ok
  · next w d c y z =>
    split at e
    · next q =>
      subst q
      cases run
      obtain ⟨lt, ok⟩ := h _ _ _ e
      refine ⟨lt, ?_⟩
      show GMIR.Refines (Regs.set s w d (choose (c.eval s.env) (s w y) (s w y)) w d) (t w x)
      rw [Regs.set_same]
      refine Refines.trans ?_ ok
      cases c.eval s.env with
      | poison => trivial
      | val b => simp only [choose]; split <;> exact .refl _
    · cases e
  · cases e

/-- For each execution of the function, the copy has an execution with the same choices. -/
theorem copy_of_run {env : FPEnv} : ∀ {A : Flagged} {M : Names} {k : Nat} {s t s' : Regs} {ns : List Nat}, M.Holds k s t →
    fpRun env (erase A) ns s = some s' → ∃ ms t' k', fpRun env (erase (copyAll M k A).1) ms t = some t' ∧
      (copyAll M k A).2.Holds k' s' t'
  | [], M, k, s, t, s', ns, h, run => by cases run; exact ⟨[], t, k, rfl, h⟩
  | x :: A, M, k, s, t, s', ns, h, run => by
    simp only [erase, List.map_cons, fpRun] at run
    cases e : x.1.step env s (ns.headD 0) with
    | none => rw [e] at run; cases run
    | some m =>
      rw [e] at run
      cases c : copyInst M k x.1 with
      | some j =>
        obtain ⟨m', t₁, a, b, old, ok⟩ := copyInst_step c (env := env) h (ns.headD 0)
        cases e.symm.trans a
        obtain ⟨ms, t', k', r, h'⟩ := copy_of_run (A := A) (h.next (k' := k + 2) (v := some k) (by omega) e old fun y q => by
          cases q; exact ⟨by omega, ok⟩) run
        simp only [copyAll, c]
        refine ⟨ns.headD 0 :: ms, t', k', ?_, h'⟩
        simp only [erase, List.map_cons, fpRun, List.headD_cons, List.tail_cons, b]
        exact r
      | none =>
        simp only [copyAll, c]
        exact copy_of_run (A := A) (h.next (Nat.le_refl _) e (fun _ _ _ => rfl) fun y q => alias_step q h e) run

/-- For each execution of the copy, the function has undefined behavior or an execution with the same choices. -/
theorem run_of_copy {env : FPEnv} : ∀ {A : Flagged} {M : Names} {k : Nat} {s t t' : Regs} {ms : List Nat}, M.Holds k s t →
    fpRun env (erase (copyAll M k A).1) ms t = some t' → ∃ ns, fpRun env (erase A) ns s = none ∨
      ∃ s' k', fpRun env (erase A) ns s = some s' ∧ (copyAll M k A).2.Holds k' s' t'
  | [], M, k, s, t, t', ms, h, run => by cases run; exact ⟨[], .inr ⟨s, k, rfl, h⟩⟩
  | x :: A, M, k, s, t, t', ms, h, run => by
    cases c : copyInst M k x.1 with
    | some j =>
      simp only [copyAll, c] at run ⊢
      simp only [erase, List.map_cons, fpRun] at run
      obtain ⟨m, t₁, a, b, old, ok⟩ := copyInst_step c (env := env) h (ms.headD 0)
      rw [b] at run
      obtain ⟨ns, r⟩ := run_of_copy (A := A) (h.next (k' := k + 2) (v := some k) (by omega) a old fun y q => by
        cases q; exact ⟨by omega, ok⟩) run
      refine ⟨ms.headD 0 :: ns, ?_⟩
      simp only [erase, List.map_cons, fpRun, List.headD_cons, List.tail_cons, a]
      exact r
    | none =>
      simp only [copyAll, c] at run ⊢
      cases a : x.1.step env s 0 with
      | none => exact ⟨[], .inl (by simp only [erase, List.map_cons, fpRun, List.headD_nil, a])⟩
      | some m =>
        obtain ⟨ns, r⟩ := run_of_copy (A := A) (h.next (Nat.le_refl _) a (fun _ _ _ => rfl) fun y q => alias_step q h a) run
        refine ⟨0 :: ns, ?_⟩
        simp only [erase, List.map_cons, fpRun, List.headD_cons, List.tail_cons, a]
        exact r

theorem copy_pure {k : Nat} {i j : FPInst} {M : Names} (e : copyInst M k i = some j) : pure j = true := by
  cases i with
  | base i =>
    cases i with
    | det i => obtain ⟨w, d, x⟩ := i; cases x <;> cases e; rfl
    | _ => cases e
  | _ =>
    simp only [copyInst, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    first
      | (obtain ⟨_, _, rfl⟩ := e; rfl)
      | (obtain ⟨_, _, _, _, rfl⟩ := e; rfl)
      | (obtain ⟨_, _, _, _, _, _, rfl⟩ := e; rfl)

theorem copyAll_pure : ∀ {A : Flagged} {M : Names} {k : Nat}, ∀ x ∈ (copyAll M k A).1, pure x.1 = true
  | [], _, _, _, m => by cases m
  | y :: A, M, k, x, m => by
    cases c : copyInst M k y.1 with
    | some j =>
      simp only [copyAll, c, List.mem_cons] at m
      rcases m with rfl | m
      · exact copy_pure c
      · exact copyAll_pure x m
    | none =>
      simp only [copyAll, c] at m
      exact copyAll_pure x m

end GMIR.Licence
