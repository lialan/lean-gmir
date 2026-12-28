import GMIR.Program
import GMIR.Fields

/-!
Two facts about `Expr.eval` that the composition of Phase 2 needs.

* Monotonicity. If each register that an expression reads is refined, the
  value is refined. It holds for the operations of
  `integration/families/`; `Expr.monoOn` is false for the others.
  `freeze` and `G_IMPLICIT_DEF` are not expressions and are not monotone.
* Substitution. Symbolic execution of a region gives one expression for each
  output, and its value is the value that the instructions compute.
-/

namespace GMIR

variable {a b c d : Nat}

theorem Refines.refl (x : Value a) : Refines x x := by
  cases x <;> simp [Refines]

theorem refines_iff {x y : Value a} : Refines x y ↔ x = .poison ∨ x = y := by
  cases x <;> cases y <;> simp [Refines]

theorem Refines.trans {x y z : Value a} (h : Refines x y) (g : Refines y z) : Refines x z := by
  cases x <;> cases y <;> cases z <;> simp_all [Refines]

theorem Refines.antisymm {x y : Value a} (h : Refines x y) (g : Refines y x) : x = y := by
  cases x <;> cases y <;> simp_all [Refines]

/-- A defined old value fixes the new value. -/
theorem Refines.eq_of_val {x : BitVec a} {y : Value a} (h : Refines (.val x) y) : y = .val x := by
  cases y <;> simp_all [Refines]

theorem mono1 {f : Value a → Value b} (hf : f .poison = .poison) {x y : Value a}
    (h : Refines x y) : Refines (f x) (f y) := by
  rcases refines_iff.1 h with rfl | rfl
  · rw [hf]; trivial
  · exact .refl _

theorem mono2 {f : Value a → Value b → Value c} (h1 : ∀ y, f .poison y = .poison)
    (h2 : ∀ x, f x .poison = .poison) {x x' : Value a} {y y' : Value b}
    (hx : Refines x x') (hy : Refines y y') : Refines (f x y) (f x' y') := by
  rcases refines_iff.1 hx with rfl | rfl
  · rw [h1]; trivial
  · rcases refines_iff.1 hy with rfl | rfl
    · rw [h2]; trivial
    · exact .refl _

theorem mono3 {f : Value a → Value b → Value c → Value d}
    (h1 : ∀ y z, f .poison y z = .poison) (h2 : ∀ x z, f x .poison z = .poison)
    (h3 : ∀ x y, f x y .poison = .poison) {x x' : Value a} {y y' : Value b} {z z' : Value c}
    (hx : Refines x x') (hy : Refines y y') (hz : Refines z z') :
    Refines (f x y z) (f x' y' z') := by
  rcases refines_iff.1 hx with rfl | rfl
  · rw [h1]; trivial
  · rcases refines_iff.1 hy with rfl | rfl
    · rw [h2]; trivial
    · rcases refines_iff.1 hz with rfl | rfl
      · rw [h3]; trivial
      · exact .refl _

/-- `G_SELECT` does not propagate poison from the operand that is not selected. -/
theorem choose_mono {x x' : Value 1} {y y' z z' : Value a}
    (hx : Refines x x') (hy : Refines y y') (hz : Refines z z') :
    Refines (choose x y z) (choose x' y' z') := by
  rcases refines_iff.1 hx with rfl | rfl
  · trivial
  · cases x with
    | poison => trivial
    | val v =>
      simp only [choose]
      split <;> assumption

theorem strict_left (f : BitVec a → BitVec a → BitVec a) (y : Value a) :
    strict f .poison y = .poison := by cases y <;> rfl

theorem strict_right (f : BitVec a → BitVec a → BitVec a) (x : Value a) :
    strict f x .poison = .poison := by cases x <;> rfl

theorem Op.eval_left (op : Op) (y : Value a) : op.eval .poison y = .poison := by
  cases op <;> cases y <;> rfl

theorem Op.eval_right (op : Op) (x : Value a) : op.eval x .poison = .poison := by
  cases op <;> cases x <;> rfl

theorem Overflow.flag_left (op : Overflow) (y : Value a) : (op.eval .poison y).2 = .poison := by
  rw [(op.poison y).1]

theorem Overflow.flag_right (op : Overflow) (x : Value a) : (op.eval x .poison).2 = .poison := by
  rw [(op.poison x).2]

/-- A poison operand makes both results of a carry operation poison. -/
theorem Carry.eval_poison1 (op : Carry) (y : Value a) (z : Value 1) :
    op.eval .poison y z = (.poison, .poison) := by cases y <;> cases z <;> rfl

theorem Carry.eval_poison2 (op : Carry) (x : Value a) (z : Value 1) :
    op.eval x .poison z = (.poison, .poison) := by cases x <;> cases z <;> rfl

theorem Carry.eval_poison3 (op : Carry) (x y : Value a) :
    op.eval x y .poison = (.poison, .poison) := by cases x <;> cases y <;> rfl

-- The equation lemmas of `Expr.monoOn` are made on first use, with the options
-- of this definition. A limit on a theorem that uses them has no effect on them.
set_option maxHeartbeats 2000000 in
mutual
/-- `ok w i` says that register `i` of width `w` may be read. -/
def Expr.monoOn (ok : Nat → Nat → Bool) : {w : Nat} → Expr w → Bool
  | w, .input i => ok w i
  | _, .lit _ => true
  | _, .bin _ x y => x.monoOn ok && y.monoOn ok
  | _, .orc x => x.monoOn ok
  | _, .division _ _ _ x y => x.monoOn ok && y.monoOn ok
  | _, .rotateBy _ x y => x.monoOn ok && y.monoOn ok
  | _, .shlSat _ x y => x.monoOn ok && y.monoOn ok
  | _, .cmp3 _ x y => x.monoOn ok && y.monoOn ok
  | _, .shl x y => x.monoOn ok && y.monoOn ok
  | _, .lshr x y => x.monoOn ok && y.monoOn ok
  | _, .ashr x y => x.monoOn ok && y.monoOn ok
  | _, .sextInReg _ x => x.monoOn ok
  | _, .resize _ x => x.monoOn ok
  | _, .truth x => x.monoOn ok
  | _, .cmp _ x y => x.monoOn ok && y.monoOn ok
  | _, .abs x => x.monoOn ok
  | _, .select x y z => x.monoOn ok && y.monoOn ok && z.monoOn ok
  | _, .requireBit c x => c.monoOn ok && x.monoOn ok
  | _, .truncSat _ x => x.monoOn ok
  | _, .bfx _ x _ _ => x.monoOn ok
  | _, .extract _ x => x.monoOn ok
  | _, .insert _ x y => x.monoOn ok && y.monoOn ok
  | _, .part x _ => x.monoOn ok
  | _, .field _ _ x y z => x.monoOn ok && y.monoOn ok && z.monoOn ok
  | _, .fix _ _ _ _ x y z => x.monoOn ok && y.monoOn ok && z.monoOn ok
  | _, .fixRuns _ _ _ x y z => x.monoOn ok && y.monoOn ok && z.monoOn ok
  | _, .merge xs => xs.monoOn ok
  | _, .count _ x => x.monoOn ok
  | _, .reverse _ x | _, .fpSign _ x => x.monoOn ok
  | _, .funnelShift _ x y z => x.monoOn ok && y.monoOn ok && z.monoOn ok
  | _, .overflow _ x y => x.monoOn ok && y.monoOn ok
  | _, .wrapped _ x y => x.monoOn ok && y.monoOn ok
  | _, .carryLow _ x y z => x.monoOn ok && y.monoOn ok && z.monoOn ok
  | _, .carryOut _ x y z => x.monoOn ok && y.monoOn ok && z.monoOn ok
  | _, .ldexp x y | _, .copySign x y => x.monoOn ok && y.monoOn ok
  | _, .fraction _ x => x.monoOn ok
  | _, .exponent _ x => x.monoOn ok
  | _, .frexpMant _ x => x.monoOn ok
  | _, .frexpExp x => x.monoOn ok
  | _, .fpClass _ x => x.monoOn ok
  | _, .fcmp _ x y => x.monoOn ok && y.monoOn ok
  | _, .fromFPSat _ x => x.monoOn ok
  | _, .fromFP _ x => x.monoOn ok
  | _, .toFP _ x => x.monoOn ok
  | _, _ => false

def Pieces.monoOn (ok : Nat → Nat → Bool) : {v : Nat} → Pieces v → Bool
  | _, .last x => x.monoOn ok
  | _, .more x rest => x.monoOn ok && rest.monoOn ok
end

/-- A conversion of poison is poison on each path of `truncateFP`. -/
theorem truncateFP_poison {v w : Nat} (s : Bool) : truncateFP (w := w) s (.poison : Value v) = .poison := by
  unfold truncateFP
  split
  · next h =>
    subst h
    split
    · next h => subst h; rfl
    · rfl
  · rfl

/-- The new environment refines the old one on the permitted registers. -/
def EnvRefines (ok : Nat → Nat → Bool) (e e' : Env) : Prop :=
  ∀ w i, ok w i = true → Refines (e.read w i) (e'.read w i)

section
set_option linter.unusedSectionVars false
variable {ok : Nat → Nat → Bool} {e e' : Env} (h : EnvRefines ok e e')
include h

mutual
theorem Expr.eval_mono : {w : Nat} → (x : Expr w) → x.monoOn ok = true →
    Refines (x.eval e) (x.eval e')
  | _, .input i, m => h _ i (by simpa [Expr.monoOn] using m)
  | _, .lit _, _ => .refl _
  | _, .bin op x y, m => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.eval]
    exact mono2 (Op.eval_left op) (Op.eval_right op) (Expr.eval_mono x m.1) (Expr.eval_mono y m.2)
  | _, .orc x, m => by
    simp only [Expr.monoOn] at m
    simp only [Expr.eval]
    exact mono1 rfl (Expr.eval_mono x m)
  | _, .division _ _ _ x y, m => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.eval]
    exact mono2 (strict_left _) (strict_right _) (Expr.eval_mono x m.1) (Expr.eval_mono y m.2)
  | _, .rotateBy _ x y, m => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.eval]
    exact mono2 (fun _ => rfl) (fun u => by cases u <;> rfl)
      (Expr.eval_mono x m.1) (Expr.eval_mono y m.2)
  | _, .shlSat _ x y, m => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.eval]
    exact mono2 (fun _ => rfl) (fun u => by cases u <;> rfl)
      (Expr.eval_mono x m.1) (Expr.eval_mono y m.2)
  | _, .cmp3 _ x y, m => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.eval]
    exact mono2 (fun _ => rfl) (fun u => by cases u <;> rfl)
      (Expr.eval_mono x m.1) (Expr.eval_mono y m.2)
  | _, .shl x y, m => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.eval]
    exact mono2 (fun _ => rfl) (fun u => by cases u <;> rfl)
      (Expr.eval_mono x m.1) (Expr.eval_mono y m.2)
  | _, .lshr x y, m => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.eval]
    exact mono2 (fun _ => rfl) (fun u => by cases u <;> rfl)
      (Expr.eval_mono x m.1) (Expr.eval_mono y m.2)
  | _, .ashr x y, m => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.eval]
    exact mono2 (fun _ => rfl) (fun u => by cases u <;> rfl)
      (Expr.eval_mono x m.1) (Expr.eval_mono y m.2)
  | _, .sextInReg k x, m => by
    simp only [Expr.monoOn] at m
    simp only [Expr.eval]
    exact mono1 (f := fun u => resizeVal true (resizeVal (w := k) false u)) rfl (Expr.eval_mono x m)
  | _, .resize _ x, m | _, .truth x, m => by
    simp only [Expr.monoOn] at m
    simp only [Expr.eval]
    exact mono1 rfl (Expr.eval_mono x m)
  | _, .cmp _ x y, m => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.eval]
    exact mono2 (fun _ => rfl) (fun u => by cases u <;> rfl)
      (Expr.eval_mono x m.1) (Expr.eval_mono y m.2)
  | _, .abs x, m => by
    simp only [Expr.monoOn] at m
    simp only [Expr.eval]
    exact mono1 rfl (Expr.eval_mono x m)
  | _, .select x y z, m => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.eval]
    exact choose_mono (Expr.eval_mono x m.1.1) (Expr.eval_mono y m.1.2) (Expr.eval_mono z m.2)
  | _, .requireBit c x, m => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.eval, requireBit]
    exact choose_mono (Expr.eval_mono c m.1) (Expr.eval_mono x m.2) (.refl _)
  | _, .truncSat _ x, m => by
    simp only [Expr.monoOn] at m
    simp only [Expr.eval]
    exact mono1 rfl (Expr.eval_mono x m)
  | _, .bfx _ x _ _, m => by
    simp only [Expr.monoOn] at m
    simp only [Expr.eval]
    exact mono1 rfl (Expr.eval_mono x m)
  | _, .extract _ x, m => by
    simp only [Expr.monoOn] at m
    simp only [Expr.eval]
    exact mono1 rfl (Expr.eval_mono x m)
  | _, .insert i x y, m => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.eval]
    exact mono2 (insertBits_left i) (insertBits_right i) (Expr.eval_mono x m.1) (Expr.eval_mono y m.2)
  | _, .part x _, m => by
    simp only [Expr.monoOn] at m
    simp only [Expr.eval]
    exact mono1 rfl (Expr.eval_mono x m)
  | _, .field s _ x y z, m => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.eval]
    exact mono3 (dynamicField_source s) (fun u v => dynamicField_offset s u v) (fun u v => dynamicField_size s u v)
      (Expr.eval_mono x m.1.1) (Expr.eval_mono y m.1.2) (Expr.eval_mono z m.2)
  | _, .fixRuns op n g x y z, m => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.eval]
    exact op.runs_mono n g (Expr.eval_mono x m.1.1) (Expr.eval_mono y m.1.2) (Expr.eval_mono z m.2)
  | _, .fix op n g _ x y z, m => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.eval]
    exact mono3 (op.value_left n g) (op.value_right n g) (op.value_choice n g)
      (Expr.eval_mono x m.1.1) (Expr.eval_mono y m.1.2) (Expr.eval_mono z m.2)
  | _, .merge xs, m => by
    simp only [Expr.monoOn] at m
    simp only [Expr.eval]
    exact Pieces.eval_mono xs m
  | _, .count _ x, m => by
    simp only [Expr.monoOn] at m
    simp only [Expr.eval]
    exact mono1 rfl (Expr.eval_mono x m)
  | _, .reverse _ x, m | _, .fpSign _ x, m => by
    simp only [Expr.monoOn] at m
    simp only [Expr.eval]
    exact mono1 rfl (Expr.eval_mono x m)
  | _, .funnelShift _ x y z, m => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.eval]
    exact mono3 (fun _ _ => rfl) (fun u _ => by cases u <;> rfl)
      (fun u v => by cases u <;> cases v <;> rfl)
      (Expr.eval_mono x m.1.1) (Expr.eval_mono y m.1.2) (Expr.eval_mono z m.2)
  | _, .overflow op x y, m => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.eval]
    exact mono2 (f := fun u v => (op.eval u v).2) op.flag_left op.flag_right
      (Expr.eval_mono x m.1) (Expr.eval_mono y m.2)
  | _, .wrapped op x y, m => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.eval]
    exact mono2 (f := fun u v => (op.eval u v).1) (fun v => by simp only [(op.poison v).1])
      (fun u => by simp only [(op.poison u).2]) (Expr.eval_mono x m.1) (Expr.eval_mono y m.2)
  | _, .carryLow op x y z, m => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.eval]
    exact mono3 (f := fun u v c => (op.eval u v c).1) (fun v c => by simp only [Carry.eval_poison1])
      (fun u c => by simp only [Carry.eval_poison2]) (fun u v => by simp only [Carry.eval_poison3])
      (Expr.eval_mono x m.1.1) (Expr.eval_mono y m.1.2) (Expr.eval_mono z m.2)
  | _, .carryOut op x y z, m => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.eval]
    exact mono3 (f := fun u v c => (op.eval u v c).2) (fun v c => by simp only [Carry.eval_poison1])
      (fun u c => by simp only [Carry.eval_poison2]) (fun u v => by simp only [Carry.eval_poison3])
      (Expr.eval_mono x m.1.1) (Expr.eval_mono y m.1.2) (Expr.eval_mono z m.2)
  | _, .ldexp x y, m => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    rcases refines_iff.mp (Expr.eval_mono x m.1) with a | a <;>
      rcases refines_iff.mp (Expr.eval_mono y m.2) with b | b <;>
      simp only [Expr.eval, a, b] <;> first | exact .refl _ | trivial | (cases x.eval e' <;> trivial)
  | _, .copySign x y, m => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.eval]
    exact mono2 (fun u => by cases u <;> rfl) (fun u => by cases u <;> rfl)
      (Expr.eval_mono x m.1) (Expr.eval_mono y m.2)
  | _, .fraction _ x, m | _, .exponent _ x, m
  | _, .frexpMant _ x, m | _, .frexpExp x, m => by
    simp only [Expr.monoOn] at m
    rcases refines_iff.mp (Expr.eval_mono x m) with h | h <;>
      simp only [Expr.eval, h] <;> first | exact .refl _ | trivial
  | _, .fpClass _ x, m => by
    simp only [Expr.monoOn] at m
    simp only [Expr.eval]
    exact mono1 rfl (Expr.eval_mono x m)
  | _, .fcmp _ x y, m => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.eval]
    exact mono2 (fun u => by cases u <;> rfl) (fun u => by cases u <;> rfl)
      (Expr.eval_mono x m.1) (Expr.eval_mono y m.2)
  | _, .fromFPSat _ x, m => by
    simp only [Expr.monoOn] at m
    simp only [Expr.eval]
    rcases refines_iff.1 (Expr.eval_mono x m) with p | p
    · rw [p]; trivial
    · rw [p]; exact .refl _
  | _, .fromFP _ x, m => by
    simp only [Expr.monoOn] at m
    simp only [Expr.eval]
    exact mono1 (truncateFP_poison _) (Expr.eval_mono x m)
  | _, .toFP _ x, m => by
    simp only [Expr.monoOn] at m
    simp only [Expr.eval]
    exact mono1 rfl (Expr.eval_mono x m)
  | _, .within .., m | _, .mulLow .., m | _, .maskedField .., m
  | _, .classMask .., m | _, .scaledNibble .., m
  | _, .fpResize .., m => by
    simp [Expr.monoOn] at m

theorem Pieces.eval_mono : {v w : Nat} → (xs : Pieces v) → xs.monoOn ok = true →
    Refines (xs.eval (w := w) e) (xs.eval (w := w) e')
  | _, _, .last x, m => by
    simp only [Pieces.monoOn] at m
    simp only [Pieces.eval]
    exact mono1 rfl (Expr.eval_mono x m)
  | v, w, .more x rest, m => by
    simp only [Pieces.monoOn, Bool.and_eq_true] at m
    simp only [Pieces.eval]
    have hx := Expr.eval_mono x m.1
    have hr := Pieces.eval_mono (w := w) rest m.2
    rcases refines_iff.1 hx with p | p
    · rw [p]; trivial
    · rcases refines_iff.1 hr with q | q
      · rw [q]; cases x.eval e <;> trivial
      · rw [p, q]; exact .refl _
end

set_option maxHeartbeats 800000 in
/-- If the old instruction does not trap, the new instruction does not trap. -/
theorem Expr.traps_mono : {w : Nat} → (x : Expr w) → x.monoOn ok = true →
    x.traps e = false → x.traps e' = false
  | w, .division signed _ _ x y, m, t => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    have hx := Expr.eval_mono h x m.1
    have hy := Expr.eval_mono h y m.2
    simp only [Expr.traps] at t ⊢
    cases ey : y.eval e with
    | poison => simp [ey] at t
    | val yv =>
      rw [ey] at hy t
      rw [hy.eq_of_val]
      cases ex : x.eval e with
      | poison =>
        rw [ex] at t
        cases ex' : x.eval e' <;> simp_all
      | val xv =>
        rw [ex] at hx t
        rw [hx.eq_of_val]
        exact t
  | _, .fix op n g ub x y z, m, t => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    have r := op.runs_mono n g (Expr.eval_mono h x m.1.1) (Expr.eval_mono h y m.1.2) (Expr.eval_mono h z m.2)
    simp only [Expr.traps, Bool.and_eq_false_iff, Bool.not_eq_false'] at t ⊢
    exact t.imp id (Value.isOne_mono r)
  | _, .field _ ub x y z, m, t => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.traps, Bool.and_eq_false_iff, Bool.not_eq_false'] at t ⊢
    exact t.imp id (fieldRuns_mono (Expr.eval_mono h y m.1.2) (Expr.eval_mono h z m.2))
  | _, .requireBit _ x, m, t => by
    simp only [Expr.monoOn, Bool.and_eq_true] at m
    simp only [Expr.traps] at t ⊢
    exact Expr.traps_mono x m.2 t
  | _, .fraction .., _, _
  | _, .exponent .., _, _
  | _, .frexpMant .., _, _
  | _, .frexpExp .., _, _
  | _, .ldexp .., _, _
  | _, .input _, _, _ | _, .lit _, _, _ | _, .bin .., _, _ | _, .orc _, _, _
  | _, .rotateBy .., _, _ | _, .shlSat .., _, _ | _, .cmp3 .., _, _ | _, .shl .., _, _
  | _, .lshr .., _, _ | _, .ashr .., _, _ | _, .sextInReg .., _, _ | _, .resize .., _, _
  | _, .cmp .., _, _ | _, .abs _, _, _ | _, .select .., _, _ | _, .truncSat .., _, _
  | _, .bfx .., _, _ | _, .fixRuns .., _, _ | _, .merge _, _, _ | _, .count .., _, _ | _, .reverse .., _, _
  | _, .extract .., _, _ | _, .insert .., _, _ | _, .part .., _, _
  | _, .funnelShift .., _, _ | _, .overflow .., _, _ | _, .wrapped .., _, _
  | _, .carryLow .., _, _ | _, .carryOut .., _, _ | _, .fpSign .., _, _ | _, .copySign .., _, _
  | _, .fpClass .., _, _ | _, .truth .., _, _ | _, .fcmp .., _, _ | _, .fromFPSat .., _, _
  | _, .fromFP .., _, _ | _, .toFP .., _, _ => rfl
  | _, .within .., m, _ | _, .mulLow .., m, _
  | _, .maskedField .., m, _ | _, .classMask .., m, _
  | _, .scaledNibble .., m, _
  | _, .fpResize .., m, _ => by
    simp [Expr.monoOn] at m
end

/-! Substitution -/

/-- A symbolic register file: one expression for each register. -/
abbrev Sym := (w id : Nat) → Expr w

mutual
def Expr.subst (σ : Sym) : {w : Nat} → Expr w → Expr w
  | w, .input i => σ w i
  | _, .lit x => .lit x
  | _, .requireBit x y => .requireBit (x.subst σ) (y.subst σ)
  | _, .within x y lo hi => .within (x.subst σ) (y.subst σ) (lo.subst σ) (hi.subst σ)
  | _, .bin op x y => .bin op (x.subst σ) (y.subst σ)
  | _, .mulLow n s hi x y => .mulLow n s hi (x.subst σ) (y.subst σ)
  | _, .maskedField n s x o k => .maskedField n s (x.subst σ) (o.subst σ) (k.subst σ)
  | _, .classMask n x m => .classMask n (x.subst σ) (m.subst σ)
  | _, .fraction n x => .fraction n (x.subst σ)
  | _, .exponent n x => .exponent n (x.subst σ)
  | _, .scaledNibble n x => .scaledNibble n (x.subst σ)
  | _, .frexpMant k x => .frexpMant k (x.subst σ)
  | _, .frexpExp x => .frexpExp (x.subst σ)
  | _, .ldexp x y => .ldexp (x.subst σ) (y.subst σ)
  | _, .orc x => .orc (x.subst σ)
  | _, .division s p r x y => .division s p r (x.subst σ) (y.subst σ)
  | _, .rotateBy l x y => .rotateBy l (x.subst σ) (y.subst σ)
  | _, .shlSat s x y => .shlSat s (x.subst σ) (y.subst σ)
  | _, .cmp3 s x y => .cmp3 s (x.subst σ) (y.subst σ)
  | _, .shl x y => .shl (x.subst σ) (y.subst σ)
  | _, .lshr x y => .lshr (x.subst σ) (y.subst σ)
  | _, .ashr x y => .ashr (x.subst σ) (y.subst σ)
  | _, .fpSign n x => .fpSign n (x.subst σ)
  | _, .copySign x y => .copySign (x.subst σ) (y.subst σ)
  | _, .fpClass m x => .fpClass m (x.subst σ)
  | _, .fcmp p x y => .fcmp p (x.subst σ) (y.subst σ)
  | _, .fpResize x => .fpResize (x.subst σ)
  | _, .fromFPSat s x => .fromFPSat s (x.subst σ)
  | _, .fromFP s x => .fromFP s (x.subst σ)
  | _, .toFP s x => .toFP s (x.subst σ)
  | _, .sextInReg k x => .sextInReg k (x.subst σ)
  | _, .resize s x => .resize s (x.subst σ)
  | _, .truth x => .truth (x.subst σ)
  | _, .cmp p x y => .cmp p (x.subst σ) (y.subst σ)
  | _, .abs x => .abs (x.subst σ)
  | _, .select x y z => .select (x.subst σ) (y.subst σ) (z.subst σ)
  | _, .truncSat op x => .truncSat op (x.subst σ)
  | _, .extract i x => .extract i (x.subst σ)
  | _, .insert i x y => .insert i (x.subst σ) (y.subst σ)
  | _, .bfx s x i k => .bfx s (x.subst σ) i k
  | _, .field s ub x y z => .field s ub (x.subst σ) (y.subst σ) (z.subst σ)
  | _, .fix op n g ub x y z => .fix op n g ub (x.subst σ) (y.subst σ) (z.subst σ)
  | _, .fixRuns op n g x y z => .fixRuns op n g (x.subst σ) (y.subst σ) (z.subst σ)
  | _, .merge xs => .merge (xs.subst σ)
  | _, .part x i => .part (x.subst σ) i
  | _, .count op x => .count op (x.subst σ)
  | _, .reverse bytes x => .reverse bytes (x.subst σ)
  | _, .funnelShift l x y z => .funnelShift l (x.subst σ) (y.subst σ) (z.subst σ)
  | _, .carryLow op x y z => .carryLow op (x.subst σ) (y.subst σ) (z.subst σ)
  | _, .carryOut op x y z => .carryOut op (x.subst σ) (y.subst σ) (z.subst σ)
  | _, .wrapped op x y => .wrapped op (x.subst σ) (y.subst σ)
  | _, .overflow op x y => .overflow op (x.subst σ) (y.subst σ)

def Pieces.subst (σ : Sym) : {v : Nat} → Pieces v → Pieces v
  | _, .last x => .last (x.subst σ)
  | _, .more x rest => .more (x.subst σ) (rest.subst σ)
end

/-- The environment in which each register has the value of its expression. -/
def Sym.env (σ : Sym) (e : Env) : Env := ⟨fun w i => (σ w i).eval e, e.facts⟩

mutual
theorem Expr.eval_subst (σ : Sym) (e : Env) : {w : Nat} → (x : Expr w) →
    (x.subst σ).eval e = x.eval (σ.env e)
  | _, .input _ => rfl
  | _, .lit _ => rfl
  | _, .requireBit x y => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e y]
  | _, .within x y lo hi => by
    simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e y,
      Expr.eval_subst σ e lo, Expr.eval_subst σ e hi]
  | _, .bin _ x y => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e y]
  | _, .mulLow _ _ _ x y => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e y]
  | _, .maskedField _ _ x o k => by
    simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e o, Expr.eval_subst σ e k]
  | _, .classMask _ x m => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e m]
  | _, .fraction _ x => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x]
  | _, .exponent _ x => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x]
  | _, .scaledNibble _ x => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x]
  | _, .frexpMant _ x => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x]
  | _, .frexpExp x => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x]
  | _, .ldexp x y => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e y]
  | _, .orc x => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x]
  | _, .division _ _ _ x y => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e y]
  | _, .rotateBy _ x y => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e y]
  | _, .shlSat _ x y => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e y]
  | _, .cmp3 _ x y => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e y]
  | _, .shl x y => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e y]
  | _, .lshr x y => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e y]
  | _, .ashr x y => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e y]
  | _, .fpSign _ x => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x]
  | _, .copySign x y => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e y]
  | _, .fpClass _ x => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x]
  | _, .fcmp _ x y => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e y]
  | _, .fpResize x => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x]
  | _, .fromFPSat _ x => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x]
  | _, .fromFP _ x => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x]
  | _, .toFP _ x => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x]
  | _, .sextInReg _ x => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x]
  | _, .resize _ x => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x]
  | _, .truth x => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x]
  | _, .cmp _ x y => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e y]
  | _, .abs x => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x]
  | _, .select x y z => by
    simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e y, Expr.eval_subst σ e z]
  | _, .truncSat _ x => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x]
  | _, .extract _ x => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x]
  | _, .insert _ x y => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e y]
  | _, .bfx _ x _ _ => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x]
  | _, .field _ _ x y z => by
    simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e y, Expr.eval_subst σ e z]
  | _, .fix _ _ _ _ x y z | _, .fixRuns _ _ _ x y z => by
    simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e y, Expr.eval_subst σ e z]
  | _, .merge xs => by simp only [Expr.subst, Expr.eval, Pieces.eval_subst σ e xs]
  | _, .part x _ => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x]
  | _, .count _ x => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x]
  | _, .reverse _ x => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x]
  | _, .funnelShift _ x y z => by
    simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e y, Expr.eval_subst σ e z]
  | _, .carryLow _ x y z => by
    simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e y, Expr.eval_subst σ e z]
  | _, .carryOut _ x y z => by
    simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e y, Expr.eval_subst σ e z]
  | _, .wrapped _ x y => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e y]
  | _, .overflow _ x y => by simp only [Expr.subst, Expr.eval, Expr.eval_subst σ e x, Expr.eval_subst σ e y]

theorem Pieces.eval_subst (σ : Sym) (e : Env) : {v w : Nat} → (xs : Pieces v) →
    (xs.subst σ).eval (w := w) e = xs.eval (w := w) (σ.env e)
  | _, _, .last x => by simp only [Pieces.subst, Pieces.eval, Expr.eval_subst σ e x]
  | _, w, .more x rest => by
    simp only [Pieces.subst, Pieces.eval, Expr.eval_subst σ e x, Pieces.eval_subst (w := w) σ e rest]
end

end GMIR
