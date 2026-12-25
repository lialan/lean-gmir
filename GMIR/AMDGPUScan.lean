import GMIR.AMDGPUGMIR

namespace GMIR.AMDGPUGMIR

variable {w : Nat}

/-- The operand has already been chosen once by the original instruction. -/
def scan (low : Bool) : Value w → Value 32
  | .poison => .poison
  | .val x => .val (if x == 0 then 0xffffffff else (if low then x.ctz else x.clz).setWidth 32)

theorem scan_zero (low : Bool) :
    scan low (.val (0#w)) = .val 0xffffffff := by simp [scan]

theorem scan_nonzero (low : Bool) (x : BitVec w) (h : x ≠ 0#w) :
    scan low (.val x) = .val ((if low then x.ctz else x.clz).setWidth 32) := by
  simp [scan, h]

theorem scan_poison (low : Bool) (x : Value w) : scan low x = .poison ↔ x = .poison := by
  cases x <;> simp [scan]

def countOp (low : Bool) : Count := if low then .trailing else .leading

theorem scan_select (low : Bool) (x : Value w) :
    choose (compareVal .eq x (.val 0)) (.val 0xffffffff) ((countOp low).eval x) = scan low x := by
  cases x with
  | poison => rfl
  | val a =>
    by_cases h : a = 0#w <;> cases low <;>
      simp [compareVal, choose, countOp, Count.eval, scan, h, BitVec.ofBool]

/-- The two private registers have different widths. Preserve all other typed locations. -/
structure TypedExpansion (opcode : String) (out dst : Nat) (temps : List (Nat × Nat))
    (value : Regs → Value out)
    (code : List Inst) : Prop where
  correct : ∀ s : Regs, ∃ t : Regs, execInsts code s = some t ∧ t out dst = value s ∧
    ∀ v i, (v, i) ∉ (out, dst) :: temps → t v i = s v i

theorem scan_steps (low : Bool) (w a n z dst : Nat)
    (_width : w = 32 ∨ w = 64) (fresh : n ≠ a ∧ n ≠ dst ∧ z ≠ a ∧ z ≠ n ∧ z ≠ dst) :
    TypedExpansion (if low then "G_AMDGPU_FFBL_B32" else "G_AMDGPU_FFBH_U32") 32 dst [(32, n), (1, z)]
      (fun s => scan low (s w a))
      [⟨32, n, .count (countOp low) (.input a : Expr w)⟩,
       ⟨1, z, .cmp .eq (.input a : Expr w) (.lit 0)⟩,
       ⟨32, dst, .select (.input z) (.lit 0xffffffff) (.input n)⟩] := by
  constructor
  intro s
  let t := s.set 32 n ((countOp low).eval (s w a))
  let u := t.set 1 z (compareVal .eq (s w a) (.val 0))
  have ha : t w a = s w a := Regs.set_other _ _ _ _ _ _ (by grind)
  have hn : u 32 n = t 32 n := Regs.set_other _ _ _ _ _ _ (by grind)
  refine ⟨u.set 32 dst (scan low (s w a)), ?_, Regs.set_same .., ?_⟩
  · simp only [execInsts, Inst.exec, Expr.traps, Expr.eval, Regs.env, Bool.false_eq_true,
      ↓reduceIte, Regs.set_same]
    simp only [u, t] at ha hn ⊢
    rw [ha, hn, Regs.set_same, scan_select]
  · intro v i hi
    simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq] at hi
    rw [Regs.set_other _ _ _ _ _ _ (by grind)]
    unfold u
    rw [Regs.set_other _ _ _ _ _ _ (by grind)]
    exact Regs.set_other _ _ _ _ _ _ (by grind)

/-- The unsigned cap repairs precisely the zero result, for either scan. -/
theorem scan_cap (low : Bool) (x : Value w) (hw : w = 32 ∨ w = 64) :
    Op.umin.eval (scan low x) (.val (BitVec.ofNat 32 w)) = (countOp low).eval x := by
  cases x with
  | poison => rfl
  | val a =>
    by_cases h : a = 0
    · subst a
      rcases hw with rfl | rfl <;> cases low <;> decide
    have lt : (if low then a.ctz else a.clz) < (w : BitVec w) := by
      split
      · exact BitVec.ctz_lt_iff_ne_zero.mpr h
      · exact BitVec.clz_lt_iff_ne_zero.mpr h
    have bound : (if low then a.ctz else a.clz).setWidth 32 < BitVec.ofNat 32 w := by
      rw [BitVec.lt_def] at lt ⊢
      rcases hw with rfl | rfl <;> simp at lt ⊢ <;> omega
    rw [scan_nonzero low a h]
    cases low <;> simp [Op.eval, strict, countOp, Count.eval, BitVec.ult, BitVec.lt_def] at bound ⊢ <;> grind

/-- The choice planner also requests proof that the chosen operand is defined. -/
theorem defined_mask (x : Value w) (h : (x != .poison) = true) :
    Refines (.val (0#w)) (Op.and.eval x (.val (0#w))) := by
  cases x <;> simp [Op.eval, band, strict, Refines] at *

/-- Local proof rules on the actual generic expressions, before any value case split. -/
theorem high_select (x : Value w) :
    choose (compareVal .eq x (.val (0#w))) (.val (0xffffffff#32)) (Count.leading.eval x) = scan false x :=
  scan_select false x

theorem high_cap (x : Value w) (hw : w = 32 ∨ w = 64) :
    Op.umin.eval (scan false x) (.val (BitVec.ofNat 32 w)) = Count.leading.eval x :=
  scan_cap false x hw

theorem low_select (x : Value w) :
    choose (compareVal .eq x (.val (0#w))) (.val (0xffffffff#32)) (Count.trailing.eval x) = scan true x :=
  scan_select true x

theorem low_cap (x : Value w) (hw : w = 32 ∨ w = 64) :
    Op.umin.eval (scan true x) (.val (BitVec.ofNat 32 w)) = Count.trailing.eval x :=
  scan_cap true x hw

/-- The upper word can change either result even when the low word is unchanged. -/
theorem high_word :
    scan false (.val (1#64)) = .val 63 ∧
    scan false (.val (0x100000001#64)) = .val 31 ∧
    scan true (.val (0x100000000#64)) = .val 32 ∧
    scan true (.val (0#64)) = .val 0xffffffff := by
  decide

def poisonOp (low : Bool) : Count := if low then .trailingNZ else .leadingNZ

/-- A defined sentinel refines the poison case. The converse fails even after the cap. -/
theorem zero_poison_forward (low : Bool) (x : Value w) :
    Refines ((poisonOp low).eval x) (scan low x) := by
  cases x with
  | poison => cases low <;> trivial
  | val a =>
    by_cases h : a = 0#w <;> cases low <;> simp [poisonOp, Count.eval, scan, Refines, h]

theorem zero_poison_cap (low : Bool) (x : Value w) (hw : w = 32 ∨ w = 64) :
    Refines ((poisonOp low).eval x) (Op.umin.eval (scan low x) (.val (BitVec.ofNat 32 w))) := by
  rw [scan_cap low x hw]
  cases low
  · exact (Count.dropZeroPoison x).1
  · exact (Count.dropZeroPoison x).2

theorem zero_poison_reverse (low : Bool) (w : Nat) :
    let x := Value.val (0#w)
    ¬ Refines (scan low x) ((poisonOp low).eval x) ∧
    ¬ Refines (Op.umin.eval (scan low x) (.val (BitVec.ofNat 32 w))) ((poisonOp low).eval x) := by
  cases low <;> simp [scan_zero, poisonOp, Count.eval, Op.eval, strict, Refines]

end GMIR.AMDGPUGMIR
