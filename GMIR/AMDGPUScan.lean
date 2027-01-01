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

/-- The word of `signScan` before the count: a negative word is complemented. -/
def foldSign (x : BitVec w) : BitVec w := if x.msb then ~~~x else x

/-- llvm.amdgcn.sffbh, V_FFBH_I32 and S_FLBIT_I32: the number of equal bits at
    the top, and all ones if every bit of the word is equal to the sign bit. -/
def signScan (x : Value 32) : Value 32 :=
  match x with
  | .poison => .poison
  | .val x => scan false (.val (foldSign x))

/-- The decomposition into a count of the redundant sign bits. -/
theorem signScan_select (x : Value 32) :
    choose (compareVal .eq (Count.sign.eval x : Value 32) (.val 31#32)) (.val 0xffffffff#32)
      (Op.add.eval (Count.sign.eval x) (.val 1#32)) = signScan x := by
  cases x with
  | poison => rfl
  | val a =>
    have e : (Count.sign.eval (.val a) : Value 32) = .val ((foldSign a).clz - 1) := by
      simp [Count.eval, foldSign]
    rw [e]
    by_cases hz : foldSign a = 0
    · simp [signScan, scan, hz, compareVal, choose, BitVec.ofBool]
    · have hn : (foldSign a).clz - 1#32 ≠ 31#32 := by
        intro hc
        apply hz
        apply BitVec.clz_eq_iff_eq_zero.mp
        rw [← BitVec.sub_add_cancel (foldSign a).clz 1#32, hc]
        rfl
      have hz' : foldSign a ≠ 0#32 := hz
      simp [signScan, scan, hz', compareVal, choose, BitVec.ofBool, hn, Op.eval, add, strict,
        BitVec.sub_add_cancel]

/-- legalizeCTLS caps the scan at the word width and subtracts one. -/
theorem signScan_cap (x : Value 32) :
    Op.sub.eval (Op.umin.eval (signScan x) (.val 32#32)) (.val 1#32) = Count.sign.eval x := by
  cases x with
  | poison => rfl
  | val a =>
    have e : (Count.sign.eval (.val a) : Value 32) = .val ((foldSign a).clz - 1) := by
      simp [Count.eval, foldSign]
    have cap := scan_cap false (.val (foldSign a)) (.inl rfl)
    rw [e]
    change Op.sub.eval (Op.umin.eval (scan false (.val (foldSign a))) (.val (BitVec.ofNat 32 32))) _ = _
    rw [cap]
    simp [countOp, Count.eval, Op.eval, sub, strict]

theorem signScan_poison (x : Value 32) : signScan x = .poison ↔ x = .poison := by
  cases x <;> simp [signScan, scan]

/-- The leading zeros of a wider register are those of the word and the added bits. -/
theorem clz_widen {v w : Nat} (pos : 0 < v) (le : v ≤ w) (x : BitVec v) :
    (x.setWidth w).clz.toNat = x.clz.toNat + (w - v) := by
  have e : (x.setWidth w).toNat = x.toNat := BitVec.toNat_setWidth_of_le le
  by_cases z : x = 0#v
  · subst z
    have a : ∀ n, (0#n).clz.toNat = n := fun n => by
      have h : (0#n).clz = BitVec.ofNat n n := BitVec.clz_eq_iff_eq_zero.mpr rfl
      rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt Nat.lt_two_pow_self]
    rw [BitVec.setWidth_zero, a, a]
    omega
  · have nz : x.setWidth w ≠ 0#w := fun h => z (BitVec.eq_of_toNat_eq (by
      have := congrArg BitVec.toNat h
      simpa [e] using this))
    have lo := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero pos z
    have hi := BitVec.toNat_lt_two_pow_sub_clz (x := x)
    have lo' := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by omega) nz
    have hi' := BitVec.toNat_lt_two_pow_sub_clz (x := x.setWidth w)
    rw [e] at lo' hi'
    have a := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt lo hi')
    have b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt lo' hi)
    have c := BitVec.lt_def.mp (BitVec.clz_lt_iff_ne_zero.mpr z)
    have d := BitVec.lt_def.mp (BitVec.clz_lt_iff_ne_zero.mpr nz)
    have small : ∀ n, n % 2 ^ n = n := fun n => Nat.mod_eq_of_lt Nat.lt_two_pow_self
    simp only [BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat, small] at c d
    omega

theorem foldSign_extend {v : Nat} (le : v ≤ 32) (x : BitVec v) :
    foldSign (x.signExtend 32) = (foldSign x).setWidth 32 := by
  rcases Nat.eq_zero_or_pos v with rfl | pos
  · rw [BitVec.eq_nil x]; decide
  · have m : (x.signExtend 32).msb = x.msb := by
      rw [BitVec.msb_signExtend]
      split
      · next h =>
        obtain rfl : v = 32 := Nat.le_antisymm le h
        simp [BitVec.msb]
      · rfl
    unfold foldSign
    rw [m]
    cases h : x.msb
    · simpa using BitVec.signExtend_eq_setWidth_of_msb_false h
    · simp only [ite_true]
      rw [BitVec.signExtend_eq_not_setWidth_not_of_msb_true h, BitVec.not_not]

/-- The sign count of a narrow value through its extension to a register. -/
theorem sign_extend {v : Nat} {c : BitVec 32} (pos : 0 < v) (le : v ≤ 32)
    (hc : c = BitVec.ofNat 32 (32 - v)) (x : Value v) :
    Op.sub.eval (Count.sign.eval (resizeVal true x : Value 32)) (.val c) = Count.sign.eval x := by
  cases x with
  | poison => rfl
  | val a =>
    have m : (foldSign a).msb = false := by
      unfold foldSign
      cases h : a.msb <;> simp [h, pos]
    have one : 0 < (foldSign a).clz.toNat := by
      refine Nat.pos_of_ne_zero fun z => ?_
      have := (BitVec.clz_eq_zero_iff pos).mp z
      have hi := BitVec.msb_eq_false_iff_two_mul_lt.mp m
      rw [show 2 ^ v = 2 * 2 ^ (v - 1) by rw [← Nat.pow_succ']; congr 1; omega] at hi
      omega
    have wide := clz_widen pos le (foldSign a)
    rw [← foldSign_extend le a] at wide
    have cap := BitVec.le_def.mp (BitVec.clz_le (x := foldSign a))
    have pow : v < 2 ^ v := Nat.lt_two_pow_self
    have bound : 2 ^ v ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) le
    have eval : ∀ {u : Nat} (b : BitVec u), (Count.sign.eval (.val b) : Value 32) =
        .val (((foldSign b).clz - 1#u).setWidth 32) := fun _ => rfl
    simp only [resizeVal, ite_true, eval]
    simp only [Op.eval, sub, strict]
    apply congrArg Value.val
    apply BitVec.eq_of_toNat_eq
    subst hc
    simp only [BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt pow] at cap
    have one' : (1#v).toNat = 1 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
    have inner : (2 ^ v - 1 + (foldSign a).clz.toNat) % 2 ^ v = (foldSign a).clz.toNat - 1 := by
      rw [show 2 ^ v - 1 + (foldSign a).clz.toNat = (foldSign a).clz.toNat - 1 + 2 ^ v by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat, one', wide, inner]
    omega

end GMIR.AMDGPUGMIR
