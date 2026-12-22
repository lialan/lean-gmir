import GMIR.FPArithSite
import GMIR.FPFused
import GMIR.FPExtreme

/-!
Operations with three operands, and the minimum and maximum operations, in programs (Phase 2.9, B3).

`fpSite₃` is `fpSite₂` for three operands. WAITS FOR 2.6 C2: a site constructor with a name that
Lean can print. Only `fpSite₃_step` and `Runs.fpSite₃` depend on the encoding.
-/

namespace GMIR
open RegionCore

/-- The value of a site with three operands. Each poison operand gives poison. -/
def siteValue₃ {v : Nat} (w : Nat) (run : Nat → Nat → Nat → Nat → Nat) (n : Nat) :
    Value v → Value v → Value v → Value w
  | .val x, .val y, .val z => .val (BitVec.ofNat w (run x.toNat y.toNat z.toNat n))
  | .val _, .val _, .poison => .poison
  | .val _, .poison, _ => .poison
  | .poison, _, _ => .poison

/-- Three operands of width `v` in registers `a`, `b` and `d`, `c` choice bits in register `tmp`. -/
def fpSite₃ (v w c : Nat) (run : Nat → Nat → Nat → Nat → Nat) (dst a b d tmp : Nat) : List ChoiceInst :=
  [.pick c tmp, .det ⟨w, dst, tableExpr (fun x => tableExpr (fun y => tableExpr (fun z => tableExpr (fun n =>
    .lit (BitVec.ofNat w (run x y z n))) (.input tmp : Expr c) (2 ^ c - 1)) (.input d : Expr v) (2 ^ v - 1))
    (.input b : Expr v) (2 ^ v - 1)) (.input a : Expr v) (2 ^ v - 1)⟩]

/-- The registers after a site with the choice number `n`. -/
def siteRegs₃ (v w c : Nat) (run : Nat → Nat → Nat → Nat → Nat) (dst a b d tmp : Nat) (s : Regs) (n : Nat) : Regs :=
  (s.set c tmp (.val (BitVec.ofNat c n))).set w dst (siteValue₃ w run n (s v a) (s v b) (s v d))

theorem fpSite₃_step {v w c : Nat} {run : Nat → Nat → Nat → Nat → Nat} {dst a b d tmp : Nat} (s : Regs) {n : Nat}
    (lt : n < 2 ^ c) (sa : ¬ (v = c ∧ a = tmp)) (sb : ¬ (v = c ∧ b = tmp)) (sd : ¬ (v = c ∧ d = tmp)) :
    runWith (fpSite₃ v w c run dst a b d tmp) [n] s = some (siteRegs₃ v w c run dst a b d tmp s n) := by
  let s' := s.set c tmp (.val (BitVec.ofNat c n))
  have at_a : s' v a = s v a := Regs.set_other _ _ _ _ _ _ sa
  have at_b : s' v b = s v b := Regs.set_other _ _ _ _ _ _ sb
  have at_d : s' v d = s v d := Regs.set_other _ _ _ _ _ _ sd
  have at_tmp : s' c tmp = .val (BitVec.ofNat c n) := Regs.set_same _ _ _ _
  have num : (BitVec.ofNat c n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
  have pos : ∀ k, 2 ^ k - 1 < 2 ^ k := fun k => Nat.sub_lt (Nat.two_pow_pos k) (by decide)
  have value : (tableExpr (fun x => tableExpr (fun y => tableExpr (fun z => tableExpr (fun n =>
      .lit (BitVec.ofNat w (run x y z n))) (.input tmp : Expr c) (2 ^ c - 1)) (.input d : Expr v) (2 ^ v - 1))
      (.input b : Expr v) (2 ^ v - 1)) (.input a : Expr v) (2 ^ v - 1)).eval s'.env =
        siteValue₃ w run n (s v a) (s v b) (s v d) := by
    cases h : s v a with
    | poison => exact tableExpr_poison (by show s' v a = _; rw [at_a, h]) _ _
    | val x =>
      rw [tableExpr_val (x := x) (by show s' v a = _; rw [at_a, h]) _ _ (pos v) (Nat.le_sub_one_of_lt x.isLt)]
      cases g : s v b with
      | poison => exact tableExpr_poison (by show s' v b = _; rw [at_b, g]) _ _
      | val y =>
        rw [tableExpr_val (x := y) (by show s' v b = _; rw [at_b, g]) _ _ (pos v) (Nat.le_sub_one_of_lt y.isLt)]
        cases k : s v d with
        | poison => exact tableExpr_poison (by show s' v d = _; rw [at_d, k]) _ _
        | val z =>
          rw [tableExpr_val (x := z) (by show s' v d = _; rw [at_d, k]) _ _ (pos v) (Nat.le_sub_one_of_lt z.isLt)]
          rw [tableExpr_val (x := BitVec.ofNat c n) (by show s' c tmp = _; exact at_tmp) _ _ (pos c)
            (Nat.le_sub_one_of_lt (BitVec.isLt _))]
          simp only [Expr.eval, num, siteValue₃]
  show (match (Inst.exec s' _ : Option Regs) with | none => none | some t => some t) = _
  simp only [Inst.exec, tableExpr_traps, Bool.false_eq_true, ite_false, value]
  rfl

/-- The results of a site are exactly the values of `run`. -/
theorem Runs.fpSite₃ {v w c : Nat} {run : Nat → Nat → Nat → Nat → Nat} {dst a b d tmp : Nat} {s : Regs}
    (sa : ¬ (v = c ∧ a = tmp)) (sb : ¬ (v = c ∧ b = tmp)) (sd : ¬ (v = c ∧ d = tmp)) {r : Option Regs} :
    Runs (fpSite₃ v w c run dst a b d tmp) s r ↔
      ∃ n, n < 2 ^ c ∧ r = some (siteRegs₃ v w c run dst a b d tmp s n) := by
  constructor
  · intro h
    obtain ⟨ns, e⟩ := runs_iff.1 h
    have lt : ns.headD 0 % 2 ^ c < 2 ^ c := Nat.mod_lt _ (Nat.two_pow_pos c)
    refine ⟨ns.headD 0 % 2 ^ c, lt, ?_⟩
    rw [← e, ← fpSite₃_step s lt sa sb sd]
    simp only [GMIR.fpSite₃, runWith, List.headD_cons, ChoiceInst.run, ofNat_mod]
  · rintro ⟨n, lt, rfl⟩
    exact runs_iff.2 ⟨[n], fpSite₃_step s lt sa sb sd⟩

def fusedSite (env : FPEnv) (k : FPFused) (f : FPFormat) (dst a b d tmp : Nat) : List ChoiceInst :=
  fpSite₃ f.width f.width (k.coins f) (fusedRun env k f) dst a b d tmp

def extremeSite (env : FPEnv) (op : FPExtreme) (f : FPFormat) (dst a b tmp : Nat) : List ChoiceInst :=
  fpSite₂ f.width f.width (FPExtreme.coins f) (extremeRun env op f) dst a b tmp

end GMIR
