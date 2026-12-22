import GMIR.Choice
import GMIR.FPMode

/-!
Floating-point operations with a choice, in programs (Phase 2.9, A2).

A site is `pick`, then a deterministic instruction on the operand and the
number. `ChoiceInst` stays as 2.6 defines it. The expression is a table, so it
is a definition for proofs. It has no useful printed form.
WAITS FOR 2.6 C2: a site constructor with a name that Lean can print. Only
`fpSite_step` and `Runs.fpSite` depend on the encoding.
-/

namespace GMIR
open RegionCore

/-- One operand of width `v` in register `src`, `c` choice bits in register `tmp`. -/
def fpSite (v w c : Nat) (run : Nat → Nat → Nat) (dst src tmp : Nat) : List ChoiceInst :=
  [.pick c tmp, .det ⟨w, dst, tableExpr (fun x => tableExpr (fun n => .lit (BitVec.ofNat w (run x n)))
    (.input tmp : Expr c) (2 ^ c - 1)) (.input src : Expr v) (2 ^ v - 1)⟩]

/-- The registers after a site with the choice number `n`. -/
def siteRegs (v w c : Nat) (run : Nat → Nat → Nat) (dst src tmp : Nat) (s : Regs) (n : Nat) : Regs :=
  (s.set c tmp (.val (BitVec.ofNat c n))).set w dst (siteValue w run n (s v src))

theorem fpSite_step {v w c : Nat} {run : Nat → Nat → Nat} {dst src tmp : Nat} (s : Regs) {n : Nat}
    (lt : n < 2 ^ c) (sep : ¬ (v = c ∧ src = tmp)) :
    runWith (fpSite v w c run dst src tmp) [n] s = some (siteRegs v w c run dst src tmp s n) := by
  let s' := s.set c tmp (.val (BitVec.ofNat c n))
  have at_src : s' v src = s v src := Regs.set_other _ _ _ _ _ _ sep
  have at_tmp : s' c tmp = .val (BitVec.ofNat c n) := Regs.set_same _ _ _ _
  have num : (BitVec.ofNat c n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
  have pos : ∀ k, 2 ^ k - 1 < 2 ^ k := fun k => Nat.sub_lt (Nat.two_pow_pos k) (by decide)
  have value : (tableExpr (fun x => tableExpr (fun n => .lit (BitVec.ofNat w (run x n)))
      (.input tmp : Expr c) (2 ^ c - 1)) (.input src : Expr v) (2 ^ v - 1)).eval s'.env =
      siteValue w run n (s v src) := by
    cases h : s v src with
    | poison => exact tableExpr_poison (by show s' v src = _; rw [at_src, h]) _ _
    | val x =>
      rw [tableExpr_val (x := x) (by show s' v src = _; rw [at_src, h]) _ _ (pos v)
        (Nat.le_sub_one_of_lt x.isLt)]
      rw [tableExpr_val (x := BitVec.ofNat c n) (by show s' c tmp = _; exact at_tmp) _ _ (pos c)
        (Nat.le_sub_one_of_lt (BitVec.isLt _))]
      simp only [Expr.eval, num, siteValue]
  show (match (Inst.exec s' _ : Option Regs) with | none => none | some t => some t) = _
  simp only [Inst.exec, tableExpr_traps, Bool.false_eq_true, ite_false, value]
  rfl

/-- The results of a site are exactly the values of `run`. Each proof about a
    floating-point site uses this theorem and not the encoding. -/
theorem Runs.fpSite {v w c : Nat} {run : Nat → Nat → Nat} {dst src tmp : Nat} {s : Regs}
    (sep : ¬ (v = c ∧ src = tmp)) {r : Option Regs} :
    Runs (fpSite v w c run dst src tmp) s r ↔
      ∃ n, n < 2 ^ c ∧ r = some (siteRegs v w c run dst src tmp s n) := by
  constructor
  · intro h
    obtain ⟨ns, e⟩ := runs_iff.1 h
    have lt : ns.headD 0 % 2 ^ c < 2 ^ c := Nat.mod_lt _ (Nat.two_pow_pos c)
    refine ⟨ns.headD 0 % 2 ^ c, lt, ?_⟩
    rw [← e, ← fpSite_step s lt sep]
    simp only [GMIR.fpSite, runWith, List.headD_cons, ChoiceInst.run, ofNat_mod]
  · rintro ⟨n, lt, rfl⟩
    exact runs_iff.2 ⟨[n], fpSite_step s lt sep⟩

def castSite (env : FPEnv) (a b : FPFormat) (dst src tmp : Nat) : List ChoiceInst :=
  fpSite a.width b.width b.coins (castRun env a b) dst src tmp

def canonSite (env : FPEnv) (f : FPFormat) (dst src tmp : Nat) : List ChoiceInst :=
  fpSite f.width f.width f.coins (canonRun env f) dst src tmp

/-! The sites with a denormal mode: the input mode, then the output mode. -/

def castInSite (env : FPEnv) (i o : Flush) (a b : FPFormat) (dst src tmp : Nat) : List ChoiceInst :=
  fpSite a.width b.width b.coins (castIn env i o a b) dst src tmp

def canonInSite (env : FPEnv) (i o : Flush) (f : FPFormat) (dst src tmp : Nat) : List ChoiceInst :=
  fpSite f.width f.width f.coins (canonIn env i o f) dst src tmp

end GMIR
