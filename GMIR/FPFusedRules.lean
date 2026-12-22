import GMIR.FPArithRules

/-!
Rules for G_FMA, G_FMAD and the minimum and maximum operations in a function (Phase 2.9, B3).

* `fmad_split_valid` and `fmad_fuse_valid`: G_FMAD and G_FMUL then G_FADD, in the two directions.
  The multiplication of `fmad_fuse_valid` has no other use.
* `fmad_shared_valid`: G_FMAD next to the same G_FMUL becomes a G_FADD of that product. There are two
  outputs. The other direction is wrong, because it separates one choice into two (29B13).
* `fused_keep_valid`: `x * 1 + -0` can return `x` for EACH `x`, also for a NaN.
* `fold_fused_valid` and `fold_extreme_valid`: constants.
* `extreme_valid`: one operation instead of another. `number_valid` is the refinement that LangRef.md names.
* `extreme_self_valid`: the minimum of `x` and `x` is `x`. It does not hold for the IEEE operations.

Each rule holds for each `FPEnv`.
-/

namespace GMIR
open RegionCore

private theorem formats {f : FPFormat} (h : f ∈ FPFormat.all) : f.width ≠ f.coins ∧ (∀ k : FPFused, f.width ≠ k.coins f) ∧
    f.width ≠ FPExtreme.coins f := by
  simp only [FPFormat.all, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> refine ⟨by decide, fun k => ?_, by decide⟩ <;> cases k <;> decide

private theorem separate_arith {f : FPFormat} (h : f ∈ FPFormat.all) (op : FPOp) (d a b t : Nat) :
    (FPInst.arith op f d a b t).separate = true := by simp [FPInst.separate, (formats h).1]
private theorem separate_fused {f : FPFormat} (h : f ∈ FPFormat.all) (k : FPFused) (d a b c t : Nat) :
    (FPInst.fused k f d a b c t).separate = true := by simp [FPInst.separate, (formats h).2.1 k]
private theorem separate_extreme {f : FPFormat} (h : f ∈ FPFormat.all) (op : FPExtreme) (d a b t : Nat) :
    (FPInst.extreme op f d a b t).separate = true := by simp [FPInst.separate, (formats h).2.2]

/-! ## One operation on both sides -/

theorem siteValue₃_refines {v w : Nat} {run : Nat → Nat → Nat → Nat → Nat} (n : Nat) {x x' y y' z z' : Value v}
    (r : GMIR.Refines x x') (s : GMIR.Refines y y') (t : GMIR.Refines z z') :
    GMIR.Refines (siteValue₃ w run n x y z) (siteValue₃ w run n x' y' z') := by
  rcases refines_iff.1 r with p | p
  · rw [p]; exact True.intro
  · rcases refines_iff.1 s with q | q
    · rw [q]; cases x <;> exact True.intro
    · rcases refines_iff.1 t with u | u
      · rw [u]; cases x <;> cases y <;> exact True.intro
      · rw [p, q, u]; exact Refines.refl _

private theorem one (env : FPEnv) (i : FPInst) : compileAll env [i] = i.compile env := List.append_nil _

/-- G_FMA or G_FMAD with related operands. -/
theorem FPSim.fused {D D' : Rel} {k : FPFused} {f : FPFormat} {d d' a a' b b' c c' t u : Nat}
    (ra : D.related f.width a a' = true) (rb : D.related f.width b b' = true) (rc : D.related f.width c c' = true)
    (sa : (FPInst.fused k f d a b c t).separate = true) (sb : (FPInst.fused k f d' a' b' c' u).separate = true)
    (ok : frameOK D [(k.coins f, t), (f.width, d)] [(k.coins f, u), (f.width, d')] [(f.width, d, d')] [] [] D'
      = true) : FPSim D [.fused k f d a b c t] [.fused k f d' a' b' c' u] D' := by
  intro env so sn hd rn r
  rw [one] at r ⊢
  obtain ⟨n, e⟩ := (FPInst.runs_iff sb).1 r
  have ro := (FPInst.runs_iff (env := env) (s := so) sa).2 ⟨n, rfl⟩
  simp only [FPInst.step] at e ro
  rw [← e] at r
  refine .inr ⟨_, _, ro, e.symm, ?_⟩
  have ro' : Runs (fusedSite env k f d a b c t) so _ := ro
  have r' : Runs (fusedSite env k f d' a' b' c' u) sn _ := r
  refine hd.frame ok (fun _ _ no => ro'.keep no) (fun _ _ no => r'.keep no) ?_ (by simp) (by simp)
  intro w' x y mem
  simp only [List.mem_singleton, Prod.mk.injEq] at mem
  obtain ⟨rfl, rfl, rfl⟩ := mem
  simp only [siteRegs₃, Regs.set_same]
  exact siteValue₃_refines _ (hd.related ra) (hd.related rb) (hd.related rc)

/-- One minimum or maximum operation with related operands. -/
theorem FPSim.extreme {D D' : Rel} {op : FPExtreme} {f : FPFormat} {d d' a a' b b' t u : Nat}
    (ra : D.related f.width a a' = true) (rb : D.related f.width b b' = true)
    (sa : (FPInst.extreme op f d a b t).separate = true) (sb : (FPInst.extreme op f d' a' b' u).separate = true)
    (ok : frameOK D [(FPExtreme.coins f, t), (f.width, d)] [(FPExtreme.coins f, u), (f.width, d')] [(f.width, d, d')] [] []
      D' = true) : FPSim D [.extreme op f d a b t] [.extreme op f d' a' b' u] D' := by
  intro env so sn hd rn r
  rw [one] at r ⊢
  obtain ⟨n, e⟩ := (FPInst.runs_iff sb).1 r
  have ro := (FPInst.runs_iff (env := env) (s := so) sa).2 ⟨n, rfl⟩
  simp only [FPInst.step] at e ro
  rw [← e] at r
  refine .inr ⟨_, _, ro, e.symm, ?_⟩
  have ro' : Runs (extremeSite env op f d a b t) so _ := ro
  have r' : Runs (extremeSite env op f d' a' b' u) sn _ := r
  refine hd.frame ok (fun _ _ no => ro'.keep no) (fun _ _ no => r'.keep no) ?_ (by simp) (by simp)
  intro w' x y mem
  simp only [List.mem_singleton, Prod.mk.injEq] at mem
  obtain ⟨rfl, rfl, rfl⟩ := mem
  simp only [siteRegs₂, Regs.set_same]
  exact siteValue₂_refines _ (hd.related ra) (hd.related rb)

/-! ## G_FMAD, and G_FMUL then G_FADD -/

/-- The value of G_FMUL with the choice `i`, then G_FADD with the choice `j`. -/
private def pair {w : Nat} (env : FPEnv) (f : FPFormat) (i j : Nat) (x y z : Value w) : Value w :=
  siteValue₂ w (arithRun env .add f) j (siteValue₂ w (arithRun env .mul f) i x y) z

private theorem fmad_pair (env : FPEnv) (f : FPFormat) (n : Nat) (x y z : Value f.width) :
    siteValue₃ f.width (fusedRun env .fmad f) n x y z = pair env f (n % 2 ^ f.coins) (n / 2 ^ f.coins) x y z := by
  cases x <;> cases y <;> cases z <;> simp only [siteValue₃, siteValue₂, pair, fusedRun, fmadRun, BitVec.toNat_ofNat]

private theorem pair_refines {w : Nat} (env : FPEnv) (f : FPFormat) (i j : Nat) {x x' y y' z z' : Value w}
    (r : GMIR.Refines x x') (s : GMIR.Refines y y') (t : GMIR.Refines z z') :
    GMIR.Refines (pair env f i j x y z) (pair env f i j x' y' z') :=
  siteValue₂_refines _ (siteValue₂_refines _ r s) t

private theorem two_coins (f : FPFormat) : 2 ^ FPFused.fmad.coins f = 2 ^ f.coins * 2 ^ f.coins := by
  rw [← Nat.pow_add, FPFused.coins, Nat.two_mul]

/-- One number for the two choices. -/
private theorem split_number (f : FPFormat) (i j : Nat) :
    ∃ n, n % 2 ^ FPFused.fmad.coins f % 2 ^ f.coins = i % 2 ^ f.coins ∧
      n % 2 ^ FPFused.fmad.coins f / 2 ^ f.coins = j % 2 ^ f.coins := by
  have pos : 0 < 2 ^ f.coins := Nat.two_pow_pos _
  have hi := Nat.mod_lt i pos
  have hj := Nat.mod_lt j pos
  refine ⟨2 ^ f.coins * (j % 2 ^ f.coins) + i % 2 ^ f.coins, ?_⟩
  have lt : 2 ^ f.coins * (j % 2 ^ f.coins) + i % 2 ^ f.coins < 2 ^ FPFused.fmad.coins f := by
    rw [two_coins]
    calc _ < 2 ^ f.coins * (j % 2 ^ f.coins) + 2 ^ f.coins := by omega
      _ = 2 ^ f.coins * (j % 2 ^ f.coins + 1) := (Nat.mul_succ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ hj
  rw [Nat.mod_eq_of_lt lt, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div pos, Nat.div_eq_of_lt hi]
  exact ⟨rfl, Nat.add_zero _⟩

/-- G_FMUL to `m`, then G_FADD of `m` and `c` to `d`. -/
def mulAdd (f : FPFormat) (d m a b c t u : Nat) : List FPInst := [.arith .mul f m a b t, .arith .add f d m c u]

private theorem mulAdd_run {env : FPEnv} {f : FPFormat} (h : f ∈ FPFormat.all) {d m a b c t u : Nat} (cm : c ≠ m) (md : m ≠ d)
    (s : Regs) (ns : List Nat) : ∃ r, fpRun env (mulAdd f d m a b c t u) ns s = some r ∧
      r f.width m = siteValue₂ f.width (arithRun env .mul f) (ns.headD 0 % 2 ^ f.coins) (s f.width a) (s f.width b) ∧
      r f.width d = pair env f (ns.headD 0 % 2 ^ f.coins) (ns.tail.headD 0 % 2 ^ f.coins) (s f.width a) (s f.width b)
        (s f.width c) := by
  have w := (formats h).1
  refine ⟨_, rfl, ?_, ?_⟩
  · show siteRegs₂ f.width f.width f.coins _ d m c u (siteRegs₂ f.width f.width f.coins _ m a b t s _) _ f.width m = _
    rw [siteRegs₂, Regs.set_other _ _ _ _ _ _ (fun e => md e.2), Regs.set_other _ _ _ _ _ _ (fun e => w e.1), siteRegs₂,
      Regs.set_same]
  · show siteRegs₂ f.width f.width f.coins _ d m c u (siteRegs₂ f.width f.width f.coins _ m a b t s _) _ f.width d = _
    rw [siteRegs₂, Regs.set_same, siteRegs₂, Regs.set_same, Regs.set_other _ _ _ _ _ _ (fun e => cm e.2),
      Regs.set_other _ _ _ _ _ _ (fun e => w e.1)]
    rfl

section
variable {f : FPFormat} {a a' b b' c c' d d' m m' t t' u v : Nat}

/-- The inputs of the rules for three operands. -/
def three (f : FPFormat) (a a' b b' c c' : Nat) : List (Nat × Nat × Nat) :=
  [(f.width, a, a'), (f.width, b, b'), (f.width, c, c')]

private theorem three_in {so sn : Regs}
    (h : ∀ x ∈ three f a a' b b' c c', GMIR.Refines (so x.1 x.2.1) (sn x.1 x.2.2)) :
    GMIR.Refines (so f.width a) (sn f.width a') ∧ GMIR.Refines (so f.width b) (sn f.width b') ∧
      GMIR.Refines (so f.width c) (sn f.width c') :=
  ⟨h (f.width, a, a') (by simp [three]), h (f.width, b, b') (by simp [three]), h (f.width, c, c') (by simp [three])⟩

/-- 29B11, `LegalizerHelper::lowerFMad`: G_FMAD becomes G_FMUL, then G_FADD. -/
theorem fmad_split_valid (h : f ∈ FPFormat.all) (cm : c' ≠ m') (md : m' ≠ d') :
    FPValid [.fused .fmad f d a b c t] (mulAdd f d' m' a' b' c' u v) (three f a a' b b' c c') [(f.width, d, d')] := by
  refine FPValid.of_coins (by simp [separate_fused h]) (by simp [mulAdd, separate_arith h]) fun env so sn hin ns => ?_
  obtain ⟨ra, rb, rc⟩ := three_in hin
  obtain ⟨n, lo, hi⟩ := split_number f (ns.headD 0) (ns.tail.headD 0)
  obtain ⟨tn, en, _, vn⟩ := mulAdd_run (env := env) h (a := a') (b := b') (t := u) (u := v) cm md sn ns
  refine ⟨[n], ?_⟩
  show ∃ tn, _ ∧ _
  refine ⟨tn, en, fun o ho => ?_⟩
  obtain rfl := List.mem_singleton.1 ho
  show GMIR.Refines (siteRegs₃ f.width f.width (FPFused.fmad.coins f) (fusedRun env .fmad f) d a b c t so
    (n % 2 ^ FPFused.fmad.coins f) f.width d) (tn f.width d')
  rw [siteRegs₃, Regs.set_same, vn, fmad_pair, lo, hi]
  exact pair_refines env f _ _ ra rb rc

/-- 29B11: G_FMUL, then G_FADD, becomes G_FMAD, if the product has no other use. -/
theorem fmad_fuse_valid (h : f ∈ FPFormat.all) (cm : c ≠ m) (md : m ≠ d) :
    FPValid (mulAdd f d m a b c t u) [.fused .fmad f d' a' b' c' v] (three f a a' b b' c c') [(f.width, d, d')] := by
  refine FPValid.of_coins (by simp [mulAdd, separate_arith h]) (by simp [separate_fused h]) fun env so sn hin ns => ?_
  obtain ⟨ra, rb, rc⟩ := three_in hin
  have lt : ns.headD 0 % 2 ^ FPFused.fmad.coins f / 2 ^ f.coins < 2 ^ f.coins :=
    Nat.div_lt_of_lt_mul (by rw [← two_coins]; exact Nat.mod_lt _ (Nat.two_pow_pos _))
  obtain ⟨to, eo, _, vo⟩ := mulAdd_run (env := env) h (a := a) (b := b) (t := t) (u := u) cm md so
    [ns.headD 0 % 2 ^ FPFused.fmad.coins f, ns.headD 0 % 2 ^ FPFused.fmad.coins f / 2 ^ f.coins]
  refine ⟨[ns.headD 0 % 2 ^ FPFused.fmad.coins f, ns.headD 0 % 2 ^ FPFused.fmad.coins f / 2 ^ f.coins], ?_⟩
  rw [eo]
  refine ⟨_, rfl, fun o ho => ?_⟩
  obtain rfl := List.mem_singleton.1 ho
  show GMIR.Refines (to f.width d) (siteRegs₃ f.width f.width (FPFused.fmad.coins f) (fusedRun env .fmad f) d' a' b' c' v sn
    (ns.headD 0 % 2 ^ FPFused.fmad.coins f) f.width d')
  simp only [List.headD_cons, List.tail_cons, Nat.mod_eq_of_lt lt] at vo
  rw [siteRegs₃, Regs.set_same, vo, fmad_pair]
  exact pair_refines env f _ _ ra rb rc

/-- 29B13: the product has a second use. A G_FMAD next to it becomes a G_FADD of the product. -/
theorem fmad_shared_valid (h : f ∈ FPFormat.all) (am : a ≠ m) (bm : b ≠ m) (cm : c ≠ m) (md : m ≠ d) (cm' : c' ≠ m')
    (md' : m' ≠ d') :
    FPValid [.arith .mul f m a b t, .fused .fmad f d a b c t'] (mulAdd f d' m' a' b' c' u v) (three f a a' b b' c c')
      [(f.width, m, m'), (f.width, d, d')] := by
  refine FPValid.of_coins (by simp [separate_arith h, separate_fused h]) (by simp [mulAdd, separate_arith h])
    fun env so sn hin ns => ?_
  obtain ⟨ra, rb, rc⟩ := three_in hin
  obtain ⟨n, lo, hi⟩ := split_number f (ns.headD 0) (ns.tail.headD 0)
  obtain ⟨tn, en, wn, vn⟩ := mulAdd_run (env := env) h (a := a') (b := b') (t := u) (u := v) cm' md' sn ns
  let s := siteRegs₂ f.width f.width f.coins (arithRun env .mul f) m a b t so (ns.headD 0 % 2 ^ f.coins)
  have other : ∀ r, r ≠ m → s f.width r = so f.width r := fun r ne => by
    show siteRegs₂ f.width f.width f.coins _ m a b t so _ f.width r = _
    rw [siteRegs₂, Regs.set_other _ _ _ _ _ _ (fun e => ne e.2), Regs.set_other _ _ _ _ _ _ (fun e => (formats h).1 e.1)]
  refine ⟨[ns.headD 0, n], ?_⟩
  show ∃ tn, _ ∧ _
  refine ⟨tn, en, fun o ho => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  · show GMIR.Refines (siteRegs₃ f.width f.width (FPFused.fmad.coins f) (fusedRun env .fmad f) d a b c t' s
      (n % 2 ^ FPFused.fmad.coins f) f.width m) (tn f.width m')
    rw [siteRegs₃, Regs.set_other _ _ _ _ _ _ (fun e => md e.2),
      Regs.set_other _ _ _ _ _ _ (fun e => (formats h).2.1 .fmad e.1), wn]
    show GMIR.Refines (siteRegs₂ f.width f.width f.coins _ m a b t so _ f.width m) _
    rw [siteRegs₂, Regs.set_same]
    exact siteValue₂_refines _ ra rb
  · show GMIR.Refines (siteRegs₃ f.width f.width (FPFused.fmad.coins f) (fusedRun env .fmad f) d a b c t' s
      (n % 2 ^ FPFused.fmad.coins f) f.width d) (tn f.width d')
    rw [siteRegs₃, Regs.set_same, vn, fmad_pair, lo, hi, other a am, other b bm, other c cm]
    exact pair_refines env f _ _ ra rb rc

end

/-! ## Constants -/

/-- A fold of three constants. `r` is a permitted result for each target. -/
theorem fold_fused_valid {k : FPFused} {f : FPFormat} (h : f ∈ FPFormat.all) {x y z r : Nat} (lx : x < 2 ^ f.width)
    (ly : y < 2 ^ f.width) (lz : z < 2 ^ f.width) (value : ∀ env, fusedRun env k f x y z 0 = r)
    (a b c d e t : Nat) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    FPValid [litInst f.width a x, litInst f.width b y, litInst f.width c z, .fused k f d a b c t] [litInst f.width e r] []
      [(f.width, d, e)] := by
  refine FPValid.of_coins (by simp [litInst, FPInst.separate, (formats h).2.1 k]) rfl fun env so sn _ ns => ⟨[], ?_⟩
  let s := ((so.set f.width a (.val (BitVec.ofNat f.width x))).set f.width b (.val (BitVec.ofNat f.width y))).set f.width c
    (.val (BitVec.ofNat f.width z))
  have at_a : s f.width a = .val (BitVec.ofNat f.width x) :=
    (Regs.set_other _ _ _ _ _ _ fun e => ac e.2).trans
      ((Regs.set_other _ _ _ _ _ _ fun e => ab e.2).trans (Regs.set_same _ _ _ _))
  have at_b : s f.width b = .val (BitVec.ofNat f.width y) :=
    (Regs.set_other _ _ _ _ _ _ fun e => bc e.2).trans (Regs.set_same _ _ _ _)
  have at_c : s f.width c = .val (BitVec.ofNat f.width z) := Regs.set_same _ _ _ _
  show ∃ tn, _ ∧ _
  refine ⟨_, rfl, fun o ho => ?_⟩
  obtain rfl := List.mem_singleton.1 ho
  show GMIR.Refines (siteRegs₃ f.width f.width (k.coins f) (fusedRun env k f) d a b c t s (0 % 2 ^ k.coins f) f.width d)
    ((sn.set f.width e (.val (BitVec.ofNat f.width r))) f.width e)
  rw [siteRegs₃, Regs.set_same, Regs.set_same, at_a, at_b, at_c]
  simp only [siteValue₃, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lx, Nat.mod_eq_of_lt ly, Nat.mod_eq_of_lt lz, Nat.zero_mod, value]
  exact .refl _

/-- The registers after three constants. -/
private def threeLits (w a b c x y z : Nat) (s : Regs) : Regs :=
  ((s.set w a (.val (BitVec.ofNat w x))).set w b (.val (BitVec.ofNat w y))).set w c (.val (BitVec.ofNat w z))

private theorem three_lits {w a b c x y z : Nat} (s : Regs) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    threeLits w a b c x y z s w a = .val (BitVec.ofNat w x) ∧ threeLits w a b c x y z s w b = .val (BitVec.ofNat w y) ∧
      threeLits w a b c x y z s w c = .val (BitVec.ofNat w z) :=
  ⟨(Regs.set_other _ _ _ _ _ _ fun e => ac e.2).trans ((Regs.set_other _ _ _ _ _ _ fun e => ab e.2).trans (Regs.set_same _ _ _ _)),
    (Regs.set_other _ _ _ _ _ _ fun e => bc e.2).trans (Regs.set_same _ _ _ _), Regs.set_same _ _ _ _⟩

/-- 29B11: one operation instead of the other on constants for which each choice of the two gives `r`. -/
theorem fused_exact_valid {k k' : FPFused} {f : FPFormat} (h : f ∈ FPFormat.all) {x y z r : Nat} (lx : x < 2 ^ f.width)
    (ly : y < 2 ^ f.width) (lz : z < 2 ^ f.width) (old : ∀ env n, fusedRun env k f x y z n = r)
    (new : ∀ env n, fusedRun env k' f x y z n = r) (a b c d t d' t' : Nat) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    FPValid [litInst f.width a x, litInst f.width b y, litInst f.width c z, .fused k f d a b c t]
      [litInst f.width a x, litInst f.width b y, litInst f.width c z, .fused k' f d' a b c t'] [] [(f.width, d, d')] := by
  refine FPValid.of_coins (by simp [litInst, FPInst.separate, (formats h).2.1 k])
    (by simp [litInst, FPInst.separate, (formats h).2.1 k']) fun env so sn _ ns => ⟨[], ?_⟩
  obtain ⟨oa, ob, oc⟩ := three_lits (w := f.width) (x := x) (y := y) (z := z) so ab ac bc
  obtain ⟨na, nb, nc⟩ := three_lits (w := f.width) (x := x) (y := y) (z := z) sn ab ac bc
  show ∃ tn, _ ∧ _
  refine ⟨_, rfl, fun o ho => ?_⟩
  obtain rfl := List.mem_singleton.1 ho
  show GMIR.Refines (siteRegs₃ f.width f.width (k.coins f) (fusedRun env k f) d a b c t (threeLits f.width a b c x y z so)
      (0 % 2 ^ k.coins f) f.width d)
    (siteRegs₃ f.width f.width (k'.coins f) (fusedRun env k' f) d' a b c t' (threeLits f.width a b c x y z sn)
      (ns.tail.tail.tail.headD 0 % 2 ^ k'.coins f) f.width d')
  rw [siteRegs₃, siteRegs₃, Regs.set_same, Regs.set_same, oa, ob, oc, na, nb, nc]
  simp only [siteValue₃, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lx, Nat.mod_eq_of_lt ly, Nat.mod_eq_of_lt lz, old, new]
  exact .refl _

/-- A fold of two constants. The choice `n` gives `r`. -/
theorem fold_extreme_valid {env : FPEnv} {op : FPExtreme} {f : FPFormat} (h : f ∈ FPFormat.all) {x y r : Nat}
    (lx : x < 2 ^ f.width) (ly : y < 2 ^ f.width) (n : Nat) (value : extremeRun env op f x y n = r) (a b d e t : Nat)
    (ab : a ≠ b) :
    ChoiceValid (compileAll env [litInst f.width a x, litInst f.width b y, .extreme op f d a b t])
      (compileAll env [litInst f.width e r]) [] [(f.width, d, e)] := by
  refine ChoiceValid.of_fpRun (by simp [litInst, FPInst.separate, (formats h).2.2]) rfl fun so sn _ ns => ⟨[0, 0, n], ?_⟩
  let s := (so.set f.width a (.val (BitVec.ofNat f.width x))).set f.width b (.val (BitVec.ofNat f.width y))
  have at_a : s f.width a = .val (BitVec.ofNat f.width x) :=
    (Regs.set_other _ _ _ _ _ _ fun e => ab e.2).trans (Regs.set_same _ _ _ _)
  have at_b : s f.width b = .val (BitVec.ofNat f.width y) := Regs.set_same _ _ _ _
  show ∃ tn, _ ∧ _
  refine ⟨_, rfl, fun o ho => ?_⟩
  obtain rfl := List.mem_singleton.1 ho
  show GMIR.Refines (siteRegs₂ f.width f.width (FPExtreme.coins f) (extremeRun env op f) d a b t s
    (n % 2 ^ FPExtreme.coins f) f.width d) ((sn.set f.width e (.val (BitVec.ofNat f.width r))) f.width e)
  rw [siteRegs₂, Regs.set_same, Regs.set_same, at_a, at_b]
  simp only [siteValue₂, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lx, Nat.mod_eq_of_lt ly, extremeRun_mod, value]
  exact .refl _

/-! ## An operation that can return its operand -/

private theorem limits : ∀ f ∈ FPFormat.all, f.oneBits < 2 ^ f.width ∧ f.zero 1 < 2 ^ f.width := by decide +kernel

private theorem unchanged {f : FPFormat} (h : f ∈ FPFormat.all) {x : Nat} (lt : x < 2 ^ f.width) (n : f.isNaN x = true)
    {extra : Nat → Bool} {xs : List Nat} (mem : x ∈ xs) : NaNAllowed f extra (f.nans xs) x := by
  have e := FPFormat.nan_fields h lt n
  have mem' : (f.quietBit x, f.payload x) ∈ f.nans xs := by
    simp only [FPFormat.nans, List.mem_map, List.mem_filter]
    exact ⟨x, ⟨mem, n⟩, rfl⟩
  have s : f.sign x < 2 := Nat.mod_lt _ (by decide)
  have a := NaNAllowed.unchanged (f := f) (extra := extra) s mem' fun q p => by
    have d := Nat.div_add_mod (f.fraction x) (2 ^ (f.frac - 1))
    have z : f.fraction x = 0 := by
      rw [← d]
      show 2 ^ (f.frac - 1) * f.quietBit x + f.payload x = 0
      rw [q, p, Nat.mul_zero]
    simp [FPFormat.isNaN, z] at n
  rwa [e] at a

/-- `x * 1 + -0`, with one rounding or with two. -/
theorem fusedRun_keep (env : FPEnv) (k : FPFused) {f : FPFormat} (h : f ∈ FPFormat.all) {x : Nat} (lt : x < 2 ^ f.width) :
    ∃ n, n < 2 ^ k.coins f ∧ fusedRun env k f x f.oneBits (f.zero 1) n = x := by
  have nz := (FPFormat.constants f h).2.2.2.1
  have no := (FPFormat.constants f h).2.2.2.2.2.2.2.2.2.2.2.2
  cases k with
  | fmad =>
    obtain ⟨i, hi, ei⟩ := arithRun_keep env (op := .mul) h no lt fun n => FPFormat.arith_mul_one h lt n
    obtain ⟨j, hj, ej⟩ := arithRun_keep env (op := .add) h nz lt fun n => FPFormat.arith_add_zero h lt n
    exact (fmadRun_iff env f x f.oneBits (f.zero 1) x).2 ⟨i, j, hi, hj, by rw [ei, Nat.mod_eq_of_lt lt, ej]⟩
  | fma =>
    cases n : f.isNaN x with
    | false =>
      have z := (limits f h).2
      refine ⟨0, Nat.two_pow_pos _, ?_⟩
      simp only [fusedRun, fmaRun, n, no, nz, Bool.or_self, Bool.false_eq_true, ite_false, FPFormat.fused_add h lt z,
        FPFormat.arith_add_zero h lt n]
    | true => exact (fmaRun_nan_iff h (by simp only [n, Bool.true_or, ite_true])).2 (unchanged h lt n (by simp))

theorem fused_keep_valid (k : FPFused) {f : FPFormat} (h : f ∈ FPFormat.all) (a a' d o z t : Nat) (ao : a ≠ o) (az : a ≠ z)
    (oz : o ≠ z) :
    FPValid [litInst f.width o f.oneBits, litInst f.width z (f.zero 1), .fused k f d a o z t] [] [(f.width, a, a')]
      [(f.width, d, a')] := by
  refine FPValid.of_coins (by simp [litInst, FPInst.separate, (formats h).2.1 k]) rfl fun env so sn hin ns => ?_
  have r : GMIR.Refines (so f.width a) (sn f.width a') := hin (f.width, a, a') (List.mem_singleton.2 rfl)
  obtain ⟨lo, lz⟩ := limits f h
  let s := (so.set f.width o (.val (BitVec.ofNat f.width f.oneBits))).set f.width z (.val (BitVec.ofNat f.width (f.zero 1)))
  have at_a : s f.width a = so f.width a :=
    (Regs.set_other _ _ _ _ _ _ fun e => az e.2).trans (Regs.set_other _ _ _ _ _ _ fun e => ao e.2)
  have at_o : s f.width o = .val (BitVec.ofNat f.width f.oneBits) :=
    (Regs.set_other _ _ _ _ _ _ fun e => oz e.2).trans (Regs.set_same _ _ _ _)
  have at_z : s f.width z = .val (BitVec.ofNat f.width (f.zero 1)) := Regs.set_same _ _ _ _
  have result : ∃ n, GMIR.Refines (siteValue₃ f.width (fusedRun env k f) (n % 2 ^ k.coins f) (so f.width a)
      (.val (BitVec.ofNat f.width f.oneBits)) (.val (BitVec.ofNat f.width (f.zero 1)))) (sn f.width a') := by
    cases v : so f.width a with
    | poison => exact ⟨0, True.intro⟩
    | val x =>
      obtain ⟨n, lt, e⟩ := fusedRun_keep env k h x.isLt
      refine ⟨n, ?_⟩
      rw [v] at r
      simpa only [siteValue₃, Nat.mod_eq_of_lt lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lo, Nat.mod_eq_of_lt lz, e,
        BitVec.ofNat_toNat, BitVec.setWidth_eq] using r
  obtain ⟨n, res⟩ := result
  refine ⟨[0, 0, n], ?_⟩
  show ∃ tn, _ ∧ _
  refine ⟨sn, rfl, fun q hq => ?_⟩
  obtain rfl := List.mem_singleton.1 hq
  show GMIR.Refines (siteRegs₃ f.width f.width (k.coins f) (fusedRun env k f) d a o z t s (n % 2 ^ k.coins f) f.width d)
    (sn f.width a')
  rw [siteRegs₃, Regs.set_same, at_a, at_o, at_z]
  exact res

/-! ## Minimum and maximum operations -/

/-- One operation instead of another, if each result of the new one is a result of the old one. -/
theorem extreme_valid {env : FPEnv} {op op' : FPExtreme} {f : FPFormat} (h : f ∈ FPFormat.all)
    (sub : ∀ x y n, ∃ k, k < 2 ^ FPExtreme.coins f ∧ extremeRun env op f x y k = extremeRun env op' f x y n)
    (a a' b b' d d' t u : Nat) :
    ChoiceValid (compileAll env [.extreme op f d a b t]) (compileAll env [.extreme op' f d' a' b' u])
      [(f.width, a, a'), (f.width, b, b')] [(f.width, d, d')] := by
  refine ChoiceValid.of_fpRun (by simp [separate_extreme h]) (by simp [separate_extreme h]) fun so sn hin ns => ?_
  have ra : GMIR.Refines (so f.width a) (sn f.width a') := hin (f.width, a, a') (by simp)
  have rb : GMIR.Refines (so f.width b) (sn f.width b') := hin (f.width, b, b') (by simp)
  have result : ∃ k, GMIR.Refines (siteValue₂ f.width (extremeRun env op f) (k % 2 ^ FPExtreme.coins f) (so f.width a)
      (so f.width b)) (siteValue₂ f.width (extremeRun env op' f) (ns.headD 0 % 2 ^ FPExtreme.coins f) (sn f.width a')
        (sn f.width b')) := by
    cases va : so f.width a with
    | poison => exact ⟨0, True.intro⟩
    | val x =>
      cases vb : so f.width b with
      | poison => exact ⟨0, True.intro⟩
      | val y =>
        rw [va] at ra; rw [vb] at rb
        have ea := (refines_iff.1 ra).resolve_left (by simp)
        have eb := (refines_iff.1 rb).resolve_left (by simp)
        obtain ⟨k, lt, e⟩ := sub x.toNat y.toNat (ns.headD 0 % 2 ^ FPExtreme.coins f)
        refine ⟨k, ?_⟩
        rw [← ea, ← eb]
        simp only [siteValue₂, Nat.mod_eq_of_lt lt, e]
        exact .refl _
  obtain ⟨k, res⟩ := result
  refine ⟨[k], ?_⟩
  show ∃ tn, _ ∧ _
  refine ⟨_, rfl, fun o ho => ?_⟩
  obtain rfl := List.mem_singleton.1 ho
  show GMIR.Refines (siteRegs₂ f.width f.width (FPExtreme.coins f) (extremeRun env op f) d a b t so
    (k % 2 ^ FPExtreme.coins f) f.width d) (siteRegs₂ f.width f.width (FPExtreme.coins f) (extremeRun env op' f) d' a' b' u sn
      (ns.headD 0 % 2 ^ FPExtreme.coins f) f.width d')
  rw [siteRegs₂, siteRegs₂, Regs.set_same, Regs.set_same]
  exact res

private theorem NaNAllowed.wider {f : FPFormat} {e e' : Nat → Bool} {ins : List (Nat × Nat)} {y : Nat}
    (le : ∀ p, e p = true → e' p = true) (a : NaNAllowed f e ins y) : NaNAllowed f e' ins y := by
  cases a with
  | preferred s => exact .preferred s
  | quieting s m => exact .quieting s m
  | unchanged s m n => exact .unchanged s m n
  | extra s l t => exact .extra s l (le _ t)

/-- 29B12: each result of `minimumnum` is a result of `minnum`, for each reading of `minnum`. The same is
    true for the maximum. LangRef.md, line 18018. -/
theorem number_results {op op' : FPExtreme} (pair : op = .minnum ∧ op' = .minimumnum ∨ op = .maxnum ∧ op' = .maximumnum)
    {f : FPFormat} (h : f ∈ FPFormat.all) (env : FPEnv) (x y n : Nat) :
    ∃ k, k < 2 ^ FPExtreme.coins f ∧ extremeRun env op f x y k = extremeRun env op' f x y n := by
  have rules : op.rule = .num ∧ op'.rule = .number ∧ op.isMax = op'.isMax := by
    rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
  have pos : 0 < 2 ^ FPExtreme.coins f := Nat.two_pow_pos _
  have zero : (0 % 2 == 1) = false := rfl
  cases nx : f.isNaN x <;> cases ny : f.isNaN y
  · refine ⟨0, pos, ?_⟩
    simp only [extremeRun, nx, ny, rules, zero, Bool.and_false, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq]
  · refine ⟨0, pos, ?_⟩
    simp only [extremeRun, nx, ny, rules, zero, Nat.zero_div, Bool.and_false, Bool.false_eq_true, ite_false, ite_true, ite_self]
  · refine ⟨0, pos, ?_⟩
    simp only [extremeRun, nx, ny, rules, zero, Nat.zero_div, Bool.and_false, Bool.false_eq_true, ite_false, ite_true, ite_self]
  · refine (extremeRun_both_iff h nx ny).2 ?_
    have e : extremeRun env op' f x y n = nanResult f (op'.extra env f [x, y]) (f.nans [x, y]) (n % 2 ^ f.coins) := by
      simp only [extremeRun, nx, ny, rules, ite_true, ite_false, reduceCtorEq]
    rw [e, ite_eq_right (by rw [rules.1]; decide)]
    refine (nanResult_allowed _ _ _ _).wider fun p t => ?_
    rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [FPExtreme.extra, FPExtreme.wider, Bool.and_self, Bool.and_eq_true] at t ⊢ <;> exact t.2

private theorem empty_extra {op : FPExtreme} {f : FPFormat} {env : FPEnv} (none : ∀ k xs p, env.extra k xs p = false)
    (xs : List Nat) (p : Nat) : op.extra env f xs p = false := by simp only [FPExtreme.extra, none, Bool.false_and]

/-- 29B12: the other direction holds if a reading orders the zeros and gives the number for a signaling NaN.
    No source of the pin has this reading. -/
theorem num_results {op op' : FPExtreme} (pair : op = .minnum ∧ op' = .minimumnum ∨ op = .maxnum ∧ op' = .maximumnum)
    {f : FPFormat} {env : FPEnv} (none : ∀ k xs p, env.extra k xs p = false)
    (zeros : env.zeros = false) (signaling : env.signaling = false) (x y n : Nat) :
    ∃ k, k < 2 ^ FPExtreme.coins f ∧ extremeRun env op' f x y k = extremeRun env op f x y n := by
  have rules : op.rule = .num ∧ op'.rule = .number ∧ op.isMax = op'.isMax := by
    rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
  have same : op.extra env f [x, y] = op'.extra env f [x, y] := funext fun p => by
    rw [empty_extra none, empty_extra none]
  refine ⟨n % 2 ^ FPExtreme.coins f, Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
  rw [extremeRun_mod]
  simp only [extremeRun, rules, same, zeros, signaling, Bool.false_and, Bool.false_eq_true, ite_false, ite_self,
    reduceCtorEq]

/-- 29B12: an IEEE operation can take the place of `minnum` if a signaling NaN can give a NaN. This is the
    reading of LangRef.md. -/
theorem ieee_results {op op' : FPExtreme} (pair : op = .minnum ∧ op' = .minnum_ieee ∨ op = .maxnum ∧ op' = .maxnum_ieee)
    {f : FPFormat} (h : f ∈ FPFormat.all) {env : FPEnv} (none : ∀ k xs p, env.extra k xs p = false)
    (signaling : env.signaling = true) (x y n : Nat) :
    ∃ k, k < 2 ^ FPExtreme.coins f ∧ extremeRun env op f x y k = extremeRun env op' f x y n := by
  have rules : op.rule = .num ∧ op'.rule = .ieee ∧ op.isMax = op'.isMax := by
    rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
  have pos : 0 < 2 ^ f.coins := Nat.two_pow_pos _
  have double : 2 ^ FPExtreme.coins f = 2 ^ f.coins + 2 ^ f.coins := by rw [FPExtreme.coins, Nat.pow_succ, Nat.mul_two]
  have zero : (0 % 2 == 1) = false := rfl
  have size : 2 ^ f.coins = 2 ^ (f.frac - 1) * 8 ∧ 2 ≤ 2 ^ (f.frac - 1) := by
    simp only [FPFormat.all, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  by_cases nan : op'.toNaN f x y
  · -- The high bit of the choice selects the NaN.
    have a := (extremeRun_nan_iff (env := env) h nan).1 ⟨_, Nat.mod_lt _ (Nat.two_pow_pos _), extremeRun_mod env op' f x y n⟩
    rw [ite_eq_left rules.2.1] at a
    have b : NaNAllowed f (op.extra env f [x, y]) (f.nans [x, y]) (extremeRun env op' f x y n) := by
      generalize extremeRun env op' f x y n = r at a
      cases a with
      | preferred s => exact .preferred s
      | quieting s m => obtain ⟨j, hj, e⟩ := List.mem_map.1 m; cases e; exact .quieting s (q := j.1) hj
      | unchanged s m _ => obtain ⟨j, hj, e⟩ := List.mem_map.1 m; cases e; exact .quieting s (q := j.1) hj
      | extra _ _ t => rw [empty_extra none] at t; cases t
    obtain ⟨k, lt, e⟩ := (nanAllowed_iff (Nat.le_trans (f.nans_le x y) size.2)).1 b
    rw [← size.1] at lt
    refine ⟨2 ^ f.coins + k, by omega, ?_⟩
    have low : (2 ^ f.coins + k) % 2 ^ f.coins = k := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt lt]
    have high : ((2 ^ f.coins + k) / 2 ^ f.coins % 2 == 1) = true := by
      rw [Nat.add_div_left _ pos, Nat.div_eq_of_lt lt]; rfl
    rw [← e]
    rcases nan with ⟨nx, ny⟩ | ⟨nx, ny, q⟩ | ⟨nx, ny, q⟩
    · simp only [extremeRun, nx, ny, rules, low, ite_true, ite_false, reduceCtorEq]
    all_goals
      have q := (q.resolve_left (by rw [rules.2.1]; decide)).2
      simp only [extremeRun, nx, ny, rules, low, high, signaling, q, Bool.true_and, Bool.false_eq_true, ite_true, ite_false,
        reduceCtorEq]
  · refine ⟨0, Nat.two_pow_pos _, ?_⟩
    simp only [FPExtreme.toNaN, rules, true_and, reduceCtorEq, false_or, not_or, not_and, Classical.not_not] at nan
    obtain ⟨both, left, right⟩ := nan
    cases nx : f.isNaN x <;> cases ny : f.isNaN y
    · simp only [extremeRun, nx, ny, rules, zero, Bool.and_false, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq]
    · have q := right nx ny
      simp only [extremeRun, nx, ny, rules, q, Bool.false_eq_true, ite_false, ite_true]
    · have q := left nx ny
      simp only [extremeRun, nx, ny, rules, q, Bool.false_eq_true, ite_false, ite_true]
    · exact absurd ny (both nx)

theorem number_valid {op op' : FPExtreme} (pair : op = .minnum ∧ op' = .minimumnum ∨ op = .maxnum ∧ op' = .maximumnum)
    {f : FPFormat} (h : f ∈ FPFormat.all) (a a' b b' d d' t u : Nat) :
    FPValid [.extreme op f d a b t] [.extreme op' f d' a' b' u] [(f.width, a, a'), (f.width, b, b')] [(f.width, d, d')] :=
  fun env => extreme_valid h (number_results pair h env) a a' b b' d d' t u

/-- The minimum and the maximum of `x` and `x`. An IEEE operation must return a quiet NaN for a signaling one. -/
theorem extremeRun_self (env : FPEnv) {op : FPExtreme} (r : op.rule ≠ .ieee) {f : FPFormat} (h : f ∈ FPFormat.all) {x : Nat}
    (lt : x < 2 ^ f.width) : ∃ n, n < 2 ^ FPExtreme.coins f ∧ extremeRun env op f x x n = x := by
  cases n : f.isNaN x with
  | false =>
    refine ⟨0, Nat.two_pow_pos _, ?_⟩
    simp only [extremeRun, n, FPFormat.pick_self, Bool.false_eq_true, ite_false, ite_self]
  | true =>
    refine (extremeRun_both_iff h n n).2 ?_
    rw [ite_eq_right r]
    exact unchanged h lt n (by simp)

theorem extreme_self_valid {op : FPExtreme} (r : op.rule ≠ .ieee) {f : FPFormat} (h : f ∈ FPFormat.all) (a a' d t : Nat) :
    FPValid [.extreme op f d a a t] [] [(f.width, a, a')] [(f.width, d, a')] := by
  refine FPValid.of_coins (by simp [separate_extreme h]) rfl fun env so sn hin ns => ?_
  have ra : GMIR.Refines (so f.width a) (sn f.width a') := hin (f.width, a, a') (List.mem_singleton.2 rfl)
  have result : ∃ n, GMIR.Refines (siteValue₂ f.width (extremeRun env op f) (n % 2 ^ FPExtreme.coins f) (so f.width a)
      (so f.width a)) (sn f.width a') := by
    cases v : so f.width a with
    | poison => exact ⟨0, True.intro⟩
    | val x =>
      obtain ⟨n, lt, e⟩ := extremeRun_self env r h x.isLt
      refine ⟨n, ?_⟩
      rw [v] at ra
      simpa only [siteValue₂, Nat.mod_eq_of_lt lt, e, BitVec.ofNat_toNat, BitVec.setWidth_eq] using ra
  obtain ⟨n, res⟩ := result
  refine ⟨[n], ?_⟩
  show ∃ tn, _ ∧ _
  refine ⟨sn, rfl, fun q hq => ?_⟩
  obtain rfl := List.mem_singleton.1 hq
  show GMIR.Refines (siteRegs₂ f.width f.width (FPExtreme.coins f) (extremeRun env op f) d a a t so
    (n % 2 ^ FPExtreme.coins f) f.width d) (sn f.width a')
  rw [siteRegs₂, Regs.set_same]
  exact res

end GMIR
