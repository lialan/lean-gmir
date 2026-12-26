import GMIR.Packing
import GMIR.EntryContract

/-!
One sequential context. No other agent changes memory read by the function or
observes intermediate states. The caller proves the bytes from the actual
instruction prefixes, for each choice of the target, at the function entry.
-/

namespace GMIR.Packing
open RegionCore

/-- A source byte and the value the target masks before shifting it. -/
def Lane {w : Nat} (b : Value 8) (v : Value w) : Prop :=
  v ≠ .poison ∧ GMIR.Refines b (resizeVal false v)

theorem live {z : Regs} {c : EntryContract} (h : EntryContract.Holds c z)
    (w r : Nat) (hr : (w, r) ∈ c.defined) :
    Lane (resizeVal false (z w r)) (z w r) := by
  obtain ⟨x, hx⟩ := h w r hr
  exact ⟨by rw [hx]; simp, .refl _⟩

theorem frozen {w : Nat} (v : Value w) (n : Nat) :
    Lane (resizeVal false v) (freeze v (BitVec.ofNat w n)) := by
  cases v <;> simp [Lane, freeze, resizeVal, GMIR.Refines]

def Bytes {w : Nat} (xs : List (Value 8)) (v : Value w) : Prop :=
  ∀ k b, xs[k]? = some b → GMIR.Refines b (byteOf v k)

/-- A masked prefix has no bits above its last byte. This allows the next
    shifted byte to be joined without changing any earlier byte. -/
structure Prefix {w : Nat} (xs : List (Value 8)) (v : Value w) : Prop where
  bytes : Bytes xs v
  high : ∃ x, v = .val x ∧ ∀ i, 8 * xs.length ≤ i → x.getLsbD i = false

private theorem mask_bit {w : Nat} (i : Nat) :
    (BitVec.ofNat w 255).getLsbD i = decide (i < w ∧ i < 8) := by
  rw [BitVec.getLsbD_ofNat]
  have h : Nat.testBit 255 i = decide (i < 8) := by
    rw [show 255 = 2^8 - 1 by rfl, Nat.testBit_two_pow_sub_one]
  simp [h]

theorem firstByte {b : Value 8} {w : Nat} {v : Value w} (h : Lane b v) (room : 8 ≤ w) :
    Prefix [b] (Op.and.eval v (.val (BitVec.ofNat w 255))) := by
  obtain ⟨x, rfl⟩ : ∃ x, v = .val x := by cases v <;> simp_all [Lane]
  refine ⟨?_, x &&& BitVec.ofNat w 255, rfl, ?_⟩
  · rintro (_ | k) a ha
    · cases ha
      apply h.2.trans
      change x.setWidth 8 = BitVec.ofNat 8 ((x &&& BitVec.ofNat w 255).toNat / 256^0)
      apply BitVec.eq_of_getLsbD_eq
      intro t ht
      rw [byteOf_bits _ _ _ ht]
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, mask_bit]
      simp [ht, show t < w by omega]
    · simp at ha
  · intro i hi
    simp at hi
    simp [mask_bit, Nat.not_lt.mpr hi]

theorem appendByte {xs : List (Value 8)} {b : Value 8} {w : Nat} {v y : Value w}
    (p : Prefix xs v) (h : Lane b y) (room : 8 * xs.length + 8 ≤ w) :
    Prefix (xs ++ [b]) (Op.or.eval v (shift (· <<< ·)
      (Op.and.eval y (.val (BitVec.ofNat w 255))) (.val (BitVec.ofNat w (8 * xs.length))))) := by
  obtain ⟨x, rfl, high⟩ := p.high
  obtain ⟨z, rfl⟩ : ∃ z, y = .val z := by cases y <;> simp_all [Lane]
  let n := 8 * xs.length
  have small : n < w := by unfold n; omega
  have fits : n < 2^w := Nat.lt_trans small (Nat.lt_two_pow_self)
  let result := x ||| ((z &&& BitVec.ofNat w 255) <<< n)
  change Prefix _ (Op.or.eval (.val x) (shift (· <<< ·)
    (.val (z &&& BitVec.ofNat w 255)) (.val (BitVec.ofNat w n))))
  rw [shift, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, ite_eq_left small]
  refine ⟨?_, result, rfl, ?_⟩
  · intro k a ha
    change GMIR.Refines a (byteOf (.val result) k)
    by_cases lo : k < xs.length
    · rw [List.getElem?_append_left lo] at ha
      have same : byteOf (.val result) k = byteOf (.val x) k := by
        simp only [byteOf]
        congr 1
        apply BitVec.eq_of_getLsbD_eq
        intro t ht
        rw [byteOf_bits _ _ _ ht, byteOf_bits _ _ _ ht]
        have : 8 * k + t < n := by unfold n; omega
        simp only [result, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
        simp [this]
      rw [same]
      exact p.bytes _ _ ha
    · have lt := (List.getElem?_eq_some_iff.mp ha).choose
      simp at lt
      obtain rfl : k = xs.length := by omega
      simp at ha
      subst a
      have same : byteOf (.val result) xs.length = (resizeVal false (.val z) : Value 8) := by
        change Value.val (BitVec.ofNat 8 (result.toNat / 256 ^ xs.length)) = .val (z.setWidth 8)
        congr 1
        apply BitVec.eq_of_getLsbD_eq
        intro t ht
        rw [byteOf_bits _ _ _ ht]
        have inside : 8 * xs.length + t < w := by omega
        simp only [result, n, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
          mask_bit, high _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        simp [inside, ht, show t < w by omega, show ¬ 8 * xs.length + t < 8 * xs.length by omega]
      rw [same]
      exact h.2
  · intro i hi
    simp only [List.length_append, List.length_cons, List.length_nil] at hi
    have far : ¬ i - n < 8 := by unfold n; omega
    simp [result, high i (by omega), BitVec.getLsbD_shiftLeft, mask_bit, far]

def mask {w : Nat} (rev : Bool) (v : Value w) :=
  let m := Value.val (BitVec.ofNat w 255)
  if rev then Op.and.eval m v else Op.and.eval v m

def join {w : Nat} (rev : Bool) (x y : Value w) :=
  if rev then Op.or.eval y x else Op.or.eval x y

theorem mask_eq {w : Nat} (r : Bool) (v : Value w) :
    mask r v = Op.and.eval v (.val (BitVec.ofNat w 255)) := by
  cases r <;> cases v <;> simp [mask, Op.eval, band, strict, BitVec.and_comm] <;> rfl

theorem startByte {b : Value 8} {w : Nat} {v : Value w} (rev : Bool)
    (h : Lane b v) (room : 8 ≤ w) : Prefix [b] (mask rev v) := by
  rw [mask_eq]
  exact firstByte h room

theorem nextByte {xs : List (Value 8)} {b : Value 8} {w : Nat} {v y : Value w}
    (r s : Bool) (p : Prefix xs v) (h : Lane b y) (room : 8 * xs.length + 8 ≤ w) :
    Prefix (xs ++ [b]) (join s v (shift (· <<< ·)
      (mask r y) (.val (BitVec.ofNat w (8 * xs.length))))) := by
  have eq (a b : Value w) : join s a b = Op.or.eval a b := by
    cases s <;> cases a <;> cases b <;> simp [join, Op.eval, bor, strict, BitVec.or_comm] <;> rfl
  rw [eq, mask_eq]
  exact appendByte p h room

private def four (a b c d : Value 32) (i : Fin 4) : Value 32 :=
  [a, b, c, d][i.val]

theorem packed {a b c d : Value 8} {w x y z : Value 32}
    (h₀ : Lane a w) (h₁ : Lane b x) (h₂ : Lane c y) (h₃ : Lane d z) :
    Bytes [a, b, c, d] (strictPack (four w x y z)) := by
  have defined : ∀ i, four w x y z i ≠ .poison := by
    intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    exact h₀.1
    exact h₁.1
    exact h₂.1
    exact h₃.1
  intro k v get
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  let i : Fin 4 := ⟨k, by simpa using lt⟩
  rw [byte_strictPack _ defined i]
  have cases4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp at lt; omega
  rcases cases4 with rfl | rfl | rfl | rfl <;> cases get
  exact h₀.2
  exact h₁.2
  exact h₂.2
  exact h₃.2

/-- Any number of byte lanes. The word can define more bytes than the vector. -/
theorem Bytes.permits {xs : List (Value 8)} {w : Nat} {v : Value w}
    (h : Bytes xs v) (P : ObservationPolicy) (m : MemoryState) (st a : Nat) :
    P.Permits (m.storeLanes st a 1 false xs) (m.store st a xs.length false v) := by
  intro t b _
  by_cases inside : t = st ∧ a ≤ b ∧ b < a + xs.length
  · obtain ⟨rfl, lo, hi⟩ := inside
    have lt : b - a < xs.length := by omega
    have get := List.getElem?_eq_getElem (l := xs) lt
    have read := MemoryState.storeLanes_get (w := 8) (st := t) (big := false) (n := 1)
      (by decide) rfl xs m a _ _ get
    simp only [MemoryState.loadLane, Nat.mul_one, load_one] at read
    rw [show b = a + (b - a) by omega, read, MemoryState.store_byte _ _ _ lt]
    exact h _ _ get
  · rw [MemoryState.storeLanes_other _ _ _ (by simpa using inside),
        MemoryState.store_other _ _ _ inside]
    exact .refl _

def global (space aw addr reg align origin size : Nat) : MemoryEffect :=
  { kind := .store, place := .space space, aw, addr, reg, align, origin, size, w := 8 * size }

/-- The list of lane registers fixes the size of both effects. Preserve the
    address, original alignment, range check, permissions and MIR origins. -/
theorem refines {old new : MemoryProgram} {C : MemoryContract} {D : EntryContract}
    (op np ot nt : List ChoiceInst) (tag : String) (space aw addr dest reg align src dst : Nat)
    (l : List (Nat × Nat)) (c : Option Nat) (stores : List MemoryInst)
    (expand : ({ global space aw addr reg align src l.length with lanes := l.length } : MemoryEffect).vector
      1 l c = some stores)
    (left : old.blocks = [⟨op.map .pure ++ (stores ++ ot.map .pure), .ret tag []⟩])
    (right : new.blocks = [⟨np.map .pure ++ ([.access (global space aw dest reg align dst l.length)] ++ nt.map .pure), .ret tag []⟩])
    (oldtail : ∀ z, ∃ v, runWith ot [] z = some v)
    (newtail : ∀ z ns, ∃ v, runWith nt ns z = some v)
    (values : ∀ z, EntryContract.Holds D z → ∀ ns,
      ∃ s t, runWith op [] z = some s ∧ runWith np ns z = some t ∧
        t aw dest = s aw addr ∧ Bytes (l.map fun p => s 8 p.2) (t (8 * l.length) reg)) :
    old.RefinesOn C new (EntryContract.Holds D) := by
  refine TargetSim.behaviorRefines (Ms := old.machine) (Mt := new.machine) (R := MemoryObsRefines C)
    (is := MemoryProgram.init) (it := MemoryProgram.init) (A := fun z => EntryContract.Holds D z.1 ∧ C.Entry z.2)
    { V := fun a b => ∃ z, EntryContract.Holds D z.1 ∧ a = MemoryProgram.init z ∧ b = MemoryProgram.init z
      rank := fun _ _ => 0, log := fun _ => rfl, answer := ?_ } fun z h => ⟨z, h.1, rfl, rfl⟩
  rintro _ _ ⟨⟨z, m⟩, h, rfl, rfl⟩
  let start := MemoryProgram.init (z, m)
  let e := { global space aw addr reg align src l.length with lanes := l.length }
  let f := global space aw dest reg align dst l.length
  obtain ⟨s, _, hs, _⟩ := values z h []
  have before : MemoryRuns (op.map .pure) ⟨z, m⟩ (some ⟨s, m⟩) :=
    memoryRuns_pure.2 ⟨some s, runs_iff.2 ⟨[], hs⟩, rfl⟩
  have run := MemoryEffect.vector_store_runs expand rfl ⟨s, m⟩ (fun _ h => (h rfl).elim)
  have step : ∀ r, MemoryRuns (stores ++ ot.map .pure) ⟨s, m⟩ r → old.StepTo start ((Jump.ret tag []).close r) :=
    fun r hr => .inr ⟨⟨_, .ret tag []⟩, r, by rw [left]; rfl, before.append hr, rfl⟩
  cases good : e.whole ⟨s, m⟩ with
  | none =>
    rw [good] at run
    exact .inl ⟨start, ⟨0, .refl _⟩, step none (((run _).2 rfl).append_none _), rfl⟩
  | some a =>
    rw [good] at run
    obtain ⟨u, hu, _⟩ := run
    let xs := l.map fun p => s 8 p.2
    let st := (Place.space space).store
    let out := m.storeLanes st a 1 false xs
    obtain ⟨v, hv⟩ := oldtail u
    have source : old.StepTo start (.done ⟨⟨tag, []⟩, out⟩) :=
      step (some ⟨v, out⟩) (((hu _).2 rfl).append (memoryRuns_pure.2 ⟨some v, runs_iff.2 ⟨[], hv⟩, rfl⟩))
    have target : ∀ r, new.StepTo start r →
        ∃ mem, r = .done ⟨⟨tag, []⟩, mem⟩ ∧ C.policy.Permits out mem := by
      intro r hr
      simp only [MemoryProgram.StepTo, start, MemoryProgram.init, right, List.getElem?_cons_zero,
        reduceCtorEq, false_and, false_or, Option.some.injEq] at hr
      obtain ⟨_, result, rfl, runs, rfl⟩ := hr
      have computed : ∀ v, MemoryRuns (np.map .pure) ⟨z, m⟩ v →
          ∃ t, v = some ⟨t, m⟩ ∧ t aw dest = s aw addr ∧ Bytes xs (t (8 * l.length) reg) := by
        intro v hv
        obtain ⟨w, hw, rfl⟩ := memoryRuns_pure.1 hv
        obtain ⟨ns, hns⟩ := runs_iff.1 hw
        obtain ⟨s', t, hs', ht, same, bytes⟩ := values z h ns
        rw [hs] at hs'
        cases hs'
        rw [ht] at hns
        subst w
        exact ⟨t, rfl, same, bytes⟩
      rcases runs.append_split with ⟨bad, _⟩ | ⟨y, hy, last⟩
      · obtain ⟨_, impossible, _⟩ := computed _ bad
        contradiction
      obtain ⟨t, eq, same, bytes⟩ := computed _ hy
      cases eq
      have cell : f.cell t = e.cell s := by
        simp only [MemoryEffect.cell, f, e, global, same]
        cases s aw addr <;> rfl
      have written : f.run ⟨t, m⟩ =
          some ⟨t, m.store st a l.length false (t (8 * l.length) reg)⟩ := by
        unfold MemoryEffect.whole at good
        unfold MemoryEffect.run
        rw [cell]
        cases hc : e.cell s with
        | none => rw [hc] at good; contradiction
        | some b =>
          rw [hc] at good
          by_cases ok : m.allows 2 space b l.length = true <;>
            simp [e, f, global, MemoryEffect.level, Place.view, Place.store, ok] at good ⊢
          exact good ▸ rfl
      rcases last.append_split with ⟨bad, _⟩ | ⟨w, store, tail⟩
      · obtain ⟨_, bad⟩ := bad.single
        change f.run ⟨t, m⟩ = none at bad
        rw [written] at bad
        contradiction
      obtain ⟨_, store⟩ := store.single
      change f.run ⟨t, m⟩ = some w at store
      rw [written] at store
      cases store
      obtain ⟨res, suffixRuns, hres⟩ := memoryRuns_pure.1 tail
      obtain ⟨ns, hns⟩ := runs_iff.1 suffixRuns
      obtain ⟨_, ok⟩ := newtail t ns
      rw [ok] at hns
      subst res
      rw [hres]
      have permits := bytes.permits C.policy m st a
      rw [show xs.length = l.length by simp [xs]] at permits
      exact ⟨_, rfl, permits⟩
    refine .inr ⟨fun bad => ?_, fun o ho => ?_, fun _ hn => ?_⟩
    · obtain ⟨_, impossible, _⟩ := target _ bad
      contradiction
    · obtain ⟨mem, eq, permits⟩ := target _ ho
      cases eq
      exact ⟨_, ⟨start, ⟨0, .refl _⟩, source, rfl⟩, .refl _, permits⟩
    · obtain ⟨_, impossible, _⟩ := target _ hn
      contradiction

/-- Compare all source choices with a single ordinary vector store. The expansion's final
    range check has no MIR load result. Its permission and wrap checks are part
    of `whole`, and `vector_store_runs` accounts for the entire expansion. -/
def separates (C : MemoryContract) (old : FPMemoryProgram) (w : MemoryWitness)
    (tag : String) (e : MemoryEffect) (l : List (Nat × Nat)) (s : Regs) : Bool :=
  let m := (w.entry C).2
  match e.whole ⟨s, m⟩ with
  | none => false
  | some a =>
    let out := m.storeLanes e.place.store a 1 e.big (l.map fun p => s 8 p.2)
    let target := (SEnd.done tag []).probe w.probes (symBytes out)
    (w.probes.all fun p => C.observes p.1) &&
      symOldMemory old m.access w.probes (fun o => o.clash target) w.fuel 0 (symEntry w.regs) (symBytes m) 1

theorem not_refines {old new : MemoryProgram} {C : MemoryContract} {D : EntryContract}
    (src : FPMemoryProgram) (w : MemoryWitness) (pre post : List ChoiceInst) (tag : String)
    (e : MemoryEffect) (l : List (Nat × Nat)) (c : Option Nat) (stores : List MemoryInst)
    (ns : List Nat) (s : Regs)
    (legal : EntryContract.Holds D (entryRegs w.regs))
    (left : src.at .none = old)
    (right : new.blocks = [⟨pre.map .pure ++ (stores ++ post.map .pure), .ret tag []⟩])
    (expand : e.vector 1 l c = some stores) (kind : e.kind = .store) (space : e.place.base = none)
    (_coins : w.coins = [ns]) (_length : ns.length = pre.length + stores.length + post.length)
    (before : runWith pre ns (entryRegs w.regs) = some s)
    (after : ∀ z, ∃ t, runWith post (ns.drop (pre.length + stores.length)) z = some t)
    (check : separates C src w tag e l s = true) :
    ¬ old.RefinesOn C new (EntryContract.Holds D) := by
  subst old
  let m := (w.entry C).2
  have run := MemoryEffect.vector_store_runs expand kind ⟨s, m⟩ (fun _ h => (h space).elim)
  unfold separates at check
  cases good : e.whole ⟨s, (w.entry C).2⟩ with
  | none => simp only [good, Bool.false_eq_true] at check
  | some a =>
    rw [good] at run
    simp only [good, Bool.and_eq_true] at check
    obtain ⟨seen, clash⟩ := check
    obtain ⟨u, hu, _⟩ := run
    obtain ⟨v, hv⟩ := after u
    let out := m.storeLanes e.place.store a 1 e.big (l.map fun p => s 8 p.2)
    let obs : MemoryObs := ⟨⟨tag, []⟩, out⟩
    have first : MemoryRuns (pre.map .pure) ⟨entryRegs w.regs, m⟩ (some ⟨s, m⟩) :=
      memoryRuns_pure.2 ⟨some s, runs_iff.2 ⟨ns, before⟩, rfl⟩
    have step : new.StepTo (MemoryProgram.init (w.entry C)) (.done obs) :=
      .inr ⟨⟨_, .ret tag []⟩, some ⟨v, out⟩, by rw [right]; rfl,
        first.append (((hu _).2 rfl).append (memoryRuns_pure.2 ⟨some v, runs_iff.2 ⟨_, hv⟩, rfl⟩)), rfl⟩
    have bytes (ρ : List Bool) (ps : List (Nat × Nat)) :
        SeenHold ρ (ps.map fun p => (8, 0, symBytes out p.1 p.2)) (obs.probed ps).values := by
      induction ps with
      | nil => trivial
      | cons p ps ih => exact ⟨⟨rfl, rfl, SVal.ofValue_holds _ _⟩, ih⟩
    have mem : MemOK [false] m.access (symBytes m) m := ⟨rfl, fun _ _ => SVal.ofValue_holds _ _⟩
    have all := symOldMemory_ok FPEnv.none_idle (ρ0 := [false]) (P := fun o => ¬ MemoryObsRefines C o obs)
      (fun ρ g _ _ o h et hx rel =>
        SEnd.clash_ok (g.get (by rfl)) et hx (o' := obs.probed w.probes) rfl (bytes ρ _) h (rel.probed seen))
      (x := ⟨entryRegs w.regs, m⟩) (.refl _) (symEntry_ok w.regs) mem clash
    intro r
    obtain ⟨b, hb, rel⟩ := (r (w.entry C) ⟨legal, entryMemory_entry _ _ _⟩).2 (.ret [] obs)
      ⟨_, ⟨0, .refl _⟩, step, rfl⟩
    obtain ⟨o, eq, no⟩ := all.returns b hb
    rw [eq] at rel
    exact no (rel : ([] : List Empty) = [] ∧ MemoryObsRefines C o obs).2

end GMIR.Packing
