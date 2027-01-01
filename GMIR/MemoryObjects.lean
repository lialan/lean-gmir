import GMIR.MemorySplit
import GMIR.MemoryRefute
import GMIR.Above

/-!
The object of a pointer, and `inbounds` on a G_PTR_ADD.

A pointer `%p` of the function entry names one allocated object. Its first address and the address after its end are two more
entry registers, `lo` and `hi`, which both sides read. `ObjectOf.check` puts the rules of LangRef into a plain program:

* "load", "store" and Pointer Aliasing Rules: an access through a pointer that is based on `%p` must be inside of the object.
  The address becomes poison if it is not, so the access is undefined.
* "getelementptr", `inbounds`: the base and the result are in the object or at its end, and the sum has the property `nusw`.
  Else the result is poison. With the offset 0 there is no condition.

The object is an interval and the end does not wrap (Allocated Objects). Nothing else is assumed: a proof holds for each `lo` and
each `hi`, also for an object at the address 0. LLVM excludes this address only in the address space 0 (`NullPointerIsDefined`).

`refines_of_object` gives this claim from the claim about the plain programs. For one entry state there are two cases. If an old
access is outside of the object, then the old side is undefined. Else each new check holds, because `ObjectOf.covered` finds
each new address between the first and the last byte of old accesses that touch each other.
-/

namespace GMIR
open RegionCore

/-- The pointer in the entry register `root` of width `w`, and the entry registers with the bounds of its object. -/
structure ObjectOf where
  w : Nat
  root : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

/-! ## The checks -/

/-- `a` is an address of the object, or the address after its end. -/
def ObjectOf.reaches (o : ObjectOf) {w : Nat} (a : Expr w) : Expr 1 :=
  .bin .and (.cmp .ule (.input o.lo) a) (.cmp .ule a (.input o.hi))

/-- The `n` bytes at `a` are in the object. -/
def ObjectOf.holds (o : ObjectOf) (n : Nat) {w : Nat} (a : Expr w) : Expr 1 :=
  .bin .and (o.reaches a) (.cmp .ule (.lit (BitVec.ofNat w n)) (.bin .sub (.input o.hi) a))

/-- `nusw`: the sum of the unsigned address `p` and the signed offset `q` is an address. The sum is less than `p` if and only if the
offset is negative. -/
def signedOffset {w : Nat} (p q : Expr w) : Expr 1 :=
  .cmp .eq (.cmp .slt q (.lit 0)) (.cmp .ult (.bin .add p q) p)

def ObjectOf.inbounds (o : ObjectOf) {w : Nat} (p q : Expr w) : Expr 1 :=
  .bin .or (.cmp .eq q (.lit 0))
    (.bin .and (signedOffset p q) (.bin .and (o.reaches p) (o.reaches (.bin .add p q))))

/-! ## The place of an address

A fact says: if the register has a value, then it is the value of the entry register `p` plus `k`, or the constant `k`. -/

def placeIn (fs : List RegFact) (w q : Nat) : Option (Option Nat × Nat) :=
  (fs.find? fun f => f.w == w && f.q == q).map fun f => (f.p, f.k)

/-- The registers of a sum, with or without `nuw`. -/
def Expr.sumOf {w : Nat} (e : Expr w) : Option (Nat × Nat) :=
  match e with
  | .bin .add (.input p) (.input q) => some (p, q)
  | e => e.nuwSum

def Expr.seat (fs : List RegFact) {w : Nat} (e : Expr w) : Option (Option Nat × Nat) :=
  match e with
  | .lit x => some (none, x.toNat)
  | .input p => placeIn fs w p
  | .bin .add (.input p) (.lit x) => (placeIn fs w p).map fun r => (r.1, r.2 + x.toNat)
  | e => match e.sumOf with
    | none => none
    | some (p, c) => match placeIn fs w p, placeIn fs w c with
      | some r, some (none, k) => some (r.1, r.2 + k)
      | _, _ => none

def MemoryInst.seats (fs : List RegFact) : MemoryInst → List RegFact
  | .pure (.det i) =>
    (match i.e.seat fs with
      | some r => [⟨i.w, i.dst, r.1, r.2⟩]
      | none => []) ++ fs.filter fun f => !(f.w == i.w && f.q == i.dst)
  | .pure i => fs.filter fun f => !(f.w == i.def.1 && f.q == i.def.2)
  | .access e => fs.filter fun f => !(f.w == e.w && f.q == e.reg)

/-! ## The program with the checks -/

/-- The address is poison if the access is not in the object. -/
def ObjectOf.guard (o : ObjectOf) (e : MemoryEffect) : Inst :=
  ⟨e.aw, e.addr, .requireBit (o.holds e.size (.input (n := e.aw) e.addr)) (.input e.addr)⟩

def ObjectOf.flagSum (o : ObjectOf) (i : Inst) (p q : Nat) : Inst :=
  ⟨i.w, i.dst, .requireBit (o.inbounds (.input (n := i.w) p) (.input q)) i.e⟩

/-- `flags` has the registers of the sums with `inbounds`. There is no result if an address is not the pointer plus a constant. -/
def ObjectOf.check (o : ObjectOf) (flags : List Nat) : List RegFact → List MemoryInst → Option (List MemoryInst)
  | _, [] => some []
  | fs, .access e :: rest =>
    match placeIn fs e.aw e.addr, o.check flags ((MemoryInst.access e).seats fs) rest with
    | some (some p, _), some rest' =>
      if p = o.root ∧ e.aw = o.w ∧ e.size < 2 ^ o.w then some (.pure (.det (o.guard e)) :: .access e :: rest') else none
    | _, _ => none
  | fs, .pure (.det i) :: rest =>
    match o.check flags ((MemoryInst.pure (.det i)).seats fs) rest with
    | none => none
    | some rest' =>
      if i.w = o.w ∧ i.dst ∈ flags then
        match i.e.sumOf with
        | none => none
        | some (p, q) => match placeIn fs i.w p with
          | some (some r, _) => if r = o.root then some (.pure (.det (o.flagSum i p q)) :: rest') else none
          | _ => none
      else some (.pure (.det i) :: rest')
  | fs, .pure i :: rest => (o.check flags ((MemoryInst.pure i).seats fs) rest).map (.pure i :: ·)

def ObjectOf.start (o : ObjectOf) : List RegFact := [⟨o.w, o.root, some o.root, 0⟩]

/-- The instructions with the checks of the object. -/
def ObjectOf.confine (o : ObjectOf) (flags : List Nat) (A : List MemoryInst) : Option (List MemoryInst) :=
  o.check flags o.start A

/-! ## The conditions of the proof -/

/-- What one check needs: the bytes of an access at `root + k`, or the two addresses of a sum. -/
inductive ObjectAsk where
  | bytes (k n : Nat)
  | sum (k r : Nat)
  | never

def ObjectOf.asks (o : ObjectOf) (flags : List Nat) : List RegFact → List MemoryInst → List ObjectAsk
  | _, [] => []
  | fs, i :: rest =>
    (match i with
      | .access e => match placeIn fs e.aw e.addr with
        | some (_, k) => [.bytes k e.size]
        | none => []
      | .pure (.det i) => if i.w = o.w ∧ i.dst ∈ flags then
          match i.e.sumOf with
          | none => []
          | some (p, q) => match placeIn fs i.w p, placeIn fs i.w q with
            | some (_, k), some (none, c) => [.sum k (k + c)]
            | _, _ => [.never]
        else []
      | .pure _ => []) ++ o.asks flags (i.seats fs) rest

/-- The instruction does not write the bounds. -/
def ObjectOf.spares (o : ObjectOf) (i : MemoryInst) : Bool :=
  let d := match i with
    | .pure i => i.def
    | .access e => (e.w, e.reg)
  d != (o.w, o.lo) && d != (o.w, o.hi)

/-- The checks of the old side only remove defined results, so each instruction must be monotone. -/
def MemoryInst.simple : MemoryInst → Bool
  | .pure (.det i) => i.mono
  | .pure (.anyext ..) => true
  -- The value does not depend on the state.
  | .pure (.pick ..) => true
  | .pure _ => false
  | .access e => match e.place with
    | .space _ => e.kind == .load || e.kind == .store
    | .frame .. => false

/-- The distance from `d` to `k` around the address space. -/
def gapFrom (w d k : Nat) : Nat := (k + (2 ^ w - d % 2 ^ w)) % 2 ^ w

/-- The end of the old bytes that start at `d` and touch each other, relative to `d`. -/
def extent (w d : Nat) (old : List (Nat × Nat)) : Nat → Nat → Nat
  | 0, m => m
  | n+1, m => extent w d old n (old.foldl (fun m x => if gapFrom w d x.1 ≤ m then max m (gapFrom w d x.1 + x.2) else m) m)

def bytesOf (l : List ObjectAsk) : List (Nat × Nat) :=
  l.filterMap fun
    | .bytes k n => some (k, n)
    | _ => none

def ObjectOf.covered (o : ObjectOf) (old : List (Nat × Nat)) (a : ObjectAsk) : Bool :=
  old.any fun x =>
    let m := extent o.w x.1 old old.length 0
    match a with
    | .bytes k n => decide (gapFrom o.w x.1 k + n ≤ m)
    | .sum k r => decide (gapFrom o.w x.1 k ≤ m) && decide (gapFrom o.w x.1 r ≤ m) && decide (2 * m < 2 ^ o.w)
    | .never => false

def ObjectOf.coveredOK (o : ObjectOf) (f g : List Nat) (A B : List MemoryInst) : Bool :=
  A.all (fun i => i.simple && o.spares i) && B.all o.spares &&
    (o.asks g o.start B).all (o.covered (bytesOf (o.asks f o.start A)))

/-! ## The checks as numbers -/

/-- The `n` bytes at `v` are in the object of the entry state `z`. -/
def ObjectOf.Has (o : ObjectOf) (z : Regs) (v : BitVec o.w) (n : Nat) : Prop :=
  ∃ l h : BitVec o.w, z o.w o.lo = .val l ∧ z o.w o.hi = .val h ∧ l.toNat ≤ v.toNat ∧ v.toNat + n ≤ h.toNat

theorem and_ofBool (a b : Bool) :
    Op.and.eval (.val (BitVec.ofBool a)) (.val (BitVec.ofBool b)) = .val (BitVec.ofBool (a && b)) := by
  cases a <;> cases b <;> rfl

theorem requireBit_poison {w : Nat} (c : Value 1) : requireBit c (.poison : Value w) = .poison := by
  cases c with
  | poison => rfl
  | val c => simp [requireBit, choose]

theorem requireBit_ofBool {w : Nat} (b : Bool) (x : Value w) :
    requireBit (.val (BitVec.ofBool b)) x = if b then x else .poison := by cases b <;> rfl

theorem reaches_eval {o : ObjectOf} {s : Regs} {a : Expr o.w} {l h v : BitVec o.w} (hl : s o.w o.lo = .val l)
    (hh : s o.w o.hi = .val h) (ha : a.eval s.env = .val v) :
    (o.reaches a).eval s.env = .val (BitVec.ofBool (decide (l.toNat ≤ v.toNat) && decide (v.toNat ≤ h.toNat))) := by
  have hl' : s.env.read o.w o.lo = .val l := hl
  have hh' : s.env.read o.w o.hi = .val h := hh
  simp only [ObjectOf.reaches, Expr.eval, ha, hl', hh', compareVal]
  exact and_ofBool _ _

/-- The value of a checked address. -/
theorem ObjectOf.guard_eval {o : ObjectOf} {s : Regs} {n : Nat} (hn : n < 2 ^ o.w) {a : Expr o.w} {v : BitVec o.w} :
    (Expr.requireBit (o.holds n a) a).eval s.env = .val v ↔ a.eval s.env = .val v ∧ o.Has s v n := by
  simp only [Expr.eval]
  cases ha : a.eval s.env with
  | poison => simp [requireBit_poison]
  | val x =>
    cases hl : s o.w o.lo with
    | poison =>
      have hl' : s.env.read o.w o.lo = .poison := hl
      simp [ObjectOf.holds, ObjectOf.reaches, Expr.eval, hl', compareVal, Op.eval, band, strict, requireBit, choose, ObjectOf.Has,
        hl]
    | val l =>
      cases hh : s o.w o.hi with
      | poison =>
        have hl' : s.env.read o.w o.lo = .val l := hl
        have hh' : s.env.read o.w o.hi = .poison := hh
        simp [ObjectOf.holds, ObjectOf.reaches, Expr.eval, hl', hh', ha, compareVal, Op.eval, band, sub, strict, requireBit,
          choose, ObjectOf.Has, hh]
      | val h =>
        have hh' : s.env.read o.w o.hi = .val h := hh
        have key : (o.holds n a).eval s.env =
            .val (BitVec.ofBool (decide (l.toNat ≤ x.toNat) && decide (x.toNat + n ≤ h.toNat))) := by
          simp only [ObjectOf.holds, Expr.eval, reaches_eval hl hh ha, hh', ha, Op.eval, compareVal]
          refine (and_ofBool _ _).trans ?_
          congr 2
          have xl := x.isLt
          have yl := h.isLt
          simp only [BitVec.ule, BitVec.toNat_ofNat, BitVec.toNat_sub, Nat.mod_eq_of_lt hn]
          by_cases c : x.toNat ≤ h.toNat
          · rw [show 2 ^ o.w - x.toNat + h.toNat = (h.toNat - x.toNat) + 2 ^ o.w by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
            simp only [c, decide_true, Bool.and_true]
            congr 1
            exact decide_eq_decide.2 (by omega)
          · simp only [c, decide_false, Bool.and_false, Bool.false_and]
            symm
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
            exact .inr (by omega)
        rw [key, requireBit_ofBool]
        constructor
        · intro e
          split at e
          · rename_i c
            simp only [Bool.and_eq_true, decide_eq_true_eq] at c
            cases e
            exact ⟨rfl, l, h, hl, hh, c.1, c.2⟩
          · cases e
        · rintro ⟨e, l', h', hl2, hh2, a1, a2⟩
          cases e
          rw [hl] at hl2
          rw [hh] at hh2
          cases hl2
          cases hh2
          simp [a1, a2]

/-- The two addresses of a sum are in the object, and the sign of the offset agrees. -/
def ObjectOf.Sound (o : ObjectOf) (z : Regs) (v y : BitVec o.w) : Prop :=
  o.Has z v 0 ∧ o.Has z (v + y) 0 ∧ y.slt 0 = (v + y).ult v

theorem ObjectOf.inbounds_eval {o : ObjectOf} {s : Regs} {p q : Expr o.w} {v y : BitVec o.w} (hp : p.eval s.env = .val v)
    (hq : q.eval s.env = .val y) (ok : o.Sound s v y) : (o.inbounds p q).eval s.env = .val 1 := by
  obtain ⟨⟨l, h, hl, hh, a1, a2⟩, ⟨l', h', hl', hh', b1, b2⟩, sign⟩ := ok
  rw [hl] at hl'
  rw [hh] at hh'
  cases hl'
  cases hh'
  have sum : (Expr.bin .add p q).eval s.env = .val (v + y) := by simp [Expr.eval, hp, hq, Op.eval, add, strict]
  have e1 := reaches_eval hl hh hp
  have e2 := reaches_eval hl hh sum
  simp only [Nat.add_zero] at a2 b2
  simp only [a1, a2, b1, b2, decide_true, Bool.and_self] at e1 e2
  have e3 : (signedOffset p q).eval s.env = .val (BitVec.ofBool true) := by
    simp only [signedOffset, Expr.eval, hp, hq, compareVal, Op.eval, add, strict]
    rw [show (0 : BitVec o.w) = 0#o.w from rfl] at *
    rw [sign]
    simp
  have e4 : (Expr.cmp Pred.eq q (.lit 0)).eval s.env = .val (BitVec.ofBool (y == 0)) := by simp [Expr.eval, hq, compareVal]
  show Op.or.eval _ (Op.and.eval _ (Op.and.eval _ _)) = _
  rw [e1, e2, e3, e4, and_ofBool, and_ofBool]
  cases (y == 0) <;> rfl

theorem Expr.sumOf_val {w : Nat} {e : Expr w} {p q : Nat} (h : e.sumOf = some (p, q)) {s : Regs} {r : BitVec w}
    (hr : e.eval s.env = .val r) : ∃ v y : BitVec w, s w p = .val v ∧ s w q = .val y ∧ r = v + y := by
  have plain : ∀ {x : Value w}, (Expr.bin .add (.input p) (.input q) : Expr w).eval s.env = x → x = .val r →
      ∃ v y : BitVec w, s w p = .val v ∧ s w q = .val y ∧ r = v + y := by
    intro x e' ex
    subst ex
    simp only [Expr.eval, Regs.env, Op.eval, add] at e'
    cases hp : s w p with
    | poison => simp [hp, strict] at e'
    | val v =>
      cases hq : s w q with
      | poison => simp [hp, hq, strict] at e'
      | val y =>
        simp only [hp, hq, strict, Value.val.injEq] at e'
        exact ⟨v, y, rfl, rfl, e'.symm⟩
  unfold Expr.sumOf at h
  split at h
  · cases h
    exact plain hr rfl
  · rw [Expr.nuwSum_eq h] at hr
    simp only [Flags.addNUW, Expr.eval] at hr
    refine plain (x := (Expr.bin .add (.input p) (.input q) : Expr w).eval s.env) rfl ?_
    revert hr
    generalize (Expr.eval s.env (Flags.fits .uadd (.input (n := w) p) (.input q))) = c
    simp only [Expr.eval]
    generalize Op.add.eval _ _ = t
    intro hr
    cases c with
    | poison => cases hr
    | val c =>
      change (if c = 1 then t else .poison) = _ at hr
      split at hr
      · exact hr
      · cases hr

/-! ## The facts about the places -/

/-- If the register has a value, then it is the value of its place in the entry state `z`. -/
def Near (z s : Regs) (f : RegFact) : Prop := ∀ v : BitVec f.w, s f.w f.q = .val v → rootValue z f.w (f.p, f.k) = .val v

theorem placeIn_sound {z s : Regs} {fs : List RegFact} (hf : ∀ f ∈ fs, Near z s f) {w q : Nat} {r : Option Nat × Nat}
    (h : placeIn fs w q = some r) {v : BitVec w} (hv : s w q = .val v) : rootValue z w r = .val v := by
  unfold placeIn at h
  cases e : fs.find? fun f => f.w == w && f.q == q with
  | none => rw [e] at h; cases h
  | some f =>
    rw [e] at h
    have m := hf f (List.mem_of_find?_eq_some e)
    have c := List.find?_some e
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    obtain ⟨rfl, rfl⟩ := c
    cases h
    exact m v hv

theorem Expr.seat_sound {z s : Regs} {fs : List RegFact} (hf : ∀ f ∈ fs, Near z s f) {w : Nat} {e : Expr w}
    {r : Option Nat × Nat} (h : e.seat fs = some r) {v : BitVec w} (hv : e.eval s.env = .val v) : rootValue z w r = .val v := by
  unfold Expr.seat at h
  split at h
  · cases h
    simp only [Expr.eval, Value.val.injEq] at hv
    subst hv
    simp [rootValue, constVal]
  · exact placeIn_sound hf h hv
  · rename_i p x
    obtain ⟨a, ea, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Expr.eval, Regs.env] at hv
    have c : (Value.val x : Value _) = constVal _ x.toNat := by simp [constVal]
    rw [c, add_const] at hv
    cases hp : s _ p with
    | poison => rw [hp] at hv; cases hv
    | val u => rw [hp] at hv; rw [← rootValue_plus, placeIn_sound hf ea hp]; exact hv
  · split at h
    · cases h
    rename_i p c sum
    split at h
    · rename_i a k ea ek
      cases h
      obtain ⟨x, y, hx, hy, e⟩ := Expr.sumOf_val sum hv
      have h1 := placeIn_sound hf ea hx
      have h2 := placeIn_sound hf ek hy
      rw [← rootValue_plus, h1]
      simp only [rootValue, constVal, Value.val.injEq] at h2
      rw [e, ← h2]
      rfl
    · cases h

theorem Near.set {z s : Regs} {f : RegFact} {w d : Nat} {x : Value w} (h : Near z s f)
    (other : (!(f.w == w && f.q == d)) = true) : Near z (s.set w d x) f := by
  intro v hv
  rw [Regs.set_other _ _ _ _ _ _ (fun ⟨a, b⟩ => by simp [a, b] at other)] at hv
  exact h v hv

/-- The facts stay true after one instruction. -/
theorem MemoryInst.seats_sound {z : Regs} {fs : List RegFact} {i : MemoryInst} {x y : World} {n : Nat}
    (hf : ∀ f ∈ fs, Near z x.regs f) (run : i.run x n = some y) : ∀ f ∈ i.seats fs, Near z y.regs f := by
  have keep : ∀ (w d : Nat), (∀ w' r, ¬ (w' = w ∧ r = d) → y.regs w' r = x.regs w' r) →
      ∀ f ∈ fs.filter (fun f => !(f.w == w && f.q == d)), Near z y.regs f := by
    intro w d same f m v hv
    obtain ⟨m, c⟩ := List.mem_filter.1 m
    rw [same _ _ fun ⟨a, b⟩ => by simp [a, b] at c] at hv
    exact hf f m v hv
  have pure : ∀ (i : ChoiceInst), (MemoryInst.pure i).run x n = some y →
      (∀ w' r, ¬ (w' = i.def.1 ∧ r = i.def.2) → y.regs w' r = x.regs w' r) := by
    intro i run w' r no
    simp only [MemoryInst.run, Option.map_eq_some_iff] at run
    obtain ⟨t, e, rfl⟩ := run
    exact ChoiceInst.run_keep e fun c => no (by rw [← c]; exact ⟨rfl, rfl⟩)
  cases i with
  | access e =>
    refine keep e.w e.reg fun w' r no => ?_
    obtain ⟨wr, st, a, k, _, _, same, _⟩ := MemoryEffect.run_frame run
    exact same w' r fun c => no c.2
  | pure i =>
    cases i with
    | det i =>
      intro f m
      rcases List.mem_append.1 m with m | m
      · split at m
        · rename_i r er
          simp only [List.mem_singleton] at m
          subst m
          intro v hv
          simp only [MemoryInst.run, ChoiceInst.run, Inst.exec] at run
          split at run
          · cases run
          · cases run
            simp only [Regs.set_same] at hv
            exact Expr.seat_sound hf er hv
        · cases m
      · exact keep _ _ (pure _ run) f m
    | _ => exact keep _ _ (pure _ run)

theorem ObjectOf.spares_sound {o : ObjectOf} {i : MemoryInst} {x y : World} {n : Nat} (ok : o.spares i = true)
    (run : i.run x n = some y) : y.regs o.w o.lo = x.regs o.w o.lo ∧ y.regs o.w o.hi = x.regs o.w o.hi := by
  cases i with
  | access e =>
    simp only [ObjectOf.spares, Bool.and_eq_true, bne_iff_ne, ne_eq, Prod.mk.injEq] at ok
    obtain ⟨wr, st, a, k, _, _, same, _⟩ := MemoryEffect.run_frame run
    exact ⟨same _ _ fun c => ok.1 ⟨c.2.1.symm, c.2.2.symm⟩, same _ _ fun c => ok.2 ⟨c.2.1.symm, c.2.2.symm⟩⟩
  | pure i =>
    simp only [ObjectOf.spares, Bool.and_eq_true, bne_iff_ne, ne_eq] at ok
    simp only [MemoryInst.run, Option.map_eq_some_iff] at run
    obtain ⟨t, e, rfl⟩ := run
    exact ⟨ChoiceInst.run_keep e fun c => ok.1 c.symm, ChoiceInst.run_keep e fun c => ok.2 c.symm⟩

theorem Regs.set_id (s : Regs) (w r : Nat) : s.set w r (s w r) = s := by
  funext w' r'
  by_cases c : w' = w ∧ r' = r
  · obtain ⟨rfl, rfl⟩ := c
    simp
  · exact Regs.set_other _ _ _ _ _ _ c

/-- The state that all instructions of one side keep. -/
structure ObjectOf.Anchored (o : ObjectOf) (z : Regs) (fs : List RegFact) (s : Regs) : Prop where
  near : ∀ f ∈ fs, Near z s f
  lo : s o.w o.lo = z o.w o.lo
  hi : s o.w o.hi = z o.w o.hi

theorem ObjectOf.Anchored.step {o : ObjectOf} {z : Regs} {fs : List RegFact} {i : MemoryInst} {x y : World} {n : Nat}
    (h : o.Anchored z fs x.regs) (ok : o.spares i = true) (run : i.run x n = some y) : o.Anchored z (i.seats fs) y.regs :=
  have s := o.spares_sound ok run
  ⟨MemoryInst.seats_sound h.near run, s.1.trans h.lo, s.2.trans h.hi⟩

theorem ObjectOf.Anchored.has {o : ObjectOf} {z s : Regs} {fs : List RegFact} (h : o.Anchored z fs s) {v : BitVec o.w} {n : Nat} :
    o.Has s v n ↔ o.Has z v n := by
  unfold ObjectOf.Has
  rw [h.lo, h.hi]

/-! ## What a check needs, and what the old accesses give -/

def ObjectOf.at (o : ObjectOf) (z : Regs) (k : Nat) : Value o.w := rootValue z o.w (some o.root, k)

def ObjectOf.Met (o : ObjectOf) (z : Regs) : ObjectAsk → Prop
  | .bytes k n => ∀ v, o.at z k = .val v → o.Has z v n
  | .sum k r => ∀ v y, o.at z k = .val v → o.at z r = .val (v + y) → o.Sound z v y
  | .never => False

def ObjectOf.Found (o : ObjectOf) (z : Regs) (x : Nat × Nat) : Prop := ∃ v, o.at z x.1 = .val v ∧ o.Has z v x.2

/-- The address at `k` follows the address at `d` by the gap, if that is not after the end. -/
theorem ObjectOf.at_gap {o : ObjectOf} {z : Regs} {d k m : Nat} {v x h : BitVec o.w} (hv : o.at z d = .val v)
    (hx : o.at z k = .val x) (le : gapFrom o.w d k ≤ m) (fit : v.toNat + m ≤ h.toNat) :
    x.toNat = v.toNat + gapFrom o.w d k := by
  unfold ObjectOf.at rootValue at hv hx
  dsimp only at hv hx
  cases e : z o.w o.root with
  | poison => rw [e] at hv; cases hv
  | val r =>
    rw [e] at hv hx
    simp only [plus, Value.val.injEq] at hv hx
    subst hv hx
    have pos : 0 < 2 ^ o.w := Nat.two_pow_pos _
    have g := gap_at r.toNat d k (2 ^ o.w) pos
    have lt := h.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod] at fit ⊢
    unfold gapFrom at le ⊢
    rw [g, Nat.mod_eq_of_lt (by omega)]

theorem ObjectOf.extent_sound {o : ObjectOf} {z : Regs} {old : List (Nat × Nat)} (found : ∀ x ∈ old, o.Found z x) {d : Nat}
    {v h : BitVec o.w} (hv : o.at z d = .val v) (hh : z o.w o.hi = .val h) :
    ∀ n m, v.toNat + m ≤ h.toNat → v.toNat + extent o.w d old n m ≤ h.toNat
  | 0, _, fit => fit
  | n+1, m, fit => by
    rw [extent]
    refine ObjectOf.extent_sound found hv hh n _ ?_
    clear n
    revert m
    induction old with
    | nil => exact fun _ fit => fit
    | cons x old ih =>
      intro m fit
      rw [List.foldl_cons]
      refine ih (fun y my => found y (.tail _ my)) _ ?_
      split
      · rename_i le
        obtain ⟨u, hu, l, h', _, hh', _, b⟩ := found x (.head _)
        rw [hh] at hh'
        cases hh'
        have e := o.at_gap hv hu le fit
        omega
      · exact fit

theorem ObjectOf.covered_sound {o : ObjectOf} {z : Regs} {old : List (Nat × Nat)} (found : ∀ x ∈ old, o.Found z x)
    {a : ObjectAsk} (ok : o.covered old a = true) : o.Met z a := by
  obtain ⟨x, mx, ok⟩ := List.any_eq_true.1 ok
  obtain ⟨v, hv, l, h, hl, hh, low, top⟩ := found x mx
  have fit := o.extent_sound found hv hh old.length 0 (by omega)
  cases a with
  | never => cases ok
  | bytes k n =>
    simp only [decide_eq_true_eq] at ok
    intro u hu
    have e := o.at_gap hv hu (Nat.le_trans (Nat.le_add_right _ _) ok) fit
    exact ⟨l, h, hl, hh, by omega, by omega⟩
  | sum k r =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨a1, a2⟩, half⟩ := ok
    intro b y hb hr
    have e1 := o.at_gap hv hb a1 fit
    have e2 := o.at_gap hv hr a2 fit
    refine ⟨⟨l, h, hl, hh, by omega, by omega⟩, ⟨l, h, hl, hh, by omega, by omega⟩, ?_⟩
    generalize extent o.w x.1 old old.length 0 = m at *
    have ly := y.isLt
    have lb := b.isLt
    have sum := BitVec.toNat_add b y
    rw [e2] at sum
    change y.slt 0#o.w = _
    rw [BitVec.slt_zero_eq_msb, BitVec.msb_eq_decide, BitVec.ult]
    refine decide_eq_decide.2 ?_
    have half' : 2 ^ (o.w - 1) * 2 = 2 ^ o.w ∨ 2 ^ o.w = 1 := by
      cases o.w with
      | zero => exact .inr rfl
      | succ n => exact .inl (by rw [Nat.add_sub_cancel, Nat.pow_succ])
    have some_ : 0 < 2 ^ (o.w - 1) := Nat.two_pow_pos _
    rw [e2]
    by_cases c : b.toNat + y.toNat < 2 ^ o.w
    · rw [Nat.mod_eq_of_lt c] at sum
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at sum
      omega

/-! ## The new side: each check holds -/

theorem guard_exec {o : ObjectOf} {e : MemoryEffect} {s : Regs} {n : Nat} {y : World} {m : MemoryState}
    (run : (MemoryInst.pure (.det (o.guard e))).run ⟨s, m⟩ n = some y) : y = ⟨s.set e.aw e.addr ((o.guard e).e.eval s.env), m⟩ := by
  simp only [MemoryInst.run, ChoiceInst.run, Inst.exec, ObjectOf.guard, Flags.traps_flag, Expr.traps] at run
  have run := (Option.some.inj run).symm
  exact run

theorem ObjectOf.check_new {o : ObjectOf} {flags : List Nat} {z : Regs} : ∀ {A G : List MemoryInst} {fs : List RegFact}
    {x : World} {r : Option World}, o.check flags fs A = some G → o.Anchored z fs x.regs → A.all o.spares = true →
    (∀ a ∈ o.asks flags fs A, o.Met z a) → MemoryRuns G x r → MemoryRuns A x r
  | [], G, fs, x, r, e, _, _, _, run => by cases e; exact run
  | .access e :: A, G, fs, x, r, eq, h, sp, met, run => by
    simp only [List.all_cons, Bool.and_eq_true] at sp
    rw [ObjectOf.check] at eq
    split at eq
    · rename_i p k rest' pl ec
      split at eq
      · rename_i c
        cases eq
        obtain ⟨rfl, ew, small⟩ := c
        -- The check changes nothing.
        have same : (o.guard e).e.eval x.regs.env = x.regs e.aw e.addr := by
          cases v : x.regs e.aw e.addr with
          | poison =>
            have v' : x.regs.env.read e.aw e.addr = .poison := v
            simp only [ObjectOf.guard, Expr.eval, v', requireBit_poison]
          | val a =>
            have place := placeIn_sound h.near pl v
            have ask := met (.bytes k e.size) (List.mem_append_left _ (by simp [pl]))
            obtain ⟨kind, pla, aw, addr, size, align, w, reg, big, lanes, ext, ord, gu, up, so, og⟩ := e
            dsimp only at ew small v place ask a ⊢
            subst ew
            exact (o.guard_eval small).2 ⟨v, h.has.2 (ask a place)⟩
        cases run with
        | trap g =>
          simp [MemoryInst.run, ChoiceInst.run, Inst.exec, ObjectOf.guard, Flags.traps_flag, Expr.traps] at g
        | cons g rest =>
          have g := guard_exec g
          rw [same, Regs.set_id] at g
          subst g
          cases rest with
          | trap g => exact .trap g
          | cons g rest => exact .cons g (ObjectOf.check_new ec (h.step sp.1 g) sp.2 (fun a m => met a (List.mem_append_right _ m)) rest)
      · cases eq
    · cases eq
  | .pure (.det i) :: A, G, fs, x, r, eq, h, sp, met, run => by
    simp only [List.all_cons, Bool.and_eq_true] at sp
    rw [ObjectOf.check] at eq
    split at eq
    · cases eq
    rename_i rest' ec
    split at eq
    · rename_i c
      split at eq
      · cases eq
      rename_i p q sum
      split at eq
      · rename_i b k pl
        split at eq
        · rename_i root
          cases eq
          subst root
          have same : ∀ m, (MemoryInst.pure (.det (o.flagSum i p q))).run x m = (MemoryInst.pure (.det i)).run x m := by
            intro m
            have ev : (o.flagSum i p q).e.eval x.regs.env = i.e.eval x.regs.env := by
              cases v : i.e.eval x.regs.env with
              | poison => simp only [ObjectOf.flagSum, Expr.eval, v, requireBit_poison]
              | val t =>
                obtain ⟨a, y, ha, hy, rfl⟩ := Expr.sumOf_val sum v
                have pa := placeIn_sound h.near pl ha
                have pl' := pl
                rw [c.1] at pl'
                have ask : ∃ c', o.Met z (.sum k (k + c')) ∧ rootValue z i.w (none, c') = .val y := by
                  cases pq : placeIn fs i.w q with
                  | none =>
                    rw [c.1] at pq
                    exact (met .never (List.mem_append_left _ (by simp [c, sum, pl', pq]))).elim
                  | some r =>
                    obtain ⟨r, c'⟩ := r
                    cases r with
                    | some _ =>
                      rw [c.1] at pq
                      exact (met .never (List.mem_append_left _ (by simp [c, sum, pl', pq]))).elim
                    | none =>
                      have at_ := placeIn_sound h.near pq hy
                      rw [c.1] at pq
                      exact ⟨c', met (.sum k (k + c')) (List.mem_append_left _ (by simp [c, sum, pl', pq])), at_⟩
                obtain ⟨c', ask, py⟩ := ask
                obtain ⟨w, dst, e⟩ := i
                obtain ⟨cw, cf⟩ := c
                dsimp only at cw a y ha hy pa py v ⊢
                subst cw
                have total : o.at z (k + c') = .val (a + y) := by
                  show rootValue z _ (some o.root, k + c') = _
                  rw [← rootValue_plus z _ (some o.root, k) c', pa]
                  simp only [rootValue, constVal, Value.val.injEq] at py
                  simp only [plus, py]
                have good := ask a y pa total
                have good : o.Sound x.regs a y := ⟨h.has.2 good.1, h.has.2 good.2.1, good.2.2⟩
                have cond := o.inbounds_eval (p := .input p) (q := .input q) (s := x.regs) ha hy good
                show requireBit ((o.inbounds (.input p) (.input q)).eval x.regs.env) (e.eval x.regs.env) = _
                rw [cond, v]
                rfl
            simp only [MemoryInst.run, ChoiceInst.run, Inst.exec, ev]
            simp only [ObjectOf.flagSum, Flags.traps_flag]
          cases run with
          | trap g => rw [same] at g; exact .trap g
          | cons g rest =>
            rw [same] at g
            exact .cons g (ObjectOf.check_new ec (h.step sp.1 g) sp.2 (fun a m => met a (List.mem_append_right _ m)) rest)
        · cases eq
      · cases eq
    · cases eq
      cases run with
      | trap g => exact .trap g
      | cons g rest => exact .cons g (ObjectOf.check_new ec (h.step sp.1 g) sp.2 (fun a m => met a (List.mem_append_right _ m)) rest)
  | .pure (.pick ..) :: A, G, fs, x, r, eq, h, sp, met, run
  | .pure (.freeze ..) :: A, G, fs, x, r, eq, h, sp, met, run
  | .pure (.anyext ..) :: A, G, fs, x, r, eq, h, sp, met, run
  | .pure (.use ..) :: A, G, fs, x, r, eq, h, sp, met, run
  | .pure (.call ..) :: A, G, fs, x, r, eq, h, sp, met, run
  | .pure (.call₂ ..) :: A, G, fs, x, r, eq, h, sp, met, run
  | .pure (.call₃ ..) :: A, G, fs, x, r, eq, h, sp, met, run => by
    simp only [List.all_cons, Bool.and_eq_true] at sp
    simp only [ObjectOf.check, Option.map_eq_some_iff] at eq
    obtain ⟨rest', ec, rfl⟩ := eq
    cases run with
    | trap g => exact .trap g
    | cons g rest => exact .cons g (ObjectOf.check_new ec (h.step sp.1 g) sp.2 (fun a m => met a (List.mem_append_right _ m)) rest)

/-! ## The old side: a failed check of an access is undefined -/

/-- `y` has each defined register and byte of `x`, and the same permissions. -/
structure World.Under (x y : World) : Prop where
  regs : x.regs.Above y.regs
  access : x.mem.access = y.mem.access
  bytes : ∀ st a, GMIR.Refines (x.mem.bytes st a) (y.mem.bytes st a)

theorem World.Under.refl (x : World) : x.Under x := ⟨.refl _, rfl, fun _ _ => .refl _⟩

theorem World.Under.trans {x y z : World} (h : x.Under y) (g : y.Under z) : x.Under z :=
  ⟨fun w r => (h.regs w r).trans (g.regs w r), h.access.trans g.access, fun st a => (h.bytes st a).trans (g.bytes st a)⟩

theorem Regs.Above.put {s t : Regs} (h : s.Above t) {w d : Nat} {x y : Value w} (v : GMIR.Refines x y) :
    (s.set w d x).Above (t.set w d y) := by
  intro w' r
  by_cases e : w' = w ∧ r = d
  · obtain ⟨rfl, rfl⟩ := e
    simpa only [Regs.set_same] using v
  · rw [Regs.set_other _ _ _ _ _ _ e, Regs.set_other _ _ _ _ _ _ e]
    exact h w' r

theorem World.Under.pure {x y : World} (h : x.Under y) {i : ChoiceInst} (ok : (MemoryInst.pure i).simple = true) {n : Nat} :
    (MemoryInst.pure i).run x n = none ∨
      ∃ x' y', (MemoryInst.pure i).run x n = some x' ∧ (MemoryInst.pure i).run y n = some y' ∧ x'.Under y' := by
  cases i with
  | det i =>
    simp only [MemoryInst.run, ChoiceInst.run, Inst.exec]
    cases tx : i.e.traps x.regs.env with
    | true => exact .inl rfl
    | false =>
      have ty := Expr.traps_mono h.regs.env i.e ok tx
      rw [ty]
      exact .inr ⟨_, _, rfl, rfl, h.regs.put (Expr.eval_mono h.regs.env i.e ok), h.access, h.bytes⟩
  | anyext v w d a =>
    refine .inr ⟨_, _, rfl, rfl, h.regs.put ?_, h.access, h.bytes⟩
    rcases refines_iff.1 (h.regs v a) with e | e
    · rw [e]; trivial
    · rw [e]; exact .refl _
  | pick w d => exact .inr ⟨_, _, rfl, rfl, h.regs.put (.refl _), h.access, h.bytes⟩
  | _ => cases ok

/-- The check of a sum only removes the result. -/
theorem ObjectOf.flagSum_run (o : ObjectOf) (i : Inst) (p q : Nat) (x : World) (n : Nat) :
    ((MemoryInst.pure (.det (o.flagSum i p q))).run x n = none ∧ (MemoryInst.pure (.det i)).run x n = none) ∨
      ∃ a b, (MemoryInst.pure (.det (o.flagSum i p q))).run x n = some a ∧ (MemoryInst.pure (.det i)).run x n = some b ∧
        a.Under b := by
  simp only [MemoryInst.run, ChoiceInst.run, Inst.exec, ObjectOf.flagSum, Flags.traps_flag]
  cases i.e.traps x.regs.env with
  | true => exact .inl ⟨rfl, rfl⟩
  | false =>
    refine .inr ⟨_, _, rfl, rfl, (Regs.Above.refl _).put ?_, rfl, fun _ _ => .refl _⟩
    simp only [Expr.eval]
    generalize i.e.eval x.regs.env = v
    cases (o.inbounds (.input (n := i.w) p) (.input q)).eval x.regs.env with
    | poison => trivial
    | val c =>
      show GMIR.Refines (if c = 1 then v else .poison) v
      split
      · exact .refl _
      · trivial

theorem World.Under.at_ {x y : World} (h : x.Under y) {e : MemoryEffect} (ok : (MemoryInst.access e).simple = true)
    {a : BitVec e.aw} (ha : x.regs e.aw e.addr = .val a) :
    (e.run x = none ∧ e.run y = none) ∨ ∃ x' y', e.run x = some x' ∧ e.run y = some y' ∧ x'.Under y' := by
  have hb : y.regs e.aw e.addr = .val a := by
    have r := h.regs e.aw e.addr
    rcases refines_iff.1 r with e' | e'
    · rw [ha] at e'; cases e'
    · rw [← e', ha]
  unfold MemoryInst.simple at ok
  dsimp only at ok
  split at ok
  · rename_i m place
    have cell : e.cell x.regs = e.cell y.regs := by unfold MemoryEffect.cell; rw [ha, hb, place]
    unfold MemoryEffect.run
    rw [cell]
    cases c : e.cell y.regs with
    | none => exact .inl ⟨rfl, rfl⟩
    | some b =>
      have al : x.mem.allows e.level e.place.view b e.size = y.mem.allows e.level e.place.view b e.size := by
        unfold MemoryState.allows; rw [h.access]
      dsimp only
      rw [al]
      by_cases p : y.mem.allows e.level e.place.view b e.size = true
      · rw [ite_eq_left p, ite_eq_left p]
        simp only [Bool.or_eq_true, beq_iff_eq] at ok
        rcases ok with k | k
        · rw [k]
          exact .inr ⟨_, _, rfl, rfl, h.regs.put (MemoryState.load_mono fun _ _ => h.bytes _ _), h.access, h.bytes⟩
        · rw [k]
          refine .inr ⟨_, _, rfl, rfl, h.regs, h.access, fun st a => ?_⟩
          by_cases c : st = e.place.store ∧ b ≤ a ∧ a < b + e.size
          · simp only [MemoryState.store, c, and_self, ite_true]
            exact byteOf_mono (h.regs _ _) _
          · rw [MemoryState.store_other _ _ _ c, MemoryState.store_other _ _ _ c]
            exact h.bytes st a
      · rw [ite_eq_right p, ite_eq_right p]
        exact .inl ⟨rfl, rfl⟩
  · cases ok

/-- Each execution of the plain old side has an execution with the checks that gives less, or the checks give undefined behavior.
In the first case each access is in the object. -/
theorem ObjectOf.check_old {o : ObjectOf} {flags : List Nat} {z : Regs} : ∀ {A G : List MemoryInst} {fs : List RegFact}
    {x y : World} {r : Option World}, o.check flags fs A = some G → o.Anchored z fs x.regs → x.Under y →
    A.all (fun i => i.simple && o.spares i) = true → MemoryRuns A y r →
    MemoryRuns G x none ∨ ∃ x' y', r = some y' ∧ MemoryRuns G x (some x') ∧ x'.Under y' ∧
      ∀ b ∈ bytesOf (o.asks flags fs A), o.Found z b := by
  intro A
  induction A with
  | nil =>
    intro G fs x y r e _ u _ run
    cases e
    cases run
    exact .inr ⟨x, y, rfl, .nil x, u, fun _ m => by cases m⟩
  | cons i A ih =>
    intro G fs x y r eq h u sp run
    simp only [List.all_cons, Bool.and_eq_true] at sp
    obtain ⟨⟨simple, spares⟩, rest⟩ := sp
    -- One instruction `j` of the checked side, which refines the instruction `i`.
    have next : ∀ {j : MemoryInst} {rest' : List MemoryInst}, o.check flags (i.seats fs) A = some rest' →
        o.spares j = true → (∀ x' n, j.run x n = some x' → ∀ f ∈ i.seats fs, Near z x'.regs f) →
        (∀ n, j.run x n = none ∨ ∃ x' y', j.run x n = some x' ∧ i.run y n = some y' ∧ x'.Under y') →
        bytesOf (o.asks flags fs (i :: A)) = bytesOf (o.asks flags (i.seats fs) A) →
        MemoryRuns (j :: rest') x none ∨ ∃ x' y', r = some y' ∧ MemoryRuns (j :: rest') x (some x') ∧ x'.Under y' ∧
          ∀ b ∈ bytesOf (o.asks flags fs (i :: A)), o.Found z b := by
      intro j rest' ec sj near one asks
      rw [asks]
      cases run with
      | @trap _ _ _ n g =>
        rcases one n with bad | ⟨x', y', _, hy, _⟩
        · exact .inl (.trap bad)
        · rw [g] at hy; cases hy
      | @cons _ _ _ y₁ n _ g more =>
        rcases one n with bad | ⟨x', y', hx, hy, under⟩
        · exact .inl (.trap bad)
        · rw [g] at hy
          cases hy
          have s := o.spares_sound sj hx
          rcases ih ec ⟨near x' n hx, s.1.trans h.lo, s.2.trans h.hi⟩ under rest more with bad | ⟨a, b, e, ra, ab, found⟩
          · exact .inl (.cons hx bad)
          · exact .inr ⟨a, b, e, .cons hx ra, ab, found⟩
    cases i with
    | access e =>
      rw [ObjectOf.check] at eq
      split at eq
      · rename_i p k rest' pl ec
        split at eq
        · rename_i c
          cases eq
          obtain ⟨rfl, ew, small⟩ := c
          have step : ∀ v₀ : Value e.aw, (o.guard e).e.eval x.regs.env = v₀ →
              (MemoryInst.pure (.det (o.guard e))).run x 0 = some ⟨x.regs.set e.aw e.addr v₀, x.mem⟩ := by
            intro v₀ hv
            subst hv
            simp only [MemoryInst.run, ChoiceInst.run, Inst.exec, ObjectOf.guard, Flags.traps_flag, Expr.traps]
            rfl
          have undefined : ∀ s, e.cell s = none → (MemoryInst.access e).run ⟨s, x.mem⟩ 0 = none := by
            intro s c
            simp only [MemoryInst.run, MemoryEffect.run, c]
          obtain ⟨v₀, v⟩ : ∃ v₀ : Value e.aw, (o.guard e).e.eval x.regs.env = v₀ := ⟨_, rfl⟩
          cases v₀ with
          | poison =>
            have step := step _ v
            refine .inl (.cons step (.trap (n := 0) ?_))
            refine undefined _ ?_
            unfold MemoryEffect.cell
            rw [Regs.set_same]
          | val a =>
            have key : x.regs e.aw e.addr = .val a ∧ (∃ b, o.at z k = .val b ∧ o.Has z b e.size) := by
              have near := fun (b : BitVec e.aw) hb => placeIn_sound h.near (v := b) pl hb
              obtain ⟨kind, pla, aw, addr, size, align, w, reg, big, lanes, ext, ord, gu, up, so, og⟩ := e
              dsimp only at ew small a v near ⊢
              subst ew
              have g := (o.guard_eval small).1 v
              exact ⟨g.1, a, near a g.1, h.has.1 g.2⟩
            have step := step _ v
            rw [← key.1, Regs.set_id] at step
            have found : ∀ b ∈ bytesOf (o.asks flags fs (.access e :: A)),
                b = (k, e.size) ∨ b ∈ bytesOf (o.asks flags ((MemoryInst.access e).seats fs) A) := by
              intro b m
              simpa [ObjectOf.asks, pl, bytesOf] using m
            have go : ∀ {y₁ : World}, e.run y = some y₁ → MemoryRuns A y₁ r →
                MemoryRuns (.pure (.det (o.guard e)) :: .access e :: rest') x none ∨
                ∃ x' y', r = some y' ∧ MemoryRuns (.pure (.det (o.guard e)) :: .access e :: rest') x (some x') ∧ x'.Under y' ∧
                  ∀ b ∈ bytesOf (o.asks flags fs (.access e :: A)), o.Found z b := by
              intro y₁ g more
              rcases u.at_ simple key.1 with ⟨_, bad⟩ | ⟨x', y', hx, hy, under⟩
              · rw [g] at bad; cases bad
              · rw [g] at hy
                cases hy
                have hx' : (MemoryInst.access e).run x 0 = some x' := hx
                rcases ih ec (h.step spares hx') under rest more with bad | ⟨a', b', e', ra, ab, all⟩
                · exact .inl (.cons step (.cons hx' bad))
                · refine .inr ⟨a', b', e', .cons step (.cons hx' ra), ab, fun b m => ?_⟩
                  rcases found b m with rfl | m
                  · exact key.2
                  · exact all b m
            cases run with
            | trap g =>
              rcases u.at_ simple key.1 with ⟨bad, _⟩ | ⟨_, y', _, hy, _⟩
              · exact .inl (.cons step (.trap (n := 0) bad))
              · have g : e.run y = none := g
                rw [g] at hy; cases hy
            | cons g more => exact go g more
        · cases eq
      · cases eq
    | pure i =>
      cases i with
      | det i =>
        rw [ObjectOf.check] at eq
        split at eq
        · cases eq
        rename_i rest' ec
        split at eq
        · rename_i c
          split at eq
          · cases eq
          rename_i p q sum
          split at eq
          · rename_i b k pl
            split at eq
            · cases eq
              have asks : bytesOf (o.asks flags fs (.pure (.det i) :: A)) =
                  bytesOf (o.asks flags ((MemoryInst.pure (.det i)).seats fs) A) := by
                simp only [ObjectOf.asks, c, and_self, ite_true, sum]
                split <;> rfl
              refine next ec ?_ ?_ ?_ asks
              · exact spares
              · intro x' n hx f m
                rcases o.flagSum_run i p q x n with ⟨bad, _⟩ | ⟨a, b, ha, hb, ab⟩
                · rw [hx] at bad; cases bad
                · rw [hx] at ha
                  cases ha
                  intro v hv
                  have r := ab.regs f.w f.q
                  rw [hv] at r
                  rcases refines_iff.1 r with e' | e'
                  · cases e'
                  · exact MemoryInst.seats_sound h.near hb f m v e'.symm
              · intro n
                rcases o.flagSum_run i p q x n with ⟨bad, _⟩ | ⟨a, b, ha, hb, ab⟩
                · exact .inl bad
                · rcases u.pure simple (n := n) with bad | ⟨b', y', hb', hy, under⟩
                  · rw [hb] at bad; cases bad
                  · rw [hb] at hb'
                    cases hb'
                    exact .inr ⟨a, y', ha, hy, ab.trans under⟩
            · cases eq
          · cases eq
        · rename_i c
          cases eq
          have asks : bytesOf (o.asks flags fs (.pure (.det i) :: A)) =
              bytesOf (o.asks flags ((MemoryInst.pure (.det i)).seats fs) A) := by
            simp only [ObjectOf.asks, ite_eq_right c]
            rfl
          exact next ec spares (fun x' n hx => MemoryInst.seats_sound h.near hx) (fun n => u.pure simple) asks
      | anyext | pick =>
        simp only [ObjectOf.check, Option.map_eq_some_iff] at eq
        obtain ⟨rest', ec, rfl⟩ := eq
        exact next ec spares (fun x' n hx => MemoryInst.seats_sound h.near hx) (fun n => u.pure simple) rfl
      | _ => cases simple

/-! ## The claim -/

/-- The result of a program with one block that returns. -/
def resultOf (tag : String) (obs : List (Nat × Nat)) : Option World → Outcome Empty MemoryObs
  | none => .ub []
  | some x => .ret [] ⟨⟨tag, obs.map fun (w, r) => ⟨w, r, x.regs w r⟩⟩, x.mem⟩

theorem oneBlock_memory {tag : String} {obs : List (Nat × Nat)} {A : List MemoryInst}
    {ha : closedTerms ([(⟨A, .ret tag obs⟩ : MemoryBlock)].map MemoryBlock.term) = true}
    {ka : memoryBlocksOK [(⟨A, .ret tag obs⟩ : MemoryBlock)] = true} (z : Regs × MemoryState) (t : Outcome Empty MemoryObs) :
    (⟨[⟨A, .ret tag obs⟩], ha, ka⟩ : MemoryProgram).machine.behaviors (MemoryProgram.init z) t ↔
      ∃ r, MemoryRuns A ⟨z.1, z.2⟩ r ∧ t = resultOf tag obs r := by
  have step : ∀ r, (⟨[⟨A, .ret tag obs⟩], ha, ka⟩ : MemoryProgram).StepTo (MemoryProgram.init z) r ↔
      ∃ m, MemoryRuns A ⟨z.1, z.2⟩ m ∧ r = (Jump.ret tag obs).close m := by
    intro r
    constructor
    · rintro (⟨g, _⟩ | ⟨b, m, g, run, e⟩)
      · cases g
      · cases g
        exact ⟨m, run, e⟩
    · rintro ⟨m, run, e⟩
      exact Or.inr ⟨_, m, rfl, run, e⟩
  have here : ∀ {n u}, (⟨[⟨A, .ret tag obs⟩], ha, ka⟩ : MemoryProgram).machine.Steps n (MemoryProgram.init z) u →
      u = MemoryProgram.init z := by
    intro n u st
    cases n with
    | zero => exact (NMachine.Steps.zero_eq st).symm
    | succ n =>
      obtain ⟨v, s, _⟩ := NMachine.Steps.succ_cases st
      obtain ⟨m, _, e⟩ := (step _).1 s
      cases m <;> cases e
  constructor
  · intro b
    cases t with
    | ret l o =>
      obtain ⟨u, ⟨n, st⟩, s, e⟩ := b
      cases here st
      obtain ⟨m, run, e'⟩ := (step _).1 s
      cases e
      cases m with
      | none => cases e'
      | some x => cases e'; exact ⟨some x, run, rfl⟩
    | ub l =>
      obtain ⟨u, ⟨n, st⟩, s, e⟩ := b
      cases here st
      obtain ⟨m, run, e'⟩ := (step _).1 s
      cases e
      cases m with
      | none => exact ⟨none, run, rfl⟩
      | some x => cases e'
    | div d =>
      obtain ⟨f, ⟨f0, fs⟩, _⟩ := b
      have s := fs 0
      rw [f0] at s
      obtain ⟨m, _, e⟩ := (step _).1 s
      cases m <;> cases e
  · rintro ⟨r, run, rfl⟩
    cases r with
    | none => exact ⟨_, ⟨0, .refl _⟩, (step _).2 ⟨none, run, rfl⟩, rfl⟩
    | some x => exact ⟨_, ⟨0, .refl _⟩, (step _).2 ⟨some x, run, rfl⟩, rfl⟩

/-- **A covered `inbounds`.** The claim about the plain programs gives the claim about the programs with the object of the pointer.
It holds for each entry state, so for each object. -/
theorem MemoryProgram.refines_of_object {C : MemoryContract} {A B A' B' : List MemoryInst} {tag tag' : String}
    {obs obs' : List (Nat × Nat)}
    {ha : closedTerms ([(⟨A, .ret tag obs⟩ : MemoryBlock)].map MemoryBlock.term) = true}
    {hb : closedTerms ([(⟨B, .ret tag' obs'⟩ : MemoryBlock)].map MemoryBlock.term) = true}
    {ka : memoryBlocksOK [(⟨A, .ret tag obs⟩ : MemoryBlock)] = true}
    {kb : memoryBlocksOK [(⟨B, .ret tag' obs'⟩ : MemoryBlock)] = true}
    {ha' : closedTerms ([(⟨A', .ret tag obs⟩ : MemoryBlock)].map MemoryBlock.term) = true}
    {hb' : closedTerms ([(⟨B', .ret tag' obs'⟩ : MemoryBlock)].map MemoryBlock.term) = true}
    {ka' : memoryBlocksOK [(⟨A', .ret tag obs⟩ : MemoryBlock)] = true}
    {kb' : memoryBlocksOK [(⟨B', .ret tag' obs'⟩ : MemoryBlock)] = true} (o : ObjectOf) (f g : List Nat)
    (plain : (⟨[⟨A, .ret tag obs⟩], ha, ka⟩ : MemoryProgram).Refines C ⟨[⟨B, .ret tag' obs'⟩], hb, kb⟩)
    (ea : o.confine f A = some A') (eb : o.confine g B = some B') (ok : o.coveredOK f g A B = true) :
    (⟨[⟨A', .ret tag obs⟩], ha', ka'⟩ : MemoryProgram).Refines C ⟨[⟨B', .ret tag' obs'⟩], hb', kb'⟩ := by
  simp only [ObjectOf.coveredOK, Bool.and_eq_true] at ok
  obtain ⟨⟨simple, spares⟩, covers⟩ := ok
  intro z hz
  have anchored : o.Anchored z.1 o.start z.1 := by
    refine ⟨fun f m v hv => ?_, rfl, rfl⟩
    simp only [ObjectOf.start, List.mem_singleton] at m
    subst m
    dsimp only at v hv ⊢
    simp only [rootValue, hv, plus, BitVec.add_zero]
  refine ⟨NMachine.nonempty _, fun t ht => ?_⟩
  obtain ⟨r, run, rfl⟩ := (oneBlock_memory z t).1 ht
  by_cases bad : MemoryRuns A' ⟨z.1, z.2⟩ none
  · refine ⟨.ub [], (oneBlock_memory z _).2 ⟨none, bad, rfl⟩, ?_⟩
    cases r with
    | none => exact List.prefix_refl _
    | some x => exact List.nil_prefix
  -- Each old access is in the object.
  have old : ∀ {r}, MemoryRuns A ⟨z.1, z.2⟩ r → ∃ x' y', r = some y' ∧ MemoryRuns A' ⟨z.1, z.2⟩ (some x') ∧ x'.Under y' ∧
      ∀ b ∈ bytesOf (o.asks f o.start A), o.Found z.1 b := fun run =>
    (o.check_old ea anchored (.refl _) simple run).resolve_left bad
  obtain ⟨r₀, run₀⟩ := MemoryRuns.total A ⟨z.1, z.2⟩
  obtain ⟨_, _, _, _, _, found⟩ := old run₀
  have run := o.check_new eb anchored spares (fun a m => o.covered_sound found (List.all_eq_true.1 covers a m)) run
  obtain ⟨s, hs, al⟩ := (plain z hz).2 _ ((oneBlock_memory z _).2 ⟨r, run, rfl⟩)
  obtain ⟨r', run', rfl⟩ := (oneBlock_memory z s).1 hs
  obtain ⟨x', y', rfl, runs, under, _⟩ := old run'
  refine ⟨_, (oneBlock_memory z _).2 ⟨some x', runs, rfl⟩, ?_⟩
  cases r with
  | none => exact al.elim
  | some y =>
    have less : MemoryObsRefines C ⟨⟨tag, obs.map fun (w, r) => ⟨w, r, x'.regs w r⟩⟩, x'.mem⟩
        ⟨⟨tag, obs.map fun (w, r) => ⟨w, r, y'.regs w r⟩⟩, y'.mem⟩ :=
      ⟨⟨rfl, seenAll_above under.regs obs⟩, fun st a _ => under.bytes st a⟩
    exact ⟨rfl, less.trans al.2⟩

/-! ## The conditions of a counterexample

A proof holds for each `lo` and `hi`. A counterexample must state an object that LLVM permits, and the flags of the new side must
hold in its state. So a flag is never the reason of the difference. -/

/-- The bounds of an object that LLVM permits. LangRef, Allocated Objects: the end does not wrap, and the size is at most one half of the
address space. The condition that no object is at the address 0 is for each address space. LLVM has it only for the address space 0
(`NullPointerIsDefined`), so it is stronger than LLVM for the others, and it only removes counterexamples. -/
def ObjectOf.Legal (o : ObjectOf) (z : Regs) : Prop :=
  ∃ l h : BitVec o.w, z o.w o.lo = .val l ∧ z o.w o.hi = .val h ∧
    0 < l.toNat ∧ l.toNat ≤ h.toNat ∧ 2 * (h.toNat - l.toNat) < 2 ^ o.w

def ObjectOf.legalB (o : ObjectOf) (z : Regs) : Bool :=
  match z o.w o.lo, z o.w o.hi with
  | .val l, .val h => decide (0 < l.toNat) && decide (l.toNat ≤ h.toNat) && decide (2 * (h.toNat - l.toNat) < 2 ^ o.w)
  | _, _ => false

theorem ObjectOf.legalB_sound {o : ObjectOf} {z : Regs} (h : o.legalB z = true) : o.Legal z := by
  unfold ObjectOf.legalB at h
  split at h
  · rename_i l t hl ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨l, t, hl, ht, h.1.1, h.1.2, h.2⟩
  · cases h

/-- The check of an access (`ObjectOf.guard`) and not a sum. It writes to the register of the address. -/
def Inst.isGuard (i : Inst) : Bool :=
  match i.e with
  | .requireBit _ (.input _) => true
  | _ => false

/-- Each executed sum of `kept` has a value. `kept` has the sums with `nuw` or `inbounds`. An access outside of the object is a
correct reason for a difference, so its check is not a condition here. -/
def sumsDefined (o : ObjectOf) (kept : List Nat) : List MemoryInst → List Nat → World → Bool
  | [], _, _ => true
  | i :: rest, ns, x =>
    (match i with
      | .pure (.det i) => !(i.w == o.w && kept.contains i.dst) || i.isGuard || i.e.eval x.regs.env != .poison
      | _ => true) &&
    match i.run x (ns.headD 0) with
    | none => true
    | some y => sumsDefined o kept rest ns.tail y

/-- The state of the witness, for two programs with the checks of the object and one block each:

* a program can read each byte of the object in each address space of the accesses (LangRef: an object has no holes);
* each executed sum of the new side with a flag has a value;
* with `blocks`, the object contains the aligned block of each old load (`MemoryEffect.block`). -/
def MemoryProgram.objectState (C : MemoryContract) (o : ObjectOf) (kept : List Nat) (blocks : Bool) (old new : MemoryProgram)
    (w : MemoryWitness) : Bool :=
  let start := init (w.entry C)
  match start.world.regs o.w o.lo, start.world.regs o.w o.hi with
  | .val l, .val h =>
    (accessPlaces (old.blocks ++ new.blocks)).eraseDups.all (fun p => start.world.mem.allows 1 p.view l.toNat (h.toNat - l.toNat)) &&
    (match new.blocks with
      | [b] => sumsDefined o kept b.insts (w.coins.headD []) start.world
      | _ => false) &&
    (!blocks || (old.loads (w.coins.map fun _ => []) start).all fun (e, a) => l.toNat ≤ a && a + e.block ≤ h.toNat)
  | _, _ => false

/-- **A counterexample with an object.** The claim states the conditions, so the kernel checks them with the difference. -/
theorem MemoryProgram.refuted_in_object {C : MemoryContract} {old new : MemoryProgram} {w : MemoryWitness} {A : Regs → Prop}
    (o : ObjectOf) (kept : List Nat) (blocks : Bool) (legal : A (entryRegs w.regs)) (bounds : o.legalB (entryRegs w.regs) = true)
    (state : MemoryProgram.objectState C o kept blocks old new w = true) (h : MemoryProgram.refutes C old new w = true) :
    (¬ old.RefinesOn C new fun z => A z ∧ o.Legal z) ∧ MemoryProgram.objectState C o kept blocks old new w = true :=
  ⟨MemoryProgram.not_refinesOn_of_refutes (A := fun z => A z ∧ o.Legal z) ⟨legal, o.legalB_sound bounds⟩ h, state⟩

end GMIR
