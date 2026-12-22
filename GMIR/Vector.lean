import GMIR.Choice

/-!
Fixed-length integer vectors (Phase 2.7, C1 to C3).

A vector value is the list of its lanes, first lane first. Each lane is a
`Value` with its own poison. Vector lanes are not the lanes of a wave.

A program has no vector registers. `integration/region_vector.py` gives each
lane a register and writes ordinary instructions, so there is one program
model, one refinement contract and one meaning for each scalar operation.

* The first part states the typed operations. The rules and their sources are
  in `docs/phase27/vectors.md`.
* `VectorOp.lower` writes the instructions, in the order of the importer.
  `VectorOp.lower_sound` proves that they compute the typed operation, for each
  number of lanes and each width, poison included, and change no other register.
* The last part has laws of the typed operations and the difference between one
  choice for all lanes and one choice for each lane.
-/

namespace GMIR

/-! ## Typed operations -/

/-- The lanes of a vector with elements of width `w`. -/
abbrev Lanes (w : Nat) := List (Value w)

namespace Lanes
variable {w v iw : Nat}

/-- Each lane keeps the low bits of its operand. -/
def truncate (xs : Lanes v) : Lanes w := xs.map (resizeVal false)

/-- `G_SPLAT_VECTOR`. A larger operand is truncated. -/
def splat (n : Nat) (x : Value v) : Lanes w := List.replicate n (resizeVal false x)

def subvector (xs : Lanes w) (first count : Nat) : Lanes w := (xs.drop first).take count

def insertSubvector (xs part : Lanes w) (first : Nat) : Lanes w :=
  xs.take first ++ part ++ xs.drop (first + part.length)

/-- The lane at a position, and poison if there is no such lane. -/
def lane (xs : Lanes w) (k : Nat) : Value w := xs.getD k .poison

/-- The index is unsigned. -/
def extractElement (xs : Lanes w) : Value iw → Value w
  | .poison => .poison
  | .val i => xs.lane i.toNat

/-- An index that is no position makes the complete vector poison. -/
def insertElement (xs : Lanes w) (x : Value w) : Value iw → Lanes w
  | .poison => List.replicate xs.length .poison
  | .val i => if i.toNat < xs.length then xs.set i.toNat x else List.replicate xs.length .poison

/-- `none` is an `undef` mask element. The other elements are positions in both vectors together. -/
def shuffle (xs ys : Lanes w) (mask : List (Option Nat)) : Lanes w :=
  mask.map fun
    | none => .poison
    | some k => (xs ++ ys).lane k

end Lanes

/-! ## Instructions -/

/-- A vector operation on registers. A vector is the list of the registers of its lanes. -/
inductive VectorOp where
  | build (w : Nat) (src : List Nat)
  /-- `v` is the width of the operands. -/
  | buildTrunc (v w : Nat) (src : List Nat)
  | splat (w n src : Nat)
  | splatTrunc (v w n src : Nat)
  | concat (w : Nat) (src : List (List Nat))
  | extractSub (w : Nat) (src : List Nat) (first count : Nat)
  | insertSub (w : Nat) (src part : List Nat) (first : Nat)
  | shuffle (w : Nat) (a b : List Nat) (mask : List (Option Nat))
  /-- The index is the constant `k`. -/
  | extractAt (w : Nat) (src : List Nat) (k : Nat)
  | insertAt (w : Nat) (src : List Nat) (elt k : Nat)
  /-- `iw` is the width of the index register. -/
  | extractElt (w iw : Nat) (src : List Nat) (idx : Nat)
  | insertElt (w iw : Nat) (src : List Nat) (elt idx : Nat)

namespace VectorOp

/-- The element width of the result. -/
def width : VectorOp → Nat
  | .build w _ | .buildTrunc _ w _ | .splat w _ _ | .splatTrunc _ w _ _ | .concat w _ | .extractSub w _ _ _
  | .insertSub w _ _ _ | .shuffle w _ _ _ | .extractAt w _ _ | .insertAt w _ _ _ | .extractElt w _ _ _
  | .insertElt w _ _ _ _ => w

/-- The meaning. An extraction gives a list with one value. -/
def eval (s : Regs) : (op : VectorOp) → Lanes op.width
  | .build w src => src.map (s w)
  | .buildTrunc v w src => Lanes.truncate (w := w) (src.map (s v))
  | .splat w n x => List.replicate n (s w x)
  | .splatTrunc v w n x => Lanes.splat (w := w) n (s v x)
  | .concat w src => (src.map fun part => part.map (s w)).flatten
  | .extractSub w src first count => Lanes.subvector (src.map (s w)) first count
  | .insertSub w src part first => Lanes.insertSubvector (src.map (s w)) (part.map (s w)) first
  | .shuffle w a b mask => Lanes.shuffle (a.map (s w)) (b.map (s w)) mask
  | .extractAt w src k => [Lanes.lane (src.map (s w)) k]
  | .insertAt w src x k =>
    if k < src.length then (src.map (s w)).set k (s w x) else List.replicate src.length .poison
  | .extractElt w iw src i => [Lanes.extractElement (src.map (s w)) (s iw i)]
  | .insertElt w iw src x i => Lanes.insertElement (src.map (s w)) (s w x) (s iw i)

/-- One instruction for each expression, with the numbers `b`, `b + 1` and so on. -/
def number (w : Nat) : List (Expr w) → Nat → List Inst
  | [], _ => []
  | e :: es, b => ⟨w, b, e⟩ :: number w es (b + 1)

/-- The two constants of a poison value: a shift by the width of the value. -/
def poisonParts (w b : Nat) : List Inst :=
  [⟨w, b, .lit 0#w⟩, ⟨w.log2 + 1, b + 1, .lit (BitVec.ofNat (w.log2 + 1) w)⟩]

def poisonExpr (w b : Nat) : Expr w := .shl (.input b) (.input (b + 1) : Expr (w.log2 + 1))

/-- The lanes from the last to the first. The register before `b` has the result for the later lanes. -/
def extractSteps (w iw idx : Nat) : List Nat → Nat → List Inst
  | [], _ => []
  | x :: rest, b =>
    ⟨iw, b, .lit (BitVec.ofNat iw rest.length)⟩ ::
    ⟨1, b + 1, .cmp .eq (.input idx : Expr iw) (.input b)⟩ ::
    ⟨w, b + 2, .select (.input (b + 1)) (.input x) (.input (b - 1))⟩ ::
    extractSteps w iw idx rest (b + 3)

/-- The lanes from `k`. The register `u` tells if the index is a position, and `p` is poison. -/
def insertSteps (w iw elt idx u p : Nat) : List Nat → Nat → Nat → List Inst
  | [], _, _ => []
  | x :: rest, k, b =>
    ⟨iw, b, .lit (BitVec.ofNat iw k)⟩ ::
    ⟨1, b + 1, .cmp .eq (.input idx : Expr iw) (.input b)⟩ ::
    ⟨w, b + 2, .select (.input (b + 1)) (.input elt) (.input x)⟩ ::
    ⟨w, b + 3, .select (.input u) (.input (b + 2)) (.input p)⟩ ::
    insertSteps w iw elt idx u p rest (k + 1) (b + 4)

def moves (w : Nat) (src : List Nat) (b : Nat) : List Inst := number w (src.map .input) b

/-- Each lane of a vector without a value of its own. -/
def nothing (w n b : Nat) : List Inst :=
  poisonParts w b ++ number w (List.replicate n (poisonExpr w b)) (b + 2)

/-- The instructions of the importer. Instruction `j` writes the register `b + j`. -/
def lower (b : Nat) : VectorOp → List Inst
  | .build w src => moves w src b
  | .buildTrunc v w src => number w (src.map fun x => .resize false (.input x : Expr v)) b
  | .splat w n x => moves w (List.replicate n x) b
  | .splatTrunc v w n x => number w (List.replicate n (.resize false (.input x : Expr v))) b
  | .concat w src => moves w src.flatten b
  | .extractSub w src first count => moves w ((src.drop first).take count) b
  | .insertSub w src part first => moves w (src.take first ++ part ++ src.drop (first + part.length)) b
  | .shuffle w x y mask =>
    if none ∈ mask then
      poisonParts w b ++ number w (mask.map fun
        | none => poisonExpr w b
        | some k => .input ((x ++ y).getD k 0)) (b + 2)
    else number w (mask.map fun k => .input ((x ++ y).getD (k.getD 0) 0)) b
  | .extractAt w src k => if k < src.length then moves w [src.getD k 0] b else nothing w 1 b
  | .insertAt w src x k => if k < src.length then moves w (src.set k x) b else nothing w src.length b
  | .extractElt w iw src i =>
    poisonParts w b ++ ⟨w, b + 2, poisonExpr w b⟩ :: extractSteps w iw i src.reverse (b + 3)
  | .insertElt w iw src x i =>
    poisonParts w b ++ ⟨w, b + 2, poisonExpr w b⟩ :: ⟨iw, b + 3, .lit (BitVec.ofNat iw src.length)⟩ ::
      ⟨1, b + 4, .cmp .ult (.input i : Expr iw) (.input (b + 3))⟩ ::
      insertSteps w iw x i (b + 4) (b + 2) src 0 (b + 5)

/-- `n` registers from `b`. -/
def upFrom (n b : Nat) : List Nat := (List.range n).map (b + ·)

/-- The registers of the result lanes. -/
def results (b : Nat) : VectorOp → List Nat
  | .build _ src | .buildTrunc _ _ src => upFrom src.length b
  | .splat _ n _ | .splatTrunc _ _ n _ => upFrom n b
  | .concat _ src => upFrom src.flatten.length b
  | .extractSub _ src first count => upFrom ((src.drop first).take count).length b
  | .insertSub _ src part first => upFrom (src.take first ++ part ++ src.drop (first + part.length)).length b
  | .shuffle _ _ _ mask => upFrom mask.length (if none ∈ mask then b + 2 else b)
  | .extractAt _ src k => [if k < src.length then b else b + 2]
  | .insertAt _ src _ k => upFrom src.length (if k < src.length then b else b + 2)
  | .extractElt _ _ src _ => [b + 2 + 3 * src.length]
  | .insertElt _ _ src _ _ => (List.range src.length).map fun k => b + 5 + 4 * k + 3

def reads : VectorOp → List Nat
  | .build _ src | .buildTrunc _ _ src | .extractSub _ src _ _ | .extractAt _ src _ => src
  | .splat _ _ x | .splatTrunc _ _ _ x => [x]
  | .concat _ src => src.flatten
  | .insertSub _ src part _ => src ++ part
  | .shuffle _ a b _ => a ++ b
  | .insertAt _ src x _ => x :: src
  | .extractElt _ _ src i => i :: src
  | .insertElt _ _ src x i => i :: x :: src

/-- The importer rejects each other form: a mask element that is no lane, and an index register that
    cannot hold the number of lanes. -/
def Formed : VectorOp → Prop
  | .shuffle _ a b mask => ∀ k, some k ∈ mask → k < (a ++ b).length
  | .extractElt _ iw src _ | .insertElt _ iw src _ _ => src.length < 2 ^ iw
  | _ => True

/-! ## The instructions compute the operation -/

/-- `r` is not one of the `n` registers from `b`. -/
def Outside (b n r : Nat) : Prop := r < b ∨ b + n ≤ r

/-- `t` differs from `s` only in the `n` registers from `b`. -/
def Same (b n : Nat) (s t : Regs) : Prop := ∀ w r, Outside b n r → t w r = s w r

theorem Same.trans {b n m k : Nat} {s t u : Regs} (h : Same b n s t) (g : Same (b + n) m t u)
    (le : n + m ≤ k) : Same b k s u := by
  intro w r out
  have : Outside b n r ∧ Outside (b + n) m r := by unfold Outside at *; omega
  rw [g w r this.2, h w r this.1]

/-- One instruction that cannot trap. -/
theorem exec_cons {i : Inst} {rest : List Inst} {s : Regs} (h : i.e.traps s.env = false) :
    execInsts (i :: rest) s = execInsts rest (s.set i.w i.dst (i.e.eval s.env)) := by
  simp [execInsts, Inst.exec, h]

/-- The same with the value of the expression. -/
theorem exec_step (s : Regs) (w b : Nat) (e : Expr w) (rest : List Inst) (x : Value w) (h : e.traps s.env = false)
    (v : e.eval s.env = x) : execInsts (⟨w, b, e⟩ :: rest) s = execInsts rest (s.set w b x) := by
  subst v
  exact exec_cons h

theorem set_id (s : Regs) (w b : Nat) (x : Value w) (w' r : Nat) (h : r ≠ b) :
    s.set w b x w' r = s w' r := Regs.set_other _ _ _ _ _ _ fun e => h e.2

theorem Same.set (s : Regs) (w b : Nat) (x : Value w) : Same b 1 s (s.set w b x) := by
  intro w' r out
  exact set_id _ _ _ _ _ _ (by unfold Outside at out; omega)

theorem number_length (w : Nat) (es : List (Expr w)) (b : Nat) : (number w es b).length = es.length := by
  induction es generalizing b with
  | nil => rfl
  | cons e es ih => simp [number, ih]

theorem upFrom_succ (n b : Nat) : upFrom (n + 1) b = b :: upFrom n (b + 1) := by
  simp only [upFrom, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero, List.cons.injEq, true_and]
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply]
  omega

/-- Independent lanes. `vals` are the values of the expressions in each state that keeps the other registers. -/
theorem number_sound {w : Nat} : ∀ (es : List (Expr w)) (vals : Lanes w) (b : Nat) (s : Regs),
    es.length = vals.length →
    (∀ (j : Nat) (e : Expr w) (x : Value w), es[j]? = some e → vals[j]? = some x → ∀ t : Regs,
      Same b es.length s t → e.traps t.env = false ∧ e.eval t.env = x) →
    ∃ t, execInsts (number w es b) s = some t ∧ (upFrom es.length b).map (t w) = vals ∧ Same b es.length s t
  | [], vals, b, s, len, _ => by
    cases vals with
    | nil => exact ⟨s, rfl, rfl, fun _ _ _ => rfl⟩
    | cons => simp at len
  | e :: es, vals, b, s, len, ok => by
    cases vals with
    | nil => simp at len
    | cons x vals =>
      have here := ok 0 e x rfl rfl s (fun _ _ _ => rfl)
      obtain ⟨t, run, values, same⟩ := number_sound es vals (b + 1) (s.set w b x) (by simpa using len) (by
        intro j e' x' he hx t st
        refine ok (j + 1) e' x' (by simpa using he) (by simpa using hx) t ?_
        exact (Same.set s w b x).trans st (by simp [Nat.add_comm]))
      have all : Same b (e :: es).length s t := (Same.set s w b x).trans same (by simp [Nat.add_comm])
      refine ⟨t, ?_, ?_, all⟩
      · show execInsts (⟨w, b, e⟩ :: number w es (b + 1)) s = some t
        rw [exec_cons here.1]
        simpa only [here.2] using run
      · rw [List.length_cons, upFrom_succ, List.map_cons, values]
        congr 1
        rw [same w b (Or.inl (Nat.lt_succ_self b)), Regs.set_same]

/-- Lanes that are copies of registers outside the new ones. -/
theorem moves_sound (w : Nat) (src : List Nat) (b : Nat) (s : Regs) (fresh : ∀ r ∈ src, Outside b src.length r) :
    ∃ t, execInsts (moves w src b) s = some t ∧ (upFrom src.length b).map (t w) = src.map (s w) ∧
      Same b src.length s t := by
  have h := number_sound (src.map (Expr.input (n := w))) (src.map (s w)) b s (by simp) (by
    intro j e x he hx t st
    simp only [List.getElem?_map, Option.map_eq_some_iff] at he hx
    obtain ⟨r, hr, rfl⟩ := he
    obtain ⟨r', hr', rfl⟩ := hx
    obtain rfl : r = r' := by rw [hr] at hr'; exact Option.some.inj hr'
    refine ⟨rfl, ?_⟩
    show t w r = s w r
    exact st w r (by simpa using fresh r (List.mem_of_getElem? hr)))
  simpa [moves] using h

theorem poison_shift {w : Nat} (x : Value w) : shift (· <<< ·) x (.val (BitVec.ofNat (w.log2 + 1) w)) = .poison := by
  cases x with
  | poison => rfl
  | val x =>
    have : (BitVec.ofNat (w.log2 + 1) w).toNat = w := by
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt Nat.lt_log2_self
    simp [shift, this]

/-- After the two constants, `poisonExpr` is poison in each state that keeps them. -/
theorem poisonParts_sound (w b : Nat) (s : Regs) : ∃ t, execInsts (poisonParts w b) s = some t ∧ Same b 2 s t ∧
    ∀ u : Regs, (∀ v r, r < b + 2 → u v r = t v r) →
      (poisonExpr w b).traps u.env = false ∧ (poisonExpr w b).eval u.env = .poison := by
  refine ⟨_, by rw [poisonParts, exec_cons rfl, exec_cons rfl]; rfl, ?_, ?_⟩
  · exact (Same.set _ _ _ _).trans (Same.set _ _ _ _) (Nat.le_refl 2)
  · intro u keep
    refine ⟨rfl, ?_⟩
    show shift (· <<< ·) (u w b) (u (w.log2 + 1) (b + 1)) = .poison
    rw [keep (w.log2 + 1) (b + 1) (by omega), Regs.set_same]
    exact poison_shift _

theorem Outside.mono {b n m r : Nat} (h : Outside b m r) (le : n ≤ m) : Outside b n r := by
  unfold Outside at *; omega

theorem run_append {A B : List Inst} {s t : Regs} (h : execInsts A s = some t) :
    execInsts (A ++ B) s = execInsts B t := by
  rw [execInsts_append, h]; rfl

theorem nothing_sound (w n b : Nat) (s : Regs) : ∃ t, execInsts (nothing w n b) s = some t ∧
    (upFrom n (b + 2)).map (t w) = List.replicate n .poison ∧ Same b (n + 2) s t := by
  obtain ⟨m, run, same, bad⟩ := poisonParts_sound w b s
  obtain ⟨t, run', values, same'⟩ := number_sound (List.replicate n (poisonExpr w b)) (List.replicate n .poison)
    (b + 2) m (by simp) (by
      intro j e x he hx t st
      obtain rfl := (List.mem_replicate.1 (List.mem_of_getElem? he)).2
      obtain rfl := (List.mem_replicate.1 (List.mem_of_getElem? hx)).2
      exact bad t fun v r lt => st v r (Or.inl lt))
  refine ⟨t, (run_append run).trans run', by simpa using values, ?_⟩
  exact same.trans same' (by simp; omega)

theorem getD_map {α β : Type} (f : α → β) (xs : List α) (k : Nat) (d : α) (d' : β) (h : k < xs.length) :
    (xs.map f).getD k d' = f (xs.getD k d) := by
  simp [List.getD, h]

theorem getD_mem {xs : List Nat} {k d : Nat} (h : k < xs.length) : xs.getD k d ∈ xs := by
  simp [List.getD, h]

theorem shuffle_sound (w : Nat) (x y : List Nat) (mask : List (Option Nat)) (b : Nat) (s : Regs)
    (formed : ∀ k, some k ∈ mask → k < (x ++ y).length)
    (fresh : ∀ r ∈ x ++ y, Outside b (lower b (.shuffle w x y mask)).length r) :
    ∃ t, execInsts (lower b (.shuffle w x y mask)) s = some t ∧
      (results b (.shuffle w x y mask)).map (t w) = Lanes.shuffle (x.map (s w)) (y.map (s w)) mask ∧
      Same b (lower b (.shuffle w x y mask)).length s t := by
  have pick : ∀ k, some k ∈ mask →
      Lanes.lane (x.map (s w) ++ y.map (s w)) k = s w ((x ++ y).getD k 0) := fun k hk => by
    rw [← List.map_append]
    exact getD_map (s w) (x ++ y) k 0 .poison (formed k hk)
  by_cases has : none ∈ mask
  · simp only [lower, results, has, ite_true, List.length_append, number_length, List.length_map] at fresh ⊢
    have two : (poisonParts w b).length = 2 := rfl
    rw [two] at fresh ⊢
    obtain ⟨m, run, same, bad⟩ := poisonParts_sound w b s
    obtain ⟨t, run', values, same'⟩ := number_sound
      (mask.map fun | none => poisonExpr w b | some k => (.input ((x ++ y).getD k 0) : Expr w))
      (Lanes.shuffle (x.map (s w)) (y.map (s w)) mask) (b + 2) m (by simp [Lanes.shuffle]) (by
        intro j e v he hv t st
        simp only [Lanes.shuffle, List.getElem?_map, Option.map_eq_some_iff] at he hv
        obtain ⟨k, hk, rfl⟩ := he
        obtain ⟨k', hk', rfl⟩ := hv
        obtain rfl : k = k' := by rw [hk] at hk'; exact Option.some.inj hk'
        cases k with
        | none => exact bad t fun v r lt => st v r (Or.inl lt)
        | some k =>
          have hm := List.mem_of_getElem? hk
          refine ⟨rfl, ?_⟩
          show t w ((x ++ y).getD k 0) = Lanes.lane (x.map (s w) ++ y.map (s w)) k
          rw [pick k hm]
          have out := fresh _ (getD_mem (d := 0) (formed k hm))
          rw [st _ _ (by simp only [List.length_map]; unfold Outside at *; omega),
            same _ _ (by unfold Outside at *; omega)])
    refine ⟨t, (run_append run).trans run', by simpa using values, ?_⟩
    exact same.trans same' (by simp)
  · simp only [lower, results, has, ite_false, number_length, List.length_map] at fresh ⊢
    obtain ⟨t, run, values, same⟩ := number_sound
      (mask.map fun k => (.input ((x ++ y).getD (k.getD 0) 0) : Expr w))
      (Lanes.shuffle (x.map (s w)) (y.map (s w)) mask) b s (by simp [Lanes.shuffle]) (by
        intro j e v he hv t st
        simp only [Lanes.shuffle, List.getElem?_map, Option.map_eq_some_iff] at he hv
        obtain ⟨k, hk, rfl⟩ := he
        obtain ⟨k', hk', rfl⟩ := hv
        obtain rfl : k = k' := by rw [hk] at hk'; exact Option.some.inj hk'
        have hm := List.mem_of_getElem? hk
        cases k with
        | none => exact absurd hm has
        | some k =>
          refine ⟨rfl, ?_⟩
          show t w ((x ++ y).getD k 0) = Lanes.lane (x.map (s w) ++ y.map (s w)) k
          rw [pick k hm]
          exact st _ _ (by simpa using fresh _ (getD_mem (d := 0) (formed k hm))))
    exact ⟨t, run, by simpa using values, by simpa using same⟩

/-! ### An index in a register -/

/-- The value of a chain over the lanes `xs` that starts with `last`. -/
def pickLane {w iw : Nat} (xs : Lanes w) (last : Value w) : Value iw → Value w
  | .poison => .poison
  | .val i => if i.toNat < xs.length then xs.getD i.toNat .poison else last

theorem compare_position {iw : Nat} (i : BitVec iw) {k : Nat} (h : k < 2 ^ iw) :
    compareVal .eq (.val i) (.val (BitVec.ofNat iw k)) = .val (BitVec.ofBool (decide (i.toNat = k))) := by
  simp only [compareVal]
  congr 2
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro rfl
    simp [Nat.mod_eq_of_lt h]
  · rintro rfl
    simp

theorem choose_bool {w : Nat} (c : Bool) (x y : Value w) : choose (.val (BitVec.ofBool c)) x y = if c then x else y := by
  cases c <;> simp [choose]

theorem extractSteps_length (w iw idx : Nat) (ys : List Nat) (b : Nat) :
    (extractSteps w iw idx ys b).length = 3 * ys.length := by
  induction ys generalizing b with
  | nil => rfl
  | cons x ys ih => simp only [extractSteps, List.length_cons, ih]; omega

theorem extractSteps_sound (w iw idx : Nat) : ∀ (ys : List Nat) (b : Nat) (s : Regs), 0 < b → ys ≠ [] →
    ys.length < 2 ^ iw → Outside (b - 1) (3 * ys.length + 1) idx →
    (∀ r ∈ ys, Outside (b - 1) (3 * ys.length + 1) r) →
    ∃ t, execInsts (extractSteps w iw idx ys b) s = some t ∧
      t w (b - 1 + 3 * ys.length) = pickLane (ys.reverse.map (s w)) (s w (b - 1)) (s iw idx) ∧
      Same b (3 * ys.length) s t
  | [], _, _, _, ne, _, _, _ => absurd rfl ne
  | x :: rest, b, s, pos, _, small, hi, hx => by
    simp only [List.length_cons] at small hi hx
    have small' : rest.length < 2 ^ iw := by omega
    let s1 := s.set iw b (.val (BitVec.ofNat iw rest.length))
    let c := compareVal .eq (s iw idx) (.val (BitVec.ofNat iw rest.length))
    let s2 := s1.set 1 (b + 1) c
    let v := choose c (s w x) (s w (b - 1))
    let s3 := s2.set w (b + 2) v
    have keep : Same b 3 s s3 :=
      ((Same.set s _ b _).trans (Same.set _ _ (b + 1) _) (Nat.le_refl 2)).trans (Same.set _ _ (b + 2) _) (Nat.le_refl 3)
    have away : ∀ r, Outside (b - 1) (3 * (rest.length + 1) + 1) r → r ≠ b ∧ r ≠ b + 1 ∧ r ≠ b + 2 := by
      intro r h; unfold Outside at h; omega
    have first : execInsts (extractSteps w iw idx (x :: rest) b) s = execInsts (extractSteps w iw idx rest (b + 3)) s3 := by
      have e1 : s1 iw idx = s iw idx := set_id _ _ _ _ _ _ (away idx hi).1
      have e2 : s1 iw b = .val (BitVec.ofNat iw rest.length) := Regs.set_same _ _ _ _
      have ex : s2 w x = s w x := by
        have a := away x (hx x (.head _))
        rw [show s2 = s1.set 1 (b + 1) c from rfl, set_id _ _ _ _ _ _ a.2.1]
        exact set_id _ _ _ _ _ _ a.1
      have ep : s2 w (b - 1) = s w (b - 1) := by
        rw [show s2 = s1.set 1 (b + 1) c from rfl, set_id _ _ _ _ _ _ (by omega)]
        exact set_id _ _ _ _ _ _ (by omega)
      have ec : s2 1 (b + 1) = c := Regs.set_same _ _ _ _
      have h1 : compareVal .eq (s1 iw idx) (s1 iw b) = c := by rw [e1, e2]
      have h2 : choose (s2 1 (b + 1)) (s2 w x) (s2 w (b - 1)) = v := by rw [ec, ex, ep]
      rw [extractSteps]
      refine (exec_step s iw b _ _ _ rfl rfl).trans ?_
      refine (exec_step s1 1 (b + 1) (.cmp .eq (.input idx : Expr iw) (.input b)) _ c rfl h1).trans ?_
      exact exec_step s2 w (b + 2) (.select (.input (b + 1)) (.input x) (.input (b - 1))) _ v rfl h2
    have v3 : s3 w (b + 2) = v := Regs.set_same _ _ _ _
    have i3 : s3 iw idx = s iw idx := keep _ _ (by unfold Outside at *; omega)
    cases rest with
    | nil =>
      refine ⟨s3, first, ?_, keep⟩
      show s3 w (b - 1 + 3) = _
      rw [show b - 1 + 3 = b + 2 by omega, v3]
      simp only [v, c]
      cases e : s iw idx with
      | poison => rfl
      | val i =>
        rw [compare_position i small', choose_bool]
        by_cases z : i.toNat = 0 <;> simp [pickLane, z]
    | cons x' rest' =>
      obtain ⟨t, run, value, same⟩ := extractSteps_sound w iw idx (x' :: rest') (b + 3) s3 (by omega) (by simp) small'
        (by simp only [List.length_cons] at *; unfold Outside at *; omega)
        (fun r hr => by
          have := hx r (.tail _ hr)
          simp only [List.length_cons] at *; unfold Outside at *; omega)
      refine ⟨t, first.trans run, ?_, ?_⟩
      · have at' : b - 1 + 3 * (x :: x' :: rest').length = b + 3 - 1 + 3 * (x' :: rest').length := by
          simp only [List.length_cons]; omega
        rw [at', value, i3, show b + 3 - 1 = b + 2 by omega, v3]
        have lanes : (x' :: rest').reverse.map (s3 w) = (x' :: rest').reverse.map (s w) := by
          apply List.map_congr_left
          intro r hr
          have := hx r (.tail _ (List.mem_reverse.1 hr))
          exact keep _ _ (by simp only [List.length_cons] at *; unfold Outside at *; omega)
        rw [lanes]
        simp only [v, c]
        cases e : s iw idx with
        | poison => rfl
        | val i =>
          rw [compare_position i small', choose_bool]
          have len : ((x' :: rest').reverse.map (s w)).length = (x' :: rest').length := by simp
          have split : (x :: x' :: rest').reverse.map (s w) = (x' :: rest').reverse.map (s w) ++ [s w x] := by simp
          rw [split]
          simp only [pickLane, List.length_append, len, List.length_singleton]
          generalize hl : (x' :: rest').reverse.map (s w) = l at len ⊢
          by_cases lt : i.toNat < (x' :: rest').length
          · rw [ite_eq_left lt, ite_eq_left (by omega)]
            simp [List.getD, List.getElem?_append_left (len ▸ lt)]
          · rw [ite_eq_right lt]
            by_cases eq : i.toNat = (x' :: rest').length
            · simp [eq, List.getD, ← len]
            · have g : ¬ i.toNat < (x' :: rest').length + 1 := by omega
              rw [ite_eq_right g]
              simp only [decide_eq_true_eq, ite_eq_right eq]
      · exact keep.trans same (by simp only [List.length_cons]; omega)

theorem insertSteps_length (w iw elt idx u p : Nat) (xs : List Nat) (k b : Nat) :
    (insertSteps w iw elt idx u p xs k b).length = 4 * xs.length := by
  induction xs generalizing k b with
  | nil => rfl
  | cons x xs ih => simp only [insertSteps, List.length_cons, ih]; omega

/-- The lane at position `k` after an insertion, if the index is a position. -/
def putLane {w iw : Nat} (inside : Value 1) (elt : Value w) (i : Value iw) (k : Nat) (x : Value w) : Value w :=
  choose inside (choose (compareVal .eq i (.val (BitVec.ofNat iw k))) elt x) .poison

theorem insertSteps_sound (w iw elt idx u p : Nat) : ∀ (xs : List Nat) (k b : Nat) (s : Regs),
    s w p = .poison → (∀ r ∈ u :: p :: elt :: idx :: xs, Outside b (4 * xs.length) r) →
    ∃ t, execInsts (insertSteps w iw elt idx u p xs k b) s = some t ∧
      ((List.range xs.length).map fun j => t w (b + 4 * j + 3)) =
        xs.mapIdx (fun j r => putLane (s 1 u) (s w elt) (s iw idx) (k + j) (s w r)) ∧
      Same b (4 * xs.length) s t
  | [], _, _, s, _, _ => ⟨s, rfl, rfl, fun _ _ _ => rfl⟩
  | x :: rest, k, b, s, hp, fresh => by
    simp only [List.length_cons] at fresh
    have away : ∀ r ∈ u :: p :: elt :: idx :: x :: rest, r ≠ b ∧ r ≠ b + 1 ∧ r ≠ b + 2 ∧ r ≠ b + 3 := by
      intro r h; have := fresh r h; unfold Outside at this; omega
    have au := away u (by simp)
    have ap := away p (by simp)
    have ae := away elt (by simp)
    have ai := away idx (by simp)
    have ax := away x (by simp)
    let c := compareVal .eq (s iw idx) (.val (BitVec.ofNat iw k))
    let s1 := s.set iw b (.val (BitVec.ofNat iw k))
    let s2 := s1.set 1 (b + 1) c
    let s3 := s2.set w (b + 2) (choose c (s w elt) (s w x))
    let v := putLane (s 1 u) (s w elt) (s iw idx) k (s w x)
    let s4 := s3.set w (b + 3) v
    have k1 : Same b 1 s s1 := Same.set _ _ _ _
    have k2 : Same b 2 s s2 := k1.trans (Same.set _ _ (b + 1) _) (Nat.le_refl 2)
    have k3 : Same b 3 s s3 := k2.trans (Same.set _ _ (b + 2) _) (Nat.le_refl 3)
    have k4 : Same b 4 s s4 := k3.trans (Same.set _ _ (b + 3) _) (Nat.le_refl 4)
    have o : ∀ r ∈ u :: p :: elt :: idx :: x :: rest, Outside b 4 r := by
      intro r h; have := fresh r h; unfold Outside at *; omega
    have first : execInsts (insertSteps w iw elt idx u p (x :: rest) k b) s =
        execInsts (insertSteps w iw elt idx u p rest (k + 1) (b + 4)) s4 := by
      have e1 : compareVal .eq (s1 iw idx) (s1 iw b) = c := by
        rw [show s1 iw idx = s iw idx from set_id _ _ _ _ _ _ ai.1, show s1 iw b = _ from Regs.set_same _ _ _ _]
      have e2 : (Expr.select (.input (b + 1)) (.input elt) (.input x) : Expr w).eval s2.env =
          choose c (s w elt) (s w x) := by
        show choose (s2 1 (b + 1)) (s2 w elt) (s2 w x) = _
        rw [show s2 1 (b + 1) = c from Regs.set_same _ _ _ _, k2 w elt ((o elt (by simp)).mono (by omega)),
          k2 w x ((o x (by simp)).mono (by omega))]
      have e3 : choose (s3 1 u) (s3 w (b + 2)) (s3 w p) = v := by
        rw [k3 1 u ((o u (by simp)).mono (by omega)), k3 w p ((o p (by simp)).mono (by omega)), hp,
          show s3 w (b + 2) = _ from Regs.set_same _ _ _ _]
        rfl
      rw [insertSteps]
      refine (exec_step s iw b _ _ _ rfl rfl).trans ?_
      refine (exec_step s1 1 (b + 1) (.cmp .eq (.input idx : Expr iw) (.input b)) _ c rfl e1).trans ?_
      refine (exec_step s2 w (b + 2) (.select (.input (b + 1)) (.input elt) (.input x)) _
        (choose c (s w elt) (s w x)) rfl e2).trans ?_
      exact exec_step s3 w (b + 3) (.select (.input u) (.input (b + 2)) (.input p)) _ v rfl e3
    obtain ⟨t, run, values, same⟩ := insertSteps_sound w iw elt idx u p rest (k + 1) (b + 4) s4
      (by rw [k4 w p (o p (by simp))]; exact hp)
      (fun r hr => by
        have := fresh r (by simp only [List.mem_cons] at hr ⊢; grind)
        unfold Outside at *; omega)
    refine ⟨t, first.trans run, ?_, k4.trans same (by simp only [List.length_cons]; omega)⟩
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.mapIdx_cons]
    congr 1
    · show t w (b + 4 * 0 + 3) = _
      rw [same w (b + 4 * 0 + 3) (by unfold Outside; omega)]
      exact Regs.set_same _ _ _ _
    · rw [List.map_map]
      have shape : ((fun j => t w (b + 4 * j + 3)) ∘ Nat.succ) = fun j => t w (b + 4 + 4 * j + 3) := by
        funext j
        simp only [Function.comp_apply]
        congr 1
        omega
      rw [shape, values]
      apply List.ext_getElem?
      intro j
      simp only [List.getElem?_mapIdx]
      cases hj : rest[j]? with
      | none => rfl
      | some r =>
        have hr := List.mem_of_getElem? hj
        simp only [Option.map_some, Option.some.injEq]
        rw [k4 1 u (o u (by simp)), k4 w elt (o elt (by simp)), k4 iw idx (o idx (by simp)),
          k4 w r (o r (by simp [hr])), show k + 1 + j = k + (j + 1) by omega]

/-- `putLane` on each lane is the typed insertion. -/
theorem putLane_all {w iw : Nat} (xs : Lanes w) (elt : Value w) (i : Value iw) (small : xs.length < 2 ^ iw) :
    xs.mapIdx (fun j x => putLane (compareVal .ult i (.val (BitVec.ofNat iw xs.length))) elt i j x) =
      Lanes.insertElement xs elt i := by
  cases i with
  | poison =>
    apply List.ext_getElem?
    intro j
    by_cases h : j < xs.length <;>
      simp [putLane, compareVal, choose, Lanes.insertElement, h]
  | val i =>
    have inside : compareVal .ult (.val i) (.val (BitVec.ofNat iw xs.length)) =
        .val (BitVec.ofBool (decide (i.toNat < xs.length))) := by
      simp [compareVal, BitVec.ult, Nat.mod_eq_of_lt small]
    rw [inside]
    apply List.ext_getElem?
    intro j
    by_cases h : j < xs.length
    · have hj : j < 2 ^ iw := by omega
      simp only [putLane, choose_bool, compare_position i hj, Lanes.insertElement, List.getElem?_mapIdx,
        List.getElem?_eq_getElem h, Option.map_some, decide_eq_true_eq]
      by_cases lt : i.toNat < xs.length
      · simp only [lt, ite_true]
        rw [List.getElem?_set]
        by_cases e : i.toNat = j <;> simp [e, h]
      · simp [lt, h]
    · simp only [Lanes.insertElement]
      split <;> simp [h]

theorem pickLane_all {w iw : Nat} (xs : Lanes w) (i : Value iw) :
    pickLane xs .poison i = Lanes.extractElement xs i := by
  cases i with
  | poison => rfl
  | val i =>
    simp only [pickLane, Lanes.extractElement, Lanes.lane]
    split
    · rfl
    · rename_i h
      simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]

/-- **The importer computes the typed operation.** The new registers are `b` to
    `b + length - 1`, and the operation reads none of them. -/
theorem lower_sound (op : VectorOp) (b : Nat) (s : Regs) (formed : op.Formed)
    (fresh : ∀ r ∈ op.reads, Outside b (op.lower b).length r) :
    ∃ t, execInsts (op.lower b) s = some t ∧ (op.results b).map (t op.width) = op.eval s ∧
      Same b (op.lower b).length s t := by
  have moved : ∀ (w : Nat) (src all : List Nat), (∀ r ∈ src, r ∈ all) →
      (∀ r ∈ all, Outside b (moves w src b).length r) → ∃ t, execInsts (moves w src b) s = some t ∧
        (upFrom src.length b).map (t w) = src.map (s w) ∧ Same b (moves w src b).length s t := by
    intro w src all sub fresh
    have len : (moves w src b).length = src.length := by simp [moves, number_length]
    rw [len] at fresh ⊢
    exact moves_sound w src b s fun r h => fresh r (sub r h)
  have truncated : ∀ (v w : Nat) (src : List Nat), (∀ r ∈ src, Outside b src.length r) →
      ∃ t, execInsts (number w (src.map fun x => .resize false (.input x : Expr v)) b) s = some t ∧
        (upFrom src.length b).map (t w) = (src.map (s v)).map (resizeVal false) ∧ Same b src.length s t := by
    intro v w src fresh
    have h := number_sound (src.map fun x => (.resize false (.input x : Expr v) : Expr w))
      ((src.map (s v)).map (resizeVal false)) b s (by simp) (by
        intro j e x he hx t st
        simp only [List.getElem?_map, Option.map_eq_some_iff] at he hx
        obtain ⟨r, hr, rfl⟩ := he
        obtain ⟨_, ⟨r', hr', rfl⟩, rfl⟩ := hx
        obtain rfl : r = r' := by rw [hr] at hr'; exact Option.some.inj hr'
        refine ⟨rfl, ?_⟩
        show resizeVal false (t v r) = _
        rw [st v r (by simpa using fresh r (List.mem_of_getElem? hr))])
    simpa using h
  cases op with
  | build w src => exact moved w src src (fun _ h => h) fresh
  | buildTrunc v w src =>
    simp only [lower, reads, number_length, List.length_map] at fresh ⊢
    exact truncated v w src fresh
  | splat w n x =>
    obtain ⟨t, run, values, same⟩ := moved w (List.replicate n x) [x]
      (fun r h => List.mem_singleton.2 (List.mem_replicate.1 h).2) fresh
    have lanes : (upFrom n b).map (t w) = List.replicate n (s w x) := by simpa using values
    exact ⟨t, run, lanes, same⟩
  | splatTrunc v w n x =>
    have text : List.replicate n (.resize false (.input x : Expr v) : Expr w) =
        (List.replicate n x).map fun x => .resize false (.input x : Expr v) := by simp
    simp only [lower, reads, number_length, List.length_replicate] at fresh ⊢
    obtain ⟨t, run, values, same⟩ := truncated v w (List.replicate n x) (by
      intro r h
      simpa using fresh r (List.mem_singleton.2 (List.mem_replicate.1 h).2))
    have lanes : (upFrom n b).map (t w) = List.replicate n (resizeVal false (s v x)) := by simpa using values
    exact ⟨t, by rw [text]; exact run, lanes, by simpa using same⟩
  | concat w src =>
    obtain ⟨t, run, values, same⟩ := moved w src.flatten src.flatten (fun _ h => h) fresh
    refine ⟨t, run, ?_, same⟩
    show (upFrom src.flatten.length b).map (t w) = (src.map fun part => part.map (s w)).flatten
    rw [values, List.map_flatten]
  | extractSub w src first count =>
    obtain ⟨t, run, values, same⟩ := moved w ((src.drop first).take count) src
      (fun r h => List.mem_of_mem_drop (List.mem_of_mem_take h)) fresh
    refine ⟨t, run, ?_, same⟩
    show (upFrom ((src.drop first).take count).length b).map (t w) =
      Lanes.subvector (src.map (s w)) first count
    rw [values]
    simp [Lanes.subvector]
  | insertSub w src part first =>
    obtain ⟨t, run, values, same⟩ := moved w (src.take first ++ part ++ src.drop (first + part.length)) (src ++ part)
      (fun r h => by
        simp only [List.mem_append] at h ⊢
        rcases h with (h | h) | h
        · exact .inl (List.mem_of_mem_take h)
        · exact .inr h
        · exact .inl (List.mem_of_mem_drop h)) fresh
    refine ⟨t, run, ?_, same⟩
    show (upFrom (src.take first ++ part ++ src.drop (first + part.length)).length b).map (t w) =
      Lanes.insertSubvector (src.map (s w)) (part.map (s w)) first
    rw [values]
    simp [Lanes.insertSubvector]
  | shuffle w x y mask => exact shuffle_sound w x y mask b s formed fresh
  | extractAt w src k =>
    by_cases h : k < src.length
    · simp only [lower, results, reads, h, ite_true] at fresh ⊢
      obtain ⟨t, run, values, same⟩ := moved w [src.getD k 0] src (by
        intro r hr
        rw [List.mem_singleton.1 hr]
        exact getD_mem h) fresh
      refine ⟨t, run, ?_, same⟩
      have : (upFrom 1 b).map (t w) = [s w (src.getD k 0)] := by simpa using values
      show [t w b] = [Lanes.lane (src.map (s w)) k]
      rw [Lanes.lane, getD_map (s w) src k 0 .poison h]
      simpa [upFrom] using this
    · simp only [lower, results, h, ite_false]
      obtain ⟨t, run, values, same⟩ := nothing_sound w 1 b s
      refine ⟨t, run, ?_, by simpa [nothing, poisonParts, number_length] using same⟩
      show [t w (b + 2)] = [Lanes.lane (src.map (s w)) k]
      have none : Lanes.lane (src.map (s w)) k = .poison := by
        simp [Lanes.lane, List.getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]
      rw [none]
      simpa [upFrom] using values
  | insertAt w src x k =>
    by_cases h : k < src.length
    · have meaning : eval s (.insertAt w src x k) = (src.map (s w)).set k (s w x) := ite_eq_left h
      rw [meaning]
      simp only [lower, results, reads, h, ite_true] at fresh ⊢
      obtain ⟨t, run, values, same⟩ := moved w (src.set k x) (x :: src) (fun r hr => by
        rcases List.mem_or_eq_of_mem_set hr with h | h
        · exact .tail _ h
        · exact h ▸ .head _) fresh
      refine ⟨t, run, ?_, same⟩
      rw [List.length_set] at values
      show (upFrom src.length b).map (t w) = (src.map (s w)).set k (s w x)
      rw [values, List.map_set]
    · have meaning : eval s (.insertAt w src x k) = List.replicate src.length .poison := ite_eq_right h
      rw [meaning]
      simp only [lower, results, h, ite_false]
      obtain ⟨t, run, values, same⟩ := nothing_sound w src.length b s
      have len : (nothing w src.length b).length = src.length + 2 := by
        simp [nothing, poisonParts, number_length]
      exact ⟨t, run, values, by rw [len]; exact same⟩
  | extractElt w iw src i =>
    have len : (lower b (.extractElt w iw src i)).length = 3 + 3 * src.length := by
      simp [lower, poisonParts, extractSteps_length]; omega
    rw [len] at fresh ⊢
    obtain ⟨m, run, same, bad⟩ := poisonParts_sound w b s
    obtain ⟨safe, value⟩ := bad m fun _ _ _ => rfl
    let m' := m.set w (b + 2) .poison
    have keep : Same b 3 s m' := same.trans (Same.set _ _ (b + 2) _) (Nat.le_refl 3)
    have start : execInsts (lower b (.extractElt w iw src i)) s = execInsts (extractSteps w iw i src.reverse (b + 3)) m' := by
      rw [lower, run_append run, exec_cons safe]
      simp only [value]
      rfl
    have base : m' w (b + 2) = .poison := Regs.set_same _ _ _ _
    by_cases ne : src = []
    · subst ne
      refine ⟨m', start, ?_, keep⟩
      show [m' w (b + 2)] = [Lanes.extractElement [] (s iw i)]
      rw [base]
      cases s iw i <;> rfl
    · obtain ⟨t, run', value', same'⟩ := extractSteps_sound w iw i src.reverse (b + 3) m' (by omega) (by simpa using ne)
        (by rw [List.length_reverse]; exact formed)
        (by have := fresh i (.head _); simp only [List.length_reverse]; unfold Outside at *; omega)
        (fun r hr => by
          have := fresh r (.tail _ (List.mem_reverse.1 hr))
          simp only [List.length_reverse]; unfold Outside at *; omega)
      refine ⟨t, start.trans run', ?_, keep.trans same' (by simp)⟩
      show [t w (b + 2 + 3 * src.length)] = [Lanes.extractElement (src.map (s w)) (s iw i)]
      have e : b + 3 - 1 + 3 * src.reverse.length = b + 2 + 3 * src.length := by simp
      rw [← e, value', List.reverse_reverse, show b + 3 - 1 = b + 2 by omega, base, pickLane_all]
      have lanes : src.map (m' w) = src.map (s w) := by
        apply List.map_congr_left
        intro r hr
        exact keep _ _ ((fresh r (.tail _ hr)).mono (by omega))
      rw [lanes, keep iw i ((fresh i (.head _)).mono (by omega))]
  | insertElt w iw src x i =>
    have len : (lower b (.insertElt w iw src x i)).length = 5 + 4 * src.length := by
      simp [lower, poisonParts, insertSteps_length]; omega
    rw [len] at fresh ⊢
    obtain ⟨m, run, same, bad⟩ := poisonParts_sound w b s
    obtain ⟨safe, value⟩ := bad m fun _ _ _ => rfl
    let m1 := m.set w (b + 2) .poison
    let m2 := m1.set iw (b + 3) (.val (BitVec.ofNat iw src.length))
    let u := compareVal .ult (s iw i) (.val (BitVec.ofNat iw src.length))
    let m3 := m2.set 1 (b + 4) u
    have k1 : Same b 3 s m1 := same.trans (Same.set _ _ (b + 2) _) (Nat.le_refl 3)
    have k2 : Same b 4 s m2 := k1.trans (Same.set _ _ (b + 3) _) (Nat.le_refl 4)
    have k3 : Same b 5 s m3 := k2.trans (Same.set _ _ (b + 4) _) (Nat.le_refl 5)
    have oi := fresh i (.head _)
    have start : execInsts (lower b (.insertElt w iw src x i)) s =
        execInsts (insertSteps w iw x i (b + 4) (b + 2) src 0 (b + 5)) m3 := by
      rw [lower, run_append run, exec_cons safe]
      simp only [value]
      rw [exec_cons rfl, exec_cons rfl]
      congr 1
      show m2.set 1 (b + 4) (compareVal .ult (m2 iw i) (m2 iw (b + 3))) = m3
      rw [k2 iw i (oi.mono (by omega)), show m2 iw (b + 3) = _ from Regs.set_same _ _ _ _]
    have bad3 : m3 w (b + 2) = .poison := by
      rw [show m3 = m2.set 1 (b + 4) u from rfl, set_id _ _ _ _ _ _ (by omega),
        show m2 = m1.set iw (b + 3) _ from rfl, set_id _ _ _ _ _ _ (by omega)]
      exact Regs.set_same _ _ _ _
    obtain ⟨t, run', values, same'⟩ := insertSteps_sound w iw x i (b + 4) (b + 2) src 0 (b + 5) m3 bad3 (by
      intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | rfl | rfl | hr
      · unfold Outside; omega
      · unfold Outside; omega
      · have := fresh r (by simp [reads]); unfold Outside at *; omega
      · unfold Outside at *; omega
      · have := fresh r (by simp [reads, hr]); unfold Outside at *; omega)
    refine ⟨t, start.trans run', ?_, k3.trans same' (Nat.le_refl _)⟩
    show ((List.range src.length).map fun k => b + 5 + 4 * k + 3).map (t w) =
      Lanes.insertElement (src.map (s w)) (s w x) (s iw i)
    rw [List.map_map]
    refine Eq.trans values ?_
    rw [← putLane_all _ _ _ (by rw [List.length_map]; exact formed)]
    apply List.ext_getElem?
    intro j
    simp only [List.getElem?_mapIdx, List.getElem?_map, Option.map_map, List.length_map]
    cases hj : src[j]? with
    | none => rfl
    | some r =>
      have or := fresh r (by simp [reads, List.mem_of_getElem? hj])
      have ox := fresh x (by simp [reads])
      simp only [Option.map_some, Function.comp_apply, Option.some.injEq, Nat.zero_add]
      rw [show m3 1 (b + 4) = u from Regs.set_same _ _ _ _, k3 w x (ox.mono (by omega)),
        k3 iw i (oi.mono (by omega)), k3 w r (or.mono (by omega))]

/-- The importer uses the form with a constant position if a constant defines the index. -/
theorem extractElt_constant {w iw : Nat} {src : List Nat} {i : Nat} {s : Regs} {c : BitVec iw} (h : s iw i = .val c) :
    eval s (.extractElt w iw src i) = eval s (.extractAt w src c.toNat) := by
  simp only [eval, h, Lanes.extractElement]
  rfl

theorem insertElt_constant {w iw : Nat} {src : List Nat} {x i : Nat} {s : Regs} {c : BitVec iw} (h : s iw i = .val c) :
    eval s (.insertElt w iw src x i) = eval s (.insertAt w src x c.toNat) := by
  simp only [eval, h, Lanes.insertElement]
  show (if c.toNat < (src.map (s w)).length then (src.map (s w)).set c.toNat (s w x)
    else List.replicate (src.map (s w)).length .poison) = _
  rw [List.length_map]
  rfl

end VectorOp

/-! ## Laws of the typed operations -/

namespace Lanes
variable {w iw : Nat}

/-- 27C01: the lanes are independent. The other lanes can be poison. -/
theorem extract_lane (xs : Lanes w) (i : BitVec iw) (h : i.toNat < xs.length) :
    extractElement xs (.val i) = xs[i.toNat] := by
  simp [extractElement, lane, List.getD, h]

/-- 27C06: an index that is no position gives poison. It never selects another lane. -/
theorem extract_outside (xs : Lanes w) (i : BitVec iw) (h : xs.length ≤ i.toNat) :
    extractElement xs (.val i) = .poison := by
  simp [extractElement, lane, List.getD, h]

/-- 27C05: read the lane that was written. This holds for each defined position in a register. -/
theorem extract_insert (xs : Lanes w) (x : Value w) (i : BitVec iw) (h : i.toNat < xs.length) :
    extractElement (insertElement xs x (.val i)) (.val i) = x := by
  simp [extractElement, insertElement, lane, List.getD, h]

/-- The same law for each index: the new value is allowed also where the old result is poison. -/
theorem extract_insert_refines (xs : Lanes w) (x : Value w) (i : Value iw) :
    Refines (extractElement (insertElement xs x i) i) x := by
  cases i with
  | poison => trivial
  | val i =>
    by_cases h : i.toNat < xs.length
    · rw [extract_insert xs x i h]
      cases x <;> simp [Refines]
    · have : extractElement (insertElement xs x (.val i)) (.val i) = .poison :=
        extract_outside _ _ (by simp only [insertElement, h, ite_false, List.length_replicate]; omega)
      rw [this]
      trivial

/-- 27C05: read another lane. -/
theorem extract_insert_other (xs : Lanes w) (x : Value w) (i j : BitVec iw) (h : i.toNat < xs.length) (ne : i ≠ j) :
    extractElement (insertElement xs x (.val i)) (.val j) = extractElement xs (.val j) := by
  have ne' : i.toNat ≠ j.toNat := fun e => ne (BitVec.eq_of_toNat_eq e)
  simp [extractElement, insertElement, lane, List.getD, h, List.getElem?_set_ne ne']

/-- 27C04 and 27C07: a part of a concatenation. -/
theorem subvector_concat (a b c : Lanes w) : subvector (a ++ b ++ c) a.length b.length = b := by
  simp [subvector, List.append_assoc]

/-- 27C07: the inserted part, and the lanes before and after it. -/
theorem subvector_insert (xs part : Lanes w) (first : Nat) (h : first + part.length ≤ xs.length) :
    subvector (insertSubvector xs part first) first part.length = part := by
  have len : (xs.take first).length = first := by simp; omega
  have := subvector_concat (xs.take first) part (xs.drop (first + part.length))
  rwa [len] at this

theorem insertSubvector_outside (xs part : Lanes w) (first k : Nat) (h : first + part.length ≤ xs.length)
    (out : k < first ∨ first + part.length ≤ k) : (insertSubvector xs part first)[k]? = xs[k]? := by
  have len : (xs.take first).length = first := by simp; omega
  simp only [insertSubvector]
  rcases out with lt | ge
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt lt]
  · rw [List.getElem?_append_right (by simp [len]; omega), List.getElem?_drop]
    congr 1
    simp [len]
    omega

/-- 27C08: one shuffle after another. The second one reads one vector. -/
theorem shuffle_shuffle (xs ys zs : Lanes w) (p q : List (Option Nat)) (h : ∀ k, some k ∈ q → k < p.length) :
    shuffle (shuffle xs ys p) zs q = shuffle xs ys (q.map fun k => k.bind fun k => p.getD k none) := by
  simp only [shuffle, List.map_map]
  apply List.map_congr_left
  intro k hk
  cases k with
  | none => rfl
  | some k =>
    have lt := h k hk
    simp only [Function.comp_apply, Option.bind_some, lane, List.getD]
    rw [List.getElem?_append_left (by simpa using lt)]
    simp only [List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some, Option.getD_some]

/-- 27C08: the identity mask. -/
theorem shuffle_identity (xs ys : Lanes w) : shuffle xs ys ((List.range xs.length).map some) = xs := by
  apply List.ext_getElem?
  intro k
  by_cases h : k < xs.length
  · simp [shuffle, lane, List.getD, h, List.getElem?_append_left h]
  · simp [shuffle, h]

/-- 27C09: an `undef` mask element is poison and not zero. -/
theorem shuffle_undef (xs ys : Lanes w) : shuffle xs ys [none] = [.poison] := rfl

/-! ### One choice for all lanes, or one choice for each lane

`c` has the choice of each lane. A source behavior must allow all lanes of a
target behavior together. -/

/-- `G_FREEZE` of a vector: each lane has its own choice. -/
def freeze (xs : Lanes w) (c : Nat → BitVec w) : Lanes w := xs.mapIdx fun k x => GMIR.freeze x (c k)

/-- 27C03: one frozen scalar in each lane. All lanes are equal for each choice. -/
theorem splat_freeze (n : Nat) (x : Value w) (c : BitVec w) :
    ∀ a ∈ List.replicate n (GMIR.freeze x c), ∀ b ∈ List.replicate n (GMIR.freeze x c), a = b := by
  intro a ha b hb
  rw [(List.mem_replicate.1 ha).2, (List.mem_replicate.1 hb).2]

/-- 27C03, the correct direction: independent choices can all be equal. -/
theorem freeze_splat_to_splat_freeze (n : Nat) (x : Value w) (c : BitVec w) :
    ∃ d : Nat → BitVec w, freeze (List.replicate n x) d = List.replicate n (GMIR.freeze x c) := by
  refine ⟨fun _ => c, ?_⟩
  apply List.ext_getElem?
  intro k
  by_cases h : k < n <;> simp [freeze, h]

/-- 27C03, the wrong direction: with two lanes and a poison operand, some independent choices match
    no shared choice. -/
theorem splat_freeze_to_freeze_splat (pos : 0 < w) :
    ∃ d : Nat → BitVec w, ∀ c : BitVec w,
      List.replicate 2 (GMIR.freeze (.poison : Value w) c) ≠ freeze (List.replicate 2 .poison) d := by
  refine ⟨fun k => BitVec.ofNat w k, fun c h => ?_⟩
  simp only [freeze, GMIR.freeze, List.replicate_succ, List.replicate_zero, List.mapIdx_cons, List.mapIdx_nil,
    List.cons.injEq, Value.val.injEq, and_true] at h
  have e : (BitVec.ofNat w 0).toNat = (BitVec.ofNat w (0 + 1)).toNat := by rw [← h.1, ← h.2]
  have big : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  simp [Nat.mod_eq_of_lt big] at e

/-- Each lane alone has a match in that case. So a check of one lane at a time is not enough. -/
theorem each_lane_matches (d : Nat → BitVec w) (k : Nat) :
    ∃ c : BitVec w, GMIR.freeze (.poison : Value w) c = GMIR.freeze .poison (d k) := ⟨d k, rfl⟩

end Lanes

end GMIR
