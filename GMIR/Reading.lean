import GMIR.Traps
import GMIR.Rename
import GMIR.Total
import GMIR.Facts
import GMIR.Reorder

/-!
The readings of an operation that has a result on a range of operands only (Phase 2.7, B2 and B3).

The pin does not decide what these executions do:

* `G_UBFX` or `G_SBFX` with operands outside the range (GenericOpcode.md gives no result);
* `G_SMULFIX` or `G_UMULFIX` with a product that does not fit (LangRef.md calls it undefined
  behavior, and Intrinsics.td marks the intrinsic as speculatable).

Each is poison or immediate undefined behavior. A `Reading` selects one for each of the two
families, and `Program.read` is the program in that reading. The rendered program has the
reading `⟨false, false⟩` (`Program.read_plain`).

* `Program.RefinesInEach` is the claim of a proof: the contract holds in each reading.
* `Program.RefinesInSomeAt` and `Program.TotalInSomeAt` are the claims that a refutation denies: the
  contract for the entry state of the counterexample holds in no reading.

A program without such an operation is the same in each reading (`Program.read_of_plain`), so
`Program.Refines` is then the complete claim.

A composition in each reading needs no new local proof. An instruction that both sides execute
has a result on the new side if it has one on the old side (`EachSim.same`). A step whose new side has
no such operation needs nothing more (`EachSim.plain`). In a changed region, each condition of the
new side must be a condition of the old side (`EachSim.region`). The search names the pairs and
the kernel compares the expressions.
-/

namespace GMIR
open RegionCore

/-- `true` is immediate undefined behavior and `false` is poison. -/
structure Reading where
  field : Bool
  product : Bool
  deriving DecidableEq, Repr

/-- One instruction in the reading `r`. Only the operation of the instruction itself changes, which is
    the one that `Expr.traps` examines. -/
def Expr.read (r : Reading) : {w : Nat} → Expr w → Expr w
  | _, .field signed ub a o k => .field signed (ub || r.field) a o k
  | _, .fix op scale edge ub a b up => .fix op scale edge (ub || (r.product && !op.div && !op.sat)) a b up
  | _, .requireBit c a => .requireBit c (a.read r)
  | _, x => x

/-- The condition that an instruction has a result, with its family: `true` is a field. -/
def Expr.needs : {w : Nat} → Expr w → Option (Bool × Expr 1)
  | w, .field _ _ _ o k => some (true, inField w o k)
  | _, .fix op scale edge _ a b up => if op.div || op.sat then none else some (false, .fixRuns op scale edge a b up)
  | _, .requireBit _ a => a.needs
  | _, _ => none

/-- The reading makes a missing result of this family undefined behavior. -/
def Reading.on (r : Reading) (field : Bool) : Bool := if field then r.field else r.product

/-- Induction over the conditions of flags (`requireBit`), the only node that `Expr.traps` looks through. -/
theorem Expr.flagInduction {P : {w : Nat} → Expr w → Prop} (flag : ∀ {w : Nat} c (a : Expr w), P a → P (.requireBit c a))
    (other : ∀ {w : Nat} (x : Expr w), (∀ c a, x ≠ .requireBit c a) → P x) : {w : Nat} → (x : Expr w) → P x
  | _, .requireBit c a => flag c a (Expr.flagInduction flag other a)
  | _, .input _ | _, .lit _ | _, .within .. | _, .bin .. | _, .mulLow .. | _, .maskedField .. | _, .classMask ..
  | _, .frexpMant .. | _, .frexpExp .. | _, .ldexp ..
  | _, .fraction .. | _, .exponent .. | _, .scaledNibble .. | _, .orc .. | _, .division .. | _, .rotateBy ..
  | _, .shlSat .. | _, .cmp3 .. | _, .shl .. | _, .lshr .. | _, .ashr .. | _, .fpSign ..
  | _, .copySign .. | _, .fpClass .. | _, .truth .. | _, .fcmp .. | _, .fpResize .. | _, .fromFPSat ..
  | _, .fromFP .. | _, .toFP .. | _, .sextInReg .. | _, .resize .. | _, .cmp .. | _, .abs ..
  | _, .select .. | _, .truncSat .. | _, .extract .. | _, .insert .. | _, .bfx .. | _, .field ..
  | _, .fix .. | _, .fixRuns .. | _, .merge .. | _, .part .. | _, .count .. | _, .reverse .. | _, .funnelShift ..
  | _, .carryLow .. | _, .carryOut .. | _, .wrapped .. | _, .overflow .. => other _ (by intro c a h; cases h)

theorem Expr.read_eval (r : Reading) (e : Env) {w : Nat} (x : Expr w) : (x.read r).eval e = x.eval e := by
  induction x using Expr.flagInduction with
  | flag c a ih => simp only [Expr.read, Expr.eval, ih]
  | other x no => cases x <;> first | rfl | exact absurd rfl (no _ _)

theorem Expr.read_mono (r : Reading) (ok : Nat → Nat → Bool) {w : Nat} (x : Expr w) :
    (x.read r).monoOn ok = x.monoOn ok := by
  induction x using Expr.flagInduction with
  | flag c a ih => simp only [Expr.read, Expr.monoOn, ih]
  | other x no => cases x <;> first | rfl | exact absurd rfl (no _ _)

theorem Expr.read_traps (r : Reading) (e : Env) {w : Nat} (x : Expr w) :
    (x.read r).traps e = false ↔
      x.traps e = false ∧ ∀ c, x.needs = some c → r.on c.1 = true → c.2.eval e = .val 1 := by
  induction x using Expr.flagInduction with
  | flag c a ih => simpa only [Expr.read, Expr.traps, Expr.needs] using ih
  | other x no =>
    cases x
    case requireBit c a => exact absurd rfl (no _ _)
    case field signed ub a o k =>
      simp only [Expr.read, Expr.traps, Expr.needs, Option.some.injEq, forall_eq', Reading.on, ite_true, inField_iff]
      cases ub <;> cases r.field <;> simp
    case fix op scale edge ub up a b =>
      simp only [Expr.read, Expr.traps, Expr.needs]
      cases d : op.div <;> cases s : op.sat <;> cases ub <;> cases p : r.product <;>
        simp [Reading.on, p, Expr.eval, Value.isOne_iff]
    all_goals simp [Expr.read, Expr.needs]

theorem Expr.read_plain {w : Nat} (x : Expr w) : x.read ⟨false, false⟩ = x := by
  induction x using Expr.flagInduction with
  | flag c a ih => simp only [Expr.read, ih]
  | other x no => cases x <;> first | exact absurd rfl (no _ _) | simp [Expr.read]

theorem Expr.read_of_needs (r : Reading) {w : Nat} (x : Expr w) : x.needs = none → x.read r = x := by
  induction x using Expr.flagInduction with
  | flag c a ih =>
    intro h
    simp only [Expr.needs] at h
    simp only [Expr.read, ih h]
  | other x no =>
    intro h
    cases x
    case requireBit c a => exact absurd rfl (no _ _)
    case fix op scale edge ub up a b =>
      cases d : op.div <;> cases s : op.sat <;> simp_all [Expr.needs, Expr.read]
    all_goals first | rfl | simp [Expr.needs] at h

/-! ## Programs -/

def Inst.read (r : Reading) (i : Inst) : Inst := ⟨i.w, i.dst, i.e.read r⟩
def Block.read (r : Reading) (b : Block) : Block := ⟨b.insts.map (Inst.read r), b.term⟩

theorem read_closed (p : Program) (r : Reading) : closedBlocks (p.blocks.map (Block.read r)) = true := by
  have ok := p.closed
  simp only [closedBlocks, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_map,
    List.mem_map] at ok ⊢
  refine ⟨ok.1, ?_⟩
  rintro _ ⟨b, hb, rfl⟩ t ht
  exact ok.2 b hb t ht

/-- The program in the reading `r`. -/
def Program.read (p : Program) (r : Reading) : Program := ⟨p.blocks.map (Block.read r), read_closed p r⟩

/-- The program has no operation whose meaning depends on the reading. -/
def Program.plain (p : Program) : Bool := p.blocks.all fun b => b.insts.all fun i => i.e.needs.isNone

theorem Program.ext_blocks {p q : Program} (h : p.blocks = q.blocks) : p = q := by
  cases p; cases q; simp only at h; subst h; rfl

theorem Program.read_plain (p : Program) : p.read ⟨false, false⟩ = p := by
  apply Program.ext_blocks
  have one : ∀ b : Block, Block.read ⟨false, false⟩ b = b := fun b => by
    have insts : b.insts.map (Inst.read ⟨false, false⟩) = b.insts := by
      refine (List.map_congr_left fun i _ => ?_).trans (List.map_id _)
      simp only [Inst.read, Expr.read_plain, id]
    simp only [Block.read, insts]
  exact (List.map_congr_left fun b _ => one b).trans (List.map_id _)

theorem Program.read_of_plain {p : Program} (h : p.plain = true) (r : Reading) : p.read r = p := by
  apply Program.ext_blocks
  simp only [Program.plain, List.all_eq_true, Option.isNone_iff_eq_none] at h
  simp only [Program.read]
  refine (List.map_congr_left fun b hb => ?_).trans (List.map_id _)
  have : b.insts.map (Inst.read r) = b.insts := by
    refine (List.map_congr_left fun i hi => ?_).trans (List.map_id _)
    simp only [Inst.read, Expr.read_of_needs r i.e (h b hb i hi), id]
  simp only [Block.read, this, id]

/-- The contract holds in each reading. -/
def Program.RefinesInEach (old new : Program) : Prop := ∀ r, (old.read r).Refines (new.read r)

/-- The contract for the entry state `z` holds in one of the readings. A refutation denies this. -/
def Program.RefinesInSomeAt (old new : Program) (z : Regs) : Prop :=
  ∃ r, (old.read r).RefinesOn (new.read r) (· = z)

/-- The optional conclusion for `z` holds in one of the readings. -/
def Program.TotalInSomeAt (old new : Program) (z : Regs) : Prop :=
  ∃ r, (old.read r).Total (new.read r) (· = z)

theorem Program.RefinesInEach.refines {old new : Program} (h : old.RefinesInEach new) : old.Refines new := by
  have g := h ⟨false, false⟩
  rwa [Program.read_plain, Program.read_plain] at g

/-- Without an operation that depends on the reading there is one claim. -/
theorem Program.refinesInEach_iff {old new : Program} (ho : old.plain = true) (hn : new.plain = true) :
    old.RefinesInEach new ↔ old.Refines new :=
  ⟨Program.RefinesInEach.refines, fun h r => by rwa [Program.read_of_plain ho, Program.read_of_plain hn]⟩

/-! ## Order and numbers -/

theorem Program.read_relabel {p : Program} {order inv : List Nat} (ok : p.relabelOK order inv = true)
    (r : Reading) : ∃ ok' : (p.read r).relabelOK order inv = true,
      (p.relabel order inv ok).read r = (p.read r).relabel order inv ok' := by
  have ok' : (p.read r).relabelOK order inv = true := by
    simpa only [Program.relabelOK, Program.read, List.length_map] using ok
  refine ⟨ok', Program.ext_blocks ?_⟩
  simp only [Program.read, Program.relabel, relabelBlocks, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, List.getElem?_map]
  cases p.blocks[i]? <;> rfl

theorem Program.RefinesInEach.relabel {old new : Program} {order inv : List Nat} (h : old.RefinesInEach new)
    (ok : new.relabelOK order inv = true) : old.RefinesInEach (new.relabel order inv ok) := fun r => by
  obtain ⟨ok', e⟩ := Program.read_relabel ok r
  rw [e]
  exact (h r).relabel ok'

theorem Expr.read_subst (r : Reading) (f : Nat → Nat) {w : Nat} (x : Expr w) :
    (x.subst fun _ i => .input (f i)).read r = (x.read r).subst fun _ i => .input (f i) := by
  induction x using Expr.flagInduction with
  | flag c a ih => simp only [Expr.read, Expr.subst, ih]
  | other x no => cases x <;> first | rfl | exact absurd rfl (no _ _)

theorem Program.read_rename (p : Program) (f : Nat → Nat) (r : Reading) :
    (p.rename f).read r = (p.read r).rename f := by
  apply Program.ext_blocks
  simp only [Program.read, Program.rename, List.map_map]
  refine List.map_congr_left fun b _ => ?_
  simp only [Function.comp_apply, Block.read, Block.rename, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, Inst.read, Inst.rename, Expr.read_subst]

theorem Expr.read_reads (r : Reading) (ok : Nat → Nat → Bool) {w : Nat} (x : Expr w) :
    (x.read r).reads ok = x.reads ok := by
  rw [← Expr.monoOn_eq_reads, ← Expr.monoOn_eq_reads, Expr.read_mono]

theorem readsInsts_read (x : Layout) (B f : Nat) (k : Nat → Nat → Bool) (r : Reading) : ∀ (xs : List Inst) (n M : Nat),
    readsInsts x B f k (xs.map (Inst.read r)) n M = readsInsts x B f k xs n M
  | [], _, _ => rfl
  | i :: xs, n, M => by
    simp only [List.map_cons, readsInsts, force_eq, readsInsts_read x B f k r xs, Inst.read, Expr.read_reads]

theorem readsBlocks_read (x : Layout) (r : Reading) : ∀ (bs : List Block) (n : Nat),
    readsBlocks x n (bs.map (Block.read r)) = readsBlocks x n bs
  | [], _ => rfl
  | b :: bs, n => by
    simp only [List.map_cons, readsBlocks, readsBlocks_read x r bs, Block.read, readsInsts_read]

theorem Program.RefinesInEach.rename {old new : Program} {N : Nat} {T : Shifts} {x : Layout}
    (h : old.RefinesInEach new) (ok : renamingOK N T = true) (reads : old.readsOK x = true)
    (all : x.lim = N) : old.RefinesInEach (new.rename (tableMap N T)) := fun r => by
  rw [Program.read_rename]
  refine (h r).rename (x := x) ok ?_ all
  simpa only [Program.readsOK, Program.read, readsBlocks_read] using reads

theorem Inst.independent_read (r : Reading) (i j : Inst) :
    (i.read r).independent (j.read r) = i.independent j := by
  simp only [Inst.independent, Inst.apart, Inst.read, Expr.read_mono]

theorem pullInsts_read (r : Reading) : ∀ (ks : List Nat) (a : List Inst),
    pullInsts (a.map (Inst.read r)) ks = (pullInsts a ks).map (Inst.read r)
  | [], _ => rfl
  | k :: ks, a => by
    unfold pullInsts
    rw [← List.map_drop]
    cases a.drop k with
    | nil => rfl
    | cons x after => simp only [List.map_cons, ← List.map_take, ← List.map_append, pullInsts_read r ks]

theorem pullOK_read (r : Reading) : ∀ (ks : List Nat) (a : List Inst), pullOK (a.map (Inst.read r)) ks = pullOK a ks
  | [], _ => rfl
  | k :: ks, a => by
    unfold pullOK
    rw [← List.map_drop]
    cases a.drop k with
    | nil => rfl
    | cons x after =>
      simp only [List.map_cons, ← List.map_take, ← List.map_append, pullOK_read r ks, List.all_map,
        Function.comp_def, Inst.independent_read]

theorem pullBlocks_read (r : Reading) : ∀ (bs : List Block) (kss : List (List Nat)),
    pullBlocks (bs.map (Block.read r)) kss = (pullBlocks bs kss).map (Block.read r)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | b :: bs, ks :: rest => by
    simp only [List.map_cons, pullBlocks, pullBlocks_read r bs rest, Block.pull, Block.read, pullInsts_read]

theorem pullBlocksOK_read (r : Reading) : ∀ (bs : List Block) (kss : List (List Nat)),
    pullBlocksOK (bs.map (Block.read r)) kss = pullBlocksOK bs kss
  | [], kss => by cases kss <;> rfl
  | _ :: _, [] => rfl
  | b :: bs, ks :: rest => by
    simp only [List.map_cons, pullBlocksOK, pullBlocksOK_read r bs rest, Block.read, pullOK_read]

theorem Program.RefinesInEach.reorder {old new : Program} {ko kn : List (List Nat)} (h : old.RefinesInEach new)
    (okOld : pullBlocksOK old.blocks ko = true) (okNew : pullBlocksOK new.blocks kn = true) :
    (old.reorder ko).RefinesInEach (new.reorder kn) := fun r => by
  have move : ∀ (p : Program) (kss : List (List Nat)), (p.reorder kss).read r = (p.read r).reorder kss :=
    fun p kss => Program.ext_blocks (pullBlocks_read r p.blocks kss).symm
  rw [move, move]
  exact (h r).reorder ((pullBlocksOK_read r _ _).trans okOld) ((pullBlocksOK_read r _ _).trans okNew)

/-! ## The conditions of an instruction list -/

/-- The conditions that each operation of the list has a result, over the inputs of the symbolic state. -/
def needConds : List Inst → Sym → List (Bool × Expr 1)
  | [], _ => []
  | i :: rest, σ => (i.e.needs.map fun c => (c.1, c.2.subst σ)).toList ++ needConds rest (σ.set i.w i.dst (i.e.subst σ))

/-- The conditions hold that count in the reading. -/
def Reading.Holds (r : Reading) (e : Env) (cs : List (Bool × Expr 1)) : Prop :=
  ∀ c ∈ cs, r.on c.1 = true → c.2.eval e = .val 1

theorem execInsts_read {r : Reading} {A : List Inst} {σ : Sym} {read : (w i : Nat) → Value w} {s t : Regs}
    (h : σ.Describes read s) :
    execInsts (A.map (Inst.read r)) s = some t ↔
      execInsts A s = some t ∧ r.Holds (plainEnv read) (needConds A σ) := by
  induction A generalizing σ s with
  | nil => simp [execInsts, needConds, Reading.Holds]
  | cons i A ih =>
    have next := ih (h.set i)
    have here : (i.e.read r).traps s.env = false ↔ i.e.traps s.env = false ∧
        r.Holds (plainEnv read) (i.e.needs.map fun c => (c.1, c.2.subst σ)).toList := by
      rw [Expr.read_traps]
      cases i.e.needs with
      | none => simp [Reading.Holds]
      | some c => simp [Reading.Holds, Expr.eval_subst, h.env]
    have split : r.Holds (plainEnv read) (needConds (i :: A) σ) ↔
        r.Holds (plainEnv read) (i.e.needs.map fun c => (c.1, c.2.subst σ)).toList ∧
          r.Holds (plainEnv read) (needConds A (σ.set i.w i.dst (i.e.subst σ))) := by
      simp only [Reading.Holds, needConds, List.mem_append]
      exact ⟨fun g => ⟨fun c m => g c (.inl m), fun c m => g c (.inr m)⟩, fun g c m => m.elim (g.1 c) (g.2 c)⟩
    rw [split]
    simp only [List.map_cons, execInsts, Inst.exec, Inst.read, Expr.read_eval]
    by_cases t1 : (i.e.read r).traps s.env = true
    · have no : ¬(i.e.traps s.env = false ∧ r.Holds (plainEnv read) (i.e.needs.map fun c => (c.1, c.2.subst σ)).toList) :=
        fun g => by rw [here.2 g] at t1; cases t1
      simp only [t1, ite_true, reduceCtorEq, false_iff]
      rintro ⟨run, hold, _⟩
      refine no ⟨?_, hold⟩
      cases t2 : i.e.traps s.env with
      | false => rfl
      | true => simp [t2] at run
    · have t1 : (i.e.read r).traps s.env = false := by simpa using t1
      obtain ⟨t2, hold⟩ := here.1 t1
      simp only [t1, t2, Bool.false_eq_true, ite_false]
      rw [next]
      exact ⟨fun g => ⟨g.1, hold, g.2⟩, fun g => ⟨g.1, g.2.2⟩⟩

/-! ## Steps in each reading -/

/-- `InstsSim` in each reading. -/
def EachSim (D : Rel) (A B : List Inst) (D' : Rel) : Prop :=
  ∀ r : Reading, InstsSim D (A.map (Inst.read r)) (B.map (Inst.read r)) D'

theorem EachSim.nil (D : Rel) : EachSim D [] [] D := fun _ => .nil D

theorem EachSim.append {D D₁ D₂ : Rel} {A B A' B' : List Inst} (h : EachSim D A B D₁) (g : EachSim D₁ A' B' D₂) :
    EachSim D (A ++ A') (B ++ B') D₂ := fun r => by
  rw [List.map_append, List.map_append]
  exact (h r).append (g r)

theorem sameOK_read (r : Reading) (D D' : Rel) (i : Inst) : sameOK D (i.read r) D' = sameOK D i D' := by
  have lit : (i.read r).lit = i.lit := by
    obtain ⟨w, d, x⟩ := i
    cases x <;> rfl
  simp only [sameOK, lit]
  simp only [Inst.read, Expr.read_mono, Inst.def]

/-- An instruction that both sides execute. If the old one has a result, the new one reads the same values. -/
theorem EachSim.step {D D' : Rel} {i : Inst} (ok : sameOK D i D' = true) : EachSim D [i] [i] D' :=
  fun r => InstsSim.step (by rw [sameOK_read]; exact ok)

theorem EachSim.same {D : Rel} {c : List Inst} (ok : chunkOK D c = true) : EachSim D c c D := fun r => by
  refine InstsSim.same ?_
  simpa only [chunkOK, List.all_map, Function.comp_def, sameOK_read] using ok

/-- `InstsSimUnder` (GMIR/Facts.lean) in each reading. -/
def EachSimUnder (fs : List Inst) (D : Rel) (A B : List Inst) (D' : Rel) : Prop :=
  ∀ r : Reading, InstsSimUnder fs D (A.map (Inst.read r)) (B.map (Inst.read r)) D'

theorem EachSim.under {D D' : Rel} {A B : List Inst} (h : EachSim D A B D') (fs : List Inst) :
    EachSimUnder fs D A B D' := fun r => (h r).under fs

theorem EachSimUnder.free {D D' : Rel} {A B : List Inst} (h : EachSimUnder [] D A B D') : EachSim D A B D' :=
  fun r => (h r).free

/-- `EachSim.plain` for the old states that satisfy the facts. -/
theorem EachSimUnder.plain {fs : List Inst} {D D' : Rel} {A B : List Inst} (h : InstsSimUnder fs D A B D')
    (ok : B.all (fun i => i.e.needs.isNone) = true) : EachSimUnder fs D A B D' := fun r => by
  have same : B.map (Inst.read r) = B := by
    simp only [List.all_eq_true, Option.isNone_iff_eq_none] at ok
    refine (List.map_congr_left fun i hi => ?_).trans (List.map_id _)
    simp only [Inst.read, Expr.read_of_needs r i.e (ok i hi), id]
  intro so sn hf hd to run
  rw [same]
  refine h so sn hf hd to ((execInsts_read (r := r) (σ := fun _ i => .input i) (read := so) ?_).1 run).1
  exact fun _ _ => rfl

/-- The old side can have such operations and the new side has none. -/
theorem EachSim.plain {D D' : Rel} {A B : List Inst} (h : InstsSim D A B D')
    (ok : B.all (fun i => i.e.needs.isNone) = true) : EachSim D A B D' :=
  (EachSimUnder.plain (h.under []) ok).free

/-- The condition with the factors of a product in the other order. -/
def Expr.exchange : Expr 1 → Expr 1
  | .fixRuns op scale edge a b up => if op.div then .fixRuns op scale edge a b up else .fixRuns op scale edge b a up
  | x => x

theorem Expr.exchange_eval (x : Expr 1) (e : Env) : x.exchange.eval e = x.eval e := by
  cases x <;> try rfl
  rename_i op scale edge up a b
  simp only [Expr.exchange]
  cases d : op.div with
  | true => rfl
  | false => exact FixOp.runs_comm scale edge d _ _ _

/-- The conditions at the given positions. With `true`, the factors change places. -/
def pickNeeds (cs : List (Bool × Expr 1)) (ks : List (Nat × Bool)) : List (Bool × Expr 1) :=
  ks.filterMap fun k => cs[k.1]?.map fun c => (c.1, if k.2 then c.2.exchange else c.2)

def oldNeeds (A : List Inst) (ins ca : List (Nat × Nat × Nat)) : List (Bool × Expr 1) :=
  needConds A (initSym (ins.map fun x => (x.1, x.2.1)) ca)
def newNeeds (B : List Inst) (ins cb : List (Nat × Nat × Nat)) : List (Bool × Expr 1) :=
  needConds B (initSym (ins.map fun x => (x.1, x.2.2)) cb)

def needsOK (D : Rel) (A : List Inst) (ins ca cb : List (Nat × Nat × Nat)) (ks : List (Nat × Bool)) : Bool :=
  ins.all (fun x => D.related x.1 x.2.1 x.2.2) && subsetOf ca D.oldConst && subsetOf cb D.newConst &&
  (pickNeeds (oldNeeds A ins ca) ks).all fun c => c.2.monoOn (inputOK ins)

/-- `EachSim.region` for the old states that satisfy the facts. -/
theorem EachSimUnder.region {fs : List Inst} {D D' : Rel} {A B : List Inst} {ins ca cb : List (Nat × Nat × Nat)}
    {ks : List (Nat × Bool)} (h : InstsSimUnder fs D A B D') (new : newNeeds B ins cb = pickNeeds (oldNeeds A ins ca) ks)
    (ok : needsOK D A ins ca cb ks = true) : EachSimUnder fs D A B D' := by
  simp only [needsOK, Bool.and_eq_true, List.all_eq_true, subsetOf, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hin, hca⟩, hcb⟩, mono⟩ := ok
  intro r so sn hf hd to run
  have so_init := initSym_eval (ins.map fun x => (x.1, x.2.1)) ca so fun w i n c => hd.oldConst w i n (hca _ c)
  have sn_init := initSym_eval (ins.map fun x => (x.1, x.2.2)) cb sn fun w i n c => hd.newConst w i n (hcb _ c)
  obtain ⟨run, holds⟩ := (execInsts_read so_init).1 run
  obtain ⟨tn, runs, ht⟩ := h so sn hf hd to run
  refine ⟨tn, (execInsts_read sn_init).2 ⟨runs, ?_⟩, ht⟩
  show r.Holds (newEnv ins sn) (newNeeds B ins cb)
  rw [new]
  intro c m on
  have v := Expr.eval_mono (region_envs hd hin) c.2 (mono c m)
  obtain ⟨k, _, g⟩ := List.mem_filterMap.1 m
  obtain ⟨d, get, e⟩ := Option.map_eq_some_iff.1 g
  subst e
  have one := holds d (List.mem_of_getElem? get) on
  have same : (if k.2 then d.2.exchange else d.2).eval (oldEnv ins so) = .val 1 := by
    split
    · rw [Expr.exchange_eval]; exact one
    · exact one
  simp only at v
  rw [same] at v
  exact v.eq_of_val

/-- The conditions of each side as functions of the old registers `base` of a context (GMIR/Facts.lean). -/
def Context.oldNeeds (C : Context) (A : List Inst) (ca : List (Nat × Nat × Nat)) : List (Bool × Expr 1) :=
  needConds A (C.sym ca)
def Context.newNeeds (C : Context) (B : List Inst) (ins ca cb : List (Nat × Nat × Nat)) : List (Bool × Expr 1) :=
  (GMIR.newNeeds B ins cb).map fun c => (c.1, C.old ins ca c.2)

def contextNeedsOK (D : Rel) (B : List Inst) (ins ca cb : List (Nat × Nat × Nat)) : Bool :=
  ins.all (fun x => D.related x.1 x.2.1 x.2.2) && subsetOf ca D.oldConst && subsetOf cb D.newConst &&
  (newNeeds B ins cb).all fun c => c.2.monoOn (inputOK ins)

/-- `EachSimUnder.region` through the definitions of a context. An operand of the new side can be a constant that the old
    side has in a register with a fact. -/
theorem EachSimUnder.context {fs : List Inst} {D D' : Rel} {C : Context} {A B : List Inst}
    {ins ca cb : List (Nat × Nat × Nat)} {qs : List Nat} {ks : List (Nat × Bool)} (facts : pickFacts fs qs = C.facts)
    (h : InstsSimUnder fs D A B D') (new : C.newNeeds B ins ca cb = pickNeeds (C.oldNeeds A ca) ks)
    (ok : contextNeedsOK D B ins ca cb = true) : EachSimUnder fs D A B D' := by
  simp only [contextNeedsOK, Bool.and_eq_true, List.all_eq_true, subsetOf, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hin, hca⟩, hcb⟩, mono⟩ := ok
  intro r so sn hf hd to run
  have here : FactsOn so C.facts := facts ▸ hf.pick qs
  have so_init := C.sym_describes here fun w i n c => hd.oldConst w i n (hca _ c)
  have sn_init := initSym_eval (ins.map fun x => (x.1, x.2.2)) cb sn fun w i n c => hd.newConst w i n (hcb _ c)
  obtain ⟨run, holds⟩ := (execInsts_read so_init).1 run
  obtain ⟨tn, runs, ht⟩ := h so sn hf hd to run
  refine ⟨tn, (execInsts_read sn_init).2 ⟨runs, ?_⟩, ht⟩
  show r.Holds (newEnv ins sn) (GMIR.newNeeds B ins cb)
  intro c m on
  have at_old : (C.old ins ca c.2).eval (C.env so) = c.2.eval (oldEnv ins so) := by
    show (c.2.subst _).eval (plainEnv _) = _
    rw [Expr.eval_subst, slotSym_env so_init]
  have picked : (c.1, C.old ins ca c.2) ∈ pickNeeds (C.oldNeeds A ca) ks := new ▸ List.mem_map.2 ⟨c, m, rfl⟩
  obtain ⟨k, _, g⟩ := List.mem_filterMap.1 picked
  obtain ⟨d, get, e⟩ := Option.map_eq_some_iff.1 g
  obtain ⟨family, cond⟩ := Prod.mk.inj e
  have one : d.2.eval (C.env so) = .val 1 := holds d (List.mem_of_getElem? get) (by rw [family]; exact on)
  have same : (if k.2 then d.2.exchange else d.2).eval (C.env so) = .val 1 := by
    split
    · rw [Expr.exchange_eval]; exact one
    · exact one
  have v := Expr.eval_mono (region_envs hd hin) c.2 (mono c m)
  rw [← at_old, ← cond, same] at v
  exact v.eq_of_val

/-- A changed region. Each operation of the new side that can lack a result has the condition of one on the
    old side, which `ks` names. The old side has a result, so its operands satisfy the condition, and the
    related operands of the new side do too. -/
theorem EachSim.region {D D' : Rel} {A B : List Inst} {ins ca cb : List (Nat × Nat × Nat)} {ks : List (Nat × Bool)}
    (h : InstsSim D A B D') (new : newNeeds B ins cb = pickNeeds (oldNeeds A ins ca) ks)
    (ok : needsOK D A ins ca cb ks = true) : EachSim D A B D' :=
  (EachSimUnder.region (h.under []) new ok).free

/-! ## Blocks -/

/-- `BlockSim` in each reading. -/
def EachBlock (Γ : Nat → Rel) (D : Rel) (bo bn : Block) : Prop := ∀ r, BlockSim Γ D (bo.read r) (bn.read r)

theorem EachBlock.mk {Γ : Nat → Rel} {D D' : Rel} {io inw : List Inst} {xo xn : Jump}
    (insts : EachSim D io inw D') (term : termOK Γ D' xo xn = true) : EachBlock Γ D ⟨io, xo⟩ ⟨inw, xn⟩ :=
  fun r => BlockSim.mk (insts r) term

inductive EachBlocks (Γ : Nat → Rel) : Nat → List Block → List Block → Prop where
  | nil (i : Nat) : EachBlocks Γ i [] []
  | cons {i : Nat} {bo bn : Block} {os ns : List Block} :
    EachBlock Γ (Γ i) bo bn → EachBlocks Γ (i+1) os ns → EachBlocks Γ i (bo :: os) (bn :: ns)

theorem EachBlocks.read {Γ : Nat → Rel} {i : Nat} {os ns : List Block} (h : EachBlocks Γ i os ns) (r : Reading) :
    BlocksSim Γ i (os.map (Block.read r)) (ns.map (Block.read r)) := by
  induction h with
  | nil => exact .nil _
  | cons b _ ih => exact .cons (b r) ih

/-- The function-level theorem in each reading. -/
theorem Program.refinesInEach_of_blocks {old new : Program} (Γ : Nat → Rel) (entry : (Γ 0).entryOK = true)
    (blocks : EachBlocks Γ 0 old.blocks new.blocks) : old.RefinesInEach new :=
  fun r => Program.refines_of_blocks (old := old.read r) (new := new.read r) Γ entry (blocks.read r)

/-! ## Facts of the old program

A reading only removes executions of the old side, and it keeps each value. So a fact of the rendered old
program (GMIR/Facts.lean) holds in each reading. -/

theorem execInsts_of_read {r : Reading} {A : List Inst} {s t : Regs} (run : execInsts (A.map (Inst.read r)) s = some t) :
    execInsts A s = some t :=
  ((execInsts_read (r := r) (σ := fun _ i => .input i) (read := s) (fun _ _ => rfl)).1 run).1

theorem FactFlow.read {fs A : List Inst} {x : Option Inst} {phis gs : List Inst} (h : FactFlow fs A x phis gs)
    (r : Reading) : FactFlow fs (A.map (Inst.read r)) x phis gs :=
  fun s m hf run hx => h s m hf (execInsts_of_read run) hx

/-- `InstsSimOn` in each reading. -/
def EachSimOn (fs : List Inst) (D : Rel) (A B : List Inst) (D' : Rel) (gs : List Inst) : Prop :=
  ∀ r : Reading, InstsSimOn fs D (A.map (Inst.read r)) (B.map (Inst.read r)) D' gs

theorem EachSimOn.step {fs gs : List Inst} {D D' : Rel} {A B : List Inst} (sim : EachSimUnder fs D A B D')
    (flow : FactFlow fs A none [] gs) : EachSimOn fs D A B D' gs := fun r => .step (sim r) (flow.read r)

theorem EachSimOn.nil (fs : List Inst) (D : Rel) : EachSimOn fs D [] [] D fs := fun _ => .nil fs D

theorem EachSimOn.append {fs gs hs : List Inst} {D D₁ D₂ : Rel} {A B A' B' : List Inst}
    (h : EachSimOn fs D A B D₁ gs) (k : EachSimOn gs D₁ A' B' D₂ hs) :
    EachSimOn fs D (A ++ A') (B ++ B') D₂ hs := fun r => by
  rw [List.map_append, List.map_append]
  exact (h r).append (k r)

/-- `BlockSimOn` in each reading. -/
def EachBlockOn (Φ : Nat → List Inst) (Γ : Nat → Rel) (fs : List Inst) (D : Rel) (bo bn : Block) : Prop :=
  ∀ r, BlockSimOn Φ Γ fs D (bo.read r) (bn.read r)

theorem EachBlockOn.mk {Φ : Nat → List Inst} {Γ : Nat → Rel} {fs gs : List Inst} {D D' : Rel} {io inw : List Inst}
    {xo xn : Jump} (insts : EachSimOn fs D io inw D' gs) (jump : xo.Carries Φ gs)
    (term : termOK Γ D' xo xn = true) : EachBlockOn Φ Γ fs D ⟨io, xo⟩ ⟨inw, xn⟩ :=
  fun r => BlockSimOn.mk (insts r) jump term

inductive EachFactBlocks (Φ : Nat → List Inst) (Γ : Nat → Rel) : Nat → List Block → List Block → Prop where
  | nil (i : Nat) : EachFactBlocks Φ Γ i [] []
  | cons {i : Nat} {bo bn : Block} {os ns : List Block} :
    EachBlockOn Φ Γ (Φ i) (Γ i) bo bn → EachFactBlocks Φ Γ (i+1) os ns → EachFactBlocks Φ Γ i (bo :: os) (bn :: ns)

theorem EachFactBlocks.read {Φ : Nat → List Inst} {Γ : Nat → Rel} {i : Nat} {os ns : List Block}
    (h : EachFactBlocks Φ Γ i os ns) (r : Reading) :
    FactBlocks Φ Γ i (os.map (Block.read r)) (ns.map (Block.read r)) := by
  induction h with
  | nil => exact .nil _
  | cons b _ ih => exact .cons (b r) ih

/-- `Program.refines_of_factBlocks` in each reading. -/
theorem Program.refinesInEach_of_factBlocks {old new : Program} (Φ : Nat → List Inst) (Γ : Nat → Rel)
    (start : Φ 0 = []) (entry : (Γ 0).entryOK = true)
    (blocks : EachFactBlocks Φ Γ 0 old.blocks new.blocks) : old.RefinesInEach new :=
  fun r => Program.refines_of_factBlocks (old := old.read r) (new := new.read r) Φ Γ start entry (blocks.read r)

/-! ## Refutation -/

/-- `ends` gives the evidence for the end of the new side in each reading. The end of the old side is the
    same in each reading, or else the evidence `eo` shows no counterexample. -/
def Program.refutesInEach (old new : Program) (z : Regs) (eo : Ending) (ends : Reading → Ending) : Bool :=
  [⟨false, false⟩, ⟨false, true⟩, ⟨true, false⟩, ⟨true, true⟩].all fun r =>
    (old.read r).refutes (new.read r) z eo (ends r)

theorem Program.refutesInEach_at {old new : Program} {z : Regs} {eo : Ending} {ends : Reading → Ending}
    (h : old.refutesInEach new z eo ends = true) (r : Reading) :
    (old.read r).refutes (new.read r) z eo (ends r) = true := by
  simp only [Program.refutesInEach, List.all_eq_true] at h
  refine h r ?_
  obtain ⟨a, b⟩ := r
  cases a <;> cases b <;> simp

theorem Program.not_refinesInSomeAt {old new : Program} {z : Regs} {eo : Ending} {ends : Reading → Ending}
    (h : old.refutesInEach new z eo ends = true) : ¬ old.RefinesInSomeAt new z :=
  fun ⟨r, g⟩ => Program.not_refinesOn_of_refutes (A := (· = z)) rfl (Program.refutesInEach_at h r) g

theorem Program.not_totalInSomeAt {old new : Program} {z : Regs} {eo : Ending} {ends : Reading → Ending}
    (h : old.refutesInEach new z eo ends = true) : ¬ old.TotalInSomeAt new z :=
  fun ⟨r, g⟩ => Program.not_refinesOn_of_refutes (A := (· = z)) rfl (Program.refutesInEach_at h r) g.2

end GMIR
