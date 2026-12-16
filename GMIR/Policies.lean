import GMIR.Selection
import GMIR.WaveExit

namespace GMIR.Policies

/-- trySExtValue returns no value for a signed integer outside int64_t. -/
def trySigned (x : Int) : Option Int :=
  if -2^63 ≤ x ∧ x < 2^63 then some x else none

theorem splat (w : Nat) (bits : BitVec w) (k : Int) (hit : Bool)
    (range : -2^63 ≤ k ∧ k < 2^63)
    (check : (trySigned bits.toInt == some k) = hit) :
    (hit = true ↔ bits.toInt = k) ∧
    (trySigned bits.toInt = none → hit = false) := by
  subst hit
  unfold trySigned
  split <;> simp_all <;> omega

/-- All alignments are byte counts. A variable index can move by any
    multiple of the stride, so only the gcd is guaranteed. -/
theorem stack (vector : Bool) (pref cap minimum stride chosen access : Nat)
    (h : chosen = max minimum (if vector then min pref cap else pref) ∧
         access = Nat.gcd chosen stride) (base i : Nat) (hb : chosen ∣ base) :
    minimum ≤ chosen ∧ (vector → minimum ≤ cap → chosen ≤ cap) ∧
    access ∣ base + i * stride := by
  obtain ⟨h, rfl⟩ := h
  refine ⟨by omega, ?_, Nat.dvd_add (Nat.dvd_trans (Nat.gcd_dvd_left ..) hb)
    (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right ..) _)⟩
  intro v _
  simp [v] at h
  omega

/-- Debug fragments use memory order. Only integer merges reverse source
    order on big-endian layouts. A final partial fragment uses low bits. -/
abbrev Fragment := Nat × Nat × Nat

def fragments (mirror : Bool) (count size base len : Nat) : List Fragment :=
  ((List.range count).filter (fun i => i*size < len)).map fun i =>
    (i, base + (if mirror then (count-1-i)*size else i*size), min size (len-i*size))

def locations (parts : List Fragment) (read : Nat → Nat → Bool) :=
  parts.flatMap fun (src, off, n) => (List.range n).map fun bit => (off+bit, read src bit)

theorem salvage (mirror : Bool) (count size base len : Nat) (parts : List Fragment)
    (h : len ≤ count*size ∧ (mirror → len = count*size) ∧
         parts = fragments mirror count size base len)
    (read : Nat → Nat → Bool) :
    (∀ bit < len,
       let i := bit / size
       let offset := if mirror then (count-1-i)*size + bit%size else bit
       (base+offset, read i (bit%size)) ∈ locations parts read) ∧
    ∀ f ∈ parts, base ≤ f.2.1 ∧ f.2.1 + f.2.2 ≤ base + len := by
  rw [h.2.2]
  constructor
  · intro bit hb
    have pos : 0 < size := by
      cases size <;> simp_all <;> omega
    have bound := Nat.div_lt_iff_lt_mul pos |>.mpr (Nat.lt_of_lt_of_le hb h.1)
    have sum := Nat.div_add_mod bit size
    rw [Nat.mul_comm size] at sum
    have right := Nat.mod_lt bit pos
    apply List.mem_flatMap.mpr
    refine ⟨_, List.mem_map.mpr ⟨bit / size, List.mem_filter.mpr
      ⟨List.mem_range.mpr bound, by simp; omega⟩, rfl⟩, ?_⟩
    apply List.mem_map.mpr
    refine ⟨bit % size, List.mem_range.mpr (by omega), ?_⟩
    cases mirror <;> simp only [Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq, and_true]
    all_goals omega
  intro f hf
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
  have ⟨hi, bound⟩ := List.mem_filter.mp hi
  simp at hi bound
  cases mirror
  · simp only [Bool.false_eq_true, ite_false]
    omega
  · have le := Nat.mul_le_mul_right size (show (count-1-i)+1 ≤ count by omega)
    rw [Nat.succ_mul] at le
    simp only [ite_true]
    have := h.2.1 rfl
    omega

/-- Every path through copies and valid optimization hints preserves
    the underlying bits. Narrow memory accesses override FPR endpoints. -/
def forward {w : Nat} (x : BitVec w) : Nat → BitVec w
  | 0 => x
  | n+1 => (forward x n).setWidth w

theorem mipsBank (w mem : Nat) (paths : List (Nat × Bool)) (fp : Bool)
    (h : paths ≠ [] ∧ (32 ≤ mem → paths.all (fun p => p.2 == fp)) ∧
         (mem < 32 → fp = false)) (x : BitVec w) :
    ∀ p ∈ paths, fp = (decide (32 ≤ mem) && p.2) ∧
      (forward x p.1).setWidth mem = x.setWidth mem := by
  have same (n : Nat) : forward x n = x := by
    induction n <;> simp_all [forward]
  intro p hp
  rw [same]
  by_cases narrow : mem < 32
  · simp [h.2.2 narrow, Nat.not_le.mpr narrow]
  · have eq := List.all_eq_true.mp (h.2.1 (by omega)) p hp
    simp at eq
    simp [eq, Nat.le_of_not_gt narrow]

inductive Mask where
  | loop | savedIf | savedElse
  deriving DecidableEq

/-- A wave selects one incoming edge at reconvergence. Saved EXEC is
    wave-wide. A loop may retire different lanes at different iterations. -/
def maskBit {w : Nat} (live saved : BitVec w) (steps : List (BitVec w))
    (lane : Fin w) : Mask → Bool
  | .loop => live.getLsbD lane.val &&
      (Legalizer.capture lane (Legalizer.counterSteps 0 steps)).isSome
  | .savedIf | .savedElse => saved.getLsbD lane.val

def sharedMask {w : Nat} (live saved : BitVec w) (steps : List (BitVec w)) : Mask → BitVec w
  | .loop => (Legalizer.countedLoop live 0 0 steps).1
  | .savedIf | .savedElse => saved

theorem maskPhi (w : Nat) (edges : List Mask) (hw : w = 32 ∨ w = 64)
    (live saved : BitVec w) (steps : List (BitVec w)) (edge : Mask) (_ : edge ∈ edges) :
    (∀ lane : Fin w, (sharedMask live saved steps edge).getLsbD lane.val =
      maskBit live saved steps lane edge) ∧
    (∃ trace : List (BitVec w), ∃ a b : Fin w,
      (Legalizer.countedLoop 3 0 0 trace).1 = 3 ∧
      Legalizer.capture a (Legalizer.counterSteps 0 trace) = some 1 ∧
      Legalizer.capture b (Legalizer.counterSteps 0 trace) = some 2) := by
  have result := Legalizer.classifyExit w hw live steps
  refine ⟨?_, result.2⟩
  cases edge
  · exact result.1
  · intro; rfl
  · intro; rfl

/-- The guaranteed target policy decomposes a non-native volatile vector
    into ordered lane loads. Each event can return an independent value. -/
def laneEvents (base n bytes : Nat) :=
  (List.range n).map fun i => (base+i*bytes, bytes)

theorem splitLoad (n bytes : Nat) (events : List (Nat × Nat))
    (h : 1 < n ∧ 0 < bytes ∧ events = laneEvents 0 n bytes)
    (read : Nat × Nat → BitVec (8*bytes)) :
    events.map read = (List.range n).map (fun i => read (i*bytes, bytes)) ∧
    ¬Legalizer.observesLoads true [(0,n*bytes)] events := by
  rw [h.2.2]
  constructor
  · simp [laneEvents, Function.comp_def]
  · simp only [Legalizer.observesLoads, ite_true]
    intro eq
    have := congrArg List.length eq
    simp [laneEvents] at this
    omega

end GMIR.Policies
