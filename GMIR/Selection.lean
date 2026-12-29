import GMIR.AArch64

namespace GMIR.Selection

/-- BFM with imms < immr inserts the low imms+1 bits at width-immr,
    preserving both the low and high portions of the old destination. -/
def bfm {w : Nat} (dst src : BitVec w) (r s : Nat) : BitVec w :=
  let mask := (BitVec.ofNat w (2^(s+1)-1)) <<< (w-r)
  (dst &&& ~~~mask) ||| ((src <<< (w-r)) &&& mask)

theorem merge (w n r s : Nat) (h : 2*n ≤ w ∧ 0 < n ∧ r = w-n ∧ s+1 = n)
    (a b : BitVec w) :
    (bfm a b r s).setWidth (n+n) = b.setWidth n ++ a.setWidth n ∧
    ∀ i, n+n ≤ i → (bfm a b r s).getLsbD i = a.getLsbD i := by
  have off : w-r = n := by omega
  have mask (j : Nat) :
      (BitVec.ofNat w (2^(s+1)-1)).getLsbD j = decide (j < n) := by
    rw [h.2.2.2, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp
    omega
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [bfm, off, mask, hi]
    grind
  · intro i hi
    simp [bfm, off, mask, show ¬i-n < n by omega]
    grind

/-- A low subregister copy and scalar DUP extract lanes without observing
    the padding of the Q register. Allow both shared and separate inserts. -/
theorem unmergeLanes (width lane count : Nat) (indices : List Nat)
    (h : count * lane = width ∧ width ≤ 128 ∧ indices = List.range count)
    (x : BitVec width) (pad : Nat → BitVec (128-width)) :
    ∀ i ∈ indices, ((pad i ++ x).extractLsb' (i*lane) lane) =
      (x.extractLsb' (i*lane) lane) := by
  intro i hi
  rw [h.2.2, List.mem_range] at hi
  have bound := Nat.mul_le_mul_right lane hi
  rw [Nat.succ_mul, h.1] at bound
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [BitVec.getLsbD_append, hj, show i*lane+j < width by omega]

/-- UMOV zero-extends a lane, including lane zero. The padding inserted
    to make a Q register is unconstrained and may differ between copies. -/
theorem unmerge (width lane count : Nat) (indices : List Nat)
    (h : count * lane = width ∧ width ≤ 128 ∧ indices = List.range count)
    (x : BitVec width) (pad : Nat → BitVec (128-width)) :
    ∀ i ∈ indices, ((pad i ++ x).extractLsb' (i*lane) lane).setWidth (max 32 lane) =
      (x.extractLsb' (i*lane) lane).setWidth (max 32 lane) := by
  intro i hi
  rw [unmergeLanes width lane count indices h x pad i hi]

/-- Lane identifiers denote input bytes or constants. None denotes an
    unconstrained lane. The source may leave more lanes undefined. -/
abbrev Lanes := List (Option Nat)

def pinsr (base : Lanes) (writes : List (Nat × Nat)) : Lanes :=
  writes.foldl (fun v p => v.set p.1 (some p.2)) base

def covers (src dst : Lanes) : Bool :=
  src.length == dst.length && (src.zip dst).all fun (a,b) => a.isNone || a == b

theorem buildBytes (src base : Lanes) (writes : List (Nat × Nat))
    (h : src.length = 16 ∧ base.length = 16 ∧
         writes.all (fun p => p.1 < 16) ∧ covers src (pinsr base writes))
    (vals : Nat → BitVec 8) (high : Nat → BitVec 24) :
    ∀ p ∈ src.zip (pinsr base writes), ∀ x, p.1 = some x →
      (p.2.map fun y => (high y ++ vals y).setWidth 8) = some (vals x) := by
  intro p hp x hx
  have ok := (Bool.and_eq_true_iff.mp h.2.2.2).2
  have eq := List.all_eq_true.mp ok p hp
  simp [hx] at eq
  rw [← eq]
  exact congrArg some (show (high x ++ vals x).setWidth 8 = vals x from BitVec.setWidth_append_eq_right)

/-- Bank selection is parametric in the shared operation, including its
    immediate and FP environment. No arithmetic identity is assumed. -/
theorem bankTransfer (input output arity : Nat)
    (op : (Fin arity → BitVec input) → BitVec output)
    (x : Fin arity → BitVec input) (hi : Fin arity → BitVec (128-input))
    (padding : BitVec (128-output)) :
    (padding ++ op (fun i => (hi i ++ x i).setWidth input)).setWidth output = op x := by
  simp only [BitVec.setWidth_append_eq_right]

/-- Integer NEON value profile. The low scalar result is observable.
    Saturation flags and exceptional floating-point state are outside it. -/
def number {w : Nat} (signed : Bool) (x : BitVec w) : Int :=
  if signed then x.toInt else x.toNat

def shr (round : Bool) (n : Nat) (x : Int) : Int :=
  (x + if round && n != 0 then 2^(n-1) else 0) / 2^n

def narrow (signed resultSigned round : Bool) (n : Nat) (x : BitVec 64) : BitVec 32 :=
  sat 32 resultSigned (shr round n (number signed x))

/-- The low signed byte controls the direction and amount of the shift. -/
def variableShift {w : Nat} (signed saturate round : Bool) (x y : BitVec w) : BitVec w :=
  let n := (y.setWidth 8).toInt
  let z := number signed x
  let result := if n < 0 then shr round (-n).toNat z else z * 2^n.toNat
  if saturate then sat w signed result else BitVec.ofInt w result

def pairAdd (signed : Bool) (x : BitVec 64) : BitVec 64 :=
  BitVec.ofInt 64 (number signed (x.setWidth 32) + number signed (x.extractLsb' 32 32))

def reduce (signed : Bool) (f : Int → Int → Int) (x : BitVec 128) : BitVec 32 :=
  let lane := fun i => number signed (x.extractLsb' (i*32) 32)
  BitVec.ofInt 32 (f (f (lane 0) (lane 1)) (f (lane 2) (lane 3)))

/-- The accumulator and signed doubled product are combined before
    rounding and saturation, including at the minimum signed input. -/
def mulHigh (sub round : Bool) (acc x y : BitVec 32) : BitVec 32 :=
  let product := 2 * x.toInt * y.toInt
  sat 32 true (shr round 32 (acc.toInt * 2^32 + if sub then -product else product))

def shiftInsert (left : Bool) (n : Nat) (a b : BitVec 64) : BitVec 64 :=
  if left then (a &&& ~~~(BitVec.allOnes 64 <<< n)) ||| (b <<< n)
  else (a &&& ~~~(BitVec.allOnes 64 >>> n)) ||| (b >>> n)

theorem insertBits (left : Bool) (n : Nat) (a b : BitVec 64) (i : Nat) (hi : i < 64) :
    (shiftInsert left n a b).getLsbD i =
      if left then (if i < n then a.getLsbD i else b.getLsbD (i-n))
      else (if i+n < 64 then b.getLsbD (i+n) else a.getLsbD i) := by
  cases left <;> simp only [shiftInsert, Bool.false_eq_true, ite_false, ite_true, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_allOnes, Nat.add_comm n i]
  all_goals split <;> simp_all
  simp [show ¬i < n by omega, show i - n < 64 by omega]

/-- Negative shuffle lanes are wildcards. Each defined lane must come
    from the same position in the in-order structure store. -/
def compatible (mask : List (Option Nat)) (actual : List Nat) : Bool :=
  covers mask (actual.map some)

theorem shuffle (lanes : Nat) (parts : List Nat) (mask : List (Option Nat))
    (h : compatible mask (AArch64.interleave lanes parts))
    (input : Nat → BitVec 32) :
    ∀ p ∈ mask.zip ((AArch64.interleave lanes parts).map some), ∀ x, p.1 = some x →
      p.2.map input = some (input x) := by
  intro p hp x hx
  have eq := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 p hp
  simp [hx] at eq
  rw [← eq]
  rfl

/-- A defined out-of-order lane distinguishes the two stores. The witness
    assigns distinct 32-bit values to the source lanes in the projection. -/
theorem shuffleMismatch (lanes : Nat) (parts : List Nat) (mask : Lanes)
    (i src dst : Nat) (h : mask[i]? = some (some src) ∧
      (AArch64.interleave lanes parts)[i]? = some dst ∧
      BitVec.ofNat 32 src ≠ BitVec.ofNat 32 dst) :
    ∃ input : Nat → BitVec 32, (mask[i]?.join.map input) ≠
      (AArch64.interleave lanes parts)[i]?.map input := by
  exact ⟨BitVec.ofNat 32, by simp [h.1, h.2.1, h.2.2]⟩

/-- A byte at a physical register boundary. An SSA choice shared by
    several observations has one index throughout the tuple. -/
inductive RegisterByte where
  | zero
  | input (i : Nat)
  | choice (i : Nat)

def RegisterByte.read (input choice : Nat → BitVec 8) : RegisterByte → BitVec 8
  | .zero => 0
  | .input i => input i
  | .choice i => choice i

/-- Compare the ordered bytes of all physical writes. Target padding and
    source ANYEXT results are quantified in refinement order. -/
def byteRefines (src dst : List RegisterByte) : Prop :=
  ∀ input target, ∃ source,
    src.map (RegisterByte.read input source) = dst.map (RegisterByte.read input target)

theorem substituteBytes (src dst : List RegisterByte) (pick : Nat → RegisterByte)
    (h : ∀ input target,
      src.map (RegisterByte.read input (RegisterByte.read input target ∘ pick)) =
        dst.map (RegisterByte.read input target)) :
    byteRefines src dst := fun input target => ⟨_, h input target⟩

/-- When a narrow physical COPY is followed by a wider return, the
    untouched bits can depend on the incoming register state. Quantify
    over the entire common writeback and return relation, including any
    choices about those bits. Every physical write remains observable. -/
def byteRefinesWithReturn (width : Nat) (src dst : List RegisterByte) : Prop :=
  ∀ input target, ∃ source,
    let before := src.map (RegisterByte.read input source)
    let after := dst.map (RegisterByte.read input target)
    before = after ∧
      ∀ finish : List (BitVec 8) → BitVec width → Prop, ∀ result,
        finish after result → finish before result

theorem throughReturn (width : Nat) (src dst : List RegisterByte)
    (h : byteRefines src dst) : byteRefinesWithReturn width src dst := by
  intro input target
  obtain ⟨source, eq⟩ := h input target
  refine ⟨source, eq, ?_⟩
  intro finish result hresult
  exact eq.symm ▸ hresult

end GMIR.Selection
