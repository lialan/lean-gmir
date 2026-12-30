import GMIR.Separate.Float
import GMIR.Program

/-!
The values and the undefined behavior of `Expr` as circuits. Each case follows
`Expr.eval`, `Expr.traps` and `Guard.holds`.
-/

namespace GMIR.Separate
open Bit

/-- `ok` is false for poison. The bits then have no meaning. -/
structure Val where
  ok : Bit
  x : Word
  deriving Inhabited

namespace Val
def poison (w : Nat) : Val := ⟨ff, bits w 0⟩
def defined (x : Word) : Val := ⟨tt, x⟩
def bit (b : Bit) : Val := defined #[b]
def when (c : Bit) (v : Val) : M Val := return { v with ok := ← Bit.and c v.ok }
def mux (c : Bit) (a b : Val) : M Val := return ⟨← Bit.mux c a.ok b.ok, ← select c a.x b.x⟩
def map (f : Word → M Word) (a : Val) : M Val := return ⟨a.ok, ← f a.x⟩
end Val

def strictly (f : Word → Word → M Word) (a b : Val) : M Val :=
  return ⟨← Bit.and a.ok b.ok, ← f a.x b.x⟩

def isValue (x : Word) (n : Nat) : M Bit := do
  if n ≥ 2 ^ x.size then return ff
  equal x (bits x.size n)
def below (x : Word) (n : Nat) : M Bit := do
  if n ≥ 2 ^ x.size then return tt
  less x (bits x.size n)

/-- `x % n` for a constant `n`. -/
def modulo (x : Word) (n : Nat) : M Word := do
  if n == 2 ^ n.log2 then return take x n.log2
  let k := max x.size (n.log2 + 1)
  return (← divide (resize x k) (bits k n)).2

/-- `GMIR.sat` for a two's complement number. -/
def clamp (x : Word) (w : Nat) (signed : Bool) : M Word := do
  let n := max x.size w + 2
  let x := resize x n true
  let (lo, hi) := if signed then (-(2 ^ (w-1) : Int), (2 ^ (w-1) - 1 : Int)) else (0, 2 ^ w - 1)
  let x ← select (← slt x (bitsInt n lo)) (bitsInt n lo) x
  return take (← select (← slt (bitsInt n hi) x) (bitsInt n hi) x) w

/-- `size` low bits of `x >> start`. The other bits are the sign or zero. -/
def fieldOf (signed : Bool) (x start size : Word) : M Word := do
  let w := x.size
  let y ← select (← below start w) (← shiftBy x start true) (bits w 0)
  let mut sign := ff
  if signed then
    for i in [0:w] do
      sign ← Bit.or sign (← Bit.and (← isValue size (i+1)) y[i]!)
  (Array.range w).mapM fun i => do Bit.mux (← below size (i+1)) sign y[i]!

def constantField (signed : Bool) (x : Word) (start size : Nat) : Word :=
  let y := resize (drop x start) size
  if size == 0 then bits x.size 0 else resize y x.size signed

def carryless (x y : Word) : M Word := do
  let n := 2 * x.size
  let mut out := bits n 0
  for h : i in [0:y.size] do
    out ← zipM Bit.xor out (← (take (bits i 0 ++ resize x n) n).mapM (Bit.and y[i]))
  return out

def compress (x mask : Word) : M Word := do
  let mut out := bits x.size 0
  for (b, m) in (x.zip mask).reverse do
    out ← select m (take (#[b] ++ out) x.size) out
  return out

def expand (x mask : Word) : M Word := do
  let mut rest := x
  let mut out := #[]
  for m in mask do
    out := out.push (← Bit.and m rest[0]!)
    rest ← select m (drop rest 1 |>.push ff) rest
  return out

def extended (signed : Bool) (k : Nat) (f : Word → Word → M Word) (x y : Word) : M Word :=
  f (resize x k signed) (resize y k signed)

def binary (op : Op) (x y : Word) : M Word := do
  let w := x.size
  let average (s : Bool) (carry : Bit) : M Word := do
    return take (drop (← adder (resize x (w+1) s) (resize y (w+1) s) ff carry).1 1) w
  let distance (s : Bool) : M Word := do
    let d ← extended s (w+1) sub x y
    return take (← select (msb d) (← negate d) d) w
  match op with
  | .and => zipM Bit.and x y
  | .or => zipM Bit.or x y
  | .xor => zipM Bit.xor x y
  | .add => add x y
  | .sub => sub x y
  | .mul => product x y
  | .smax => select (← slt x y) y x
  | .smin => select (← slt x y) x y
  | .umax => select (← less x y) y x
  | .umin => select (← less x y) x y
  | .uaddsat => clamp (← extended false (w+2) add x y) w false
  | .saddsat => clamp (← extended true (w+2) add x y) w true
  | .usubsat => clamp (← extended false (w+2) sub x y) w false
  | .ssubsat => clamp (← extended true (w+2) sub x y) w true
  | .umulh => return drop (← extended false (2*w) product x y) w
  | .smulh => return drop (← extended true (2*w) product x y) w
  | .uavgfloor => average false ff
  | .uavgceil => average false tt
  | .savgfloor => average true ff
  | .savgceil => average true tt
  | .abds => distance true
  | .abdu => distance false
  | .clmul => return take (← carryless x y) w
  | .clmulh => return drop (← carryless x y) w
  | .clmulr => return take (drop (← carryless x y) (w-1)) w
  | .pext => compress x y
  | .pdep => expand x y

def predicate (p : Pred) (x y : Word) : M Bit := do
  match p with
  | .eq => equal x y
  | .ne => return (← equal x y).not
  | .slt => slt x y
  | .sgt => slt y x
  | .sge => return (← slt x y).not
  | .sle => return (← slt y x).not
  | .ult => less x y
  | .ugt => less y x
  | .uge => return (← less x y).not
  | .ule => return (← less y x).not

/-- The number of zeros before the first set bit of the list. -/
def zeros (order : Word) (w : Nat) : M Word := do
  let mut out := bits w order.size
  for i in (List.range order.size).reverse do
    out ← select order[i]! (bits w i) out
  return out

def countBits (op : Count) (a : Val) (v : Nat) : M Val := do
  let x := a.x
  let w := x.size
  let some' ← anyB x
  match op with
  | .leading => return ⟨a.ok, resize (← zeros x.reverse w) v⟩
  | .trailing => return ⟨a.ok, resize (← zeros x w) v⟩
  | .leadingNZ => return ⟨← Bit.and a.ok some', resize (← zeros x.reverse w) v⟩
  | .trailingNZ => return ⟨← Bit.and a.ok some', resize (← zeros x w) v⟩
  | .sign =>
    let y ← x.mapM (Bit.xor (msb x))
    return ⟨a.ok, resize (← plus (← zeros y.reverse w) (-1)) v⟩
  | .population =>
    let mut out := bits w 0
    for b in x do out ← add out (resize #[b] w)
    return ⟨a.ok, resize out v⟩

/-- The low bits of an exact result, and whether the register does not hold it. -/
def fitted (exact : Word) (w : Nat) (signed : Bool) : M (Word × Bit) := do
  let low := take exact w
  return (low, (← equal (resize low exact.size signed) exact).not)

def overflowing (op : Overflow) (x y : Word) : M (Word × Bit) := do
  let w := x.size
  match op with
  | .uadd => fitted (← extended false (w+2) add x y) w false
  | .sadd => fitted (← extended true (w+2) add x y) w true
  | .usub => fitted (← extended false (w+2) sub x y) w false
  | .ssub => fitted (← extended true (w+2) sub x y) w true
  | .umul => fitted (← extended false (2*w+1) product x y) w false
  | .smul => fitted (← extended true (2*w+1) product x y) w true

def carrying (op : Carry) (x y : Word) (c : Bit) : M (Word × Bit) := do
  let w := x.size
  let signed := match op with | .sadd | .ssub => true | _ => false
  let minus := match op with | .usub | .ssub => tt | _ => ff
  fitted (← adder (resize x (w+2) signed) (resize y (w+2) signed) minus c).1 w signed

/-! ## Fixed-point operations -/

/-- The exact quotient, rounded down and up. The numbers have one common width. -/
def quotients (op : FixOp) (scale : Nat) (x y : Word) : M (Word × Word) := do
  let k := 2 * x.size + scale + 2
  let x := resize x k op.signed
  let y := resize y k op.signed
  if op.div then
    let n := take (bits scale 0 ++ x) k
    let a ← select (msb n) (← negate n) n
    let b ← select (msb y) (← negate y) y
    let (q, r) ← divide a b
    let step := resize #[← anyB r] k
    let neg ← Bit.xor (msb n) (msb y)
    let far ← add q step
    return (← select neg (← negate far) q, ← select neg (← negate q) far)
  let p ← product x y
  let floor := resize (drop p scale) k true
  return (floor, ← add floor (resize #[← anyB (take p scale)] k))

def bounds (op : FixOp) (w k : Nat) : Word × Word :=
  (bitsInt k (lowest w op.signed), bitsInt k (highest w op.signed))

def inBounds (op : FixOp) (w : Nat) (z : Word) : M Bit := do
  let (lo, hi) := bounds op w z.size
  Bit.and (← slt z lo).not (← slt hi z).not

def fixFits (op : FixOp) (scale : Nat) (edge : Bool) (up : Bit) (x y : Word) : M Bit := do
  let (floor, ceil) ← quotients op scale x y
  let (lo, hi) := bounds op x.size floor.size
  if edge then Bit.and (← slt hi floor).not (← slt ceil lo).not
  else inBounds op x.size (← select up ceil floor)

def fixValue (op : FixOp) (scale : Nat) (edge : Bool) (a b r : Val) : M Val := do
  let w := a.x.size
  let up := r.x[0]!
  let (floor, ceil) ← quotients op scale a.x b.x
  let z ← select up ceil floor
  let ok ← allB #[a.ok, b.ok, r.ok, ← if op.div then anyB b.x else pure tt]
  if op.sat then return ⟨ok, ← clamp z w op.signed⟩
  let fits ← inBounds op w z
  if !edge then return ⟨← Bit.and ok fits, take z w⟩
  let near ← fixFits op scale true up a.x b.x
  return ⟨← Bit.and ok (← Bit.or fits near), take (← select fits z (← select up floor ceil)) w⟩

/-- `FixOp.runs`. A poison operand stands for its two limits. -/
def fixRuns (op : FixOp) (scale : Nat) (edge : Bool) (a b r : Val) : M Val := do
  let w := a.x.size
  let up := r.x[0]!
  let (lo, hi) := bounds op w w
  let choices (v : Val) : List (Bit × Word) :=
    if v.ok == tt then [(tt, v.x)] else [(v.ok, v.x), (v.ok.not, lo), (v.ok.not, hi)]
  let mut good ← if op.div then Bit.and b.ok (← anyB b.x) else pure tt
  if !op.sat then
    for (p, x) in choices a do
      for (q, y) in choices b do
        let used ← Bit.and p q
        good ← Bit.and good (← Bit.or used.not (← fixFits op scale edge up x y))
  let known ← Bit.and a.ok b.ok
  return ⟨← Bit.and r.ok (← Bit.or known good), #[good]⟩

/-! ## Expressions -/

def swapped (bytes : Bool) (x : Word) : Word :=
  if !bytes then x.reverse else
    let n := x.size / 8
    (Array.range x.size).map fun i => if i < 8*n then x[8*(n-1-i/8) + i%8]! else ff

def signOnly (x : Word) (f : Bit → M Bit) : M Word := return x.pop.push (← f (msb x))

abbrev Reader := Nat → Nat → M Val

def shifted (a n : Val) (f : Word → M Word) : M Val := do
  return ⟨← allB #[a.ok, n.ok, ← below n.x a.x.size], ← f a.x⟩

mutual
partial def expr (read : Reader) : {w : Nat} → Expr w → M Val
  | w, .input i => read w i
  | w, .lit x => return .defined (bits w x.toNat)
  | w, .requireBit c a => do
    let c ← expr read c
    let a ← expr read a
    if w == 0 then throw "width 0"
    a.when (← Bit.and c.ok c.x[0]!)
  | _, .within a b lo hi => do
    let a ← expr read a
    let b ← expr read b
    let lo ← expr read lo
    let hi ← expr read hi
    let inBounds (x : Word) : M Bit := do
      Bit.and (← less x lo.x).not (← less hi.x x).not
    let good ← allB #[lo.ok, hi.ok, ← anyB lo.x, ← inBounds a.x, ← inBounds b.x]
    return ⟨← Bit.and a.ok b.ok, #[← Bit.or (← equal a.x b.x) good]⟩
  | _, .bin op a b => do strictly (binary op) (← expr read a) (← expr read b)
  | w, .mulLow _ signed high a b => do
    let n := if high then 64 else w
    let low (v : Val) : Word := resize (take v.x 24) n signed
    let r ← strictly (fun x y => product x y)
      { ← expr read a with x := low (← expr read a) } { ← expr read b with x := low (← expr read b) }
    return if high then ⟨r.ok, resize (drop r.x 32) w⟩ else r
  | w, .maskedField _ signed a o n => do
    let a ← expr read a
    let o ← expr read o
    let n ← expr read n
    let start := resize (← modulo o.x w) (w.log2 + 2)
    let size := resize (← modulo n.x w) (w.log2 + 2)
    let room ← sub (bits (w.log2 + 2) w) start
    let size ← select (← less size room) size room
    return ⟨← allB #[a.ok, o.ok, n.ok], ← fieldOf signed a.x start size⟩
  | _, .classMask _ a mask => do
    let a ← expr read a
    let m ← expr read mask
    let hit ← anyB (← zipM Bit.and (← classes (← ieeeFormat a.x.size) a.x) m.x)
    return ⟨← Bit.and a.ok m.ok, #[hit]⟩
  | w, .fraction _ a => do (← expr read a).map fun x => return (← splitNumber x w).1
  | w, .exponent _ a => do (← expr read a).map fun x => return (← splitNumber x w).2
  | _, .scaledNibble _ a => do
    (← expr read a).map fun x => do
      scaleBy (← fromInteger .single (take x 4) true) (bitsInt 32 (-4))
  | w, .frexpMant _ a => do (← expr read a).map fun x => return (← splitNumber x w).1
  | w, .frexpExp a => do (← expr read a).map fun x => return (← splitNumber x w).2
  | _, .ldexp a b => do strictly scaleBy (← expr read a) (← expr read b)
  | w, .orc a => do
    (← expr read a).map fun x => (Array.range w).mapM fun i => anyB (x.extract (i/8*8) (i/8*8+8))
  | _, .division signed _ rem a b => do
    strictly (fun x y => return (if rem then Prod.snd else Prod.fst) (← divide x y signed))
      (← expr read a) (← expr read b)
  | w, .rotateBy left a b => do
    strictly (fun x n => do
      let n ← modulo n w
      let y ← shiftBy (x ++ x) n !left
      return if left then drop y w else take y w) (← expr read a) (← expr read b)
  | w, .shlSat s a b => do
    let a ← expr read a
    let b ← expr read b
    shifted a b fun x => do clamp (← shiftBy (resize x (2*w+1) s) b.x) w s
  | w, .cmp3 s a b => do
    strictly (fun x y => do
      let lt ← if s then slt x y else less x y
      select (← equal x y) (bits w 0) (← select lt (bitsInt w (-1)) (bits w 1)))
      (← expr read a) (← expr read b)
  | _, .shl a b => do
    let b ← expr read b
    shifted (← expr read a) b fun x => shiftBy x b.x
  | _, .lshr a b => do
    let b ← expr read b
    shifted (← expr read a) b fun x => shiftBy x b.x true
  | _, .ashr a b => do
    let b ← expr read b
    shifted (← expr read a) b fun x => shiftBy x b.x true true
  | _, .fpSign neg a => do
    (← expr read a).map fun x => signOnly x fun b => return if neg then b.not else ff
  | _, .copySign a b => do
    strictly (fun x y => signOnly x fun _ => return msb y) (← expr read a) (← expr read b)
  | _, .fpClass mask a => do
    (← expr read a).map fun x => do
      return #[← anyB (← zipM Bit.and (← classes (← ieeeFormat x.size) x) (bits 10 mask))]
  | _, .fcmp p a b => do
    strictly (fun x y => do
      return #[← anyB (← zipM Bit.and (← ordering (← ieeeFormat x.size) x y) (bits 4 p))])
      (← expr read a) (← expr read b)
  | w, .fpResize a => do
    (← expr read a).map fun x => do convertFormat (← ieeeFormat x.size) (← ieeeFormat w) x
  | w, .fromFPSat s a => do
    (← expr read a).map fun x => return (← toInteger (← ieeeFormat x.size) x w s true).1
  | w, .fromFP s a => do
    let a ← expr read a
    let (r, bad) ← toInteger (← ieeeFormat a.x.size) a.x w s false
    return ⟨← Bit.and a.ok bad.not, r⟩
  | w, .toFP s a => do (← expr read a).map fun x => do fromInteger (← ieeeFormat w) x s
  | w, .sextInReg k a => do
    (← expr read a).map fun x => return if k == 0 then bits w 0 else resize (resize x k) w true
  | w, .resize s a => do (← expr read a).map fun x => return resize x w (s && x.size != 0)
  | _, .truth a => do (← expr read a).map fun x => return resize x 1
  | _, .cmp p a b => do
    strictly (fun x y => return #[← predicate p x y]) (← expr read a) (← expr read b)
  | _, .abs a => do (← expr read a).map fun x => do select (msb x) (← negate x) x
  | _, .select c a b => do
    let c ← expr read c
    (← Val.mux c.x[0]! (← expr read a) (← expr read b)).when c.ok
  | w, .truncSat op a => do
    (← expr read a).map fun x => match op with
      | .signed => clamp x w true
      | .signedToUnsigned => clamp x w false
      | .unsigned => clamp (x.push ff) w false
  | w, .extract i a => do (← expr read a).map fun x => return resize (drop x i) w
  | w, .insert i a b => do
    strictly (fun x y => return (Array.range w).map fun j =>
      if i ≤ j ∧ j < i + y.size then y[j-i]! else x[j]!) (← expr read a) (← expr read b)
  | _, .bfx signed a i k => do
    (← expr read a).map fun x => return constantField signed x i.toNat k.toNat
  | w, .field signed _ a o k => do
    let a ← expr read a
    let o ← expr read o
    let k ← expr read k
    return ⟨← allB #[a.ok, ← fieldRuns w o k], ← fieldOf signed a.x o.x k.x⟩
  | _, .fix op scale edge _ a b up => do
    fixValue op scale edge (← expr read a) (← expr read b) (← expr read up)
  | _, .fixRuns op scale edge a b up => do
    fixRuns op scale edge (← expr read a) (← expr read b) (← expr read up)
  | w, .merge xs => do (← pieces read xs).map fun x => return resize x w
  | w, .part a i => do (← expr read a).map fun x => return resize (drop x (i*w)) w
  | w, .count op a => do countBits op (← expr read a) w
  | _, .reverse bytes a => do (← expr read a).map fun x => return swapped bytes x
  | w, .funnelShift left a b c => do
    let a ← expr read a
    let b ← expr read b
    let c ← expr read c
    let y ← shiftBy (b.x ++ a.x) (← modulo c.x w) !left
    return ⟨← allB #[a.ok, b.ok, c.ok], if left then drop y w else take y w⟩
  | _, .carryLow op a b c => return (← carry read op a b c).1
  | _, .carryOut op a b c => return (← carry read op a b c).2
  | _, .wrapped op a b => do
    strictly (fun x y => return (← overflowing op x y).1) (← expr read a) (← expr read b)
  | _, .overflow op a b => do
    strictly (fun x y => return #[(← overflowing op x y).2]) (← expr read a) (← expr read b)

partial def carry (read : Reader) (op : Carry) {w : Nat} (a b : Expr w) (c : Expr 1) : M (Val × Val) := do
  let a ← expr read a
  let b ← expr read b
  let c ← expr read c
  let ok ← allB #[a.ok, b.ok, c.ok]
  let (low, out) ← carrying op a.x b.x c.x[0]!
  return (⟨ok, low⟩, ⟨ok, #[out]⟩)

partial def pieces (read : Reader) : {v : Nat} → Pieces v → M Val
  | _, .last a => expr read a
  | _, .more a rest => do strictly (fun x y => return x ++ y) (← expr read a) (← pieces read rest)

/-- `GMIR.fieldRuns`. -/
partial def fieldRuns (w : Nat) (o k : Val) : M Bit := do
  let n := max (max o.x.size k.x.size) (w.log2 + 1) + 2
  let stop ← add (resize o.x n) (resize k.x n)
  allB #[o.ok, k.ok, ← anyB k.x, ← below stop (w+1)]
end

/-- `Expr.traps`. -/
def traps (read : Reader) : {w : Nat} → Expr w → M Bit
  | w, .division signed _ _ a b => do
    let b ← expr read b
    let zero := (← anyB b.x).not
    let mut bad ← Bit.or b.ok.not zero
    if signed then
      let a ← expr read a
      let lowest ← equal a.x (bits w (2 ^ (w-1)))
      bad ← Bit.or bad (← Bit.and (← allB b.x) (← Bit.or a.ok.not lowest))
    return bad
  | _, .fix op scale edge ub a b up => do
    if !(op.div || ub) then return ff
    let r ← fixRuns op scale edge (← expr read a) (← expr read b) (← expr read up)
    return (← Bit.and r.ok r.x[0]!).not
  | w, .field _ ub _ o k => do
    if ub then return (← fieldRuns w (← expr read o) (← expr read k)).not else return ff
  | _, .requireBit _ a => traps read a
  | _, _ => return ff

/-! ## Guards -/

def factHolds (x : Word) : ValueFact w → M Bit
  | .signBits n => equal (constantField true x 0 (w + 1 - n)) x
  | .nonzero => anyB x
  | .signBit negative => return if negative then msb x else (msb x).not
  | .fpClasses mask => do anyB (← zipM Bit.and (← classes (← ieeeFormat w) x) (bits 10 mask))
  | .range signed lo hi => do
    let lt := if signed then slt else less
    Bit.and (← lt x (bits w lo.toNat)).not (← lt (bits w hi.toNat) x).not
  | .intervals pairs => do
    anyB (← pairs.toArray.mapM fun (lo, hi) => do
      let above := (← less x (bits w lo.toNat)).not
      let under ← less x (bits w hi.toNat)
      if lo.ult hi then Bit.and above under else Bit.or above under)
  | .powerOfTwo => do
    Bit.and (← anyB x) (← anyB (← zipM Bit.and x (← plus x (-1)))).not
  | .aligned mask => return (← anyB (← zipM Bit.and x (bits w mask.toNat))).not

/-- `GMIR.top` and `GMIR.bottom` for a constant count. -/
def highOnes (x : Word) (n : Nat) : M Bit := do
  if n > x.size then return ff
  allB (drop x (x.size - n))
def lowOnes (x : Word) (n : Nat) : M Bit := do
  if n > x.size then return ff
  allB (take x n)
/-- The same for the number in a register, or for `w` minus that number. -/
def manyOnes (ones : Word → Nat → M Bit) (x count : Word) (rest := false) : M Bit := do
  let w := x.size
  let mut out := if rest then tt else ff
  for i in [0:w+1] do
    out ← Bit.mux (← isValue count i) (← ones x (match rest with | true => w - i | false => i)) out
  return out

def polar (ones : Bool) (x : Word) : Word := if ones then x else x.map Bit.not

/-- The bits below `n` for `n < 32`. -/
def lowBits (n : Word) : M Word :=
  (Array.range 32).mapM fun i => return (← below n (i+1)).not

/-- `Guard.holds`, if the facts give each bit of the inputs. -/
def guardHolds (value : Reader) (word : Nat → Nat → M Word) : Guard → M Bit
  | .always => return tt
  | .conj l r => do Bit.and (← guardHolds value word l) (← guardHolds value word r)
  | .fact w i f => do
    let v ← value w i
    Bit.or v.ok.not (← factHolds v.x f)
  | .defined w i => return (← value w i).ok
  | .both w => do Bit.and (← value w 0).ok (← value w 1).ok
  | .divFits s w k i j => do
    let x ← value w i
    let y ← value w j
    let a := resize x.x k
    let b := resize y.x k
    let same (x a : Word) : M Bit := do equal (resize x (max w k) s) (resize a (max w k) s)
    let mut ok ← allB #[x.ok, y.ok, ← anyB y.x, ← anyB b, ← same x.x a, ← same y.x b]
    if s then
      for (x, y) in [(x.x, y.x), (a, b)] do
        ok ← Bit.and ok (← Bit.and (← isValue x (2 ^ (x.size-1))) (← allB y)).not
    return ok
  | .knownBits w i z o => do
    let x ← word w i
    allB <| (Array.range w).map fun j =>
      if z.getLsbD j then (if o.getLsbD j then ff else x[j]!.not) else if o.getLsbD j then x[j]! else tt
  | .required w i mask => do
    let x ← word w i
    allB ((Array.range w).map fun j => if mask.getLsbD j then x[j]!.not else tt)
  | .zero w i => return (← anyB (← word w i)).not
  | .ones w i => do allB (← word w i)
  | .cover w i j => do allB (← zipM Bit.or (← word w i) (← word w j))
  | .masks w i j o => do
    let y ← word w j
    allB (← zipM (fun a b => Bit.or a.not (cond o b b.not)) (← word w i) y)
  | .ult w i j => do less (← word w i) (← word w j)
  | .bound w v j lt => do
    let x := resize (← word w 0) (max w v)
    let y := resize (← word v j) (max w v)
    if lt then less x y else return (← less y x).not
  | .high w k i o => do highOnes (polar o (← word w i)) (w - k)
  | .trailing w i v j o => do manyOnes lowOnes (polar o (← word w i)) (← word v j)
  | .trailComplement w i j => do manyOnes lowOnes (polar false (← word w i)) (← word w j) true
  | .boundedOnes w v => do if 2 ^ v ≤ w then allB (← word v 1) else return ff
  | .lowBits w k o => do lowOnes (polar o (← word w o.toNat)) k
  | .shiftAtLeast w k => return (← below (← word w 1) k).not
  | .active w v i => do manyOnes highOnes (polar false (← word w i)) (← word v 1) true
  | .signZero w => return (msb (← word w 0)).not
  | .leadingZeros w v => do manyOnes highOnes (polar false (← word w 0)) (← word v 1)
  | .ashrMask w v => do
    let m ← word w 2
    let n ← word v 1
    Bit.and (← manyOnes highOnes (polar false m) n) (← manyOnes lowOnes m n true)
  | .shlMask w => do manyOnes lowOnes (← word w 1) (← word w 2) true
  | .doubleShift w => do
    let x ← word w 1
    let n ← word w 2
    Bit.and (← manyOnes lowOnes n x) (← manyOnes lowOnes (polar false x) n true)
  | .absRange w => do
    let x ← word w 0
    let y ← word w 1
    Bit.and (← manyOnes highOnes (polar false y) x) (← less y x).not
  | .low w small => do equal (← word w 1) (resize (Array.replicate small tt) w)
  | .subset w => do
    let x ← word w 0
    let y ← word w 1
    let z ← word w 2
    Bit.and (← allB (← zipM (fun a c => Bit.or a c.not) x z))
      (← allB (← zipM (fun b c => Bit.or b.not c) y z))
  | .fits s => do
    let x ← word 32 0
    let n ← plus x 0
    let limit ← if s then select (msb x) (← negate n) n else pure x
    anyB (← (Array.range 34).mapM fun k => do
      let small ← below limit (2 ^ k + 1)
      Bit.and small (← anyB (take x (k - 24))).not)
  | .integral => do
    let v ← value 32 0
    let mag ← unpack .single v.x
    let below1 := msb mag.e
    let shift ← plus mag.e (1 - (mag.m.size : Int))
    let lost ← anyB (← zipM Bit.and (resize mag.m 32)
      (← lowBits (← negate shift)))
    let whole ← allB #[below1.not, (← allB (field .single v.x)).not, (← Bit.and (msb shift) lost).not]
    anyB #[v.ok.not, (← anyB v.x).not, whole]

end GMIR.Separate
