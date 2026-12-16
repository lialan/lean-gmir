import GMIR.Region

namespace GMIR.X86

inductive SIMD where
  | sse2 | ssse3 | avx | avx2 | avx512f | avx512vl | avx512bw
  deriving DecidableEq

inductive Operation where
  | abs | smulh | umulh

def Operation.lane (op : Operation) (x y : Value w) : Value w :=
  match op with
  | .abs => absVal x
  | .smulh => Op.smulh.eval x y
  | .umulh => Op.umulh.eval x y

/-- Named profiles include the lower SIMD levels. BW alone does not imply VL. -/
def legal (cpu : SIMD) (op : Operation) (w n : Nat) : Bool :=
  let avx2 := cpu != .sse2 && cpu != .ssse3 && cpu != .avx
  let avx512 := avx2 && cpu != .avx2
  match op with
  | .abs =>
    if w == 64 then
      avx512 && (n == 8 || (cpu == .avx512vl && (n == 2 || n == 4)))
    else
      [8, 16, 32].contains w &&
        ((w * n == 128 && cpu != .sse2) || (w * n == 256 && avx2) ||
         (w * n == 512 && (if w == 32 then avx512 else cpu == .avx512bw)))
  | .smulh | .umulh =>
    w == 16 && (n == 8 || (n == 16 && avx2) || (n == 32 && cpu == .avx512bw))

/-- Directly legal shapes take precedence over clamping. A scalar fallback
    or a qword shape without the required VL feature has no vector plan. -/
def plan (cpu : SIMD) (op : Operation) (w n : Nat) : Option Nat := do
  if legal cpu op w n then return n
  let sizes := [512 / w, 256 / w, 128 / w]
  let largest ← sizes.find? (legal cpu op w)
  let size := min largest (max n (128 / w))
  guard (legal cpu op w size)
  return size

/-- A partial last chunk may use arbitrary padding in both operands. -/
def chunk (n size block : Nat) (x pad : Nat → Value w) (lane : Nat) : Value w :=
  let i := size * block + lane
  if i < n then x i else pad i

theorem vector (cpu : SIMD) (op : Operation) (w n size : Nat)
    (ok : plan cpu op w n = some size) (pos : 0 < size) :
    plan cpu op w n = some size ∧
    ∀ (x y px py : Nat → Value w) (i : Fin n),
      i.val % size < size ∧
      op.lane (chunk n size (i.val / size) x px (i.val % size))
              (chunk n size (i.val / size) y py (i.val % size)) =
        op.lane (x i.val) (y i.val) := by
  refine ⟨ok, ?_⟩
  intro x y px py i
  exact ⟨Nat.mod_lt _ pos, by simp [chunk, Nat.div_add_mod, i.isLt]⟩

theorem featureBounds :
    legal .avx512f .abs 64 2 = false ∧ legal .avx512vl .abs 64 2 = true ∧
    legal .avx512f .umulh 16 32 = false ∧ legal .avx512bw .smulh 16 32 = true ∧
    legal .sse2 .abs 8 16 = false ∧ legal .ssse3 .abs 8 16 = true := by decide

end GMIR.X86
