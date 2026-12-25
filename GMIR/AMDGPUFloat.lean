import GMIR.FPWideRules

/-! One instruction reads one tuple of already chosen values. No temporary, extra choice
or change in the order of the operands. The mode and the exact instruction are indices
of the application checked during projection and replay. -/

namespace GMIR.AMDGPUFloat

inductive Selection where
  | med3 | clamp

def Selection.opcode : Selection → String
  | .med3 => "G_AMDGPU_FMED3" | .clamp => "G_AMDGPU_CLAMP"

def Selection.op (m : AMDGPUFPMode) : Selection → FPIntegral
  | .med3 => .med3 m | .clamp => .clamp m

def Selection.result (sel : Selection) (env : FPEnv) (i o : Flush) (f : FPFormat) (x y z : Nat) : Nat :=
  let a := i.input f x
  o.input f (match sel with
    | .med3 => FPIntegral.median .gfx1250 env.med3Number f a (i.input f y) (i.input f z)
    | .clamp => FPIntegral.saturate .gfx1250 f a)

def Application (opcode : String) (sel : Selection) (i o : Flush) (f : FPFormat) (d a b c : Nat) (inst : FPInst) : Prop :=
  opcode = sel.opcode ∧ inst = .wide (.integral i o (sel.op .gfx1250) f) d a b c ∧
  ∀ env, (inst.compile env).Writes f.width d (fun s _ =>
    siteValue₃ f.width (fun x y z _ => sel.result env i o f x y z) 0
      (s f.width a) (s f.width b) (s f.width c))

theorem checked (sel : Selection) (i o : Flush) (f : FPFormat) (d a b c : Nat) :
    Application sel.opcode sel i o f d a b c (.wide (.integral i o (sel.op .gfx1250) f) d a b c) := by
  refine ⟨rfl, rfl, ?_⟩
  intro env s n
  rw [wide_writes]
  unfold wideValue siteValue₃
  simp only [FPWide.format]
  cases sel <;> cases s f.width a <;> cases s f.width b <;> cases s f.width c <;> rfl

end GMIR.AMDGPUFloat
