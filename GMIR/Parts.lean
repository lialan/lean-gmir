import GMIR.Bounds

namespace GMIR
open Expr

/-- A low-result replacement leaves every other observed part intact. -/
def replaceLow (w k : Nat) (ws : List Nat) (guard : Guard) (src : Expr w) (dst : Expr k)
    (name : String)
    (h : ∀ e : Env, e.Sound → guard.holds e → Refines ((part src 0 : Expr k).eval e) (dst.eval e)) :
    Checked :=
  let keep := (List.range (w / k - 1)).map fun i =>
    Output.mk k (part src (i+1)) (part src (i+1))
  ⟨⟨ws,guard,⟨k,part src 0,dst⟩ :: keep⟩,name,by
    intro e he hg o ho
    rcases List.mem_cons.mp ho with rfl | hm
    · exact h e he hg
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
      exact selfRefines _⟩

def partExtend (w m k : Nat) (h : k ≤ m) (hw : k ≤ w) : Checked :=
  let a : Expr w := input 0
  replaceLow w k [w] .always (resize false (resize false a : Expr m)) (resize false a)
    "partExtend" (by
      intro e _ _
      simp only [a,Expr.eval]
      cases e.read w 0 <;> simp [Refines,extractBits,resizeVal,BitVec.setWidth_setWidth_of_le _ hw,
        BitVec.setWidth_setWidth_of_le _ h])

def partAnd (w k : Nat) : Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  replaceLow w k [w,w] (.lowBits w k true) (bin .and a b) (resize false a)
    "partAnd" (by
      intro e he hg
      simp only [a,b,Expr.eval]
      cases e.read w 0 <;> cases hb : e.read w 1 <;>
        simp [Refines,extractBits,resizeVal,Op.eval,band,strict]
      have h := he w 1
      rw [hb] at h
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi,bitOne h (lowBit hg hi)])

def parts : List Checked :=
  [partAnd 64 32, partAnd 16 8, partAnd 32 8, partAnd 64 8, partAnd 32 16, partAnd 64 16,
   partExtend 64 63 32 (by decide) (by decide), partExtend 32 16 8 (by decide) (by decide),
   partExtend 64 16 8 (by decide) (by decide), partExtend 64 32 8 (by decide) (by decide),
   partExtend 64 63 8 (by decide) (by decide), partExtend 64 32 16 (by decide) (by decide),
   partExtend 64 63 16 (by decide) (by decide)]

end GMIR
