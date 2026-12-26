import GMIR.VectorCast

/-! Endian-aware fixed-vector bitcasts. Register pieces are always combined
from least to most significant. Only the correspondence with logical vector
lanes changes. No byte or bit inside an individual lane is reversed. -/

namespace GMIR.Lanes

def inOrder (big : Bool) (xs : List α) : List α := if big then xs.reverse else xs

@[simp] theorem inOrder_length (big : Bool) (xs : List α) :
    (inOrder big xs).length = xs.length := by cases big <;> simp [inOrder]

@[simp] theorem inOrder_map (big : Bool) (xs : List α) (f : α → β) :
    (inOrder big xs).map f = inOrder big (xs.map f) := by cases big <;> simp [inOrder]

@[simp] theorem inOrder_twice (big : Bool) (xs : List α) :
    inOrder big (inOrder big xs) = xs := by cases big <;> simp [inOrder]

def laneSlot (big : Bool) (n i : Nat) := if big then n - 1 - i else i

theorem lane_inOrder (big : Bool) (xs : Lanes v) (k : Nat) (h : k < xs.length) :
    lane (inOrder big xs) k = xs.lane (laneSlot big xs.length k) := by
  cases big
  · rfl
  · have lt : xs.length - 1 - k < xs.length := by omega
    simp [lane, List.getD, inOrder, laneSlot, h, lt, List.getElem_reverse]

def regroupEndian (big : Bool) (w m : Nat) (xs : Lanes v) : Lanes w :=
  inOrder big (regroup w m (inOrder big xs))

/-- A result lane comes from the designated bit positions, including poison
from any contributing source lane. The two lane counts need not agree. -/
theorem regroupEndian_lane (big : Bool) (xs : Lanes v) (w m k : Nat)
    (pos : 0 < v) (total : m * w = xs.length * v) (hk : k < m) :
    lane (regroupEndian big w m xs) k = gather w fun i =>
      let j := laneSlot big m k * w + i
      valueBit (xs.lane (laneSlot big xs.length (j / v))) (j % v) := by
  have ht : laneSlot big m k < m := by unfold laneSlot; split <;> omega
  unfold regroupEndian
  rw [lane_inOrder _ _ _ (by simpa [regroup_length] using hk), regroup_length, regroup_lane _ _ _ _ ht]
  apply gather_congr
  intro i hi
  have bound : laneSlot big m k * w + i < xs.length * v := by
    rw [← total]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) (by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w ht)
  unfold bit
  rw [lane_inOrder _ _ _ ((Nat.div_lt_iff_lt_mul pos).mpr bound)]

theorem round_trip_endian (big : Bool) (xs : Lanes v) (c m : Nat) (pos : 0 < v)
    (total : xs.length = m * c) (defined : ∀ x ∈ xs, x ≠ .poison) :
    regroupEndian big v xs.length (regroupEndian big (c * v) m xs) = xs := by
  have h := round_trip (inOrder big xs) c m pos (by simpa using total)
    (by cases big <;> simpa [inOrder] using defined)
  simp only [inOrder_length] at h
  simp only [regroupEndian, inOrder_twice, h]

end GMIR.Lanes

namespace GMIR.Cast
open Lanes

def ordered (big : Bool) (c : Cast) : Cast := { c with src := inOrder big c.src }

/-- Run the usual split and merge tree in significance order. The importer
assigns the resulting registers to logical lanes in the inverse order. -/
theorem lower_sound_endian (big : Bool) (c : Cast) (b : Nat) (s : Regs)
    (formed : c.Formed) (fresh : ∀ r ∈ c.src, r < b) :
    let d := c.ordered big
    ∃ t, execInsts (d.lower b) s = some t ∧
      (inOrder big (d.results b)).map (t d.width) =
        regroupEndian big d.width (d.results b).length (c.src.map (s c.v)) ∧
      VectorOp.Same b (d.lower b).length s t := by
  let d := c.ordered big
  have hd : d.Formed := by simpa [d, ordered, Formed] using formed
  have hf : ∀ r ∈ d.src, r < b := by cases big <;> simpa [d, ordered, inOrder] using fresh
  obtain ⟨t, run, out, same⟩ := lower_sound d b s hd hf
  refine ⟨t, run, ?_, same⟩
  change (inOrder big (d.results b)).map (t d.width) = _
  rw [inOrder_map, out]
  simp only [d, ordered, inOrder_map, regroupEndian]

end GMIR.Cast
