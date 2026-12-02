import Slice.Colex.Basic
import Slice.Colex.ShiftOrder
import Slice.Fiber.EdgeSumIndicator

/-!
# Obstructions to colex minimization and closure

In the slice of two-element subsets of five coordinates, the four pairs
containing coordinate zero form a clique. The first four pairs in colex
order have fewer internal edges. The resulting ordered boundary counts
are 24 and 28, respectively.

On four coordinates a single shift can move a pair from above a target to
below it in colex order while reducing the weighted deficit. The family of
pairs through coordinate zero is left-compressed and fails colex closure.
-/

namespace Slice.Colex

open scoped BigOperators

def pairFive (i j : Fin 5) (h : i ≠ j) : Slice 5 2 :=
  ⟨{i, j}, by simp [h]⟩

/-- The four pairs containing coordinate zero. -/
def starFour : Finset (Slice 5 2) :=
  {pairFive 0 1 (by decide), pairFive 0 2 (by decide),
    pairFive 0 3 (by decide), pairFive 0 4 (by decide)}

theorem starFour_card : starFour.card = 4 := by decide

theorem colexSegment_five_two_four :
    colexSegment 5 2 4 = {pairFive 0 1 (by decide), pairFive 0 2 (by decide),
      pairFive 1 2 (by decide), pairFive 0 3 (by decide)} := by decide

theorem edgeSum_indicator_five_two_eq_cast (U : Finset (Slice 5 2)) :
    edgeSum (indicator U) =
      ((∑ F : Slice 5 1, 2 * fiberCount (by decide : 0 < 2) U F *
        (4 - fiberCount (by decide : 0 < 2) U F) : ℕ) : ℝ) := by
  rw [edgeSum_indicator_via_fibers (by decide : 0 < 2)]
  push_cast
  refine Finset.sum_congr rfl fun F _ => ?_
  have h := fiberCount_le (by decide : 0 < 2) U F
  rw [card_fiberChoices] at h
  norm_num at h ⊢
  rw [Nat.cast_sub h]
  norm_num

theorem edgeSum_starFour : edgeSum (indicator starFour) = 24 := by
  rw [edgeSum_indicator_five_two_eq_cast]
  have h : (∑ F : Slice 5 1, 2 * fiberCount (by decide : 0 < 2) starFour F *
    (4 - fiberCount (by decide : 0 < 2) starFour F) : ℕ) = 24 := by decide
  exact_mod_cast h

theorem edgeSum_colexSegment_five_two_four : edgeSum (indicator (colexSegment 5 2 4)) = 28 := by
  rw [edgeSum_indicator_five_two_eq_cast, colexSegment_five_two_four]
  let U : Finset (Slice 5 2) :=
    {pairFive 0 1 (by decide), pairFive 0 2 (by decide), pairFive 1 2 (by decide), pairFive 0 3 (by decide)}
  have h : (∑ F : Slice 5 1, 2 * fiberCount (by decide : 0 < 2) U F *
    (4 - fiberCount (by decide : 0 < 2) U F) : ℕ) = 28 := by decide
  exact_mod_cast h

/-- The four-element colex segment does not minimize the Johnson-walk edge
boundary among four-member families on the same slice. -/
theorem exists_smaller_boundary_than_colexSegment :
    ∃ U : Finset (Slice 5 2), U.card = 4 ∧
      edgeSum (indicator U) < edgeSum (indicator (colexSegment 5 2 4)) :=
  ⟨starFour, starFour_card, by rw [edgeSum_starFour, edgeSum_colexSegment_five_two_four]; norm_num⟩

theorem starFour_energy_lt_colexSegment :
    energy (indicator starFour) < energy (indicator (colexSegment 5 2 4)) := by
  have hdenom : (0 : ℝ) < 2 * (Fintype.card (Slice 5 2) : ℝ) * (2 * (5 - 2)) := by
    norm_num [Slice.card, Nat.choose]
  rw [energy_eq_of_denom_ne_zero _ hdenom.ne', energy_eq_of_denom_ne_zero _ hdenom.ne',
    edgeSum_starFour, edgeSum_colexSegment_five_two_four]
  exact div_lt_div_of_pos_right (by norm_num) hdenom

theorem starFour_conductance_lt_colexSegment :
    conductance (indicator starFour) < conductance (indicator (colexSegment 5 2 4)) := by
  have hk : (colexSegment 5 2 4).card = 4 := by
    rw [colexSegment_five_two_four]
    decide
  unfold conductance
  rw [mean_indicator, mean_indicator, starFour_card, hk]
  apply div_lt_div_of_pos_right starFour_energy_lt_colexSegment
  norm_num [Slice.card, Nat.choose]

/-- Two distinct coordinates viewed as a point of the slice on four coordinates. -/
def pairFour (i j : Fin 4) (h : i ≠ j) : Slice 4 2 :=
  ⟨{i, j}, by simp [h]⟩

/-- Shifting `{0, 3}` to `{0, 2}` reduces the weighted deficit to `{1, 2}`
despite crossing it in colex order. -/
theorem exists_shift_crosses_colex_of_deficit_drop :
    ∃ (S T : Slice 4 2) (i j : Fin 4) (hij : i < j),
      j ∈ S.val ∧ i ∉ S.val ∧
      colexLT T S ∧ colexLT (Slice.shift i j hij S) T ∧
      wTotalDeficit T S = 5 ∧ wTotalDeficit T (Slice.shift i j hij S) = 1 := by
  let S := pairFour 0 3 (by decide)
  let T := pairFour 1 2 (by decide)
  have hij : (2 : Fin 4) < 3 := by decide
  have hj : (3 : Fin 4) ∈ S.val := by decide
  have hi : (2 : Fin 4) ∉ S.val := by decide
  have hshift : Slice.shift 2 3 hij S = pairFour 0 2 (by decide) :=
    Subtype.ext ((Slice.shift_val_eq 2 3 hij S ⟨hj, hi⟩).trans (by decide))
  refine ⟨S, T, 2, 3, hij, hj, hi, ?_, ?_, ?_, ?_⟩
  · apply rank_lt_implies_colexLT
    decide
  · rw [hshift]
    apply rank_lt_implies_colexLT
    decide
  · decide
  · rw [hshift]
    decide

/-- A left-compressed family of pairs can omit a pair that precedes one
of its members in colex order. -/
theorem exists_leftCompressed_not_colex_closed :
    ∃ U : Finset (Slice 4 2), LeftCompressed U ∧
      ∃ S ∈ U, ∃ T ∉ U, colexLT T S ∧ ¬ ReachableByShifts S T := by
  let U := Finset.univ.filter (fun S : Slice 4 2 => 1 ≤ lowerCount S 0)
  have hU : LeftCompressed U := by
    apply (leftCompressed_iff_lowerCount_closed U).mpr
    intro S T hS h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (Finset.mem_filter.mp hS).2.trans (h 0)
  let S := pairFour 0 3 (by decide)
  let T := pairFour 1 2 (by decide)
  refine ⟨U, hU, S, by decide, T, by decide, ?_, ?_⟩
  · apply rank_lt_implies_colexLT
    decide
  · intro h
    have hzero := reachableByShifts_iff_lowerCount_le.mp h 0
    exact (by decide : ¬ lowerCount S 0 ≤ lowerCount T 0) hzero

end Slice.Colex
