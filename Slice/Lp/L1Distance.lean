import Slice.Basic
import Probability.Average.Basic

/-!
# L¹ distance on the slice

The L¹ distance `l1Distance f g`, the average of `|f - g|` over the slice `Slice n r`, and its
triangle inequality.
-/

namespace Slice


/--
L¹ distance between two functions on the slice.
Defined as the average of the absolute difference.
-/
noncomputable def l1Distance (f g : Slice n r → ℝ) : ℝ :=
  Probability.avg fun S => |f S - g S|

/-- The L¹ distance satisfies the triangle inequality. -/
lemma l1Distance_triangle {n r : ℕ} (f g h : Slice n r → ℝ) :
    l1Distance f h ≤ l1Distance f g + l1Distance g h := by
  unfold l1Distance Probability.avg
  calc (∑ S : Slice n r, |f S - h S|) / (Fintype.card (Slice n r) : ℝ)
      ≤ (∑ S : Slice n r, (|f S - g S| + |g S - h S|)) / (Fintype.card (Slice n r) : ℝ) := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply Finset.sum_le_sum
        intro S _
        calc |f S - h S|
            = |(f S - g S) + (g S - h S)| := by ring_nf
          _ ≤ |f S - g S| + |g S - h S| := abs_add_le _ _
    _ = (∑ S : Slice n r, |f S - g S| + ∑ S : Slice n r, |g S - h S|) / (Fintype.card (Slice n r) : ℝ) := by
        congr 1
        rw [Finset.sum_add_distrib]
    _ = (∑ S : Slice n r, |f S - g S|) / (Fintype.card (Slice n r) : ℝ) +
        (∑ S : Slice n r, |g S - h S|) / (Fintype.card (Slice n r) : ℝ) := by
        rw [add_div]
end Slice
