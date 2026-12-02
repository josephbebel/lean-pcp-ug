import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Additive neighborhoods and `cthickening`

The inclusion `closedBall 0 r + K ⊆ cthickening r K`, used to control supports of convolutions,
which are contained in Minkowski sums of supports.
-/

namespace ForMathlib

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E]

/-- `closedBall 0 r + K ⊆ cthickening r K` in a normed group. -/
theorem closedBall_add_subset_cthickening (r : ℝ) (K : Set E) :
    _root_.Metric.closedBall (0 : E) r + K ⊆ _root_.Metric.cthickening r K := by
  intro x hx
  rcases hx with ⟨y, hy, z, hz, rfl⟩
  refine _root_.Metric.mem_cthickening_of_dist_le (x := y + z) (y := z) (δ := r) (E := K) hz ?_
  -- `dist (y+z) z = dist y 0` and `hy : dist y 0 ≤ r`.
  have hy' : dist y (0 : E) ≤ r := by
    simpa [_root_.Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg, add_comm, add_left_comm,
      add_assoc] using hy
  simpa [dist_eq_norm, add_sub_cancel_right] using hy'

end ForMathlib
