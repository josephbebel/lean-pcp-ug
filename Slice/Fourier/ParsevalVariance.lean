import Slice.Basic
import Probability.Average.Basic
import Slice.Fourier
import Slice.Fourier.Parseval
import Slice.Harmonic.DegreeProjectionEigenspace

namespace Slice
open Slice.Fourier

/-!
# Variance form of Parseval

The Parseval identity on the slice with the mean split off:
`avg(f²) = (avg f)² + ∑_{d≥1} avg((degreeProj d f)²)` (`slice_parseval`).
-/

/-- Parseval on the slice with the mean split off: for `0 < r < n`,
`avg(f²) = (avg f)² + ∑_{d=1}^{min r (n-r)} avg((degreeProj d f)²)`.

The degree-0 projection of `f` is the constant `avg f` (`proj_onto_constant`). -/
lemma slice_parseval {n r : ℕ} (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ) :
    Probability.avg (fun S => f S ^ 2) = (Probability.avg f)^2 + ∑ d ∈ Finset.Icc 1 (min r (n - r)),
      Probability.avg (fun S => (degreeProj d f S)^2) := by
  have h_parseval := parseval_slice hr hrn f
  have h_l2_eq : l2NormSq f = Probability.avg (fun S => f S ^ 2) := by
    simp only [l2NormSq, l2Inner, sq]
  have h_l2_proj : ∀ d, l2NormSq (degreeProj d f) = Probability.avg (fun S => (degreeProj d f S)^2) := by
    intro d; simp only [l2NormSq, l2Inner, sq]
  rw [h_l2_eq] at h_parseval
  simp only [h_l2_proj, maxDeg] at h_parseval
  -- Split off the `d = 0` term, which is `(avg f)²`.
  have h_mem0 : 0 ∈ Finset.range (min r (n - r) + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_sum_sdiff_singleton_add h_mem0] at h_parseval
  have h_proj0 := proj_onto_constant hr hrn f
  have h_d0_term : Probability.avg (fun S => (degreeProj 0 f S)^2) = (Probability.avg f)^2 := by
    simp only [h_proj0]
    simp only [Probability.avg]
    rw [Finset.sum_const, Finset.card_univ]
    have h_card_pos : 0 < Fintype.card (Slice n r) := by
      rw [Slice.card]
      exact Nat.choose_pos (le_of_lt hrn)
    have h_card_ne : (Fintype.card (Slice n r) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp h_card_pos)
    simp only [nsmul_eq_mul, sq]
    field_simp
  have h_range_sdiff : Finset.range (min r (n - r) + 1) \ {0} = Finset.Icc 1 (min r (n - r)) := by
    ext d
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton, Finset.mem_Icc]
    omega
  rw [h_range_sdiff, h_d0_term, add_comm] at h_parseval
  exact h_parseval
end Slice
