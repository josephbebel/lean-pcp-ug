import Slice.Fourier.EdegDimension
import Slice.Johnson.SpectralUtils

/-!
# Johnson energy above a spectral cutoff

Functions supported in degrees at or above a cutoff satisfy the Poincaré
inequality with the eigenvalue of that cutoff. The same bound applies
when the cutoff exceeds the largest degree, since then the function is zero.
-/

namespace Slice

open scoped BigOperators
open Fourier SpectralUtils

variable {n r : ℕ}

/-- Pairing with a projection isolates the same degree in the other function. -/
theorem l2Inner_degreeProj_right (hr : 0 < r) (hrn : r < n) (s : ℕ)
    (hs : s ≤ maxDeg n r) (f g : Slice n r → ℝ) :
    l2Inner f (degreeProj s g) = l2Inner (degreeProj s f) (degreeProj s g) := by
  calc
    _ = l2Inner (fun S => ∑ j ∈ Finset.range (maxDeg n r + 1), degreeProj j f S)
        (degreeProj s g) := congrArg (fun h => l2Inner h (degreeProj s g))
          (degreeProj_complete hr hrn f)
    _ = _ := by
      rw [l2Inner_sum_left, Finset.sum_eq_single s]
      · intro j hj hne
        exact l2Inner_degreeProj_orthog hr hrn j s hne (Nat.lt_succ_iff.mp
          (Finset.mem_range.mp hj)) hs f g
      · exact fun h => (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))).elim

/-- If every layer below `d` vanishes, its eigenvalue gives a lower bound on energy. -/
theorem layerGap_mul_l2NormSq_le_energy (hr : 0 < r) (hrn : r < n) (d : ℕ)
    (f : Slice n r → ℝ) (hbelow : ∀ s < d, degreeProj s f = 0) :
    (1 - lambdaDeg n r d) * l2NormSq f ≤ energy f := by
  rw [parseval_slice hr hrn, energy_decomposition hr hrn, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s hs
  by_cases hd : s < d
  · rw [hbelow s hd, show l2NormSq (0 : Slice n r → ℝ) = 0 from l2NormSq_zero,
      mul_zero, mul_zero]
  · have hEigen : lambdaDeg n r s ≤ lambdaDeg n r d := by
      rcases (le_of_not_gt hd).eq_or_lt with h | h
      · rw [h]
      · exact (lambdaDeg_lt_of_lt hr hrn d s h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))).le
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left hEigen 1) (l2NormSq_nonneg _)

/-- Each existing degree has a nonzero function attaining the cutoff bound. -/
theorem exists_energy_eq_layerGap_mul_l2NormSq (hr : 0 < r) (hrn : r < n)
    (d : ℕ) (hd : d ≤ maxDeg n r) :
    ∃ f : Slice n r → ℝ, f ≠ 0 ∧ (∀ s < d, degreeProj s f = 0) ∧
      energy f = (1 - lambdaDeg n r d) * l2NormSq f := by
  have hex := Edeg_nontrivial_spectral n r d hr hrn hd
  rw [Submodule.ne_bot_iff] at hex
  obtain ⟨f, hmem, hne⟩ := hex
  have hproj : degreeProj d f = f := (degreeProj_as_projection hr hrn hd f).2 f hmem
  refine ⟨f, hne, fun s hs => ?_, ?_⟩
  · have h := degreeProj_orthog hr hrn s d hs.ne (hs.le.trans hd) hd f
    rwa [hproj] at h
  · have h := energy_degreeProj hr hrn d hd f
    rwa [hproj] at h

end Slice
