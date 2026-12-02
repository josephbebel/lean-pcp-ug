import Gaussian.Isoperimetry.Profile

/-!
# Midpoint value of the Gaussian isoperimetric profile
-/

namespace Gaussian

lemma gaussianIsoProfile_half_eq_inv_sqrt_two_pi :
    gaussianIsoProfile (1 / 2 : ℝ) = (Real.sqrt (2 * Real.pi))⁻¹ := by
  have h : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  rw [gaussianIsoProfile_of_mem_Ioo h, stdNormalQuantile_half]
  simp [stdNormalPDF]

lemma gaussianIsoProfile_half_sq_eq_inv_two_pi :
    gaussianIsoProfile (1 / 2 : ℝ) ^ 2 = (2 * Real.pi)⁻¹ := by
  rw [gaussianIsoProfile_half_eq_inv_sqrt_two_pi, inv_pow, Real.sq_sqrt (by positivity)]

end Gaussian
