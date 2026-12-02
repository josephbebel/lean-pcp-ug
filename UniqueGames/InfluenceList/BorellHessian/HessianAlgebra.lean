import UniqueGames.InfluenceList.Replacement.Algebra

/-!
# Algebra for the rank-one Hessian inequality of Borell's function

The Hessian matrix inequality for Borell's function `J` follows from explicit second-derivative
formulas of the form `Jxx = -c λ`, `Jxy = c`, `Jyy = -c / λ` with `c ≥ 0` and `λ > 0`. This file
proves the real algebra: a quadratic form with these coefficients is nonpositive, because it
equals `-c (λ s² - 2 s t + t² / λ) = -(c / λ) (λ s - t)²`.
-/

namespace UniqueGames
section

/--
For `λ > 0`, `λ s² - 2 s t + t² / λ ≥ 0`, since `λ` times it is `(λ s - t)²`.
-/
theorem rankOneQuadratic_nonneg
    {lam s t : ℝ} (hlam : 0 < lam) :
    0 ≤ lam * s ^ (2 : ℕ) - 2 * s * t + t ^ (2 : ℕ) / lam := by
  let D : ℝ := lam * s ^ (2 : ℕ) - 2 * s * t + t ^ (2 : ℕ) / lam
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hmul :
      lam * D = (lam * s - t) ^ (2 : ℕ) := by
    dsimp [D]
    field_simp [hlam_ne]
    ring
  have hmul_nonneg : 0 ≤ lam * D := by
    rw [hmul]
    exact sq_nonneg _
  have hinv_nonneg : 0 ≤ lam⁻¹ := inv_nonneg.mpr (le_of_lt hlam)
  have hscaled : 0 ≤ lam⁻¹ * (lam * D) :=
    mul_nonneg hinv_nonneg hmul_nonneg
  have hcancel : lam⁻¹ * (lam * D) = D := by
    dsimp [D]
    field_simp [hlam_ne]
  simpa [D, hcancel] using hscaled

/--
For `c ≥ 0` and `λ > 0`, the quadratic form `-c λ s² + 2 c s t - (c / λ) t²` is nonpositive.
In the application to Borell's function, `c = ρ J_xy` and `λ` is the positive density ratio
appearing in the explicit second-derivative formulas.
-/
theorem negativeRankOneHessianQuadratic_nonpos
    {c lam s t : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam) :
    (-c * lam) * s ^ (2 : ℕ) + 2 * c * (s * t) +
      (-c / lam) * t ^ (2 : ℕ) ≤ 0 := by
  let D : ℝ := lam * s ^ (2 : ℕ) - 2 * s * t + t ^ (2 : ℕ) / lam
  have hD : 0 ≤ D := by
    simpa [D] using rankOneQuadratic_nonneg (lam := lam) (s := s) (t := t) hlam
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hident :
      (-c * lam) * s ^ (2 : ℕ) + 2 * c * (s * t) +
        (-c / lam) * t ^ (2 : ℕ) = -c * D := by
    dsimp [D]
    field_simp [hlam_ne]
    ring
  rw [hident]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hD

end
end UniqueGames
