import Gaussian.NoiseStability.BorellDefs
import Gaussian.Halfspace.CanonicalThreshold
import Gaussian.NoiseStability.Coupling

/-!
# Canonical halfspace thresholds for general linear forms (Gaussian)

For `L(x) = ∑ i, a i * x i` with `σ² = ∑ i, (a i)^2 > 0`, the Gaussian measure of
`{x | L(x) ≥ b}` is `1 - Φ(b/σ)`. This file defines the threshold `b = σ · Φ⁻¹(1 - m)` and proves
that the corresponding halfspace has Gaussian measure exactly `m` for every `m ∈ (0,1)`.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace GaussianHalfspace

/-- The linear form `x ↦ ∑ i, a i * x i`. -/
def linearForm (a : Fin n → ℝ) : Rn(n) → ℝ :=
  fun x => ∑ i : Fin n, a i * x i

/-- The variance scale `σ = sqrt(∑ i, (a i)^2)` for the linear form. -/
def sigma (a : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (a i) ^ 2)

lemma sigma_pos (a : Fin n → ℝ) (hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2) :
    0 < sigma (n := n) a := by
  simpa [sigma] using Real.sqrt_pos_of_pos hσ_pos

lemma sigma_ne_zero (a : Fin n → ℝ) (hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2) :
    sigma (n := n) a ≠ 0 :=
  ne_of_gt (sigma_pos (n := n) (a := a) hσ_pos)

/-- Gaussian measure of the halfspace `{x | ∑ i, a i * x i ≥ b}`. -/
lemma gaussianMeasure'_halfspace_linearForm
    (a : Fin n → ℝ) (b : ℝ) (hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2) :
    gaussianMeasure' n ({x : Rn(n) | linearForm (n := n) a x ≥ b}) =
      1 - stdNormalCDF (b / sigma (n := n) a) := by
  -- This is `Gaussian.gaussianMeasure_halfspace_linearForm`.
  simpa [gaussianMeasure', linearForm, sigma] using
    (gaussianMeasure_halfspace_linearForm n a b hσ_pos)

/--
The canonical threshold `σ · t_m` for the halfspace `{x | ∑ i, a i * x i ≥ b}`, where
`σ = sigma a` and `t_m = canonicalHalfspaceThreshold m`; for `m ∈ (0,1)` and `a ≠ 0` the
halfspace has Gaussian measure `m`.
-/
noncomputable def canonicalThreshold (a : Fin n → ℝ) (m : ℝ) : ℝ :=
  sigma (n := n) a * canonicalHalfspaceThreshold m

/-- For `∑ i, (a i)^2 > 0` and `m ∈ (0,1)`, the halfspace `{x | ∑ i, a i * x i ≥ σ · t_m}` with
the canonical threshold has Gaussian measure `m`. -/
lemma gaussianMeasure'_halfspace_linearForm_canonicalThreshold
    (a : Fin n → ℝ) (m : ℝ)
    (hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2)
    (hm0 : 0 < m) (hm1 : m < 1) :
    gaussianMeasure' n ({x : Rn(n) | linearForm (n := n) a x ≥ canonicalThreshold (n := n) a m}) =
      m := by
  have hσne : sigma (n := n) a ≠ 0 := sigma_ne_zero (n := n) (a := a) hσ_pos
  have hmeas :
      gaussianMeasure' n ({x : Rn(n) | linearForm (n := n) a x ≥ canonicalThreshold (n := n) a m}) =
        1 - stdNormalCDF ((canonicalThreshold (n := n) a m) / sigma (n := n) a) :=
    gaussianMeasure'_halfspace_linearForm (n := n) (a := a) (b := canonicalThreshold (n := n) a m) hσ_pos
  have hcancel :
      (canonicalThreshold (n := n) a m) / sigma (n := n) a = canonicalHalfspaceThreshold m := by
    simp [canonicalThreshold, hσne]
  rw [hmeas, hcancel]
  unfold canonicalHalfspaceThreshold
  simp [hm0, hm1]
  -- `stdNormalCDF (stdNormalQuantile (1 - m)) = 1 - m`.
  have h1m_pos : 0 < 1 - m := by linarith
  have h1m_lt1 : 1 - m < 1 := by linarith
  rw [stdNormalQuantile_spec (1 - m) h1m_pos h1m_lt1]
  ring

end GaussianHalfspace

end

end Gaussian
