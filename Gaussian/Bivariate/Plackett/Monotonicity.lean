import Gaussian.Bivariate.Density.Differentiability
import Gaussian.Bivariate.Density.PartialDerivatives
import Gaussian.Bivariate.Plackett.PDE
import Gaussian.Bivariate.Density.QuadraticForm
import Gaussian.Bivariate.Density.AsymptoticDecay
import Gaussian.Bivariate.Density.PolynomialBounds
import Gaussian.Bivariate.Density.DerivativeBounds
import Gaussian.Bivariate.Plackett.Coupling
import Gaussian.Bivariate.Density.HasPDF
import Gaussian.Bivariate.Plackett.CDFIntegral
import Gaussian.Bivariate.Density.DerivativeIntegrand
import Gaussian.Bivariate.Density.IntegrabilityOnIic
import Gaussian.Bivariate.Plackett.FTC
import Gaussian.Bivariate.Density.DifferentiabilityRho
import Gaussian.Bivariate.Density.Schwarz
import Gaussian.Bivariate.Plackett.CornerValue
import Gaussian.Bivariate.Plackett.MixedPartialHelpers
import Gaussian.Bivariate.Plackett.XDerivIntegral
import Gaussian.Bivariate.Plackett.MixedPartialBound
import Gaussian.Bivariate.Plackett.InnerIntegralDeriv
import Gaussian.Bivariate.Density.XDerivativeBounds
import Gaussian.Bivariate.Plackett.OuterIntegralHelpers
import Gaussian.Bivariate.Plackett.OuterIntegralDeriv
import Gaussian.Bivariate.Plackett.Formula
import Gaussian.Bivariate.GCI.PlackettGap
import Gaussian.Bivariate.GCI.Continuous

/-!
# Monotonicity of the bivariate Gaussian CDF in the correlation

The rectangle gap `gciGap ρ a b = P[X ≤ a, Y ≤ b] - Φ(a) Φ(b)` is nonnegative for
`0 ≤ ρ < 1`, hence `Φ(a) Φ(b) ≤ P[X ≤ a, Y ≤ b]` (`gaussian_fkg_rectangle`). The proof
integrates Plackett's formula `∂G/∂ρ = f_ρ(a, b) > 0` from the independent case `ρ = 0`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

set_option maxHeartbeats 1900000

/-- For `0 ≤ ρ < 1`, the rectangle gap `gciGap ρ a b = P[X ≤ a, Y ≤ b] - Φ(a) Φ(b)` of the
bivariate Gaussian with correlation `ρ` is nonnegative.

By Plackett's formula (`gciGap_deriv`), `∂/∂ρ gciGap ρ a b = f_ρ(a, b)`, the bivariate density at
the corner, for `0 < ρ < 1`. The density is positive, so the gap is monotone on `[0, 1)`
(it is continuous at `0` by `gciGap_continuousAt_zero`), and it vanishes at `ρ = 0`
(`gciGap_at_zero`). The argument does not use the Gaussian correlation inequality. -/


lemma gciGap_nonneg_of_rho_nonneg (ρ a b : ℝ) (hρ_nonneg : 0 ≤ ρ) (hρ_lt_one : ρ < 1) :
    0 ≤ gciGap ρ a b := by

  -- The gap is monotone on [0, 1)
  have h_mono : MonotoneOn (fun ρ => gciGap ρ a b) (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · -- Continuity on [0, 1)
      intro t ht
      by_cases ht_zero : t = 0
      · -- At t = 0, by `gciGap_continuousAt_zero`
        subst ht_zero
        exact (gciGap_continuousAt_zero a b).continuousWithinAt
      · -- For t > 0, from differentiability
        have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht_zero)
        have ht_lt : t < 1 := ht.2
        exact (gciGap_differentiableAt t a b ht_pos ht_lt).continuousAt.continuousWithinAt
    · -- Differentiability on the interior (0, 1)
      intro ρ hρ
      rw [interior_Ico] at hρ
      exact (gciGap_differentiableAt ρ a b hρ.1 hρ.2).differentiableWithinAt
    · -- Its derivative is the density at (a, b), which is positive
      intro ρ hρ
      rw [interior_Ico] at hρ
      rw [gciGap_deriv ρ a b hρ.1 hρ.2]
      have hρ_abs : |ρ| < 1 := abs_lt.mpr ⟨by linarith [hρ.1], hρ.2⟩
      exact le_of_lt (bivariateGaussianPDF_pos ρ a b hρ_abs)

  -- Compare with the value 0 at ρ = 0
  have h0_mem : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_refl 0, one_pos⟩
  have hρ_mem : ρ ∈ Set.Ico 0 1 := ⟨hρ_nonneg, hρ_lt_one⟩
  have h_ge := h_mono h0_mem hρ_mem hρ_nonneg
  simp only [gciGap_at_zero] at h_ge
  exact h_ge

/-- **FKG inequality for the bivariate Gaussian, rectangle form.**

For the bivariate Gaussian with correlation `ρ ∈ (0, 1)`, the probability of the lower-left
quadrant `(-∞, a] × (-∞, b]` is at least the product of its marginals:
`Φ(a) · Φ(b) ≤ P[X ≤ a, Y ≤ b]`.

This is an inequality of the same kind as the Gaussian correlation inequality (GCI) of
Royen, which concerns symmetric convex sets. Lower-left quadrants are not symmetric, and this
case follows directly from Plackett's formula, via `gciGap_nonneg_of_rho_nonneg`.

**References** (on the GCI):
- Royen (2014): "A simple proof of the Gaussian correlation conjecture"
- Latała–Matlak (2017): a simplified exposition of Royen's proof
- Pitt: the case of symmetric convex sets in the plane -/
theorem gaussian_fkg_rectangle (ρ a b : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    stdNormalCDF a * stdNormalCDF b ≤
      (bivariateGaussian ρ).real (Set.Iic a ×ˢ Set.Iic b) := by
  rw [gci_iff_gciGap_nonneg]
  exact gciGap_nonneg_of_rho_nonneg ρ a b hρ.1.le hρ.2

end Gaussian
