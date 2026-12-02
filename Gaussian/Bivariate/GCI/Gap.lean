import Gaussian.Bivariate.Defs
import Gaussian.Bivariate.Symmetric
import Gaussian.Bivariate.ZeroRectangle
import Gaussian.CDF.Basic

/-!
# The rectangle gap of the bivariate Gaussian

`gciGap ρ a b = P[X ≤ a, Y ≤ b] - Φ(a) Φ(b)` under `bivariateGaussian ρ`. Its nonnegativity for
`ρ ≥ 0` is a correlation inequality for lower-left quadrants; the prefix `gci` refers to the
Gaussian correlation inequality (GCI) of Royen, the analogous statement for symmetric convex sets.
This file shows that the gap vanishes at `ρ = 0` and is symmetric in `a` and `b`.
-/

namespace Gaussian
/-- The rectangle gap `G(ρ, a, b) = P[X ≤ a, Y ≤ b] - Φ(a)·Φ(b)` for `(X, Y) ~ bivariateGaussian ρ`.
It is nonnegative for all `a, b` and `0 ≤ ρ < 1` (`gciGap_nonneg_of_rho_nonneg`). -/
noncomputable def gciGap (ρ a b : ℝ) : ℝ :=
  (bivariateGaussian ρ).real (Set.Iic a ×ˢ Set.Iic b) - stdNormalCDF a * stdNormalCDF b

/-- `gciGap 0 a b = 0`: at `ρ = 0` the coordinates are independent. -/
lemma gciGap_at_zero (a b : ℝ) : gciGap 0 a b = 0 := by
  unfold gciGap
  rw [bivariateGaussian_zero_rectangle]
  ring

/-- `Φ(a)Φ(b) ≤ P[X ≤ a, Y ≤ b]` if and only if `0 ≤ gciGap ρ a b`. -/
lemma gci_iff_gciGap_nonneg (ρ a b : ℝ) :
    stdNormalCDF a * stdNormalCDF b ≤ (bivariateGaussian ρ).real (Set.Iic a ×ˢ Set.Iic b) ↔
    0 ≤ gciGap ρ a b := by
  unfold gciGap
  constructor <;> intro h <;> linarith

/-- For `ρ² ≤ 1`, `gciGap ρ a b = gciGap ρ b a`, since `(X, Y)` and `(Y, X)` have the same law
(`bivariateGaussian_symmetric`). -/
lemma gciGap_symm (ρ a b : ℝ) (hρ : ρ^2 ≤ 1) : gciGap ρ a b = gciGap ρ b a := by
  unfold gciGap
  congr 1
  · exact bivariateGaussian_symmetric ρ hρ (Set.Iic a) (Set.Iic b)
      measurableSet_Iic measurableSet_Iic
  · ring
end Gaussian
