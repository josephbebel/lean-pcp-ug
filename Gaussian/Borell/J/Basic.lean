import Gaussian.CDF.Quantile
import Gaussian.Bivariate.Defs

/-!
# Borell's `J` and `Γ` functions

The functions `J(x, y; ρ)` and `Γ_ρ(μ) = J(μ, μ; ρ)` of Borell's noise-stability inequality,
as in Section 1 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*.
-/

namespace Gaussian
/-- **Borell's `J` function**: the bivariate Gaussian CDF at quantile points.

Following Mossel–Neeman, *Robust optimality of Gaussian noise stability*, Section 1,
  `J(x, y; ρ) = Pr[X ≤ Φ⁻¹(x), Y ≤ Φ⁻¹(y)]`
for `x, y ∈ (0, 1)`, where `(X, Y)` are `ρ`-correlated standard Gaussians (`E[XY] = ρ`).

Outside `(0, 1)²` the value is the limit of this formula, as if `Φ⁻¹(0) = -∞` and
`Φ⁻¹(1) = +∞`:
- `J(x, y; ρ) = 0` if `x ≤ 0` or `y ≤ 0`;
- `J(x, y; ρ) = 1` if `x, y ≥ 1`;
- `J(x, y; ρ) = y` if `x ≥ 1` and `0 < y < 1`, and `J(x, y; ρ) = x` if `y ≥ 1` and `0 < x < 1`
  (the marginal CDFs).

It is symmetric in `x, y` for `ρ² ≤ 1` (`borellJ_symmetric`). For `0 < ρ < 1` it is monotone in
`x` (`borellJ_monotone_left`), hence by symmetry in `y`, and `x y ≤ J(x, y; ρ)` on `[0,1]²`
(`mul_le_borellJ`). -/
noncomputable def borellJ (x y ρ : ℝ) : ℝ :=
  if x ≤ 0 ∨ y ≤ 0 then
    0  -- Lower boundary: J(0,y) = J(x,0) = 0
  else if x ≥ 1 ∧ y ≥ 1 then
    1  -- Upper corner: J(1,1) = 1
  else if x ≥ 1 then
    y  -- Right boundary: J(1,y) = y (marginal CDF)
  else if y ≥ 1 then
    x  -- Top boundary: J(x,1) = x (marginal CDF)
  else
    -- Interior (0,1) × (0,1): bivariate normal CDF at quantile points
    (bivariateGaussian ρ).real
      (Set.Iic (stdNormalQuantile x) ×ˢ Set.Iic (stdNormalQuantile y))

/-- **Borell's `Γ` function**: `Γ_ρ(μ) = J(μ, μ; ρ)`.

By Borell's theorem, for `0 < ρ < 1` the Gaussian noise stability of a `[0, 1]`-valued function
with mean `μ` is at most `Γ_ρ(μ)` (`borell_gaussian_stability_bound_measurable`); indicators of
halfspaces of Gaussian measure `μ` attain this value. -/
noncomputable def borelGamma (ρ μ : ℝ) : ℝ := borellJ μ μ ρ
end Gaussian
