import Gaussian.RobustBorell.Poincare.HermiteData
import Gaussian.NoiseStability.BorellDefs

/-!
# Hermite–Poincaré hypotheses for `v_t`

Abbreviations specializing `HermitePoincareData` and `HermiteAffineData` to the function
`v_t t f = Φ⁻¹ ∘ P_t f` of Mossel–Neeman's proof, where `P_t` is the Ornstein–Uhlenbeck
semigroup.
-/

namespace Gaussian.RobustBorell

noncomputable section

/-- The Hermite–Poincaré hypotheses (`HermitePoincareData`) for `v_t t f`: `v_t t f` and its
partial derivatives are in `L²` of the Gaussian measure, its degree-one Hermite coefficients are
its expected partial derivatives, and differentiation shifts its Hermite coefficients. -/
abbrev VtHermitePoincareData (n : ℕ) (t : ℝ) (f : (Fin n → ℝ) → ℝ) :=
  HermitePoincareData n (v_t t f)

/-- `HermiteAffineData` for `v_t t f`: the hypotheses of `VtHermitePoincareData` plus
measurability of `v_t t f` and integrability of the squared residual
`(v_t t f - affineOfExpectedGradient (v_t t f))²`. -/
abbrev VtHermiteAffineData (n : ℕ) (t : ℝ) (f : (Fin n → ℝ) → ℝ) :=
  HermiteAffineData n (v_t t f)

end

end Gaussian.RobustBorell
