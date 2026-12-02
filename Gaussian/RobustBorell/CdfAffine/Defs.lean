import Gaussian.CDF.Basic

/-!
# The affine-CDF model

Defines `cdfAffine a b`, the function `x ↦ Φ(∑ᵢ aᵢ xᵢ - b)`: the form of the approximating
function in the robust Borell theorem.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-- The affine-CDF model function `x ↦ Φ(∑ᵢ aᵢ xᵢ - b)`. -/
def cdfAffine (a : Fin n → ℝ) (b : ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => stdNormalCDF (∑ i : Fin n, a i * x i - b)

end

end Gaussian.RobustBorell
