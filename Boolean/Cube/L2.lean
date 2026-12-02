import Slice.Harmonic.Extension.Defs
open Finset

namespace Boolean

open BigOperators Real MeasureTheory Slice.Fourier

/-!
# Biased cube `L²` notation

The squared `L²(μ_p)` norm `cubeL2Sq n p f` of a function on `{0,1}ⁿ`.
-/

/-- The L² norm squared of a function on the biased cube under `μ_p`.

  ‖f‖²_{μ_p} = ∑_{x∈{0,1}ⁿ} f(x)² · ∏ᵢ p^{xᵢ}(1-p)^{1-xᵢ}

For uniform `p = 1/2`, this reduces to `(1/2^n) * ∑_x f(x)²`. -/
noncomputable def cubeL2Sq (n : ℕ) (p : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x : Fin n → Bool, f x ^ 2 * ∏ i : Fin n, if x i then p else (1 - p)

end Boolean
