import Invariance.FKMW.CubeGaussian.Moments.AbsThird
open Finset

/-!
# Third absolute moment of the swapped coordinate

The cube-to-Gaussian invariance step of Filmus–Kindler–Mossel–Wimmer (*Invariance principle on
the slice*) runs a Lindeberg hybrid argument on the product space `Ω n`: the hybrid
`Z_t = replaceOn (X n p0) (Y n) t` uses Gaussian coordinates on `t` and standardized Bernoulli
coordinates `stdBool p0` off `t`. For `k ∉ s`, coordinate `k` is Bernoulli in `Z_s` and Gaussian
in `Z_{insert k s}`. This file proves

  E[ |Z_s(k)|³ + |Z_{insert k s}(k)|³ ] ≤ E[|stdBool p0|³] + 3.

This is the coordinate factor of the Lindeberg right-hand side; it is elementary, unlike the
hypercontractive bound on the factor `|B|³`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian

variable {n : ℕ}

/-- For `0 < p0 < 1` and `k ∉ s`, the third absolute moments of coordinate `k` in the hybrids
`Z_s` and `Z_{insert k s}` sum to at most `E|stdBool p0|³ + 3`; a restatement of
`integral_abs_pow_three_replaceOn_add_le`. -/
lemma integral_abs_pow_three_replaceOn_coord_add_le (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (s : Finset (Fin n)) (k : Fin n) (hk : k ∉ s) :
    (∫ ω : Ω n,
        (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)
          + |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))
        ∂(μ (n := n) p0))
      ≤
      (∫ b : Bool, |stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0))
        + 3 := by
  simpa using (integral_abs_pow_three_replaceOn_add_le (n := n) (p0 := p0) hp0 hp1 s k hk)

end CubeGaussian

end

end Invariance.FKMW
