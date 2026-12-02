import Gaussian.RobustBorell.Lipschitz.TailMoment
import Gaussian.RobustBorell.Lipschitz.ExpSq
import Gaussian.RobustBorell.ExpSquared.Intended
import Gaussian.RobustBorell.DerivativeBound.WeightMomentBound
import Gaussian.Borell.RtPath.FormulaHelpers
import Boolean.Polynomial.InfluenceBounds
import Gaussian.NoiseStability.BooleanBridge
import Gaussian.Borell.HalfspaceIndicator
import Gaussian.OU.ViaNoiseOp
import Gaussian.Borell.CrossingCore

namespace Gaussian.RobustBorell

open Classical
open BigOperators Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

/-!
# One-function exp-squared bounds for the reverse-Hölder step

The one-function reverse-Hölder step needs an upper bound on the weight moment
`E_ρ[exp(β * Q(v(X), v(Y), ρ))]` for a Lipschitz function `v`. This file proves the algebraic
normal-form identities for the quadratic form `Q` used in the paper, and the weight-moment bound
`vt_weight_moment_bound_scaled` with `β = r/(1-r)`, obtained from `weight_moment_bound`.
-/

section

variable {ρ v w : ℝ}

/-- A normal form for the quadratic form `Q` of Borell's noise stability argument: for `ρ ≠ ±1`,

`Q(v,w,ρ) = (v-w)^2/(2(1-ρ^2)) + (v*w)/(1+ρ)`.
-/
lemma quadraticFormQ_eq_diff_sq_div_add_mul_div (hρ1 : ρ ≠ 1) (hρm1 : ρ ≠ -1) :
    quadraticFormQ v w ρ =
      (v - w) ^ 2 / (2 * (1 - ρ ^ 2)) + (v * w) / (1 + ρ) := by
  unfold quadraticFormQ
  -- Expand `v^2+w^2-2ρvw = (v-w)^2 + 2(1-ρ)vw`.
  have hnum :
      v ^ 2 + w ^ 2 - 2 * ρ * v * w = (v - w) ^ 2 + 2 * (1 - ρ) * (v * w) := by
    ring
  have hρ' : 1 + ρ ≠ 0 := by
    intro h
    apply hρm1
    linarith
  calc
    (v ^ 2 + w ^ 2 - 2 * ρ * v * w) / (2 * (1 - ρ ^ 2))
        = ((v - w) ^ 2 + 2 * (1 - ρ) * (v * w)) / (2 * (1 - ρ ^ 2)) := by
            simp [hnum]
    _ = (v - w) ^ 2 / (2 * (1 - ρ ^ 2)) + (2 * (1 - ρ) * (v * w)) / (2 * (1 - ρ ^ 2)) := by
            ring_nf
    _ = (v - w) ^ 2 / (2 * (1 - ρ ^ 2)) + (v * w) / (1 + ρ) := by
            -- Cancel the factor 2 and use `1 - ρ^2 = (1-ρ)(1+ρ)`.
            have hcross :
                (2 * (1 - ρ) * (v * w)) / (2 * (1 - ρ ^ 2)) = (v * w) / (1 + ρ) := by
              -- `field_simp` needs the denominators nonzero.
              have hne : 1 - ρ ^ 2 ≠ 0 := by
                intro h
                have hsq : ρ ^ 2 = 1 := by linarith
                rcases (sq_eq_one_iff).1 hsq with hρeq | hρeq
                · exact hρ1 hρeq
                · exact hρm1 hρeq
              field_simp [hρ', hρ1, hρm1, hne]
              ring_nf
            simp [hcross]

/-- A simple inequality used repeatedly: `v*w ≤ (v^2+w^2)/2`. -/
lemma mul_le_add_sq_div_two (v w : ℝ) : v * w ≤ (v ^ 2 + w ^ 2) / 2 := by
  -- `2vw ≤ v^2+w^2` is `two_mul_le_add_sq`.
  have h := two_mul_le_add_sq v w
  linarith

end

/-!
### Weight moment bound with `β = r/(1-r)`

The coefficient of `M²` in the bound depends on `ρ`: by an affine example, no bound of the form
`E_ρ[exp(β Q)] ≤ C0^β * exp(β * M^2 / 2)` holds uniformly in `ρ`. This section specializes
`weight_moment_bound` (from `Gaussian.RobustBorell.DerivativeBound.WeightMomentBound`) to
`β = r/(1-r)`.
-/

section

variable {n : ℕ} {ρ r : ℝ}

/-- The standard Gaussian measure `γₙ` on `Fin n → ℝ`, as a product of `N(0,1)` factors. -/
private def γnOneFunc (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

/-- `Gaussian.RobustBorell.weight_moment_bound` with `β = r/(1-r)`: for `0 < ρ < 1`, `0 < r < 1`,
`v` `L`-Lipschitz in the Euclidean metric with median `M`, and `λ L² < 1` where
`λ = 2β/(1-ρ)`,
`E_ρ[exp(β Q(v(X), v(Y), ρ))] ≤ (2 / sqrt(1 - λL²)) · exp(λ M² / (2(1 - λL²)))`. -/
theorem vt_weight_moment_bound_scaled
    (hρ : 0 < ρ ∧ ρ < 1)
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_lip_euc :
      LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (M : ℝ)
    (h_median_le : (1 / 2 : ENNReal) ≤ (γnOneFunc n) {x | v x ≤ M})
    (h_median_ge : (1 / 2 : ENNReal) ≤ (γnOneFunc n) {x | v x ≥ M})
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hlam : (2 * (r / (1 - r)) / (1 - ρ)) * L ^ 2 < 1) :
    gaussianExpectation (n := n) ρ (fun x y =>
        Real.exp ((r / (1 - r)) * quadraticFormQ (v x) (v y) ρ)) ≤
      (2 / Real.sqrt (1 - (2 * (r / (1 - r)) / (1 - ρ)) * L ^ 2)) *
        Real.exp ((2 * (r / (1 - r)) / (1 - ρ)) * M ^ 2 /
          (2 * (1 - (2 * (r / (1 - r)) / (1 - ρ)) * L ^ 2))) := by
  classical
  set β : ℝ := r / (1 - r)
  have hβ0 : 0 ≤ β := by
    have : 0 < 1 - r := sub_pos.2 hr1
    exact div_nonneg hr0.le this.le
  have h :=
    Gaussian.RobustBorell.weight_moment_bound (n := n) (ρ := ρ) (β := β)
      hρ hβ0 v L hL hv_lip_euc M
        (by simpa [γnOneFunc] using h_median_le) (by simpa [γnOneFunc] using h_median_ge)
      (by simpa [β] using hlam)
  simpa [β] using h

end

end

end Gaussian.RobustBorell
