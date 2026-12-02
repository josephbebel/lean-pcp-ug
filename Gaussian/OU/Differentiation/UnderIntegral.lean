import Gaussian.OU.PolynomialGrowth.TimesGaussian

/-!
# Differentiation under the Gaussian integral

A form of `hasDerivAt_integral_of_dominated_loc_of_deriv_le` for the standard Gaussian `γⁿ`
and integrands whose `t`-derivative has polynomial growth.
-/

namespace Gaussian
open _root_.MeasureTheory

/-- Differentiation under the standard Gaussian integral `γⁿ`: if `F(t, ·)` is continuous for
every `t`, `F(t₀, ·)` is `γⁿ`-integrable, `F'(t₀, ·)` is continuous, and for `t` in the ball of
radius `ε > 0` around `t₀` the derivative `F'(t, z)` of `F(·, z)` satisfies
`‖F'(t,z)‖ ≤ C·(1 + ‖z‖^m)` with `m ≥ 0`, then `t ↦ ∫ F(t,z) dγⁿ(z)` has derivative
`∫ F'(t₀,z) dγⁿ(z)` at `t₀`.

This is `hasDerivAt_integral_of_dominated_loc_of_deriv_le` with dominating function
`C·(1 + ‖z‖^m)`, which is `γⁿ`-integrable because Gaussian moments of all orders are finite. -/
lemma hasDerivAt_gaussianIntegral_of_polynomial_growth {n : ℕ}
    (F : ℝ → (Fin n → ℝ) → ℝ)
    (F' : ℝ → (Fin n → ℝ) → ℝ)
    (t₀ ε C m : ℝ)
    (hε_pos : 0 < ε)
    (hm_nn : 0 ≤ m)
    -- Continuity conditions (imply measurability)
    (hF_cont : ∀ t, Continuous (F t ·))
    (hF_int_at_t₀ : Integrable (F t₀ ·)
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hF'_cont : Continuous (fun z => F' t₀ z))
    -- Derivative bound (polynomial growth, uniform in t near t₀)
    (h_bound : ∀ z, ∀ t ∈ Metric.ball t₀ ε, ‖F' t z‖ ≤ C * (1 + ‖z‖^m))
    -- Derivative exists
    (h_diff : ∀ z, ∀ t ∈ Metric.ball t₀ ε, HasDerivAt (F · z) (F' t z) t) :
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    HasDerivAt (fun t => ∫ z, F t z ∂γn) (∫ z, F' t₀ z ∂γn) t₀ := by
  intro γn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := F')
      (bound := fun z => C * (1 + ‖z‖^m))
      (Metric.ball_mem_nhds t₀ hε_pos) ?_ ?_ ?_ ?_ ?_ ?_).2

  · -- F(t,·) is AEStronglyMeasurable for t near t₀
    filter_upwards [Metric.ball_mem_nhds t₀ hε_pos] with t _ht
    exact (hF_cont t).aestronglyMeasurable

  · -- F(t₀,·) is integrable
    exact hF_int_at_t₀

  · -- F'(t₀,·) is AEStronglyMeasurable
    exact hF'_cont.aestronglyMeasurable

  · -- ‖F'(t,z)‖ ≤ C·(1 + ‖z‖^m) for t ∈ ball(t₀, ε)
    filter_upwards with z
    intro t ht
    exact h_bound z t ht

  · -- the polynomial bound is Gaussian-integrable
    exact polynomial_times_gaussian_integrable C m hm_nn

  · -- F(·,z) has derivative F'(t,z) for t near t₀
    filter_upwards with z
    intro t ht
    exact h_diff z t ht
end Gaussian
