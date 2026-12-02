import Gaussian.OU.Interior
import Gaussian.Isoperimetry.ContinuityAtZero

/-!
# Ornstein–Uhlenbeck smoothing without a uniform interior margin

Theorem 1.5 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*, does not assume a
uniform interior margin `ε0 ≤ f ≤ 1-ε0`. The smoothed function `P_t f` (the Ornstein–Uhlenbeck
semigroup applied to `f`) takes values in `(0,1)` whenever `0 < E f < 1` and `t > 0`.

This file proves two facts about `P_t f` for `[0,1]`-valued measurable `f`:

* `ornsteinUhlenbeck'_strict_of_gaussianMean_mem_Ioo`: `0 < P_t f < 1` pointwise if
  `0 < E f < 1` and `t > 0`;
* `ornsteinUhlenbeck'_preserves_mean_of_range01`: `E[P_t f] = E f` for `t ≥ 0`.

The sign of the head coefficient of an approximating halfspace without a uniform margin is
treated in `Gaussian.RobustBorell.Halfspace.HeadCoeff.NegStrict`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

/-- For `[0,1]`-valued measurable `f` with Gaussian mean in `(0, 1)` and `t > 0`,
`0 < P_t f x < 1` for every `x`. -/
lemma ornsteinUhlenbeck'_strict_of_gaussianMean_mem_Ioo
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hμ : gaussianMean n f ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) :
    ∀ x, 0 < ornsteinUhlenbeck' n t f x ∧ ornsteinUhlenbeck' n t f x < 1 := by
  intro x
  have hx := KernelInterior.ornsteinUhlenbeck'_mem_Ioo_of_gaussianMean_mem_Ioo
    (n := n) (f := f) (hf_meas := hf_meas) (hf_range := hf_range)
    (hμ := by simpa [Set.mem_Ioo] using hμ) (t := t) ht x
  simpa [Set.mem_Ioo] using hx

/-- The Ornstein–Uhlenbeck semigroup preserves the Gaussian mean of a `[0,1]`-valued measurable
function, for `t ≥ 0`. -/
lemma ornsteinUhlenbeck'_preserves_mean_of_range01
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) :
    gaussianMean n (ornsteinUhlenbeck' n t f) = gaussianMean n f := by
  have hf_int :
      MeasureTheory.Integrable f
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    -- bounded `[0,1]` functions are integrable under the product Gaussian.
    refine MeasureTheory.Integrable.of_bound (C := 1) ?_ ?_
    · exact hf_meas.aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun x => ?_)
      have hx0 : 0 ≤ f x := (hf_range x).1
      have hx1 : f x ≤ 1 := (hf_range x).2
      simpa [Real.norm_eq_abs, abs_of_nonneg hx0] using hx1
  simpa using
    (Gaussian.ornsteinUhlenbeck'_preserves_mean (n := n) (f := f) (hf_int := hf_int) (t := t) ht)

end OneFunc

end

end Gaussian.RobustBorell
