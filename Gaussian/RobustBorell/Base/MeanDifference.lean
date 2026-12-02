import Gaussian.RobustBorell.TimeReversal.Integrated

/-!
# Mean difference bounds

The difference of Gaussian means is bounded by the Gaussian `L¹` distance, and, for
`[0,1]`-valued functions, by the `L²` distance.

These are used in the last step of the epigraph argument, where a smoothed halfspace model `g`
is close to `P_t 1_A` and this closeness is converted into control of the measure of the
halfspace.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-- For integrable `f, g`, `|E f - E g| ≤ ‖f - g‖₁` in Gaussian space. -/
lemma abs_gaussianMean_sub_le_gaussianL1Distance'
    (f g : (Fin n → ℝ) → ℝ)
    (hf_int : MeasureTheory.Integrable f (gaussianPi n))
    (hg_int : MeasureTheory.Integrable g (gaussianPi n)) :
    |gaussianMean n f - gaussianMean n g| ≤ gaussianL1Distance' n f g := by
  calc
    |gaussianMean n f - gaussianMean n g|
        = |∫ x : Fin n → ℝ, (f x - g x) ∂gaussianPi n| := by
            have hsub :
                ∫ x : Fin n → ℝ, (f x - g x) ∂gaussianPi n =
                  ∫ x : Fin n → ℝ, f x ∂gaussianPi n -
                    ∫ x : Fin n → ℝ, g x ∂gaussianPi n :=
              MeasureTheory.integral_sub hf_int hg_int
            change |∫ x : Fin n → ℝ, f x ∂gaussianPi n - ∫ x : Fin n → ℝ, g x ∂gaussianPi n| =
              |∫ x : Fin n → ℝ, (f x - g x) ∂gaussianPi n|
            exact congrArg abs hsub.symm
    _ ≤ ∫ x : Fin n → ℝ, |f x - g x| ∂gaussianPi n := by
          exact MeasureTheory.abs_integral_le_integral_abs
    _ = gaussianL1Distance' n f g := by
          unfold gaussianL1Distance'
          change ∫ x : Fin n → ℝ, |f x - g x| ∂gaussianPi n =
            ∫ x : Fin n → ℝ, |f x - g x| ∂(MeasureTheory.Measure.pi
              (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
          rfl

/-- For measurable `[0,1]`-valued `f, g`, `|E f - E g| ≤ ‖f - g‖₂` in Gaussian space. -/
lemma abs_gaussianMean_sub_le_gaussianL2Distance'_of_range01
    (f g : (Fin n → ℝ) → ℝ)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_meas : Measurable f)
    (hg_meas : Measurable g) :
    |gaussianMean n f - gaussianMean n g| ≤ gaussianL2Distance' n f g := by
  have hf_int : MeasureTheory.Integrable f (gaussianPi n) := by
    refine MeasureTheory.Integrable.of_bound hf_meas.aestronglyMeasurable 1 ?_
    filter_upwards with x
    have hx := hf_range x
    have habs : |f x| ≤ 1 := by
      refine abs_le.2 ?_
      exact ⟨by linarith [hx.1], hx.2⟩
    simpa [Real.norm_eq_abs] using habs
  have hg_int : MeasureTheory.Integrable g (gaussianPi n) := by
    refine MeasureTheory.Integrable.of_bound hg_meas.aestronglyMeasurable 1 ?_
    filter_upwards with x
    have hx := hg_range x
    have habs : |g x| ≤ 1 := by
      refine abs_le.2 ?_
      exact ⟨by linarith [hx.1], hx.2⟩
    simpa [Real.norm_eq_abs] using habs
  have hL1 :
      |gaussianMean n f - gaussianMean n g| ≤ gaussianL1Distance' n f g :=
    abs_gaussianMean_sub_le_gaussianL1Distance' (n := n) f g hf_int hg_int
  have hL1L2 :
      gaussianL1Distance' n f g ≤ gaussianL2Distance' n f g :=
    gaussianL1Distance'_le_gaussianL2Distance'_of_range01 (n := n)
      (g := f) (h := g) hf_range hg_range hf_meas hg_meas
  exact le_trans hL1 hL1L2

end

end Gaussian.RobustBorell
