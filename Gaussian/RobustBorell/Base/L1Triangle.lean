import Gaussian.NoiseStability.BorellDefs
import Gaussian.RobustBorell.Epigraph.PerLevelL2FromSymmDiff

/-!
# Triangle inequality for the Gaussian `L¹` distance

This file proves the triangle inequality for `gaussianL1Distance'` for measurable
`[0,1]`-valued functions, used in the assembly of the robust Borell theorem and in the epigraph
argument.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

/-- Triangle inequality for `gaussianL1Distance'` for measurable `[0,1]`-valued functions. -/
lemma gaussianL1Distance'_triangle_of_range01
    (n : ℕ) (f g h : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    gaussianL1Distance' n f h ≤ gaussianL1Distance' n f g + gaussianL1Distance' n g h := by
  -- Expand the definition and use the pointwise triangle inequality under the integral.
  simp only [gaussianL1Distance']
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  change (∫ x, |f x - h x| ∂γn) ≤ (∫ x, |f x - g x| ∂γn) + (∫ x, |g x - h x| ∂γn)
  have hpoint : (fun x => |f x - h x|) ≤ᵐ[γn] fun x => |f x - g x| + |g x - h x| := by
    refine Filter.Eventually.of_forall ?_
    intro x
    -- `|f-h| = |(f-g) + (g-h)| ≤ |f-g| + |g-h|`
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      (abs_add_le (f x - g x) (g x - h x))
  have hRHS_int : MeasureTheory.Integrable (fun x => |f x - g x| + |g x - h x|) γn := by
    refine MeasureTheory.Integrable.of_bound (f := fun x => |f x - g x| + |g x - h x|) (C := (2 : ℝ))
      ?_ ?_
    · have hfg : MeasureTheory.AEStronglyMeasurable (fun x => |f x - g x|) γn := by
        have hsub : MeasureTheory.AEStronglyMeasurable (fun x => f x - g x) γn :=
          (hf_meas.aestronglyMeasurable.sub hg_meas.aestronglyMeasurable)
        simpa [Real.norm_eq_abs] using (MeasureTheory.AEStronglyMeasurable.norm hsub)
      have hgh : MeasureTheory.AEStronglyMeasurable (fun x => |g x - h x|) γn := by
        have hsub : MeasureTheory.AEStronglyMeasurable (fun x => g x - h x) γn :=
          (hg_meas.aestronglyMeasurable.sub hh_meas.aestronglyMeasurable)
        simpa [Real.norm_eq_abs] using (MeasureTheory.AEStronglyMeasurable.norm hsub)
      exact (hfg.add hgh)
    · refine Filter.Eventually.of_forall ?_
      intro x
      have hfg : |f x - g x| ≤ 1 :=
        ForMathlib.abs_sub_le_one_of_bounds (hf x).1 (hf x).2 (hg x).1 (hg x).2
      have hgh : |g x - h x| ≤ 1 :=
        ForMathlib.abs_sub_le_one_of_bounds (hg x).1 (hg x).2 (hh x).1 (hh x).2
      have hnonneg : 0 ≤ |f x - g x| + |g x - h x| := by positivity
      have hle : |f x - g x| + |g x - h x| ≤ (2 : ℝ) := by linarith
      simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hle
  have hmono := MeasureTheory.integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun x => by positivity))
    hRHS_int
    hpoint
  -- Split the RHS integral.
  have h_add :
      (∫ x, |f x - g x| + |g x - h x| ∂γn) = (∫ x, |f x - g x| ∂γn) + (∫ x, |g x - h x| ∂γn) := by
    exact MeasureTheory.integral_add (by
      -- integrable of each term by boundedness
      refine MeasureTheory.Integrable.of_bound (f := fun x => |f x - g x|) (C := (1 : ℝ)) ?_ ?_
      · have hsub : MeasureTheory.AEStronglyMeasurable (fun x => f x - g x) γn :=
          (hf_meas.aestronglyMeasurable.sub hg_meas.aestronglyMeasurable)
        simpa [Real.norm_eq_abs] using (MeasureTheory.AEStronglyMeasurable.norm hsub)
      · refine Filter.Eventually.of_forall ?_
        intro x
        have : |f x - g x| ≤ 1 :=
          ForMathlib.abs_sub_le_one_of_bounds (hf x).1 (hf x).2 (hg x).1 (hg x).2
        have h0 : 0 ≤ |f x - g x| := abs_nonneg _
        simpa [Real.norm_eq_abs, abs_of_nonneg h0] using this) (by
      refine MeasureTheory.Integrable.of_bound (f := fun x => |g x - h x|) (C := (1 : ℝ)) ?_ ?_
      · have hsub : MeasureTheory.AEStronglyMeasurable (fun x => g x - h x) γn :=
          (hg_meas.aestronglyMeasurable.sub hh_meas.aestronglyMeasurable)
        simpa [Real.norm_eq_abs] using (MeasureTheory.AEStronglyMeasurable.norm hsub)
      · refine Filter.Eventually.of_forall ?_
        intro x
        have : |g x - h x| ≤ 1 :=
          ForMathlib.abs_sub_le_one_of_bounds (hg x).1 (hg x).2 (hh x).1 (hh x).2
        have h0 : 0 ≤ |g x - h x| := abs_nonneg _
        simpa [Real.norm_eq_abs, abs_of_nonneg h0] using this)
  exact le_trans hmono (by simp [h_add])

end

end Gaussian.RobustBorell
