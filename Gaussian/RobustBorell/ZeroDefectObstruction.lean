import Gaussian.RobustBorell.Defect
import Gaussian.RobustBorell.Epigraph.ToCDF
import Gaussian.RobustBorell.CdfAffine.Facts
import Gaussian.Halfspace.NoiseStability
import ForMathlib.Analysis.SpecialFunctions.SqrtBounds

/-!
# A zero-defect function that is not an affine-CDF function

Some mean-`1/2` robustness statements of this component conclude closeness to an affine-CDF
function `cdfAffine (n := n) a 0 = (x ↦ Φ(⟪a, x⟫))` up to an additive slack `τ > 0`. This file
shows that the slack cannot be removed while keeping that target family fixed:

* in dimension `1`, the indicator of the halfspace `{x | 0 ≤ x 0}`, which has Gaussian mean `1/2`,
  has zero Borell defect;
* but its Gaussian `L¹` distance to every `cdfAffine (n := 1) a 0` is positive.

So an exact zero-defect theorem with target `cdfAffine (n := n) a 0` is false unless the target
family is enlarged (for example by the infinite-slope limits, i.e. halfspace indicators) or an
additive slack is kept. The statement is `exists_zeroDefect_function_with_no_exact_cdfAffine_model`.
-/

namespace Gaussian.RobustBorell

namespace OneFunc
open ForMathlib

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

private lemma hn1 : 0 < (1 : ℕ) := by
  norm_num

/-- The indicator of the halfspace `{x | 0 ≤ x 0}` in dimension `1`, the canonical halfspace of
Gaussian measure `1/2`. -/
noncomputable def canonicalHalfspaceIndicatorHalf : (Fin 1 → ℝ) → ℝ :=
  gaussianHalfspaceIndicator 1 hn1 (canonicalHalfspaceThreshold (1 / 2 : ℝ))

private lemma canonicalHalfspaceThreshold_half :
    canonicalHalfspaceThreshold (1 / 2 : ℝ) = 0 := by
  unfold canonicalHalfspaceThreshold
  rw [ite_eq_left (by constructor <;> norm_num)]
  have hhalf : (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by ring
  rw [hhalf, stdNormalQuantile_half]

lemma canonicalHalfspaceIndicatorHalf_eq_zeroThreshold :
    canonicalHalfspaceIndicatorHalf = gaussianHalfspaceIndicator 1 hn1 0 := by
  funext x
  rw [canonicalHalfspaceIndicatorHalf, canonicalHalfspaceThreshold_half]

lemma canonicalHalfspaceIndicatorHalf_measurable :
    Measurable canonicalHalfspaceIndicatorHalf := by
  simpa [canonicalHalfspaceIndicatorHalf] using
    gaussianHalfspaceIndicator_measurable 1 hn1 (canonicalHalfspaceThreshold (1 / 2 : ℝ))

lemma canonicalHalfspaceIndicatorHalf_range :
    ∀ x, 0 ≤ canonicalHalfspaceIndicatorHalf x ∧ canonicalHalfspaceIndicatorHalf x ≤ 1 := by
  intro x
  simpa [canonicalHalfspaceIndicatorHalf] using
    gaussianHalfspaceIndicator_bounded 1 hn1 (canonicalHalfspaceThreshold (1 / 2 : ℝ)) x

lemma gaussianMean_canonicalHalfspaceIndicatorHalf :
    gaussianMean 1 canonicalHalfspaceIndicatorHalf = (1 / 2 : ℝ) := by
  simpa [canonicalHalfspaceIndicatorHalf] using
    canonicalHalfspace_mean 1 hn1 (1 / 2 : ℝ) (by norm_num) (by norm_num)

lemma borellJ_bool (x y ρ : ℝ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    borellJ x y ρ = x * y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [borellJ]

lemma gaussianNoiseStabilityJ'_gaussianIndicator_eq_gaussianNoiseStabilitySet
    (A : Set (Fin 1 → ℝ)) (ρ : ℝ) :
    gaussianNoiseStabilityJ' 1 ρ (gaussianIndicator (n := 1) A) (gaussianIndicator (n := 1) A) =
      gaussianNoiseStabilitySet (n := 1) A ρ := by
  classical
  unfold gaussianNoiseStabilityJ' gaussianNoiseStabilitySet gaussianNoiseStabilitySet'
    gaussianNoiseStability gaussianIndicator setIndicator'
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards with xy
  set x : Fin 1 → ℝ := fun i => (xy i).1
  set y : Fin 1 → ℝ := fun i => (xy i).2
  have hx : (if x ∈ A then (1 : ℝ) else 0) = 0 ∨ (if x ∈ A then (1 : ℝ) else 0) = 1 := by
    by_cases h : x ∈ A <;> simp [h]
  have hy : (if y ∈ A then (1 : ℝ) else 0) = 0 ∨ (if y ∈ A then (1 : ℝ) else 0) = 1 := by
    by_cases h : y ∈ A <;> simp [h]
  simp [x, y, borellJ_bool _ _ ρ hx hy, mul_comm]

/-- The one-function Borell defect of `canonicalHalfspaceIndicatorHalf` is zero for
`0 < ρ < 1`. -/
lemma borellDefect1Func_canonicalHalfspaceIndicatorHalf_zero
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    borellDefect1Func 1 ρ canonicalHalfspaceIndicatorHalf = 0 := by
  let A : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0}
  have h_ind :
      gaussianIndicator (n := 1) A = canonicalHalfspaceIndicatorHalf := by
    funext x
    rw [canonicalHalfspaceIndicatorHalf, canonicalHalfspaceThreshold_half]
    simp [A, gaussianIndicator, setIndicator', gaussianHalfspaceIndicator]
  have hJ :
      gaussianNoiseStabilityJ' 1 ρ canonicalHalfspaceIndicatorHalf canonicalHalfspaceIndicatorHalf =
        gaussianNoiseStabilitySet (n := 1) A ρ := by
    simpa [h_ind] using
      gaussianNoiseStabilityJ'_gaussianIndicator_eq_gaussianNoiseStabilitySet A ρ
  have hNoise :
      gaussianNoiseStability 1 ρ canonicalHalfspaceIndicatorHalf = borellJ (1 / 2) (1 / 2) ρ := by
    simpa [canonicalHalfspaceIndicatorHalf, borelGamma] using
      gaussianHalfspace_noiseStability 1 hn1 ρ hρ (1 / 2 : ℝ) (by norm_num) (by norm_num)
  calc
    borellDefect1Func 1 ρ canonicalHalfspaceIndicatorHalf
        = borellJ (1 / 2 : ℝ) (1 / 2 : ℝ) ρ -
            gaussianNoiseStabilityJ' 1 ρ canonicalHalfspaceIndicatorHalf canonicalHalfspaceIndicatorHalf := by
          rfl
    _ = borellJ (1 / 2 : ℝ) (1 / 2 : ℝ) ρ - gaussianNoiseStabilitySet (n := 1) A ρ := by
          rw [hJ]
    _ = borellJ (1 / 2 : ℝ) (1 / 2 : ℝ) ρ - gaussianNoiseStability 1 ρ canonicalHalfspaceIndicatorHalf := by
          simp [gaussianNoiseStabilitySet, gaussianNoiseStabilitySet', h_ind]
    _ = 0 := by
          rw [hNoise]
          ring

private lemma cdfAffine_range01
    (a : Fin 1 → ℝ) :
    ∀ x, 0 ≤ cdfAffine (n := 1) a 0 x ∧ cdfAffine (n := 1) a 0 x ≤ 1 := by
  intro x
  exact ⟨stdNormalCDF_nonneg _, stdNormalCDF_le_one _⟩

private lemma canonicalHalfspaceIndicatorHalf_abs_sub_cdfAffine_pos
    (a : Fin 1 → ℝ) {x : Fin 1 → ℝ}
    (hx : 0 < x 0) :
    0 < |canonicalHalfspaceIndicatorHalf x - cdfAffine (n := 1) a 0 x| := by
  have hhalf : canonicalHalfspaceIndicatorHalf x = 1 := by
    rw [canonicalHalfspaceIndicatorHalf_eq_zeroThreshold]
    simp [gaussianHalfspaceIndicator, hx.le]
  have hcdf_lt : cdfAffine (n := 1) a 0 x < 1 := by
    simp [cdfAffine, stdNormalCDF_lt_one]
  have hsub_pos : 0 < canonicalHalfspaceIndicatorHalf x - cdfAffine (n := 1) a 0 x := by
    rw [hhalf]
    linarith
  simpa [abs_of_nonneg hsub_pos.le] using hsub_pos

lemma gaussianL1Distance'_canonicalHalfspaceIndicatorHalf_cdfAffine_ne_zero
    (a : Fin 1 → ℝ) :
    gaussianL1Distance' 1 canonicalHalfspaceIndicatorHalf (cdfAffine (n := 1) a 0) ≠ 0 := by
  let μ : MeasureTheory.Measure (Fin 1 → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin 1 => ProbabilityTheory.gaussianReal 0 1)
  let U : Set (Fin 1 → ℝ) := {x | 0 < x 0}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_apply 0)
  have hU_nonempty : (fun _ : Fin 1 => (1 : ℝ)) ∈ U := by
    simp [U]
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  have hgauss_openPos : MeasureTheory.Measure.IsOpenPosMeasure (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 hv).isOpenPosMeasure
  have : ∀ i : Fin 1, MeasureTheory.Measure.IsOpenPosMeasure (ProbabilityTheory.gaussianReal 0 1) :=
    fun _ => hgauss_openPos
  have hU_nonzero : μ U ≠ 0 := by
    have hpi_openPos : MeasureTheory.Measure.IsOpenPosMeasure μ :=
      MeasureTheory.Measure.pi.isOpenPosMeasure _
    exact MeasureTheory.Measure.IsOpenPosMeasure.open_pos _ hU_open ⟨_, hU_nonempty⟩
  intro hL1
  have hnorm_nonneg :
      0 ≤ᵐ[μ] fun x => |canonicalHalfspaceIndicatorHalf x - cdfAffine (n := 1) a 0 x| := by
    exact Filter.Eventually.of_forall (fun _ => abs_nonneg _)
  have hnorm_int :
      MeasureTheory.Integrable
        (fun x => |canonicalHalfspaceIndicatorHalf x - cdfAffine (n := 1) a 0 x|) μ := by
    apply MeasureTheory.Integrable.of_bound (C := 1)
    · simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        (canonicalHalfspaceIndicatorHalf_measurable.sub
          (Gaussian.RobustBorell.measurable_cdfAffine (n := 1) a 0)).norm.aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun x => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] using
          abs_sub_le_one_of_zero_le_le_one
            (canonicalHalfspaceIndicatorHalf_range x).1
            (canonicalHalfspaceIndicatorHalf_range x).2
            (cdfAffine_range01 a x).1
            (cdfAffine_range01 a x).2)
  have hzero_int :
      ∫ x, |canonicalHalfspaceIndicatorHalf x - cdfAffine (n := 1) a 0 x| ∂μ = 0 := by
    simpa [gaussianL1Distance', μ] using hL1
  have hzero_ae :
      (fun x => |canonicalHalfspaceIndicatorHalf x - cdfAffine (n := 1) a 0 x|) =ᵐ[μ] fun _ => (0 : ℝ) :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnorm_nonneg hnorm_int).mp hzero_int
  have hU_ae : ∀ᵐ x ∂μ, x ∉ U := by
    filter_upwards [hzero_ae] with x hx
    intro hxU
    have hpos :=
      canonicalHalfspaceIndicatorHalf_abs_sub_cdfAffine_pos a (show 0 < x 0 by simpa [U] using hxU)
    linarith
  have hU_zero : μ U = 0 := by
    simpa [U] using (MeasureTheory.ae_iff).1 hU_ae
  exact hU_nonzero hU_zero

/-- `canonicalHalfspaceIndicatorHalf` has positive Gaussian `L¹` distance to every
`cdfAffine (n := 1) a 0`: the two differ on the open set `{x | 0 < x 0}`, where the indicator is
`1` and `Φ < 1`. -/
lemma gaussianL1Distance'_canonicalHalfspaceIndicatorHalf_cdfAffine_pos
    (a : Fin 1 → ℝ) :
    0 < gaussianL1Distance' 1 canonicalHalfspaceIndicatorHalf (cdfAffine (n := 1) a 0) := by
  have hnonneg :=
    gaussianL1Distance'_nonneg 1 canonicalHalfspaceIndicatorHalf (cdfAffine (n := 1) a 0)
  exact lt_of_le_of_ne hnonneg (by
    simpa using
      (gaussianL1Distance'_canonicalHalfspaceIndicatorHalf_cdfAffine_ne_zero (a := a)).symm)

/-- For `0 < ρ < 1` there is a measurable `[0,1]`-valued function on `ℝ¹` with Gaussian mean `1/2`
and zero Borell defect whose Gaussian `L¹` distance to every `cdfAffine (n := 1) a 0` is positive.
The witness is `canonicalHalfspaceIndicatorHalf`. -/
theorem exists_zeroDefect_function_with_no_exact_cdfAffine_model
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    ∃ f : (Fin 1 → ℝ) → ℝ,
      Measurable f ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      gaussianMean 1 f = (1 / 2 : ℝ) ∧
      borellDefect1Func 1 ρ f = 0 ∧
      ∀ a : Fin 1 → ℝ, 0 < gaussianL1Distance' 1 f (cdfAffine (n := 1) a 0) := by
  refine ⟨canonicalHalfspaceIndicatorHalf, canonicalHalfspaceIndicatorHalf_measurable,
    canonicalHalfspaceIndicatorHalf_range, gaussianMean_canonicalHalfspaceIndicatorHalf,
    borellDefect1Func_canonicalHalfspaceIndicatorHalf_zero ρ hρ, ?_⟩
  intro a
  exact gaussianL1Distance'_canonicalHalfspaceIndicatorHalf_cdfAffine_pos a

end

end OneFunc

end Gaussian.RobustBorell
