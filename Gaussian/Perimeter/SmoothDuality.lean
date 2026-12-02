import Gaussian.Perimeter.TestField.Approx
import Gaussian.Perimeter.L2
import ForMathlib.MeasureTheory.WithDensityIntegral

/-!
# Duality between `∫ ‖ν‖₂` and pairings with test fields

For a vector field `ν` on `ℝⁿ` and a finite measure `μ`, this file compares `∫ ‖ν‖₂ dμ` with the
pairings `∫ ⟪ν, F⟫ dμ` against `GaussianTestField`s `F` (compactly supported `C¹` fields with
`‖F‖₂ ≤ 1` pointwise). This is the smooth duality step used to identify a total variation with a
supremum over test fields.

## Main results

* `abs_integral_dot_gaussianTestField_le_integral_l2Norm`: `|∫ ⟪ν, F⟫ dμ| ≤ ∫ ‖ν‖₂ dμ`.
* `dot_ge_one_sub_l2Norm_sub_of_l2Norm_eq_one`: if `‖v‖₂ = 1` then `⟪v, w⟫ ≥ 1 - ‖v - w‖₂`.
* `exists_gaussianTestField_integral_dot_ge_integral_l2Norm_sub`: for a measurable unit field `ν`
  on a regular finite measure, some test field attains `∫ ⟪ν, F⟫ dμ ≥ ∫ ‖ν‖₂ dμ - ε`.
* `exists_gaussianTestField_integral_dot_ge_integral_l2Norm_sub_of_integrable`: the same
  conclusion for any measurable `G` with `‖G‖₂` integrable, by normalizing `G` and passing to the
  measure `‖G‖₂ · μ`.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace BV
open ForMathlib

lemma dot_ge_one_sub_l2Norm_sub_of_l2Norm_eq_one
    (v w : Fin n → ℝ)
    (hv : l2Norm (n := n) v = 1) :
    (∑ i : Fin n, v i * w i) ≥ 1 - l2Norm (n := n) (v - w) := by
  have hvv :
      (∑ i : Fin n, v i * v i) = 1 := by
    have hvsq : (l2Norm (n := n) v) ^ 2 = 1 := by
      nlinarith [hv]
    have hsum : (l2Norm (n := n) v) ^ 2 = (∑ i : Fin n, v i * v i) := by
      have hnonneg : 0 ≤ ∑ i : Fin n, v i * v i := by
        exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
      simp [l2Norm, pow_two, Real.sq_sqrt hnonneg]
    linarith
  have hdecomp :
      (∑ i : Fin n, v i * w i) =
        (∑ i : Fin n, v i * v i) - (∑ i : Fin n, v i * (v - w) i) := by
    calc
      (∑ i : Fin n, v i * w i)
          = ∑ i : Fin n, (v i * v i - v i * (v - w) i) := by
              refine Finset.sum_congr rfl ?_
              intro i _hi
              calc
                v i * w i = v i * v i - v i * (v i - w i) := by ring
                _ = v i * v i - v i * (v - w) i := by simp [Pi.sub_apply]
      _ = (∑ i : Fin n, v i * v i) - (∑ i : Fin n, v i * (v - w) i) := by
            simp [Finset.sum_sub_distrib]
  have hdot_le :
      (∑ i : Fin n, v i * (v - w) i) ≤ l2Norm (n := n) (v - w) := by
    have habs :
        |∑ i : Fin n, v i * (v - w) i| ≤ l2Norm (n := n) (v - w) := by
      have htmp :=
        abs_sum_mul_le_l2Norm_mul_l2Norm (n := n) (v := v) (w := (v - w))
      have hmul :
          l2Norm (n := n) v * l2Norm (n := n) (v - w) ≤
            (1 : ℝ) * l2Norm (n := n) (v - w) := by
        have h0 : 0 ≤ l2Norm (n := n) (v - w) := by simp [l2Norm]
        exact mul_le_mul_of_nonneg_right (by simp [hv]) h0
      exact htmp.trans (by simpa using hmul)
    exact (le_abs_self _).trans habs
  calc
    (∑ i : Fin n, v i * w i)
        = 1 - (∑ i : Fin n, v i * (v - w) i) := by
            simpa [hvv] using hdecomp
    _ ≥ 1 - l2Norm (n := n) (v - w) := by linarith

lemma dot_gaussianTestField_ge_one_sub_l2Norm_sub
    (ν : (Fin n → ℝ) → (Fin n → ℝ))
    (F : GaussianTestField n)
    {x : Fin n → ℝ}
    (hx : l2Norm (n := n) (ν x) = 1) :
    (∑ i : Fin n, (ν x) i * (F x) i) ≥ 1 - l2Norm (n := n) (ν x - F x) :=
  dot_ge_one_sub_l2Norm_sub_of_l2Norm_eq_one (n := n) (v := ν x) (w := F x)
    hx

/-- For a test field `F`, `|∫ ⟪ν, F⟫ dμ| ≤ ∫ ‖ν‖₂ dμ`, by Cauchy–Schwarz and `‖F‖₂ ≤ 1`. -/
theorem abs_integral_dot_gaussianTestField_le_integral_l2Norm
    {μ : MeasureTheory.Measure (Fin n → ℝ)}
    (ν : (Fin n → ℝ) → (Fin n → ℝ))
    (hν_int : MeasureTheory.Integrable (fun x => l2Norm (n := n) (ν x)) μ)
    (F : GaussianTestField n)
    (hDotInt : MeasureTheory.Integrable
      (fun x : Fin n → ℝ => ∑ i : Fin n, (ν x) i * (F x) i) μ)
    :
    |∫ x, (∑ i : Fin n, (ν x) i * (F x) i) ∂μ| ≤
      ∫ x, l2Norm (n := n) (ν x) ∂μ := by
  have hpoint :
      ∀ x : Fin n → ℝ,
        |∑ i : Fin n, (ν x) i * (F x) i| ≤ l2Norm (n := n) (ν x) := by
    intro x
    exact abs_sum_mul_le_l2Norm (n := n) (v := ν x) (w := F x) (F.l2Norm_le_one x)
  have habs :
      |∫ x, (∑ i : Fin n, (ν x) i * (F x) i) ∂μ| ≤
        ∫ x, |∑ i : Fin n, (ν x) i * (F x) i| ∂μ :=
    MeasureTheory.abs_integral_le_integral_abs (μ := μ)
      (f := fun x : Fin n → ℝ => ∑ i : Fin n, (ν x) i * (F x) i)
  have hmono :
      (∫ x, |∑ i : Fin n, (ν x) i * (F x) i| ∂μ) ≤
        ∫ x, l2Norm (n := n) (ν x) ∂μ := by
    refine MeasureTheory.integral_mono_ae hDotInt.abs hν_int ?_
    filter_upwards with x
    exact hpoint x
  exact habs.trans hmono

theorem integral_dot_gaussianTestField_ge_integral_one_sub_l2Norm_sub
    {μ : MeasureTheory.Measure (Fin n → ℝ)}
    [MeasureTheory.IsFiniteMeasure μ]
    (ν : (Fin n → ℝ) → (Fin n → ℝ))
    (F : GaussianTestField n)
    (hν_unit : ∀ᵐ x ∂μ, l2Norm (n := n) (ν x) = 1)
    (hDotInt : MeasureTheory.Integrable
      (fun x : Fin n → ℝ => ∑ i : Fin n, (ν x) i * (F x) i) μ)
    (hDiffInt : MeasureTheory.Integrable
      (fun x : Fin n → ℝ => l2Norm (n := n) (ν x - F x)) μ) :
    (∫ x, (1 : ℝ) - l2Norm (n := n) (ν x - F x) ∂μ) ≤
      ∫ x, (∑ i : Fin n, (ν x) i * (F x) i) ∂μ := by
  have hleftInt : MeasureTheory.Integrable
      (fun x : Fin n → ℝ => (1 : ℝ) - l2Norm (n := n) (ν x - F x)) μ :=
    (MeasureTheory.integrable_const (1 : ℝ)).sub hDiffInt
  have hpoint :
      (fun x : Fin n → ℝ => (1 : ℝ) - l2Norm (n := n) (ν x - F x)) ≤ᵐ[μ]
        (fun x : Fin n → ℝ => ∑ i : Fin n, (ν x) i * (F x) i) := by
    filter_upwards [hν_unit] with x hx
    exact (dot_gaussianTestField_ge_one_sub_l2Norm_sub (n := n) (ν := ν) (F := F) hx)
  exact MeasureTheory.integral_mono_ae hleftInt hDotInt hpoint

theorem integral_dot_gaussianTestField_ge_integral_l2Norm_sub_integral_l2NormSub
    {μ : MeasureTheory.Measure (Fin n → ℝ)}
    [MeasureTheory.IsFiniteMeasure μ]
    (ν : (Fin n → ℝ) → (Fin n → ℝ))
    (F : GaussianTestField n)
    (hν_unit : ∀ᵐ x ∂μ, l2Norm (n := n) (ν x) = 1)
    (hDotInt : MeasureTheory.Integrable
      (fun x : Fin n → ℝ => ∑ i : Fin n, (ν x) i * (F x) i) μ)
    (hDiffInt : MeasureTheory.Integrable
      (fun x : Fin n → ℝ => l2Norm (n := n) (ν x - F x)) μ) :
    (∫ x, l2Norm (n := n) (ν x) ∂μ) - (∫ x, l2Norm (n := n) (ν x - F x) ∂μ) ≤
      ∫ x, (∑ i : Fin n, (ν x) i * (F x) i) ∂μ := by
  have hν_eq_one :
      (fun x : Fin n → ℝ => l2Norm (n := n) (ν x)) =ᵐ[μ] (fun _ => (1 : ℝ)) := by
    filter_upwards [hν_unit] with x hx
    simp [hx]
  have hν_one_int :
      (∫ x, l2Norm (n := n) (ν x) ∂μ) = ∫ x, (1 : ℝ) ∂μ :=
    MeasureTheory.integral_congr_ae hν_eq_one
  have hsub :
      (∫ x, (1 : ℝ) - l2Norm (n := n) (ν x - F x) ∂μ) =
        (∫ x, (1 : ℝ) ∂μ) - (∫ x, l2Norm (n := n) (ν x - F x) ∂μ) := by
    exact MeasureTheory.integral_sub (MeasureTheory.integrable_const (1 : ℝ)) hDiffInt
  have hbase :
      (∫ x, (1 : ℝ) - l2Norm (n := n) (ν x - F x) ∂μ) ≤
        ∫ x, (∑ i : Fin n, (ν x) i * (F x) i) ∂μ :=
    integral_dot_gaussianTestField_ge_integral_one_sub_l2Norm_sub (n := n)
      (ν := ν) (F := F) (hν_unit := hν_unit) (hDotInt := hDotInt) (hDiffInt := hDiffInt)
  calc
    (∫ x, l2Norm (n := n) (ν x) ∂μ) - (∫ x, l2Norm (n := n) (ν x - F x) ∂μ)
        = (∫ x, (1 : ℝ) ∂μ) - (∫ x, l2Norm (n := n) (ν x - F x) ∂μ) := by
          simp [hν_one_int]
    _ = ∫ x, (1 : ℝ) - l2Norm (n := n) (ν x - F x) ∂μ := by
          simp [hsub]
    _ ≤ ∫ x, (∑ i : Fin n, (ν x) i * (F x) i) ∂μ := hbase

lemma aestronglyMeasurable_dot_gaussianTestField
    {μ : MeasureTheory.Measure (Fin n → ℝ)}
    (ν : (Fin n → ℝ) → (Fin n → ℝ))
    (hν_meas : MeasureTheory.AEStronglyMeasurable ν μ)
    (F : GaussianTestField n) :
    MeasureTheory.AEStronglyMeasurable
      (fun x : Fin n → ℝ => ∑ i : Fin n, (ν x) i * (F x) i) μ := by
  have hF_meas : MeasureTheory.AEStronglyMeasurable (fun x => F x) μ :=
    (F.contDiff.continuous.aestronglyMeasurable)
  classical
  refine Finset.induction_on (s := (Finset.univ : Finset (Fin n))) ?_ ?_
  · simpa using
      (MeasureTheory.aestronglyMeasurable_const :
        MeasureTheory.AEStronglyMeasurable (fun _x : Fin n → ℝ => (0 : ℝ)) μ)
  · intro i s hi hs
    have hterm :
        MeasureTheory.AEStronglyMeasurable (fun x => (ν x) i * (F x) i) μ := by
      have hνi :
          MeasureTheory.AEStronglyMeasurable (fun x => (ν x) i) μ :=
        (continuous_apply i).comp_aestronglyMeasurable hν_meas
      have hFi :
          MeasureTheory.AEStronglyMeasurable (fun x => (F x) i) μ :=
        (continuous_apply i).comp_aestronglyMeasurable hF_meas
      exact hνi.mul hFi
    refine (hterm.add hs).congr (Filter.Eventually.of_forall ?_)
    intro x
    simp [Finset.sum_insert, hi]

lemma integrable_l2Norm_of_ae_le_one
    {μ : MeasureTheory.Measure (Fin n → ℝ)}
    [MeasureTheory.IsFiniteMeasure μ]
    (ν : (Fin n → ℝ) → (Fin n → ℝ))
    (hν_meas : MeasureTheory.AEStronglyMeasurable ν μ)
    (hν_le : ∀ᵐ x ∂μ, l2Norm (n := n) (ν x) ≤ 1) :
    MeasureTheory.Integrable (fun x => l2Norm (n := n) (ν x)) μ := by
  refine MeasureTheory.Integrable.of_bound (C := (1 : ℝ)) ?_ ?_
  · exact (continuous_l2Norm (n := n)).comp_aestronglyMeasurable hν_meas
  · filter_upwards [hν_le] with x hx
    have hnonneg : 0 ≤ l2Norm (n := n) (ν x) := by simp [l2Norm]
    simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hx

lemma integrable_l2Norm_sub_of_ae_le_one
    {μ : MeasureTheory.Measure (Fin n → ℝ)}
    [MeasureTheory.IsFiniteMeasure μ]
    (ν : (Fin n → ℝ) → (Fin n → ℝ))
    (hν_meas : MeasureTheory.AEStronglyMeasurable ν μ)
    (hν_le : ∀ᵐ x ∂μ, l2Norm (n := n) (ν x) ≤ 1)
    (F : GaussianTestField n) :
    MeasureTheory.Integrable (fun x => l2Norm (n := n) (ν x - F x)) μ := by
  have hF_meas : MeasureTheory.AEStronglyMeasurable (fun x => F x) μ :=
    (F.contDiff.continuous.aestronglyMeasurable)
  have hsub_meas : MeasureTheory.AEStronglyMeasurable (fun x => ν x - F x) μ :=
    hν_meas.sub hF_meas
  refine MeasureTheory.integrable_of_ae_norm_le_const (μ := μ)
    (g := fun x => l2Norm (n := n) (ν x - F x)) (C := (2 : ℝ))
    (hg_meas := (continuous_l2Norm (n := n)).comp_aestronglyMeasurable hsub_meas) ?_
  filter_upwards [hν_le] with x hx
  have htri :=
    Gaussian.BV.l2Norm_add_le (n := n) (ν x) (-F x)
  have hF1 : l2Norm (n := n) (F x) ≤ 1 := F.l2Norm_le_one x
  have : l2Norm (n := n) (ν x - F x) ≤ 2 := by
    have hFneg : l2Norm (n := n) (-F x) ≤ 1 := by simpa [l2Norm_neg] using hF1
    have hsum : l2Norm (n := n) (ν x + -F x) ≤ 2 := by
      exact le_trans htri (by nlinarith [hx, hFneg])
    simpa [sub_eq_add_neg] using hsum
  have hnonneg : 0 ≤ l2Norm (n := n) (ν x - F x) := by simp [l2Norm]
  simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using this

lemma integrable_dot_gaussianTestField_of_ae_le_one
    {μ : MeasureTheory.Measure (Fin n → ℝ)}
    [MeasureTheory.IsFiniteMeasure μ]
    (ν : (Fin n → ℝ) → (Fin n → ℝ))
    (hν_meas : MeasureTheory.AEStronglyMeasurable ν μ)
    (hν_le : ∀ᵐ x ∂μ, l2Norm (n := n) (ν x) ≤ 1)
    (F : GaussianTestField n) :
    MeasureTheory.Integrable
      (fun x : Fin n → ℝ => ∑ i : Fin n, (ν x) i * (F x) i) μ := by
  have hν_int : MeasureTheory.Integrable (fun x => l2Norm (n := n) (ν x)) μ :=
    integrable_l2Norm_of_ae_le_one (n := n) (ν := ν) hν_meas hν_le
  refine MeasureTheory.Integrable.mono' hν_int
    (aestronglyMeasurable_dot_gaussianTestField (n := n) (ν := ν) hν_meas F) ?_
  filter_upwards [hν_le] with x hx
  have habs :
      |∑ i : Fin n, (ν x) i * (F x) i| ≤ l2Norm (n := n) (ν x) := by
    exact abs_sum_mul_le_l2Norm (n := n) (v := ν x) (w := F x) (F.l2Norm_le_one x)
  simpa [Real.norm_eq_abs] using habs

/-- For an a.e. strongly measurable field `ν` with `‖ν‖₂ = 1` a.e. on a regular finite measure `μ`,
and `ε > 0`, there is a test field `F` with `∫ ‖ν‖₂ dμ - ε ≤ ∫ ⟪ν, F⟫ dμ`. The proof
approximates `ν` in `L¹(μ)` by test fields and uses `⟪ν, F⟫ ≥ 1 - ‖ν - F‖₂`. -/
theorem exists_gaussianTestField_integral_dot_ge_integral_l2Norm_sub
    {μ : MeasureTheory.Measure (Fin n → ℝ)}
    [MeasureTheory.IsFiniteMeasure μ] [μ.Regular]
    (ν : (Fin n → ℝ) → (Fin n → ℝ))
    (hν_meas : MeasureTheory.AEStronglyMeasurable ν μ)
    (hν_le : ∀ᵐ x ∂μ, l2Norm (n := n) (ν x) ≤ 1)
    (hν_unit : ∀ᵐ x ∂μ, l2Norm (n := n) (ν x) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : GaussianTestField n,
      (∫ x, l2Norm (n := n) (ν x) ∂μ) - ε ≤
        ∫ x, (∑ i : Fin n, (ν x) i * (F x) i) ∂μ := by
  rcases GaussianTestField.exists_approx_l1_of_aestronglyMeasurable_l2Norm_le_one
    (n := n) (μ := μ) (ν := ν) hν_meas hν_le (ε := ε) hε with ⟨F, hFapprox⟩
  have hDotInt : MeasureTheory.Integrable
      (fun x : Fin n → ℝ => ∑ i : Fin n, (ν x) i * (F x) i) μ :=
    integrable_dot_gaussianTestField_of_ae_le_one (n := n) (ν := ν) hν_meas hν_le F
  have hDiffInt : MeasureTheory.Integrable (fun x => l2Norm (n := n) (ν x - F x)) μ :=
    integrable_l2Norm_sub_of_ae_le_one (n := n) (ν := ν) hν_meas hν_le F
  have hbase :
      (∫ x, l2Norm (n := n) (ν x) ∂μ) - (∫ x, l2Norm (n := n) (ν x - F x) ∂μ) ≤
        ∫ x, (∑ i : Fin n, (ν x) i * (F x) i) ∂μ :=
    integral_dot_gaussianTestField_ge_integral_l2Norm_sub_integral_l2NormSub (n := n)
      (ν := ν) (F := F) (hν_unit := hν_unit) (hDotInt := hDotInt) (hDiffInt := hDiffInt)
  have hstep :
      (∫ x, l2Norm (n := n) (ν x) ∂μ) - ε ≤
        (∫ x, l2Norm (n := n) (ν x) ∂μ) - (∫ x, l2Norm (n := n) (ν x - F x) ∂μ) := by
    linarith [hFapprox]
  exact ⟨F, le_trans hstep hbase⟩

theorem integral_l2Norm_eq_measure_univ_toReal_of_ae_eq_one
    {μ : MeasureTheory.Measure (Fin n → ℝ)}
    [MeasureTheory.IsFiniteMeasure μ]
    (ν : (Fin n → ℝ) → (Fin n → ℝ))
    (hν_unit : ∀ᵐ x ∂μ, l2Norm (n := n) (ν x) = 1) :
    (∫ x, l2Norm (n := n) (ν x) ∂μ) = (μ Set.univ).toReal := by
  have hν_eq_one :
      (fun x : Fin n → ℝ => l2Norm (n := n) (ν x)) =ᵐ[μ] (fun _ => (1 : ℝ)) := by
    filter_upwards [hν_unit] with x hx
    simp [hx]
  calc
    (∫ x, l2Norm (n := n) (ν x) ∂μ) = ∫ x, (1 : ℝ) ∂μ :=
      MeasureTheory.integral_congr_ae hν_eq_one
    _ = (μ Set.univ).toReal := by simp [MeasureTheory.Measure.real]

theorem exists_gaussianTestField_integral_dot_ge_measure_univ_sub
    {μ : MeasureTheory.Measure (Fin n → ℝ)}
    [MeasureTheory.IsFiniteMeasure μ] [μ.Regular]
    (ν : (Fin n → ℝ) → (Fin n → ℝ))
    (hν_meas : MeasureTheory.AEStronglyMeasurable ν μ)
    (hν_le : ∀ᵐ x ∂μ, l2Norm (n := n) (ν x) ≤ 1)
    (hν_unit : ∀ᵐ x ∂μ, l2Norm (n := n) (ν x) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : GaussianTestField n,
      (μ Set.univ).toReal - ε ≤
        ∫ x, (∑ i : Fin n, (ν x) i * (F x) i) ∂μ := by
  rcases exists_gaussianTestField_integral_dot_ge_integral_l2Norm_sub (n := n)
    (μ := μ) (ν := ν) (hν_meas := hν_meas) (hν_le := hν_le) (hν_unit := hν_unit) hε with
    ⟨F, hF⟩
  refine ⟨F, ?_⟩
  simpa [integral_l2Norm_eq_measure_univ_toReal_of_ae_eq_one (n := n) (μ := μ) (ν := ν) hν_unit]
    using hF

/-- For a measurable field `G` with `‖G‖₂ ∈ L¹(μ)` on a regular finite measure `μ`, and `ε > 0`,
there is a test field `F` with `∫ ‖G‖₂ dμ - ε ≤ ∫ ⟪G, F⟫ dμ`. The proof applies
`exists_gaussianTestField_integral_dot_ge_measure_univ_sub` to the unit field `G / ‖G‖₂` and
the measure `μ.withDensity ‖G‖₂`. -/
theorem exists_gaussianTestField_integral_dot_ge_integral_l2Norm_sub_of_integrable
    {μ : MeasureTheory.Measure (Fin n → ℝ)}
    [MeasureTheory.IsFiniteMeasure μ] [μ.Regular]
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (hG_meas : Measurable G)
    (hG_int : MeasureTheory.Integrable (fun x => l2Norm (n := n) (G x)) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : GaussianTestField n,
      (∫ x, l2Norm (n := n) (G x) ∂μ) - ε ≤
        ∫ x, (∑ i : Fin n, (G x) i * (F x) i) ∂μ := by
  let w : (Fin n → ℝ) → ENNReal := fun x => ENNReal.ofReal (l2Norm (n := n) (G x))
  let μw : MeasureTheory.Measure (Fin n → ℝ) := μ.withDensity w
  let ν : (Fin n → ℝ) → (Fin n → ℝ) := fun x => l2Unit (n := n) (G x)
  let : MeasureTheory.IsFiniteMeasure μw := by
    change MeasureTheory.IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (l2Norm (n := n) (G x))))
    refine MeasureTheory.isFiniteMeasure_withDensity_ofReal (μ := μ)
      (f := fun x => l2Norm (n := n) (G x)) ?_
    simpa using hG_int.hasFiniteIntegral
  have hw_meas : Measurable w := by
    change Measurable (ENNReal.ofReal ∘ (fun v => l2Norm (n := n) v) ∘ G)
    exact ENNReal.measurable_ofReal.comp ((measurable_l2Norm (n := n)).comp hG_meas)
  have hν_meas : MeasureTheory.AEStronglyMeasurable ν μw := by
    exact ((measurable_l2Unit (n := n)).comp hG_meas).aestronglyMeasurable
  have hν_le : ∀ᵐ x ∂μw, l2Norm (n := n) (ν x) ≤ 1 := by
    refine Filter.Eventually.of_forall ?_
    intro x
    exact l2Norm_l2Unit_le_one (n := n) (v := G x)
  have hν_unit : ∀ᵐ x ∂μw, l2Norm (n := n) (ν x) = 1 := by
    rw [MeasureTheory.ae_withDensity_iff hw_meas]
    refine Filter.Eventually.of_forall ?_
    intro x hxw
    have hx : l2Norm (n := n) (G x) ≠ 0 := by
      intro h0
      have : w x = 0 := by simp [w, h0]
      exact hxw this
    exact l2Norm_l2Unit_eq_one_of_ne_zero (n := n) (v := G x) hx
  rcases exists_gaussianTestField_integral_dot_ge_measure_univ_sub (n := n)
    (μ := μw) (ν := ν) (hν_meas := hν_meas) (hν_le := hν_le) (hν_unit := hν_unit)
    (ε := ε) hε with ⟨F, hF⟩
  refine ⟨F, ?_⟩
  have hw_lt_top : ∀ᵐ x ∂μ, w x < ⊤ := by
    refine Filter.Eventually.of_forall ?_
    intro x
    simp [w]
  have hIntNorm :
      (∫ x, l2Norm (n := n) (G x) ∂μ) = (μw Set.univ).toReal := by
    calc
      (∫ x, l2Norm (n := n) (G x) ∂μ)
          = ∫ x, (w x).toReal * (1 : ℝ) ∂μ := by simp [w, l2Norm]
      _ = ∫ x, (1 : ℝ) ∂μw := by
            symm
            exact ForMathlib.MeasureTheory.integral_withDensity_eq_integral_toReal_mul
              (μ := μ) (f := w) hw_meas hw_lt_top (g := fun _ => (1 : ℝ))
      _ = (μw Set.univ).toReal := by simp [MeasureTheory.Measure.real]
  have hDotEq :
      (∫ x, (∑ i : Fin n, (G x) i * (F x) i) ∂μ) =
        ∫ x, (∑ i : Fin n, (ν x) i * (F x) i) ∂μw := by
    have hpoint :
        (fun x => (w x).toReal * (∑ i : Fin n, (ν x) i * (F x) i)) =
          (fun x => ∑ i : Fin n, (G x) i * (F x) i) := by
      funext x
      by_cases hx : l2Norm (n := n) (G x) = 0
      · have hGi : ∀ i : Fin n, (G x) i = 0 := by
          intro i
          exact coord_eq_zero_of_l2Norm_eq_zero (n := n) hx i
        simp [w, ν, l2Unit, hx, hGi]
      · have hnorm_pos : 0 < l2Norm (n := n) (G x) := by
          exact lt_of_le_of_ne (by simp [l2Norm]) (Ne.symm hx)
        have hnorm_ne : l2Norm (n := n) (G x) ≠ 0 := hnorm_pos.ne'
        have htoReal :
            (w x).toReal = l2Norm (n := n) (G x) := by
          simp [w, ENNReal.toReal_ofReal, le_of_lt hnorm_pos]
        simp [htoReal, ν, l2Unit, hx, smul_eq_mul, Finset.mul_sum,
          mul_assoc, mul_left_comm, mul_comm]
    calc
      (∫ x, (∑ i : Fin n, (G x) i * (F x) i) ∂μ)
          = ∫ x, (w x).toReal * (∑ i : Fin n, (ν x) i * (F x) i) ∂μ := by simp [hpoint]
      _ = ∫ x, (∑ i : Fin n, (ν x) i * (F x) i) ∂μw := by
            simpa using
              (ForMathlib.MeasureTheory.integral_withDensity_eq_integral_toReal_mul
                (μ := μ) (f := w) hw_meas hw_lt_top
                (g := fun x => (∑ i : Fin n, (ν x) i * (F x) i))).symm
  calc
    (∫ x, l2Norm (n := n) (G x) ∂μ) - ε
        = (μw Set.univ).toReal - ε := by simp [hIntNorm]
    _ ≤ ∫ x, (∑ i : Fin n, (ν x) i * (F x) i) ∂μw := hF
    _ = ∫ x, (∑ i : Fin n, (G x) i * (F x) i) ∂μ := by
          simpa using hDotEq.symm

end BV

end
