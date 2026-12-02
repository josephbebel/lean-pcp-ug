import Gaussian.NoiseStability.BorellDefs
import Gaussian.Measure.CauchySchwarz
import ForMathlib.Analysis.SpecialFunctions.SqrtBounds

/-!
# Gaussian distances between `[0, 1]`-valued functions

For measurable `[0, 1]`-valued `g, h`, the Gaussian `L¹` distance is at most the `L²` distance
(Hölder's inequality with exponents `2, 2`), and both are at most `1`. The file also records
`(∫ u)² ≤ ∫ u²` for `|u| ≤ 1` on a probability space.
-/

namespace Gaussian
open ForMathlib

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "γn" =>
  (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

/-- On a probability space, `(∫ f)² ≤ ∫ f²` for an a.e.-strongly measurable `f` with `|f| ≤ 1`
almost everywhere. -/
lemma sq_integral_le_integral_sq_of_abs_le_one_ae
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    [MeasureTheory.IsProbabilityMeasure μ]
    (f : α → ℝ)
    (hf_meas : MeasureTheory.AEStronglyMeasurable f μ)
    (hf_bdd : ∀ᵐ x ∂μ, |f x| ≤ 1) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, (f x) ^ 2 ∂μ := by
  have h_int : MeasureTheory.Integrable f μ := by
    refine MeasureTheory.Integrable.of_bound hf_meas 1 ?_
    simpa [Real.norm_eq_abs] using hf_bdd
  have h_int_sq : MeasureTheory.Integrable (fun x => (f x) ^ (2 : ℕ)) μ := by
    refine MeasureTheory.Integrable.of_bound ?_ 1 ?_
    · rw [show (fun x => (f x) ^ (2 : ℕ)) = f * f by
        funext x
        simp [pow_two]]
      exact hf_meas.mul hf_meas
    · filter_upwards [hf_bdd] with x hx
      have hsq : (f x) ^ (2 : ℕ) ≤ 1 := sq_le_one_of_abs_le_one_real hx
      have hnonneg : 0 ≤ (f x) ^ (2 : ℕ) := by positivity
      simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hsq
  exact sq_integral_le_integral_sq_of_isProbabilityMeasure μ f hf_meas h_int_sq

/-- On a probability space, `(∫ f)² ≤ ∫ f²` for a measurable `f` with `|f| ≤ 1` everywhere. -/
lemma sq_integral_le_integral_sq_of_abs_le_one
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    [MeasureTheory.IsProbabilityMeasure μ]
    (f : α → ℝ)
    (hf_meas : Measurable f)
    (hf_bdd : ∀ x, |f x| ≤ 1) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, (f x) ^ 2 ∂μ := by
  exact sq_integral_le_integral_sq_of_abs_le_one_ae μ f hf_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall hf_bdd)

/-- For measurable `[0,1]`-valued functions, the Gaussian `L¹` distance is at most the Gaussian
`L²` distance, by Hölder's inequality against the constant `1`. -/
lemma gaussianL1Distance'_le_gaussianL2Distance'_of_range01_aux
    (g h : (Fin n → ℝ) → ℝ)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hh01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hg_meas : Measurable g) (hh_meas : Measurable h) :
    gaussianL1Distance' n g h ≤ gaussianL2Distance' n g h := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h_nonneg : 0 ≤ᵐ[γn] fun x => |g x - h x| := by
    filter_upwards with x
    exact abs_nonneg _
  have h_one_nonneg : 0 ≤ᵐ[γn] fun _x : Fin n → ℝ => (1 : ℝ) := by
    filter_upwards with _x
    exact zero_le_one
  have h_memLp_abs : MeasureTheory.MemLp (fun x => |g x - h x|) (ENNReal.ofReal 2) γn := by
    have h_bdd : ∀ᵐ x ∂γn, |g x - h x| ≤ 1 := by
      filter_upwards with x
      exact abs_sub_le_one_of_zero_le_le_one (hg01 x).1 (hg01 x).2 (hh01 x).1 (hh01 x).2
    refine MeasureTheory.MemLp.of_bound ?_ 1 ?_
    · have hsub : MeasureTheory.AEStronglyMeasurable (fun x => g x - h x) γn :=
        (hg_meas.aestronglyMeasurable.sub hh_meas.aestronglyMeasurable)
      simpa [Real.norm_eq_abs] using (MeasureTheory.AEStronglyMeasurable.norm hsub)
    · simpa using h_bdd
  have h_memLp_one : MeasureTheory.MemLp (fun _x : Fin n → ℝ => (1 : ℝ)) (ENNReal.ofReal 2) γn := by
    have : MeasureTheory.IsFiniteMeasure γn := inferInstance
    simpa using (MeasureTheory.memLp_const (μ := γn) (p := ENNReal.ofReal 2) (c := (1 : ℝ)))
  have h_holder :=
    MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := γn) (p := 2) (q := 2) hpq
      h_nonneg h_one_nonneg h_memLp_abs h_memLp_one
  have h_one_int : (∫ _x : Fin n → ℝ, (1 : ℝ) ^ (2 : ℝ) ∂γn) = 1 := by
    simp [MeasureTheory.integral_const, MeasureTheory.probReal_univ]
  have h_abs_sq :
      (∫ x : Fin n → ℝ, |g x - h x| ^ (2 : ℝ) ∂γn) =
        ∫ x : Fin n → ℝ, (g x - h x) ^ 2 ∂γn := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    simp
  have hle : (∫ x : Fin n → ℝ, |g x - h x| ∂γn) ≤
      (∫ x : Fin n → ℝ, (g x - h x) ^ 2 ∂γn) ^ (1 / (2 : ℝ)) := by
    simpa [mul_one, h_one_int, h_abs_sq] using h_holder
  simpa [gaussianL1Distance', gaussianL2Distance', Real.sqrt_eq_rpow] using hle

/-- For measurable `[0,1]`-valued functions, the Gaussian `L¹` distance is at most the Gaussian
`L²` distance. -/
lemma gaussianL1Distance'_le_gaussianL2Distance'_of_range01
    (g h : (Fin n → ℝ) → ℝ)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hh01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hg_meas : Measurable g) (hh_meas : Measurable h) :
    gaussianL1Distance' n g h ≤ gaussianL2Distance' n g h := by
  exact gaussianL1Distance'_le_gaussianL2Distance'_of_range01_aux g h hg01 hh01 hg_meas hh_meas

/-- For measurable `[0,1]`-valued functions, the Gaussian `L²` distance is at most `1`. -/
lemma gaussianL2Distance'_le_one_of_range01_aux
    (g h : (Fin n → ℝ) → ℝ)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hh01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hg_meas : Measurable g) (hh_meas : Measurable h) :
    gaussianL2Distance' n g h ≤ 1 := by
  have h_intg : MeasureTheory.Integrable (fun x : Fin n → ℝ => (g x - h x) ^ 2) γn := by
    refine MeasureTheory.Integrable.of_bound ?_ (1 : ℝ) ?_
    · have hmeas : Measurable fun x => (g x - h x) ^ 2 := by
        simpa using (hg_meas.sub hh_meas).pow_const (2 : ℕ)
      exact hmeas.aestronglyMeasurable
    · refine Filter.Eventually.of_forall ?_
      intro x
      have habs : |g x - h x| ≤ 1 :=
        abs_sub_le_one_of_zero_le_le_one (hg01 x).1 (hg01 x).2 (hh01 x).1 (hh01 x).2
      have : (g x - h x) ^ 2 ≤ 1 :=
        sq_le_one_of_abs_le_one_real habs
      have hnonneg : 0 ≤ (g x - h x) ^ 2 := by positivity
      simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using this
  have hmono :
      (∫ x : Fin n → ℝ, (g x - h x) ^ 2 ∂γn) ≤ ∫ _x : Fin n → ℝ, (1 : ℝ) ∂γn := by
    refine MeasureTheory.integral_mono h_intg (MeasureTheory.integrable_const 1) ?_
    intro x
    exact sq_le_one_of_abs_le_one_real
      (abs_sub_le_one_of_zero_le_le_one (hg01 x).1 (hg01 x).2 (hh01 x).1 (hh01 x).2)
  have h_int_le_one :
      (∫ x : Fin n → ℝ, (g x - h x) ^ 2 ∂γn) ≤ 1 := by
    simpa [MeasureTheory.integral_const, MeasureTheory.probReal_univ] using hmono
  have h0 : 0 ≤ ∫ x : Fin n → ℝ, (g x - h x) ^ 2 ∂γn :=
    MeasureTheory.integral_nonneg (fun x => sq_nonneg _)
  have : Real.sqrt (∫ x : Fin n → ℝ, (g x - h x) ^ 2 ∂γn) ≤ 1 := by
    exact sqrt_le_one_of_nonneg_of_le_one h0 h_int_le_one
  simpa [gaussianL2Distance'] using this

/-- For measurable `[0,1]`-valued functions, the Gaussian `L²` distance is at most `1`. -/
lemma gaussianL2Distance'_le_one_of_range01
    (g h : (Fin n → ℝ) → ℝ)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hh01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hg_meas : Measurable g) (hh_meas : Measurable h) :
    gaussianL2Distance' n g h ≤ 1 := by
  exact gaussianL2Distance'_le_one_of_range01_aux g h hg01 hh01 hg_meas hh_meas

/-- For measurable `[0,1]`-valued functions, the Gaussian `L¹` distance is at most `1`. -/
lemma gaussianL1Distance'_le_one_of_range01_aux
    (g h : (Fin n → ℝ) → ℝ)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hh01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hg_meas : Measurable g) (hh_meas : Measurable h) :
    gaussianL1Distance' n g h ≤ 1 := by
  exact le_trans
    (gaussianL1Distance'_le_gaussianL2Distance'_of_range01_aux g h hg01 hh01 hg_meas hh_meas)
    (gaussianL2Distance'_le_one_of_range01_aux g h hg01 hh01 hg_meas hh_meas)

/-- For measurable `[0,1]`-valued functions, the Gaussian `L¹` distance is at most `1`. -/
lemma gaussianL1Distance'_le_one_of_range01
    (g h : (Fin n → ℝ) → ℝ)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hh01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hg_meas : Measurable g) (hh_meas : Measurable h) :
    gaussianL1Distance' n g h ≤ 1 := by
  exact gaussianL1Distance'_le_one_of_range01_aux g h hg01 hh01 hg_meas hh_meas

end

end Gaussian
