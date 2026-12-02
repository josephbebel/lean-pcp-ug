import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Prod
open Finset

/-!
# Integrability of products of square-integrable and independent random variables

If `f²` and `g²` are integrable then so is `|f| |g|`; `f²` is integrable whenever `∫ f² > 0`;
a finite product of independent `L²` random variables is integrable and so is its square. These
are used in the `L²` identities of the Lindeberg replacement argument for the invariance
principle on the cube and Gaussian space (e.g. for `Boolean.Lindeberg.polySplitB`).
-/

namespace ForMathlib

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

/-- Integrability of product `|f| * |g|` when `f²` and `g²` are integrable.

Uses the algebraic inequality `2|f||g| ≤ f² + g²` (pointwise). -/
lemma integrable_abs_mul_of_sq_integrable
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {f g : Ω → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_sq_int : MeasureTheory.Integrable (fun ω => (f ω) ^ (2 : ℕ)) μ)
    (hg_sq_int : MeasureTheory.Integrable (fun ω => (g ω) ^ (2 : ℕ)) μ) :
    MeasureTheory.Integrable (fun ω => |f ω| * |g ω|) μ := by
  have h_prod_meas : MeasureTheory.AEStronglyMeasurable (fun ω => |f ω| * |g ω|) μ := by
    -- use `Measurable.norm` and rewrite `‖x‖ = |x|` for `ℝ`.
    change MeasureTheory.AEStronglyMeasurable
      ((fun ω => ‖f ω‖) * fun ω => ‖g ω‖) μ
    exact (hf_meas.norm.mul hg_meas.norm).aestronglyMeasurable
  exact MeasureTheory.Integrable.mono (hf_sq_int.add hg_sq_int) h_prod_meas (by
    filter_upwards with ω
    have h1 := sq_abs (f ω)
    have h2 := sq_abs (g ω)
    have h3 := sq_nonneg (|f ω| - |g ω|)
    have hfg_nonneg : 0 ≤ |f ω| * |g ω| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hsum_nonneg : 0 ≤ (f ω) ^ (2 : ℕ) + (g ω) ^ (2 : ℕ) := by
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    simp only [Real.norm_eq_abs, Pi.add_apply, abs_of_nonneg hfg_nonneg, abs_of_nonneg hsum_nonneg]
    nlinarith)

/-- Integrability of `f²` when `∫ f² = c > 0`.

This uses `MeasureTheory.integral_undef`: if `f²` is non-integrable, its integral is defined as `0`. -/
lemma integrable_sq_of_integral_pos
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {f : Ω → ℝ} {c : ℝ} (hc_pos : 0 < c) (h_eq : ∫ ω, (f ω) ^ (2 : ℕ) ∂μ = c) :
    MeasureTheory.Integrable (fun ω => (f ω) ^ (2 : ℕ)) μ := by
  by_contra h_not_int
  have h_zero := MeasureTheory.integral_undef h_not_int
  linarith

/-- Integrability of `(∏ i ∈ S, Z i)²` for independent `L²` random variables. -/
lemma integrable_sq_finset_prod_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    {n : ℕ} (Z : Fin n → Ω → ℝ)
    (hZ_indep : ProbabilityTheory.iIndepFun Z μ)
    (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_sq_int : ∀ i, MeasureTheory.Integrable (fun ω => (Z i ω) ^ (2 : ℕ)) μ)
    (S : Finset (Fin n)) :
    MeasureTheory.Integrable (fun ω => (∏ i ∈ S, Z i ω) ^ (2 : ℕ)) μ := by
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, one_pow]
      exact MeasureTheory.integrable_const 1
  | insert j t hj ih =>
      simp only [Finset.prod_insert hj]
      -- `(Z j * ∏ i∈t, Z i)² = Z j² * (∏ i∈t, Z i)²`
      have h_eq : ∀ ω, (Z j ω * ∏ i ∈ t, Z i ω) ^ (2 : ℕ) =
          (Z j ω) ^ (2 : ℕ) * (∏ i ∈ t, Z i ω) ^ (2 : ℕ) := by
        intro ω
        ring
      simp_rw [h_eq]
      -- `Z j` is independent from the product over `t`.
      have h_indep_prod : ProbabilityTheory.IndepFun (Z j) (fun ω => ∏ i ∈ t, Z i ω) μ := by
        have :
            (fun ω => ∏ i ∈ t, Z i ω) = ∏ i ∈ t, Z i := by
          ext ω
          simp only [Finset.prod_apply]
        rw [this]
        exact (ProbabilityTheory.iIndepFun.indepFun_finsetProd_of_notMem hZ_indep hZ_meas hj).symm
      -- squaring preserves independence
      have h_indep_sq :
          ProbabilityTheory.IndepFun (fun ω => (Z j ω) ^ (2 : ℕ))
            (fun ω => (∏ i ∈ t, Z i ω) ^ (2 : ℕ)) μ := by
        have h_sq_meas : Measurable (fun x : ℝ => x ^ (2 : ℕ)) := measurable_id.pow_const 2
        have hcomp := h_indep_prod.comp h_sq_meas h_sq_meas
        simpa only [Function.comp_def] using hcomp
      exact ProbabilityTheory.IndepFun.integrable_mul h_indep_sq (hZ_sq_int j) ih

/-- Integrability of finite products of independent `L²` random variables. -/
lemma integrable_finset_prod_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    {n : ℕ} (Z : Fin n → Ω → ℝ)
    (hZ_indep : ProbabilityTheory.iIndepFun Z μ)
    (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_sq_int : ∀ i, MeasureTheory.Integrable (fun ω => (Z i ω) ^ (2 : ℕ)) μ)
    (S : Finset (Fin n)) :
    MeasureTheory.Integrable (fun ω => ∏ i ∈ S, Z i ω) μ := by
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      exact MeasureTheory.integrable_const 1
  | insert j t hj ih =>
      simp only [Finset.prod_insert hj]
      have h1 : MeasureTheory.Integrable (fun ω => (Z j ω) ^ (2 : ℕ)) μ := hZ_sq_int j
      have h2 : MeasureTheory.Integrable (fun ω => (∏ i ∈ t, Z i ω) ^ (2 : ℕ)) μ :=
        integrable_sq_finset_prod_of_iIndepFun μ Z hZ_indep hZ_meas hZ_sq_int t
      have h_abs :
          MeasureTheory.Integrable (fun ω => |Z j ω| * |∏ i ∈ t, Z i ω|) μ :=
        integrable_abs_mul_of_sq_integrable μ (hZ_meas j)
          (Finset.measurable_prod _ (fun i _ => hZ_meas i)) h1 h2
      apply MeasureTheory.Integrable.mono h_abs
      · exact
          ((hZ_meas j).mul (Finset.measurable_prod _ (fun i _ => hZ_meas i))).aestronglyMeasurable
      · filter_upwards with ω
        simp only [Real.norm_eq_abs, abs_mul, abs_abs]
        exact le_refl _

end
