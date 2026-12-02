import Gaussian.Borell.BivariateIBP.Differentiability
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-! # Differentiability of the swapped CDF arguments

Here `v_t t f = Φ⁻¹ ∘ P_t f` is the Gaussian quantile of the Ornstein–Uhlenbeck evolution of `f`
and `σ = √(1 - ρ²)`. This file proves differentiability, in each variable separately, of the CDF
argument `(v_t t f x - ρ * v_t t g y) / σ` that appears in `borell_IBP_term2`, and of `Φ` applied
to it. The argument `(v_t t g y - ρ * v_t t f x) / σ` of `borell_IBP_term1` is handled in
`Gaussian.Borell.BivariateIBP.Differentiability`; the lemmas here are its counterparts with the
roles of `x` and `y` exchanged.
-/

/-- Differentiability of the inner argument `x ↦ (v_t t f x - ρ * v_val) / σ` (swapped version). -/
lemma differentiable_cdf_inner_arg_x' {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t ρ v_val : ℝ)
    (x : Fin n → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hρ : |ρ| < 1) :
    let σ := Real.sqrt (1 - ρ^2)
    DifferentiableAt ℝ (fun x' => (v_t t f x' - ρ * v_val) / σ) x := by
  intro σ
  have hv_diff : DifferentiableAt ℝ (v_t t f) x := by
    have hf_meas : Measurable f := hf_smooth.continuous.measurable
    have hf_growth := bounded_has_poly_growth f hf
    have hPt_diff : DifferentiableAt ℝ (ornsteinUhlenbeck' n t f) x :=
      ornsteinUhlenbeck'_differentiable f t x ht hf_smooth hf_growth hf_grad_growth
    have hPt_pos : 0 < ornsteinUhlenbeck' n t f x :=
      ornsteinUhlenbeck'_pos (fun y => (hf_interior y).1) (fun y => (hf y).2) hf_meas
    have hPt_lt1 : ornsteinUhlenbeck' n t f x < 1 :=
      ornsteinUhlenbeck'_lt_one (fun y => (hf_interior y).2) (fun y => (hf y).1) hf_meas
    have h_quant_diff : DifferentiableAt ℝ stdNormalQuantile (ornsteinUhlenbeck' n t f x) :=
      (stdNormalQuantile_hasDerivAt hPt_pos hPt_lt1).differentiableAt
    change DifferentiableAt ℝ (stdNormalQuantile ∘ ornsteinUhlenbeck' n t f) x
    exact h_quant_diff.comp x hPt_diff
  have hconst : DifferentiableAt ℝ (fun _ : Fin n → ℝ => ρ * v_val) x :=
    differentiableAt_const _
  have h_sub : DifferentiableAt ℝ (fun x' => v_t t f x' - ρ * v_val) x := hv_diff.sub hconst
  have hσ_ne : σ ≠ 0 := by
    simp only [σ]
    apply ne_of_gt
    apply Real.sqrt_pos_of_pos
    have hρ_sq : ρ^2 < 1 := (sq_lt_one_iff_abs_lt_one ρ).mpr hρ
    linarith
  have h_as_smul : (fun x' => (v_t t f x' - ρ * v_val) / σ) =
      fun x' => σ⁻¹ * (v_t t f x' - ρ * v_val) := by ext x'; ring
  simpa [h_as_smul] using h_sub.const_mul σ⁻¹

/-- Differentiability of `x ↦ Φ((v_t t f x - ρ * v_val) / σ)` (swapped version). -/
lemma differentiable_cdf_of_v_t_x' {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (y : Fin n → ℝ) (x : Fin n → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hρ : |ρ| < 1) :
    let σ := Real.sqrt (1 - ρ^2)
    DifferentiableAt ℝ (fun x' => stdNormalCDF ((v_t t f x' - ρ * v_t t g y) / σ)) x := by
  intro σ
  have h_inner_diff := differentiable_cdf_inner_arg_x' f t ρ (v_t t g y) x hf hf_interior ht hf_smooth
    hf_grad_growth hρ
  apply DifferentiableAt.comp
  · exact (stdNormalCDF_hasDerivAt _).differentiableAt
  · exact h_inner_diff

/-- Differentiability of the inner argument `y ↦ (v_val - ρ * v_t t g y) / σ` (swapped version). -/
lemma differentiable_cdf_inner_arg_y' {n : ℕ} (g : (Fin n → ℝ) → ℝ) (t ρ v_val : ℝ)
    (y : Fin n → ℝ)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (ht : 0 < t)
    (hg_smooth : ContDiff ℝ 2 g)
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (hρ : |ρ| < 1) :
    let σ := Real.sqrt (1 - ρ^2)
    DifferentiableAt ℝ (fun y' => (v_val - ρ * v_t t g y') / σ) y := by
  intro σ
  have hw_diff : DifferentiableAt ℝ (v_t t g) y := by
    have hg_meas : Measurable g := hg_smooth.continuous.measurable
    have hg_growth := bounded_has_poly_growth g hg
    have hPt_diff : DifferentiableAt ℝ (ornsteinUhlenbeck' n t g) y :=
      ornsteinUhlenbeck'_differentiable g t y ht hg_smooth hg_growth hg_grad_growth
    have hPt_pos : 0 < ornsteinUhlenbeck' n t g y :=
      ornsteinUhlenbeck'_pos (fun z => (hg_interior z).1) (fun z => (hg z).2) hg_meas
    have hPt_lt1 : ornsteinUhlenbeck' n t g y < 1 :=
      ornsteinUhlenbeck'_lt_one (fun z => (hg_interior z).2) (fun z => (hg z).1) hg_meas
    have h_quant_diff : DifferentiableAt ℝ stdNormalQuantile (ornsteinUhlenbeck' n t g y) :=
      (stdNormalQuantile_hasDerivAt hPt_pos hPt_lt1).differentiableAt
    change DifferentiableAt ℝ (stdNormalQuantile ∘ ornsteinUhlenbeck' n t g) y
    exact h_quant_diff.comp y hPt_diff
  have hconst : DifferentiableAt ℝ (fun _ : Fin n → ℝ => v_val) y :=
    differentiableAt_const _
  have hmul : DifferentiableAt ℝ (fun y' => ρ * v_t t g y') y := hw_diff.const_mul ρ
  have h_sub : DifferentiableAt ℝ (fun y' => v_val - ρ * v_t t g y') y := hconst.sub hmul
  have hσ_ne : σ ≠ 0 := by
    simp only [σ]
    apply ne_of_gt
    apply Real.sqrt_pos_of_pos
    have hρ_sq : ρ^2 < 1 := (sq_lt_one_iff_abs_lt_one ρ).mpr hρ
    linarith
  have h_as_smul : (fun y' => (v_val - ρ * v_t t g y') / σ) =
      fun y' => σ⁻¹ * (v_val - ρ * v_t t g y') := by ext y'; ring
  simpa [h_as_smul] using h_sub.const_mul σ⁻¹

/-- Differentiability of `y ↦ Φ((v_val - ρ * v_t t g y) / σ)` (swapped version). -/
lemma differentiable_cdf_of_v_t_y' {n : ℕ} (g : (Fin n → ℝ) → ℝ) (t ρ v_val : ℝ)
    (y : Fin n → ℝ)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (ht : 0 < t)
    (hg_smooth : ContDiff ℝ 2 g)
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (hρ : |ρ| < 1) :
    let σ := Real.sqrt (1 - ρ^2)
    DifferentiableAt ℝ (fun y' => stdNormalCDF ((v_val - ρ * v_t t g y') / σ)) y := by
  intro σ
  have h_inner_diff := differentiable_cdf_inner_arg_y' g t ρ v_val y hg hg_interior ht hg_smooth
    hg_grad_growth hρ
  apply DifferentiableAt.comp
  · exact (stdNormalCDF_hasDerivAt _).differentiableAt
  · exact h_inner_diff


end Gaussian
