import Gaussian.Borell.RtDeriv.HessianGrowth
import Gaussian.Borell.RtDeriv.GradientContinuity
import Gaussian.Borell.RtDeriv.HessianContinuity
import Gaussian.Borell.RtDeriv.VtContinuity
import Gaussian.Borell.RtDeriv.IntegrabilityHelpers
import Gaussian.Borell.RtDeriv.MeasurabilityHelpers

/-!
# Integrability of the generator terms in `dR_t/dt`

The drift terms `∑ᵢ xᵢ Φ((w-ρv)/σ) ∂ᵢ(P_t f)` and Laplacian terms `∑ᵢ Φ((w-ρv)/σ) ∂ᵢᵢ(P_t f)`,
and their `y`-analogues for `g`, are integrable against the product bivariate Gaussian measure.
These are the integrability hypotheses for splitting `E[Φ(·) L(P_t f)]` before integrating by
parts.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-- Integrability of the drift term: if `∇(P_t f)` grows polynomially, then
`xy ↦ -∑ᵢ xᵢ Φ((w - ρv)/σ) ∂ᵢ(P_t f)(x)` is integrable against the `n`-fold bivariate Gaussian
`μ_ρ`, where `v = v_t t f (x)`, `w = v_t t g (y)` and `σ = √(1 - ρ²)`.

The integrand is bounded by a polynomial in `S = ∑ⱼ (|xⱼ| + |yⱼ|)`, using `|xᵢ| ≤ S` and
`0 ≤ Φ ≤ 1`, and `integrable_polynomial_bivariateGaussian` applies. -/
lemma drift_term_integrable {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hg_smooth : ContDiff ℝ 2 g)
    (hf_meas : Measurable f)
    (hg_meas : Measurable g)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hPt_grad_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x i, ‖gradient' (ornsteinUhlenbeck' n t f) x i‖ ≤ C * (1 + ‖x‖^m)) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
    let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
    let σ := Real.sqrt (1 - ρ^2)
    let v := fun xy => v_t t f (x_coords xy)
    let w := fun xy => v_t t g (y_coords xy)
    MeasureTheory.Integrable (fun xy => -∑ i, (x_coords xy) i *
      stdNormalCDF ((w xy - ρ * v xy) / σ) *
      gradient' (ornsteinUhlenbeck' n t f) (x_coords xy) i) μn := by
  intro μn x_coords y_coords σ v w
  -- `|xᵢ| ≤ S`, `Φ ≤ 1` and `|∂ᵢ(P_t f)(x)| ≤ C (1 + ‖x‖^m)`, so the integrand is bounded by a
  -- polynomial in `S`
  obtain ⟨C, m, hC, hm, hbound⟩ := hPt_grad_bound

  let S := bivariateNormSum (n := n)
  have hS_nn : ∀ xy, 0 ≤ S xy := bivariateNormSum_nonneg
  have h_xi_le_S : ∀ xy i, |(x_coords xy) i| ≤ S xy := x_coord_abs_le_bivariateNormSum
  have h_x_norm_le_S : ∀ xy, ‖x_coords xy‖ ≤ S xy := x_coords_norm_le_bivariateNormSum

  -- each summand is at most `S · 1 · C (1 + S^m)`
  have h_summand_bound : ∀ xy i, ‖(x_coords xy) i * stdNormalCDF ((w xy - ρ * v xy) / σ) *
      gradient' (ornsteinUhlenbeck' n t f) (x_coords xy) i‖ ≤
      (S xy) * C * (1 + (S xy)^m) := fun xy i => by
    have h1 : ‖(x_coords xy) i‖ ≤ S xy := by rw [Real.norm_eq_abs]; exact h_xi_le_S xy i
    have h2 : ‖stdNormalCDF ((w xy - ρ * v xy) / σ)‖ ≤ 1 := norm_stdNormalCDF_le_one _
    have h3 : ‖gradient' (ornsteinUhlenbeck' n t f) (x_coords xy) i‖ ≤ C * (1 + ‖x_coords xy‖^m) :=
      hbound (x_coords xy) i
    have h4 : ‖x_coords xy‖^m ≤ (S xy)^m := Real.rpow_le_rpow (norm_nonneg _) (h_x_norm_le_S xy) hm
    have h5 : C * (1 + ‖x_coords xy‖^m) ≤ C * (1 + (S xy)^m) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hC); linarith
    calc ‖(x_coords xy) i * stdNormalCDF _ * gradient' (ornsteinUhlenbeck' n t f) (x_coords xy) i‖
        ≤ ‖(x_coords xy) i‖ * ‖stdNormalCDF _‖ * ‖gradient' (ornsteinUhlenbeck' n t f) (x_coords xy) i‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ (S xy) * 1 * (C * (1 + (S xy)^m)) := by
          apply mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (hS_nn xy))
          · exact le_trans h3 h5
          · exact norm_nonneg _
          · apply mul_nonneg (hS_nn xy) (by norm_num)
      _ = (S xy) * C * (1 + (S xy)^m) := by ring

  have h_sum_bound : ∀ xy, ‖∑ i, (x_coords xy) i * stdNormalCDF ((w xy - ρ * v xy) / σ) *
      gradient' (ornsteinUhlenbeck' n t f) (x_coords xy) i‖ ≤
      (Fintype.card (Fin n) : ℝ) * (S xy) * C * (1 + (S xy)^m) := fun xy => by
    have h := norm_sum_le_card_mul _ _ (h_summand_bound xy)
    calc ‖∑ i, _‖ ≤ _ := h
      _ = (Fintype.card (Fin n) : ℝ) * (S xy) * C * (1 + (S xy)^m) := by ring

  -- `n S C (1 + S^m) ≤ C' (1 + S^(m+1))` (`drift_bound_upgrade`)
  let m' := m + 1
  have hm'_nn : 0 ≤ m' := by simp [m']; linarith
  let C' := (Fintype.card (Fin n) : ℝ) * C * 4

  have h_final_bound : ∀ xy, ‖-∑ i, (x_coords xy) i * stdNormalCDF ((w xy - ρ * v xy) / σ) *
      gradient' (ornsteinUhlenbeck' n t f) (x_coords xy) i‖ ≤ C' * (1 + (S xy)^m') := fun xy => by
    rw [norm_neg]
    calc ‖∑ i, _‖ ≤ (Fintype.card (Fin n) : ℝ) * (S xy) * C * (1 + (S xy)^m) := h_sum_bound xy
      _ ≤ C' * (1 + (S xy)^m') := drift_bound_upgrade (Fintype.card (Fin n)) (hS_nn xy) hC hm

  have h_poly := integrable_polynomial_bivariateGaussian (n := n) ρ hρ C' m' hm'_nn
  apply MeasureTheory.Integrable.mono' h_poly
  · exact drift_term_aestronglyMeasurable hf hg hf_interior hg_interior ht hf_smooth hg_smooth
      hf_meas hg_meas hf_grad_growth _
  · filter_upwards with xy
    simp only [S] at h_final_bound
    exact h_final_bound xy

/-- Integrability of the Laplacian term: if the Hessian of `P_t f` grows polynomially, then
`xy ↦ ∑ᵢ Φ((w - ρv)/σ) ∂ᵢ∂ᵢ(P_t f)(x)` is integrable against the `n`-fold bivariate Gaussian
`μ_ρ` (notation as in `drift_term_integrable`), since `0 ≤ Φ ≤ 1`. -/
lemma laplacian_term_integrable {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 3 f)
    (hg_smooth : ContDiff ℝ 2 g)
    (hf_meas : Measurable f)
    (hg_meas : Measurable g)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i j y, ‖gradient' (fun x => gradient' f x i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hPt_hess_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x i j, ‖gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) x j‖ ≤ C * (1 + ‖x‖^m)) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
    let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
    let σ := Real.sqrt (1 - ρ^2)
    let v := fun xy => v_t t f (x_coords xy)
    let w := fun xy => v_t t g (y_coords xy)
    MeasureTheory.Integrable (fun xy => ∑ i, stdNormalCDF ((w xy - ρ * v xy) / σ) *
      gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) (x_coords xy) i) μn := by
  intro μn x_coords y_coords σ v w
  -- `|Φ(·)| ≤ 1` and `|∂ᵢ∂ᵢ(P_t f)(x)| ≤ C (1 + ‖x‖^m)`
  obtain ⟨C, m, hC, hm, hbound⟩ := hPt_hess_bound

  let S := bivariateNormSum (n := n)
  have hS_nn : ∀ xy, 0 ≤ S xy := bivariateNormSum_nonneg
  have h_x_norm_le_S : ∀ xy, ‖x_coords xy‖ ≤ S xy := x_coords_norm_le_bivariateNormSum

  have h_summand_bound : ∀ xy i, ‖stdNormalCDF ((w xy - ρ * v xy) / σ) *
      gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) (x_coords xy) i‖ ≤
      C * (1 + (S xy)^m) := fun xy i => by
    have h_cdf : ‖stdNormalCDF ((w xy - ρ * v xy) / σ)‖ ≤ 1 := norm_stdNormalCDF_le_one _
    have h_hess : ‖gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) (x_coords xy) i‖ ≤
        C * (1 + ‖x_coords xy‖^m) := hbound (x_coords xy) i i
    have h_x_bound : ‖x_coords xy‖^m ≤ (S xy)^m :=
      Real.rpow_le_rpow (norm_nonneg _) (h_x_norm_le_S xy) hm
    calc ‖stdNormalCDF _ * gradient' _ (x_coords xy) i‖
        ≤ ‖stdNormalCDF _‖ * ‖gradient' _ (x_coords xy) i‖ := norm_mul_le _ _
      _ ≤ 1 * (C * (1 + ‖x_coords xy‖^m)) := mul_le_mul h_cdf h_hess (norm_nonneg _) (by norm_num)
      _ ≤ 1 * (C * (1 + (S xy)^m)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC); linarith
      _ = C * (1 + (S xy)^m) := one_mul _

  have h_sum_bound : ∀ xy, ‖∑ i, stdNormalCDF ((w xy - ρ * v xy) / σ) *
      gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) (x_coords xy) i‖ ≤
      (Fintype.card (Fin n) : ℝ) * (C * (1 + (S xy)^m)) := fun xy =>
    norm_sum_le_card_mul _ _ (h_summand_bound xy)

  -- `n C (1 + S^m) ≤ C' (1 + S^m)` (`laplacian_bound_upgrade`)
  let C' := max 1 (Fintype.card (Fin n) : ℝ) * C
  have hC'_pos : 0 < C' := laplacian_C'_pos (Fintype.card (Fin n)) hC

  have h_final_bound : ∀ xy, ‖∑ i, stdNormalCDF ((w xy - ρ * v xy) / σ) *
      gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) (x_coords xy) i‖ ≤
      C' * (1 + (S xy)^m) := fun xy => by
    calc ‖∑ i, _‖ ≤ (Fintype.card (Fin n) : ℝ) * (C * (1 + (S xy)^m)) := h_sum_bound xy
      _ = (Fintype.card (Fin n) : ℝ) * C * (1 + (S xy)^m) := by ring
      _ ≤ C' * (1 + (S xy)^m) := laplacian_bound_upgrade (Fintype.card (Fin n)) (hS_nn xy) hC hm

  have h_poly := integrable_polynomial_bivariateGaussian (n := n) ρ hρ C' m hm
  apply MeasureTheory.Integrable.mono' h_poly
  · exact laplacian_term_aestronglyMeasurable hf hg hf_interior hg_interior ht hf_smooth hg_smooth
      hf_meas hg_meas hf_grad_growth hf_hess_growth _
  · filter_upwards with xy
    simp only [S] at h_final_bound
    exact h_final_bound xy

/-- The `y`-coordinate version of `drift_term_integrable`: if `∇(P_t g)` grows polynomially, then
`xy ↦ -∑ᵢ yᵢ Φ((v - ρw)/σ) ∂ᵢ(P_t g)(y)` is integrable against `μ_ρ`. -/
lemma drift_term_integrable_g {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hg_smooth : ContDiff ℝ 2 g)
    (hf_meas : Measurable f)
    (hg_meas : Measurable g)
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (hPtg_grad_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ y i, ‖gradient' (ornsteinUhlenbeck' n t g) y i‖ ≤ C * (1 + ‖y‖^m)) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
    let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
    let σ := Real.sqrt (1 - ρ^2)
    let v := fun xy => v_t t f (x_coords xy)
    let w := fun xy => v_t t g (y_coords xy)
    MeasureTheory.Integrable (fun xy => -∑ i, (y_coords xy) i *
      stdNormalCDF ((v xy - ρ * w xy) / σ) *
      gradient' (ornsteinUhlenbeck' n t g) (y_coords xy) i) μn := by
  intro μn x_coords y_coords σ v w
  obtain ⟨C, m, hC, hm, hbound⟩ := hPtg_grad_bound

  let S := bivariateNormSum (n := n)
  have hS_nn : ∀ xy, 0 ≤ S xy := bivariateNormSum_nonneg
  have h_yi_le_S : ∀ xy i, |(y_coords xy) i| ≤ S xy := y_coord_abs_le_bivariateNormSum
  have h_y_norm_le_S : ∀ xy, ‖y_coords xy‖ ≤ S xy := y_coords_norm_le_bivariateNormSum

  have h_summand_bound : ∀ xy i, ‖(y_coords xy) i * stdNormalCDF ((v xy - ρ * w xy) / σ) *
      gradient' (ornsteinUhlenbeck' n t g) (y_coords xy) i‖ ≤
      (S xy) * C * (1 + (S xy)^m) := fun xy i => by
    have h1 : ‖(y_coords xy) i‖ ≤ S xy := by rw [Real.norm_eq_abs]; exact h_yi_le_S xy i
    have h2 : ‖stdNormalCDF ((v xy - ρ * w xy) / σ)‖ ≤ 1 := norm_stdNormalCDF_le_one _
    have h3 : ‖gradient' (ornsteinUhlenbeck' n t g) (y_coords xy) i‖ ≤ C * (1 + ‖y_coords xy‖^m) :=
      hbound (y_coords xy) i
    have h4 : ‖y_coords xy‖^m ≤ (S xy)^m := Real.rpow_le_rpow (norm_nonneg _) (h_y_norm_le_S xy) hm
    have h5 : C * (1 + ‖y_coords xy‖^m) ≤ C * (1 + (S xy)^m) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hC); linarith
    calc ‖(y_coords xy) i * stdNormalCDF _ * gradient' (ornsteinUhlenbeck' n t g) (y_coords xy) i‖
        ≤ ‖(y_coords xy) i‖ * ‖stdNormalCDF _‖ * ‖gradient' (ornsteinUhlenbeck' n t g) (y_coords xy) i‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ (S xy) * 1 * (C * (1 + (S xy)^m)) := by
          apply mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (hS_nn xy))
          · exact le_trans h3 h5
          · exact norm_nonneg _
          · apply mul_nonneg (hS_nn xy) (by norm_num)
      _ = (S xy) * C * (1 + (S xy)^m) := by ring

  have h_sum_bound : ∀ xy, ‖∑ i, (y_coords xy) i * stdNormalCDF ((v xy - ρ * w xy) / σ) *
      gradient' (ornsteinUhlenbeck' n t g) (y_coords xy) i‖ ≤
      (Fintype.card (Fin n) : ℝ) * (S xy) * C * (1 + (S xy)^m) := fun xy => by
    have h := norm_sum_le_card_mul _ _ (h_summand_bound xy)
    calc ‖∑ i, _‖ ≤ _ := h
      _ = (Fintype.card (Fin n) : ℝ) * (S xy) * C * (1 + (S xy)^m) := by ring

  -- `drift_bound_upgrade`
  let m' := m + 1
  have hm'_nn : 0 ≤ m' := by simp [m']; linarith
  let C' := (Fintype.card (Fin n) : ℝ) * C * 4

  have h_final_bound : ∀ xy, ‖-∑ i, (y_coords xy) i * stdNormalCDF ((v xy - ρ * w xy) / σ) *
      gradient' (ornsteinUhlenbeck' n t g) (y_coords xy) i‖ ≤ C' * (1 + (S xy)^m') := fun xy => by
    rw [norm_neg]
    calc ‖∑ i, _‖ ≤ (Fintype.card (Fin n) : ℝ) * (S xy) * C * (1 + (S xy)^m) := h_sum_bound xy
      _ ≤ C' * (1 + (S xy)^m') := drift_bound_upgrade (Fintype.card (Fin n)) (hS_nn xy) hC hm

  have h_poly := integrable_polynomial_bivariateGaussian (n := n) ρ hρ C' m' hm'_nn
  apply MeasureTheory.Integrable.mono' h_poly
  · exact drift_term_g_aestronglyMeasurable hf hg hf_interior hg_interior ht hf_smooth hg_smooth
      hf_meas hg_meas hg_grad_growth _
  · filter_upwards with xy
    simp only [S] at h_final_bound
    exact h_final_bound xy

/-- The `y`-coordinate version of `laplacian_term_integrable`: if the Hessian of `P_t g` grows
polynomially, then `xy ↦ ∑ᵢ Φ((v - ρw)/σ) ∂ᵢ∂ᵢ(P_t g)(y)` is integrable against `μ_ρ`. -/
lemma laplacian_term_integrable_g {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hg_smooth : ContDiff ℝ 3 g)
    (hf_meas : Measurable f)
    (hg_meas : Measurable g)
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i j y, ‖gradient' (fun x => gradient' g x i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hPtg_hess_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ y i j, ‖gradient' (fun z => gradient' (ornsteinUhlenbeck' n t g) z i) y j‖ ≤ C * (1 + ‖y‖^m)) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
    let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
    let σ := Real.sqrt (1 - ρ^2)
    let v := fun xy => v_t t f (x_coords xy)
    let w := fun xy => v_t t g (y_coords xy)
    MeasureTheory.Integrable (fun xy => ∑ i, stdNormalCDF ((v xy - ρ * w xy) / σ) *
      gradient' (fun z => gradient' (ornsteinUhlenbeck' n t g) z i) (y_coords xy) i) μn := by
  intro μn x_coords y_coords σ v w
  obtain ⟨C, m, hC, hm, hbound⟩ := hPtg_hess_bound

  let S := bivariateNormSum (n := n)
  have hS_nn : ∀ xy, 0 ≤ S xy := bivariateNormSum_nonneg
  have h_y_norm_le_S : ∀ xy, ‖y_coords xy‖ ≤ S xy := y_coords_norm_le_bivariateNormSum

  have h_summand_bound : ∀ xy i, ‖stdNormalCDF ((v xy - ρ * w xy) / σ) *
      gradient' (fun z => gradient' (ornsteinUhlenbeck' n t g) z i) (y_coords xy) i‖ ≤
      C * (1 + (S xy)^m) := fun xy i => by
    have h_cdf : ‖stdNormalCDF ((v xy - ρ * w xy) / σ)‖ ≤ 1 := norm_stdNormalCDF_le_one _
    have h_hess : ‖gradient' (fun z => gradient' (ornsteinUhlenbeck' n t g) z i) (y_coords xy) i‖ ≤
        C * (1 + ‖y_coords xy‖^m) := hbound (y_coords xy) i i
    have h_y_bound : ‖y_coords xy‖^m ≤ (S xy)^m := Real.rpow_le_rpow (norm_nonneg _) (h_y_norm_le_S xy) hm
    calc ‖stdNormalCDF _ * gradient' _ (y_coords xy) i‖
        ≤ ‖stdNormalCDF _‖ * ‖gradient' _ (y_coords xy) i‖ := norm_mul_le _ _
      _ ≤ 1 * (C * (1 + ‖y_coords xy‖^m)) := mul_le_mul h_cdf h_hess (norm_nonneg _) (by norm_num)
      _ ≤ 1 * (C * (1 + (S xy)^m)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC); linarith
      _ = C * (1 + (S xy)^m) := one_mul _

  have h_sum_bound : ∀ xy, ‖∑ i, stdNormalCDF ((v xy - ρ * w xy) / σ) *
      gradient' (fun z => gradient' (ornsteinUhlenbeck' n t g) z i) (y_coords xy) i‖ ≤
      (Fintype.card (Fin n) : ℝ) * (C * (1 + (S xy)^m)) := fun xy =>
    norm_sum_le_card_mul _ _ (h_summand_bound xy)

  -- `n C (1 + S^m) ≤ C' (1 + S^m)` (`laplacian_bound_upgrade`)
  let C' := max 1 (Fintype.card (Fin n) : ℝ) * C
  have hC'_pos : 0 < C' := laplacian_C'_pos (Fintype.card (Fin n)) hC

  have h_final_bound : ∀ xy, ‖∑ i, stdNormalCDF ((v xy - ρ * w xy) / σ) *
      gradient' (fun z => gradient' (ornsteinUhlenbeck' n t g) z i) (y_coords xy) i‖ ≤ C' * (1 + (S xy)^m) := fun xy => by
    calc ‖∑ i, _‖ ≤ (Fintype.card (Fin n) : ℝ) * (C * (1 + (S xy)^m)) := h_sum_bound xy
      _ = (Fintype.card (Fin n) : ℝ) * C * (1 + (S xy)^m) := by ring
      _ ≤ C' * (1 + (S xy)^m) := laplacian_bound_upgrade (Fintype.card (Fin n)) (hS_nn xy) hC hm

  have h_poly := integrable_polynomial_bivariateGaussian (n := n) ρ hρ C' m hm
  apply MeasureTheory.Integrable.mono' h_poly
  · exact laplacian_term_g_aestronglyMeasurable hf hg hf_interior hg_interior ht hf_smooth hg_smooth
      hf_meas hg_meas hg_grad_growth hg_hess_growth _
  · filter_upwards with xy
    simp only [S] at h_final_bound
    exact h_final_bound xy

end Gaussian
