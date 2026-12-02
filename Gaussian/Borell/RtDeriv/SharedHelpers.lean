import Gaussian.Borell.RtDeriv.IntegrabilityHelpers
import Gaussian.Borell.RtDeriv.Differentiability
import Gaussian.Borell.BivariateIBP.Measurability
import Gaussian.Borell.BivariateIBP.Identity
import Gaussian.OU.Gradient
import Gaussian.Calculus.Gradient.Bridge
open Finset

/-!
# Common lemmas for the two integration-by-parts terms of `dR_t/dt`

Lemmas used in the proofs of both `borell_IBP_term1` and `borell_IBP_term2`. The two proofs are
symmetric: they differ by exchanging `f ↔ g`, the `x`- and `y`-coordinates, and `v ↔ w`, and by
the sign of the coefficient (`ρ/σ` for the first term, `-(ρ/σ)` for the second).

## Main definitions and lemmas

* `x_coords`, `y_coords`: the two coordinate projections `(ℝ × ℝ)ⁿ → ℝⁿ`.
* `bivNormSum`: the dominating variable `∑ⱼ (|xⱼ| + |yⱼ|)`.
* `integrable_cdf_times_hessian_x`, `integrable_drift_term_x` and their `y`-versions:
  integrability, against the product bivariate Gaussian, of `Φ(·)` times a Hessian entry or a
  coordinate times a gradient entry of an Ornstein–Uhlenbeck semigroup.
* `integrable_Fi_gradient_fst`, `integrable_Fi_gradient_snd`: integrability of partial gradients
  of a family `F_i(x, y)` with polynomially growing gradients.
* `gradient'_cdf_mul_ouGrad`: the product rule for `Φ((w - ρ v_t(z))/σ) ∂ᵢ(P_t f)(z)`.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n : ℕ}

/-! ### Coordinate projections -/

/-- The `x`-coordinates `(x₁, …, xₙ)` of a point `((x₁, y₁), …, (xₙ, yₙ))` of `(ℝ × ℝ)ⁿ`. -/
@[reducible] def x_coords (xy : Fin n → ℝ × ℝ) : Fin n → ℝ := fun i => (xy i).1

/-- The `y`-coordinates `(y₁, …, yₙ)` of a point `((x₁, y₁), …, (xₙ, yₙ))` of `(ℝ × ℝ)ⁿ`. -/
@[reducible] def y_coords (xy : Fin n → ℝ × ℝ) : Fin n → ℝ := fun i => (xy i).2

/-- The x-coordinate projection is continuous. -/
lemma continuous_x_coords : Continuous (x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ)) := by
  apply continuous_pi
  intro i
  exact (continuous_apply i).fst

/-- The y-coordinate projection is continuous. -/
lemma continuous_y_coords : Continuous (y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ)) := by
  apply continuous_pi
  intro i
  exact (continuous_apply i).snd

/-- `xy ↦ (x_coords xy, y_coords xy)` is continuous. -/
lemma continuous_coords_pair :
    Continuous (fun xy : Fin n → ℝ × ℝ => (x_coords xy, y_coords xy)) := by
  apply Continuous.prodMk
  · exact continuous_x_coords
  · exact continuous_y_coords

/-! ### Positivity of `σ = √(1 - ρ²)` -/

/-- `σ = √(1 - ρ²) > 0` when `|ρ| < 1`. -/
lemma sigma_pos_of_abs_lt_one {ρ : ℝ} (hρ_abs : |ρ| < 1) :
    0 < Real.sqrt (1 - ρ^2) :=
  Real.sqrt_pos_of_pos (one_sub_sq_pos_of_abs_lt_one hρ_abs)

/-- `σ = √(1 - ρ²) ≠ 0` when `|ρ| < 1`. -/
lemma sigma_ne_zero_of_abs_lt_one {ρ : ℝ} (hρ_abs : |ρ| < 1) :
    Real.sqrt (1 - ρ^2) ≠ 0 :=
  ne_of_gt (sigma_pos_of_abs_lt_one hρ_abs)

/-! ### Norm bounds for coordinates -/

/-- `‖x_coords xy‖ ≤ ∑ⱼ (|xⱼ| + |yⱼ|)` (a restatement of `x_coords_norm_le_sum'`). -/
lemma x_coords_norm_le_bivNormSum (xy : Fin n → ℝ × ℝ) :
    ‖x_coords xy‖ ≤ ∑ j : Fin n, (‖(xy j).1‖ + ‖(xy j).2‖) :=
  x_coords_norm_le_sum' xy

/-- `‖y_coords xy‖ ≤ ∑ⱼ (|xⱼ| + |yⱼ|)` (a restatement of `y_coords_norm_le_sum'`). -/
lemma y_coords_norm_le_bivNormSum (xy : Fin n → ℝ × ℝ) :
    ‖y_coords xy‖ ≤ ∑ j : Fin n, (‖(xy j).1‖ + ‖(xy j).2‖) :=
  y_coords_norm_le_sum' xy

/-! ### Continuity of CDF composition -/

/-- Continuity of `xy ↦ Φ((w - ρv)/σ)` with `v = v_t t f (x)`, `w = v_t t g (y)` (the CDF factor of
the first term). -/
lemma continuous_Phi_val_term1 (t ρ : ℝ)
    (f g : (Fin n → ℝ) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (hf_cont : Continuous f)
    (hg_cont : Continuous g) :
    Continuous (fun xy : Fin n → ℝ × ℝ =>
      stdNormalCDF ((v_t t g (y_coords xy) - ρ * v_t t f (x_coords xy)) /
        Real.sqrt (1 - ρ^2))) :=
  continuous_Phi_val t ρ f g hf hg hf_interior hg_interior hf_cont hg_cont

/-- Continuity of `xy ↦ Φ((v - ρw)/σ)` with `v = v_t t f (x)`, `w = v_t t g (y)` (the CDF factor of
the second term). -/
lemma continuous_Phi_val_term2 (t ρ : ℝ)
    (f g : (Fin n → ℝ) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (hf_cont : Continuous f)
    (hg_cont : Continuous g) :
    Continuous (fun xy : Fin n → ℝ × ℝ =>
      stdNormalCDF ((v_t t f (x_coords xy) - ρ * v_t t g (y_coords xy)) /
        Real.sqrt (1 - ρ^2))) :=
  continuous_Phi_val' t ρ f g hf hg hf_interior hg_interior hf_cont hg_cont

/-! ### Bivariate norm sum -/

/-- The sum of coordinate norms `∑ⱼ (|xⱼ| + |yⱼ|)` of a point of `(ℝ × ℝ)ⁿ`; polynomials in it
dominate the integrands in this file. -/
@[reducible] def bivNormSum (xy : Fin n → ℝ × ℝ) : ℝ := ∑ j : Fin n, (‖(xy j).1‖ + ‖(xy j).2‖)

/-- The bivariate norm sum is nonnegative. -/
lemma bivNormSum_nonneg (xy : Fin n → ℝ × ℝ) : 0 ≤ bivNormSum xy :=
  sum_norm_nonneg xy

/-! ### CDF norm bounds -/

/-- `‖Φ(x)‖ ≤ 1`. -/
lemma stdNormalCDF_norm_le_one (x : ℝ) : ‖stdNormalCDF x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (stdNormalCDF_nonneg _)]
  exact stdNormalCDF_le_one _

/-! ### Coordinate component norm bounds -/

/-- The i-th x-coordinate component norm is bounded by the bivariate norm sum. -/
lemma x_coord_i_norm_le_bivNormSum (xy : Fin n → ℝ × ℝ) (i : Fin n) :
    ‖(x_coords xy) i‖ ≤ bivNormSum xy :=
  calc ‖(x_coords xy) i‖ ≤ ‖x_coords xy‖ := norm_le_pi_norm _ i
    _ ≤ bivNormSum xy := x_coords_norm_le_bivNormSum xy

/-- The i-th y-coordinate component norm is bounded by the bivariate norm sum. -/
lemma y_coord_i_norm_le_bivNormSum (xy : Fin n → ℝ × ℝ) (i : Fin n) :
    ‖(y_coords xy) i‖ ≤ bivNormSum xy :=
  calc ‖(y_coords xy) i‖ ≤ ‖y_coords xy‖ := norm_le_pi_norm _ i
    _ ≤ bivNormSum xy := y_coords_norm_le_bivNormSum xy

/-- Continuity of `xy ↦ xᵢ`. -/
lemma continuous_x_coord_i (i : Fin n) : Continuous (fun xy : Fin n → ℝ × ℝ => (x_coords xy) i) :=
  (continuous_apply i).fst

/-- Continuity of `xy ↦ yᵢ`. -/
lemma continuous_y_coord_i (i : Fin n) : Continuous (fun xy : Fin n → ℝ × ℝ => (y_coords xy) i) :=
  (continuous_apply i).snd

/-! ### Integrability of the CDF-weighted terms

Each integrand below is dominated by a polynomial in `bivNormSum`, which is integrable by
`integrable_polynomial_bivariateGaussian`; measurability comes from continuity, and the
pointwise bound from `Φ ≤ 1` and the polynomial growth hypotheses.
-/

/-- If the Hessian of `P_t h` grows polynomially and its diagonal entries are continuous, then
`xy ↦ Φ((w - ρv)/σ) ∂ᵢ∂ᵢ(P_t h)(x)` is integrable against the product bivariate Gaussian. -/
lemma integrable_cdf_times_hessian_x {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (t : ℝ) (f g h : (Fin n → ℝ) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (hf_cont : Continuous f)
    (hg_cont : Continuous g)
    (hPt_hess_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x i j, ‖gradient' (gradient' (ornsteinUhlenbeck' n t h) · i) x j‖ ≤ C * (1 + ‖x‖^m))
    (hPt_hess_cont : ∀ i, Continuous (fun x => gradient' (gradient' (ornsteinUhlenbeck' n t h) · i) x i))
    (i : Fin n) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let σ := Real.sqrt (1 - ρ^2)
    MeasureTheory.Integrable (fun xy =>
      stdNormalCDF ((v_t t g (y_coords xy) - ρ * v_t t f (x_coords xy)) / σ) *
      gradient' (gradient' (ornsteinUhlenbeck' n t h) · i) (x_coords xy) i) μn := by
  intro μn σ
  obtain ⟨C, m, hC_pos, hm_nn, hbound⟩ := hPt_hess_bound
  have h_poly : MeasureTheory.Integrable (fun xy : Fin n → ℝ × ℝ =>
      C * (1 + (bivNormSum xy)^m)) μn :=
    integrable_polynomial_bivariateGaussian ρ hρ C m hm_nn
  apply MeasureTheory.Integrable.mono' h_poly
  · have hΦ_cont : Continuous (fun xy : Fin n → ℝ × ℝ =>
        stdNormalCDF ((v_t t g (y_coords xy) - ρ * v_t t f (x_coords xy)) / σ)) :=
      continuous_Phi_val t ρ f g hf hg hf_interior hg_interior hf_cont hg_cont
    have hP_hess_cont : Continuous (fun xy =>
        gradient' (gradient' (ornsteinUhlenbeck' n t h) · i) (x_coords xy) i) :=
      (hPt_hess_cont i).comp continuous_x_coords
    exact (hΦ_cont.mul hP_hess_cont).aestronglyMeasurable
  · filter_upwards with xy
    have hcdf_le : ‖stdNormalCDF ((v_t t g (y_coords xy) - ρ * v_t t f (x_coords xy)) / σ)‖ ≤ 1 :=
      stdNormalCDF_norm_le_one _
    have hhess_le : ‖gradient' (gradient' (ornsteinUhlenbeck' n t h) · i) (x_coords xy) i‖ ≤
        C * (1 + ‖x_coords xy‖^m) := hbound (x_coords xy) i i
    have h_x_norm_le : ‖x_coords xy‖ ≤ bivNormSum xy := x_coords_norm_le_bivNormSum xy
    calc ‖stdNormalCDF ((v_t t g (y_coords xy) - ρ * v_t t f (x_coords xy)) / σ) *
            gradient' (gradient' (ornsteinUhlenbeck' n t h) · i) (x_coords xy) i‖
        ≤ ‖stdNormalCDF ((v_t t g (y_coords xy) - ρ * v_t t f (x_coords xy)) / σ)‖ *
            ‖gradient' (gradient' (ornsteinUhlenbeck' n t h) · i) (x_coords xy) i‖ := norm_mul_le _ _
      _ ≤ 1 * (C * (1 + ‖x_coords xy‖^m)) := by
          apply mul_le_mul hcdf_le hhess_le (norm_nonneg _) zero_le_one'
      _ ≤ C * (1 + (bivNormSum xy)^m) := by
          simp only [one_mul]
          gcongr

/-- If the Hessian of `P_t h` grows polynomially and its diagonal entries are continuous, then
`xy ↦ Φ((v - ρw)/σ) ∂ᵢ∂ᵢ(P_t h)(y)` is integrable against the product bivariate Gaussian. -/
lemma integrable_cdf_times_hessian_y {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (t : ℝ) (f g h : (Fin n → ℝ) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (hf_cont : Continuous f)
    (hg_cont : Continuous g)
    (hPt_hess_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ y i j, ‖gradient' (gradient' (ornsteinUhlenbeck' n t h) · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hPt_hess_cont : ∀ i, Continuous (fun y => gradient' (gradient' (ornsteinUhlenbeck' n t h) · i) y i))
    (i : Fin n) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let σ := Real.sqrt (1 - ρ^2)
    MeasureTheory.Integrable (fun xy =>
      stdNormalCDF ((v_t t f (x_coords xy) - ρ * v_t t g (y_coords xy)) / σ) *
      gradient' (gradient' (ornsteinUhlenbeck' n t h) · i) (y_coords xy) i) μn := by
  intro μn σ
  obtain ⟨C, m, hC_pos, hm_nn, hbound⟩ := hPt_hess_bound
  have h_poly : MeasureTheory.Integrable (fun xy : Fin n → ℝ × ℝ =>
      C * (1 + (bivNormSum xy)^m)) μn :=
    integrable_polynomial_bivariateGaussian ρ hρ C m hm_nn
  apply MeasureTheory.Integrable.mono' h_poly
  · have hΦ_cont : Continuous (fun xy : Fin n → ℝ × ℝ =>
        stdNormalCDF ((v_t t f (x_coords xy) - ρ * v_t t g (y_coords xy)) / σ)) :=
      continuous_Phi_val' t ρ f g hf hg hf_interior hg_interior hf_cont hg_cont
    have hP_hess_cont : Continuous (fun xy =>
        gradient' (gradient' (ornsteinUhlenbeck' n t h) · i) (y_coords xy) i) :=
      (hPt_hess_cont i).comp continuous_y_coords
    exact (hΦ_cont.mul hP_hess_cont).aestronglyMeasurable
  · filter_upwards with xy
    have hcdf_le : ‖stdNormalCDF ((v_t t f (x_coords xy) - ρ * v_t t g (y_coords xy)) / σ)‖ ≤ 1 :=
      stdNormalCDF_norm_le_one _
    have hhess_le : ‖gradient' (gradient' (ornsteinUhlenbeck' n t h) · i) (y_coords xy) i‖ ≤
        C * (1 + ‖y_coords xy‖^m) := hbound (y_coords xy) i i
    have h_y_norm_le : ‖y_coords xy‖ ≤ bivNormSum xy := y_coords_norm_le_bivNormSum xy
    calc ‖stdNormalCDF ((v_t t f (x_coords xy) - ρ * v_t t g (y_coords xy)) / σ) *
            gradient' (gradient' (ornsteinUhlenbeck' n t h) · i) (y_coords xy) i‖
        ≤ ‖stdNormalCDF ((v_t t f (x_coords xy) - ρ * v_t t g (y_coords xy)) / σ)‖ *
            ‖gradient' (gradient' (ornsteinUhlenbeck' n t h) · i) (y_coords xy) i‖ := norm_mul_le _ _
      _ ≤ 1 * (C * (1 + ‖y_coords xy‖^m)) := by
          apply mul_le_mul hcdf_le hhess_le (norm_nonneg _) zero_le_one'
      _ ≤ C * (1 + (bivNormSum xy)^m) := by
          simp only [one_mul]
          gcongr

/-- If `∇(P_t h)` grows polynomially and is continuous, then the drift term
`xy ↦ xᵢ Φ((w - ρv)/σ) ∂ᵢ(P_t h)(x)` is integrable against the product bivariate Gaussian. -/
lemma integrable_drift_term_x {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (t : ℝ) (f g h : (Fin n → ℝ) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (hf_cont : Continuous f)
    (hg_cont : Continuous g)
    (hPt_grad_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x i, ‖gradient' (ornsteinUhlenbeck' n t h) x i‖ ≤ C * (1 + ‖x‖^m))
    (hPt_grad_cont : ∀ i, Continuous (fun x => gradient' (ornsteinUhlenbeck' n t h) x i))
    (i : Fin n) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let σ := Real.sqrt (1 - ρ^2)
    MeasureTheory.Integrable (fun xy =>
      (x_coords xy) i *
      (stdNormalCDF ((v_t t g (y_coords xy) - ρ * v_t t f (x_coords xy)) / σ) *
       gradient' (ornsteinUhlenbeck' n t h) (x_coords xy) i)) μn := by
  intro μn σ
  obtain ⟨C_grad, m_grad, hC_pos, hm_nn, hbound⟩ := hPt_grad_bound
  have hm'_nn : 0 ≤ m_grad + 1 := hm_plus_one_nonneg hm_nn
  have h_poly : MeasureTheory.Integrable
      (fun xy : Fin n → ℝ × ℝ => (2 * C_grad) * (1 + (bivNormSum xy) ^ (m_grad + 1))) μn :=
    integrable_polynomial_bivariateGaussian ρ hρ (2 * C_grad) (m_grad + 1) hm'_nn
  apply MeasureTheory.Integrable.mono' h_poly
  · have hxi_cont : Continuous (fun xy : Fin n → ℝ × ℝ => (x_coords xy) i) := continuous_x_coord_i i
    have hΦ_cont : Continuous (fun xy : Fin n → ℝ × ℝ =>
        stdNormalCDF ((v_t t g (y_coords xy) - ρ * v_t t f (x_coords xy)) / σ)) :=
      continuous_Phi_val t ρ f g hf hg hf_interior hg_interior hf_cont hg_cont
    have hPt_grad_cont_i : Continuous (fun xy =>
        gradient' (ornsteinUhlenbeck' n t h) (x_coords xy) i) :=
      (hPt_grad_cont i).comp continuous_x_coords
    exact (hxi_cont.mul (hΦ_cont.mul hPt_grad_cont_i)).aestronglyMeasurable
  · filter_upwards with xy
    have hS_nonneg : 0 ≤ bivNormSum xy := bivNormSum_nonneg xy
    have h_x_norm_le : ‖x_coords xy‖ ≤ bivNormSum xy := x_coords_norm_le_bivNormSum xy
    have h_xi_le : ‖(x_coords xy) i‖ ≤ bivNormSum xy := x_coord_i_norm_le_bivNormSum xy i
    have hcdf_le : ‖stdNormalCDF ((v_t t g (y_coords xy) - ρ * v_t t f (x_coords xy)) / σ)‖ ≤ 1 :=
      stdNormalCDF_norm_le_one _
    have hgrad_le : ‖gradient' (ornsteinUhlenbeck' n t h) (x_coords xy) i‖ ≤
        C_grad * (1 + ‖x_coords xy‖ ^ m_grad) := hbound (x_coords xy) i
    have hgrad_le' : ‖gradient' (ornsteinUhlenbeck' n t h) (x_coords xy) i‖ ≤
        C_grad * (1 + (bivNormSum xy) ^ m_grad) := by
      have h_rpow : ‖x_coords xy‖ ^ m_grad ≤ (bivNormSum xy) ^ m_grad :=
        Real.rpow_le_rpow (norm_nonneg _) h_x_norm_le hm_nn
      calc ‖gradient' (ornsteinUhlenbeck' n t h) (x_coords xy) i‖
          ≤ C_grad * (1 + ‖x_coords xy‖ ^ m_grad) := hgrad_le
        _ ≤ C_grad * (1 + (bivNormSum xy) ^ m_grad) :=
            mul_le_mul_of_nonneg_left (one_add_le_one_add h_rpow) (nonneg_of_pos hC_pos)
    have hm_sum_ne : m_grad + (1 : ℝ) ≠ 0 := hm_plus_one_ne_zero hm_nn
    have hmul' : (bivNormSum xy) ^ (m_grad + 1) = (bivNormSum xy) ^ m_grad * (bivNormSum xy) := by
      have h := Real.rpow_add' hS_nonneg hm_sum_ne
      simpa [Real.rpow_one, mul_comm, mul_left_comm, mul_assoc] using h
    have hS_le : bivNormSum xy ≤ 1 + (bivNormSum xy) ^ (m_grad + 1) :=
      norm_le_one_add_rpow hS_nonneg hm_nn
    calc ‖(x_coords xy) i * (stdNormalCDF ((v_t t g (y_coords xy) - ρ * v_t t f (x_coords xy)) / σ) *
            gradient' (ornsteinUhlenbeck' n t h) (x_coords xy) i)‖
        = ‖(x_coords xy) i‖ *
          ‖stdNormalCDF ((v_t t g (y_coords xy) - ρ * v_t t f (x_coords xy)) / σ)‖ *
          ‖gradient' (ornsteinUhlenbeck' n t h) (x_coords xy) i‖ := by
            rw [norm_mul, norm_mul]; ring
      _ ≤ (bivNormSum xy) * 1 * (C_grad * (1 + (bivNormSum xy) ^ m_grad)) := by
          apply mul_le_mul
          · apply mul_le_mul h_xi_le hcdf_le (norm_nonneg _) hS_nonneg
          · exact hgrad_le'
          · exact norm_nonneg _
          · exact mul_nonneg hS_nonneg zero_le_one
      _ ≤ (2 * C_grad) * (1 + (bivNormSum xy) ^ (m_grad + 1)) := by
          simp only [mul_one]
          have hmul'' : (bivNormSum xy) * (bivNormSum xy) ^ m_grad = (bivNormSum xy) ^ (m_grad + 1) := by
            rw [hmul']; ring
          calc (bivNormSum xy) * (C_grad * (1 + (bivNormSum xy) ^ m_grad))
              = C_grad * ((bivNormSum xy) * (1 + (bivNormSum xy) ^ m_grad)) := by ring
            _ = C_grad * ((bivNormSum xy) + (bivNormSum xy) * (bivNormSum xy) ^ m_grad) := by ring
            _ = C_grad * ((bivNormSum xy) + (bivNormSum xy) ^ (m_grad + 1)) := by rw [hmul'']
            _ ≤ C_grad * ((1 + (bivNormSum xy) ^ (m_grad + 1)) +
                          (bivNormSum xy) ^ (m_grad + 1)) := by
                gcongr
            _ = C_grad * (1 + 2 * (bivNormSum xy) ^ (m_grad + 1)) := by ring
            _ ≤ (2 * C_grad) * (1 + (bivNormSum xy) ^ (m_grad + 1)) := by
                have hC_pos' : 0 ≤ C_grad := le_of_lt hC_pos
                have h_rpow_nn : 0 ≤ (bivNormSum xy) ^ (m_grad + 1) :=
                  Real.rpow_nonneg hS_nonneg _
                nlinarith

/-- If `∇(P_t h)` grows polynomially and is continuous, then the drift term
`xy ↦ yᵢ Φ((v - ρw)/σ) ∂ᵢ(P_t h)(y)` is integrable against the product bivariate Gaussian. -/
lemma integrable_drift_term_y {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (t : ℝ) (f g h : (Fin n → ℝ) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (hf_cont : Continuous f)
    (hg_cont : Continuous g)
    (hPt_grad_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ y i, ‖gradient' (ornsteinUhlenbeck' n t h) y i‖ ≤ C * (1 + ‖y‖^m))
    (hPt_grad_cont : ∀ i, Continuous (fun y => gradient' (ornsteinUhlenbeck' n t h) y i))
    (i : Fin n) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let σ := Real.sqrt (1 - ρ^2)
    MeasureTheory.Integrable (fun xy =>
      (y_coords xy) i *
      (stdNormalCDF ((v_t t f (x_coords xy) - ρ * v_t t g (y_coords xy)) / σ) *
       gradient' (ornsteinUhlenbeck' n t h) (y_coords xy) i)) μn := by
  intro μn σ
  obtain ⟨C_grad, m_grad, hC_pos, hm_nn, hbound⟩ := hPt_grad_bound
  have hm'_nn : 0 ≤ m_grad + 1 := hm_plus_one_nonneg hm_nn
  have h_poly : MeasureTheory.Integrable
      (fun xy : Fin n → ℝ × ℝ => (2 * C_grad) * (1 + (bivNormSum xy) ^ (m_grad + 1))) μn :=
    integrable_polynomial_bivariateGaussian ρ hρ (2 * C_grad) (m_grad + 1) hm'_nn
  apply MeasureTheory.Integrable.mono' h_poly
  · have hyi_cont : Continuous (fun xy : Fin n → ℝ × ℝ => (y_coords xy) i) := continuous_y_coord_i i
    have hΦ_cont : Continuous (fun xy : Fin n → ℝ × ℝ =>
        stdNormalCDF ((v_t t f (x_coords xy) - ρ * v_t t g (y_coords xy)) / σ)) :=
      continuous_Phi_val' t ρ f g hf hg hf_interior hg_interior hf_cont hg_cont
    have hPt_grad_cont_i : Continuous (fun xy =>
        gradient' (ornsteinUhlenbeck' n t h) (y_coords xy) i) :=
      (hPt_grad_cont i).comp continuous_y_coords
    exact (hyi_cont.mul (hΦ_cont.mul hPt_grad_cont_i)).aestronglyMeasurable
  · filter_upwards with xy
    have hS_nonneg : 0 ≤ bivNormSum xy := bivNormSum_nonneg xy
    have h_y_norm_le : ‖y_coords xy‖ ≤ bivNormSum xy := y_coords_norm_le_bivNormSum xy
    have h_yi_le : ‖(y_coords xy) i‖ ≤ bivNormSum xy := y_coord_i_norm_le_bivNormSum xy i
    have hcdf_le : ‖stdNormalCDF ((v_t t f (x_coords xy) - ρ * v_t t g (y_coords xy)) / σ)‖ ≤ 1 :=
      stdNormalCDF_norm_le_one _
    have hgrad_le : ‖gradient' (ornsteinUhlenbeck' n t h) (y_coords xy) i‖ ≤
        C_grad * (1 + ‖y_coords xy‖ ^ m_grad) := hbound (y_coords xy) i
    have hgrad_le' : ‖gradient' (ornsteinUhlenbeck' n t h) (y_coords xy) i‖ ≤
        C_grad * (1 + (bivNormSum xy) ^ m_grad) := by
      have h_rpow : ‖y_coords xy‖ ^ m_grad ≤ (bivNormSum xy) ^ m_grad :=
        Real.rpow_le_rpow (norm_nonneg _) h_y_norm_le hm_nn
      calc ‖gradient' (ornsteinUhlenbeck' n t h) (y_coords xy) i‖
          ≤ C_grad * (1 + ‖y_coords xy‖ ^ m_grad) := hgrad_le
        _ ≤ C_grad * (1 + (bivNormSum xy) ^ m_grad) :=
            mul_le_mul_of_nonneg_left (one_add_le_one_add h_rpow) (nonneg_of_pos hC_pos)
    have hm_sum_ne : m_grad + (1 : ℝ) ≠ 0 := hm_plus_one_ne_zero hm_nn
    have hmul' : (bivNormSum xy) ^ (m_grad + 1) = (bivNormSum xy) ^ m_grad * (bivNormSum xy) := by
      have h := Real.rpow_add' hS_nonneg hm_sum_ne
      simpa [Real.rpow_one, mul_comm, mul_left_comm, mul_assoc] using h
    have hS_le : bivNormSum xy ≤ 1 + (bivNormSum xy) ^ (m_grad + 1) :=
      norm_le_one_add_rpow hS_nonneg hm_nn
    calc ‖(y_coords xy) i * (stdNormalCDF ((v_t t f (x_coords xy) - ρ * v_t t g (y_coords xy)) / σ) *
            gradient' (ornsteinUhlenbeck' n t h) (y_coords xy) i)‖
        = ‖(y_coords xy) i‖ *
          ‖stdNormalCDF ((v_t t f (x_coords xy) - ρ * v_t t g (y_coords xy)) / σ)‖ *
          ‖gradient' (ornsteinUhlenbeck' n t h) (y_coords xy) i‖ := by
            rw [norm_mul, norm_mul]; ring
      _ ≤ (bivNormSum xy) * 1 * (C_grad * (1 + (bivNormSum xy) ^ m_grad)) := by
          apply mul_le_mul
          · apply mul_le_mul h_yi_le hcdf_le (norm_nonneg _) hS_nonneg
          · exact hgrad_le'
          · exact norm_nonneg _
          · exact mul_nonneg hS_nonneg zero_le_one
      _ ≤ (2 * C_grad) * (1 + (bivNormSum xy) ^ (m_grad + 1)) := by
          simp only [mul_one]
          have hmul'' : (bivNormSum xy) * (bivNormSum xy) ^ m_grad = (bivNormSum xy) ^ (m_grad + 1) := by
            rw [hmul']; ring
          calc (bivNormSum xy) * (C_grad * (1 + (bivNormSum xy) ^ m_grad))
              = C_grad * ((bivNormSum xy) * (1 + (bivNormSum xy) ^ m_grad)) := by ring
            _ = C_grad * ((bivNormSum xy) + (bivNormSum xy) * (bivNormSum xy) ^ m_grad) := by ring
            _ = C_grad * ((bivNormSum xy) + (bivNormSum xy) ^ (m_grad + 1)) := by rw [hmul'']
            _ ≤ C_grad * ((1 + (bivNormSum xy) ^ (m_grad + 1)) +
                          (bivNormSum xy) ^ (m_grad + 1)) := by
                gcongr
            _ = C_grad * (1 + 2 * (bivNormSum xy) ^ (m_grad + 1)) := by ring
            _ ≤ (2 * C_grad) * (1 + (bivNormSum xy) ^ (m_grad + 1)) := by
                have hC_pos' : 0 ≤ C_grad := le_of_lt hC_pos
                have h_rpow_nn : 0 ≤ (bivNormSum xy) ^ (m_grad + 1) :=
                  Real.rpow_nonneg hS_nonneg _
                nlinarith

/-! ### Integrability of the partial gradients of `F_i`

`F_i(x, y)` stands for the integrand of the first term (`G_i` for the second). If
`|∂ⱼ^x F_i| + |∂ⱼ^y F_i| ≤ C (1 + ‖x‖^m + ‖y‖^m)`, each partial gradient is dominated by
`3C (1 + bivNormSum^m)`, using `1 + 2a ≤ 3(1 + a)`.
-/

/-- `xy ↦ ∂ᵢ^x F_i(x, y)` is integrable against the product bivariate Gaussian when the partial
gradients of `F_i` grow polynomially and `∂ⱼ^x F_i` is jointly continuous. -/
lemma integrable_Fi_gradient_fst {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (F_i : Fin n → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hF_grad_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i x y j, ‖gradient' (fun x' => F_i i x' y) x j‖ +
                 ‖gradient' (fun y' => F_i i x y') y j‖ ≤ C * (1 + ‖x‖^m + ‖y‖^m))
    (hF_grad_cont_fst : ∀ i j, Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        gradient' (fun x' => F_i i x' p.2) p.1 j))
    (i : Fin n) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    Integrable (fun xy : Fin n → ℝ × ℝ =>
        gradient' (fun x => F_i i x (y_coords xy)) (x_coords xy) i) μn := by
  intro μn
  obtain ⟨C_F, m_F, hC_F_pos, hm_F_nn, hbound_F⟩ := hF_grad_bound
  have h_poly : MeasureTheory.Integrable
      (fun xy : Fin n → ℝ × ℝ => (3 * C_F) * (1 + (bivNormSum xy) ^ m_F)) μn :=
    integrable_polynomial_bivariateGaussian ρ hρ (3 * C_F) m_F hm_F_nn
  apply MeasureTheory.Integrable.mono' h_poly
  · have hxy_cont : Continuous (fun xy : Fin n → ℝ × ℝ => (x_coords xy, y_coords xy)) :=
      continuous_coords_pair
    have hgrad_cont := hF_grad_cont_fst i i
    exact (hgrad_cont.comp hxy_cont).aestronglyMeasurable
  · filter_upwards with xy
    have hS_nonneg : 0 ≤ bivNormSum xy := bivNormSum_nonneg xy
    have h_x_norm_le : ‖x_coords xy‖ ≤ bivNormSum xy := x_coords_norm_le_bivNormSum xy
    have h_y_norm_le : ‖y_coords xy‖ ≤ bivNormSum xy := y_coords_norm_le_bivNormSum xy
    have hb := hbound_F i (x_coords xy) (y_coords xy) i
    have hgrad_x_le :
        ‖gradient' (fun x => F_i i x (y_coords xy)) (x_coords xy) i‖ ≤
          C_F * (1 + ‖x_coords xy‖ ^ m_F + ‖y_coords xy‖ ^ m_F) := by
      have hsum :
          ‖gradient' (fun x => F_i i x (y_coords xy)) (x_coords xy) i‖ ≤
            ‖gradient' (fun x => F_i i x (y_coords xy)) (x_coords xy) i‖ +
            ‖gradient' (fun y => F_i i (x_coords xy) y) (y_coords xy) i‖ :=
        norm_le_norm_add_norm _ _
      exact (hsum.trans hb)
    have hx : ‖x_coords xy‖ ^ m_F ≤ (bivNormSum xy) ^ m_F :=
      Real.rpow_le_rpow (norm_nonneg _) h_x_norm_le hm_F_nn
    have hy : ‖y_coords xy‖ ^ m_F ≤ (bivNormSum xy) ^ m_F :=
      Real.rpow_le_rpow (norm_nonneg _) h_y_norm_le hm_F_nn
    have h1 : 1 + ‖x_coords xy‖ ^ m_F + ‖y_coords xy‖ ^ m_F ≤ 1 + 2 * (bivNormSum xy) ^ m_F :=
      grad_bound_sum_le hx hy
    have h2 : 1 + 2 * (bivNormSum xy) ^ m_F ≤ 3 * (1 + (bivNormSum xy) ^ m_F) :=
      nlinarith_rpow_factor (Real.rpow_nonneg hS_nonneg _)
    have hxy : 1 + ‖x_coords xy‖ ^ m_F + ‖y_coords xy‖ ^ m_F ≤ 3 * (1 + (bivNormSum xy) ^ m_F) :=
      le_trans h1 h2
    have hC : 0 ≤ C_F := le_of_lt hC_F_pos
    have hfinal := mul_le_mul_of_nonneg_left hxy hC
    calc
      ‖gradient' (fun x => F_i i x (y_coords xy)) (x_coords xy) i‖
          ≤ C_F * (1 + ‖x_coords xy‖ ^ m_F + ‖y_coords xy‖ ^ m_F) := hgrad_x_le
      _ ≤ C_F * (3 * (1 + (bivNormSum xy) ^ m_F)) := hfinal
      _ = (3 * C_F) * (1 + (bivNormSum xy) ^ m_F) := by ring

/-- `xy ↦ ∂ᵢ^y F_i(x, y)` is integrable against the product bivariate Gaussian when the partial
gradients of `F_i` grow polynomially and `∂ⱼ^y F_i` is jointly continuous. -/
lemma integrable_Fi_gradient_snd {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (F_i : Fin n → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hF_grad_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i x y j, ‖gradient' (fun x' => F_i i x' y) x j‖ +
                 ‖gradient' (fun y' => F_i i x y') y j‖ ≤ C * (1 + ‖x‖^m + ‖y‖^m))
    (hF_grad_cont_snd : ∀ i j, Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        gradient' (fun y' => F_i i p.1 y') p.2 j))
    (i : Fin n) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    Integrable (fun xy : Fin n → ℝ × ℝ =>
        gradient' (fun y => F_i i (x_coords xy) y) (y_coords xy) i) μn := by
  intro μn
  obtain ⟨C_F, m_F, hC_F_pos, hm_F_nn, hbound_F⟩ := hF_grad_bound
  have h_poly : MeasureTheory.Integrable
      (fun xy : Fin n → ℝ × ℝ => (3 * C_F) * (1 + (bivNormSum xy) ^ m_F)) μn :=
    integrable_polynomial_bivariateGaussian ρ hρ (3 * C_F) m_F hm_F_nn
  apply MeasureTheory.Integrable.mono' h_poly
  · have hxy_cont : Continuous (fun xy : Fin n → ℝ × ℝ => (x_coords xy, y_coords xy)) :=
      continuous_coords_pair
    have hgrad_cont := hF_grad_cont_snd i i
    exact (hgrad_cont.comp hxy_cont).aestronglyMeasurable
  · filter_upwards with xy
    have hS_nonneg : 0 ≤ bivNormSum xy := bivNormSum_nonneg xy
    have h_x_norm_le : ‖x_coords xy‖ ≤ bivNormSum xy := x_coords_norm_le_bivNormSum xy
    have h_y_norm_le : ‖y_coords xy‖ ≤ bivNormSum xy := y_coords_norm_le_bivNormSum xy
    have hb := hbound_F i (x_coords xy) (y_coords xy) i
    have hgrad_y_le :
        ‖gradient' (fun y => F_i i (x_coords xy) y) (y_coords xy) i‖ ≤
          C_F * (1 + ‖x_coords xy‖ ^ m_F + ‖y_coords xy‖ ^ m_F) := by
      have hsum :
          ‖gradient' (fun y => F_i i (x_coords xy) y) (y_coords xy) i‖ ≤
            ‖gradient' (fun x => F_i i x (y_coords xy)) (x_coords xy) i‖ +
            ‖gradient' (fun y => F_i i (x_coords xy) y) (y_coords xy) i‖ :=
        norm_le_add_norm_left _ _
      exact (hsum.trans hb)
    have hx : ‖x_coords xy‖ ^ m_F ≤ (bivNormSum xy) ^ m_F :=
      Real.rpow_le_rpow (norm_nonneg _) h_x_norm_le hm_F_nn
    have hy : ‖y_coords xy‖ ^ m_F ≤ (bivNormSum xy) ^ m_F :=
      Real.rpow_le_rpow (norm_nonneg _) h_y_norm_le hm_F_nn
    have h1 : 1 + ‖x_coords xy‖ ^ m_F + ‖y_coords xy‖ ^ m_F ≤ 1 + 2 * (bivNormSum xy) ^ m_F :=
      grad_bound_sum_le hx hy
    have h2 : 1 + 2 * (bivNormSum xy) ^ m_F ≤ 3 * (1 + (bivNormSum xy) ^ m_F) :=
      nlinarith_rpow_factor (Real.rpow_nonneg hS_nonneg _)
    have hxy : 1 + ‖x_coords xy‖ ^ m_F + ‖y_coords xy‖ ^ m_F ≤ 3 * (1 + (bivNormSum xy) ^ m_F) :=
      le_trans h1 h2
    have hC : 0 ≤ C_F := le_of_lt hC_F_pos
    have hfinal := mul_le_mul_of_nonneg_left hxy hC
    calc
      ‖gradient' (fun y => F_i i (x_coords xy) y) (y_coords xy) i‖
          ≤ C_F * (1 + ‖x_coords xy‖ ^ m_F + ‖y_coords xy‖ ^ m_F) := hgrad_y_le
      _ ≤ C_F * (3 * (1 + (bivNormSum xy) ^ m_F)) := hfinal
      _ = (3 * C_F) * (1 + (bivNormSum xy) ^ m_F) := by ring

/-! ### Product rule for `Φ(·)` times a gradient of `P_t f` -/

/-- Product rule: with `σ = √(1 - ρ²)`,
`∂ᵢ[Φ((v_t t g w - ρ v_t t f z)/σ) ∂ᵢ(P_t f)(z)]` equals
`∂ᵢ[Φ((v_t t g w - ρ v_t t f z)/σ)] ∂ᵢ(P_t f)(z) + Φ((v_t t g w - ρ v_t t f z)/σ) ∂ᵢ∂ᵢ(P_t f)(z)`.
Both factors are differentiable under the stated hypotheses. Applied with `f` and `g` exchanged it
gives the corresponding product rule in the second term. -/
lemma gradient'_cdf_mul_ouGrad {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ σ : ℝ)
    (z w : Fin n → ℝ) (i : Fin n)
    (hρ_abs : |ρ| < 1) (ht : 0 < t) (hσ : σ = Real.sqrt (1 - ρ^2))
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m)):
    gradient' (fun z' => stdNormalCDF ((v_t t g w - ρ * v_t t f z') / σ) *
               gradient' (ornsteinUhlenbeck' n t f) z' i) z i =
    gradient' (fun z' => stdNormalCDF ((v_t t g w - ρ * v_t t f z') / σ)) z i *
      gradient' (ornsteinUhlenbeck' n t f) z i +
    stdNormalCDF ((v_t t g w - ρ * v_t t f z) / σ) *
      gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) z i := by
  subst hσ
  let A : (Fin n → ℝ) → ℝ := fun z' => stdNormalCDF ((v_t t g w - ρ * v_t t f z') / Real.sqrt (1 - ρ^2))
  let B : (Fin n → ℝ) → ℝ := fun z' => gradient' (ornsteinUhlenbeck' n t f) z' i
  have hf_smooth2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
  have hA_diff : DifferentiableAt ℝ A z := by
    have h := @differentiable_cdf_of_v_t_x n f g t ρ w z
      hf hf_interior ht hf_smooth2 hf_grad_growth hρ_abs
    simpa [A] using h
  have hB_diff : DifferentiableAt ℝ B z := by
    have h := differentiable_gradient_ornsteinUhlenbeck' f t i hf ht hf_smooth hf_grad_growth hf_hess_growth
    simpa [B] using h z
  have h_prod := gradient'_mul A B z hA_diff hB_diff i
  change gradient' (A * B) z i = gradient' A z i * B z + A z * gradient' B z i
  exact h_prod

end Gaussian
