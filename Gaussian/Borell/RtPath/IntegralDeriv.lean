import Gaussian.Borell.RtPath.PointwiseDeriv

/-!
# Differentiating `R_t` under the integral

`R_t_deriv_eq_integral_deriv`: for `t > 0`, `dR_t/dt` is the integral of
`∂_t J(P_t f(x), P_t g(y))` against the product bivariate Gaussian measure.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

set_option maxHeartbeats 0 in
/-- Leibniz rule for `R_t`: for `t > 0`, `0 < ρ < 1`, and measurable `C³` functions `f, g` with
values in `(0, 1)` and polynomially growing gradients,

  `d/dt R_t = ∫ ∂_t J(P_t f(x), P_t g(y)) dμ_ρ(x, y)`,

where `μ_ρ` is the product of `n` bivariate Gaussians with correlation `ρ`.

The derivative of the integral comes from `R_t_integral_hasDerivAt`, and its integrand is
identified with the pointwise derivative by `R_t_pointwise_hasDerivAt_integrand`.
-/
lemma R_t_deriv_eq_integral_deriv {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (hf_meas : Measurable f)
    (hg_meas : Measurable g)
    (hf_smooth : ContDiff ℝ 3 f)
    (hg_smooth : ContDiff ℝ 3 g)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (ht : 0 < t) :
    deriv (fun s => R_t s f g ρ) t =
      let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
      ∫ (xy : Fin n → ℝ × ℝ),
        deriv (fun s => borellJ (ornsteinUhlenbeck' n s f (fun i => (xy i).1))
                                (ornsteinUhlenbeck' n s g (fun i => (xy i).2)) ρ) t ∂μn := by
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  let ε : ℝ := t / 2
  let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
  let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
  let F : ℝ → (Fin n → ℝ × ℝ) → ℝ := fun s xy =>
    borellJ (ornsteinUhlenbeck' n s f (x_coords xy))
            (ornsteinUhlenbeck' n s g (y_coords xy)) ρ
  let F' : ℝ → (Fin n → ℝ × ℝ) → ℝ := fun s xy =>
    deriv (fun u => borellJ u (ornsteinUhlenbeck' n s g (y_coords xy)) ρ)
          (ornsteinUhlenbeck' n s f (x_coords xy)) *
    deriv (fun s' => ornsteinUhlenbeck' n s' f (x_coords xy)) s +
    deriv (fun v => borellJ (ornsteinUhlenbeck' n s f (x_coords xy)) v ρ)
          (ornsteinUhlenbeck' n s g (y_coords xy)) *
    deriv (fun s' => ornsteinUhlenbeck' n s' g (y_coords xy)) s
  have h_R_eq : (fun s => R_t s f g ρ) = fun s => ∫ xy, F s xy ∂μn := by
    ext s
    simp only [R_t, R_t', gaussianNoiseStabilityJ', F, μn, x_coords, y_coords]
  rw [h_R_eq]
  have h_integral_hasDerivAt :
      HasDerivAt (fun s => ∫ xy, F s xy ∂μn) (∫ xy, F' t xy ∂μn) t := by
    simpa [μn, ε, x_coords, y_coords, F, F']
      using R_t_integral_hasDerivAt f g t ρ hρ hf hg hf_interior hg_interior
        hf_meas hg_meas hf_smooth hg_smooth hf_grad_growth hg_grad_growth ht
  rw [h_integral_hasDerivAt.deriv]
  congr 1
  ext xy
  have hε_pos : 0 < ε := by
    simp only [ε]
    linarith
  have ht_in_ball : t ∈ Metric.ball t ε := by
    simp only [Metric.mem_ball, dist_self]
    exact hε_pos
  have h_deriv_at_t :
      HasDerivAt (F · xy) (F' t xy) t := by
    simpa [ε, x_coords, y_coords, F, F']
      using R_t_pointwise_hasDerivAt_integrand f g t ρ hρ hf hg hf_interior hg_interior
        hf_meas hg_meas hf_smooth hg_smooth hf_grad_growth hg_grad_growth ht xy t ht_in_ball
  exact h_deriv_at_t.deriv.symm




end Gaussian
