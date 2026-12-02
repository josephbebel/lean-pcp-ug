import Gaussian.OU.PolynomialGrowth.BorellJMeasurability
import Gaussian.Borell.J.Range
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Gaussian.Borell.RtPath.Norms
import Gaussian.Borell.RtPath.WindowControl
import Gaussian.Borell.RtPath.ConstantControl
import Gaussian.Borell.RtPath.Envelope
import Gaussian.Borell.RtPath.IntegrandBound

/-!
# Pointwise and integrated derivative of the `R_t` integrand

`R_t_pointwise_hasDerivAt_integrand` differentiates `s ↦ J(P_s f(x), P_s g(y))` at every point
`(x, y)` and every `s` with `|s - t| < t/2`, and `R_t_integral_hasDerivAt` differentiates the
integral `R_s` at `s = t` by dominated differentiation
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le`), with the envelope of
`R_t_deriv_helpers.F'_norm_le_bound`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-- For `t > 0`, `0 < ρ < 1`, and measurable `C³` functions `f, g` with values in `(0, 1)` and
polynomially growing gradients: at every `(x, y)` and every `s` with `|s - t| < t/2`, the map
`s ↦ J(P_s f(x), P_s g(y))` has derivative `∂_u J · ∂_s P_s f(x) + ∂_v J · ∂_s P_s g(y)`
(`hasDerivAt_borellJ_ornsteinUhlenbeck`). -/
lemma R_t_pointwise_hasDerivAt_integrand {n : ℕ}
    (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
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
    ∀ xy, ∀ s ∈ Metric.ball t ε, HasDerivAt (F · xy) (F' s xy) s := by
  intro ε x_coords y_coords F F'
  have hPf_bounds : ∀ s xy, 0 < s → 0 < ornsteinUhlenbeck' n s f (x_coords xy) ∧
      ornsteinUhlenbeck' n s f (x_coords xy) < 1 := fun s xy hs =>
    ⟨ornsteinUhlenbeck'_pos (fun y => (hf_interior y).1) (fun y => (hf y).2) hf_meas,
     ornsteinUhlenbeck'_lt_one (fun y => (hf_interior y).2) (fun y => (hf y).1) hf_meas⟩
  have hPg_bounds : ∀ s xy, 0 < s → 0 < ornsteinUhlenbeck' n s g (y_coords xy) ∧
      ornsteinUhlenbeck' n s g (y_coords xy) < 1 := fun s xy hs =>
    ⟨ornsteinUhlenbeck'_pos (fun y => (hg_interior y).1) (fun y => (hg y).2) hg_meas,
     ornsteinUhlenbeck'_lt_one (fun y => (hg_interior y).2) (fun y => (hg y).1) hg_meas⟩
  have hρ_abs : |ρ| < 1 := abs_lt.mpr ⟨by linarith [hρ.1], hρ.2⟩
  intro xy s hs
  have hs_pos : 0 < s := by
    have : |s - t| < ε := Metric.mem_ball.mp hs
    simp only [ε] at this
    have : s > t - t / 2 := by linarith [abs_sub_lt_iff.mp this]
    linarith
  have hPf_s := hPf_bounds s xy hs_pos
  have hPg_s := hPg_bounds s xy hs_pos
  simp only [F, F']
  exact hasDerivAt_borellJ_ornsteinUhlenbeck f g s ρ (x_coords xy) (y_coords xy)
    hρ_abs hPf_s hPg_s hf hg hs_pos hf_smooth hg_smooth hf_grad_growth hg_grad_growth

/-- Under the hypotheses of `R_t_pointwise_hasDerivAt_integrand`, the integral
`s ↦ ∫ J(P_s f(x), P_s g(y)) dμ_ρ` has derivative
`∫ (∂_u J · ∂_t P_t f(x) + ∂_v J · ∂_t P_t g(y)) dμ_ρ` at `s = t`, where `μ_ρ` is the product of
`n` bivariate Gaussians with correlation `ρ`. -/
lemma R_t_integral_hasDerivAt {n : ℕ}
    (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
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
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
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
    HasDerivAt (fun s => ∫ xy, F s xy ∂μn) (∫ xy, F' t xy ∂μn) t := by
  intro μn x_coords y_coords F F'
  let ε : ℝ := t / 2
  have h_pointwise :=
    R_t_pointwise_hasDerivAt_integrand f g t ρ hρ hf hg hf_interior hg_interior
      hf_meas hg_meas hf_smooth hg_smooth hf_grad_growth hg_grad_growth ht
  obtain ⟨Cf, mf, hCf_pos, hmf_nonneg, hf_grad_bound⟩ := hf_grad_growth
  obtain ⟨Cg, mg, hCg_pos, hmg_nonneg, hg_grad_bound⟩ := hg_grad_growth
  let m := max mf mg
  let C := max Cf Cg
  let ρ_max := Real.exp (-t / 2)
  let σ_min := Real.sqrt (1 - Real.exp (-t))
  have hσ_min_pos : 0 < σ_min := by
    apply Real.sqrt_pos.mpr
    have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith : -t < 0)
    linarith
  let kmax_max := Real.exp (-t) / σ_min
  let C0_max := 1 + 2 * (2 : ℝ)^m
  let γn_unif := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let Cz_max := ∫ z, (1 + ‖z‖^(m + 1)) ∂γn_unif
  let CxConst_max := 8 * (n : ℝ) * C * C0_max * (ρ_max + kmax_max)
  let K := 2 * (CxConst_max * (2 * Cz_max + 1) + 1)
  let bound : (Fin n → ℝ × ℝ) → ℝ := fun xy =>
    K * (1 + ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := bound) (s := Metric.ball t ε)
    (hs := Metric.ball_mem_nhds t (by
      have hε_pos : 0 < ε := by simp only [ε]; linarith
      exact hε_pos)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · apply Filter.eventually_of_mem
      (Metric.ball_mem_nhds t (by
        have hε_pos : 0 < ε := by simp only [ε]; linarith
        exact hε_pos))
    intro s hs
    simp only [F]
    have hs_pos : 0 < s := by
      have : |s - t| < ε := Metric.mem_ball.mp hs
      simp only [ε] at this
      have : s > t - t / 2 := by linarith [abs_sub_lt_iff.mp this]
      linarith
    exact aestronglymeasurable_borellJ_ornsteinUhlenbeck ρ hρ f g s
      hf hg
      (fun xy => ⟨ornsteinUhlenbeck'_pos (fun y => (hf_interior y).1) (fun y => (hf y).2) hf_meas,
                 ornsteinUhlenbeck'_lt_one (fun y => (hf_interior y).2) (fun y => (hf y).1) hf_meas⟩)
      (fun xy => ⟨ornsteinUhlenbeck'_pos (fun y => (hg_interior y).1) (fun y => (hg y).2) hg_meas,
                 ornsteinUhlenbeck'_lt_one (fun y => (hg_interior y).2) (fun y => (hg y).1) hg_meas⟩)
      hf_smooth hg_smooth μn
  · simp only [F]
    have hPf_t : ∀ xy, 0 < ornsteinUhlenbeck' n t f (x_coords xy) ∧
        ornsteinUhlenbeck' n t f (x_coords xy) < 1 := fun xy =>
      ⟨ornsteinUhlenbeck'_pos (fun y => (hf_interior y).1) (fun y => (hf y).2) hf_meas,
       ornsteinUhlenbeck'_lt_one (fun y => (hf_interior y).2) (fun y => (hf y).1) hf_meas⟩
    have hPg_t : ∀ xy, 0 < ornsteinUhlenbeck' n t g (y_coords xy) ∧
        ornsteinUhlenbeck' n t g (y_coords xy) < 1 := fun xy =>
      ⟨ornsteinUhlenbeck'_pos (fun y => (hg_interior y).1) (fun y => (hg y).2) hg_meas,
       ornsteinUhlenbeck'_lt_one (fun y => (hg_interior y).2) (fun y => (hg y).1) hg_meas⟩
    have h_F_bound : ∀ xy, ‖F t xy‖ ≤ 1 := fun xy => by
      simp only [F, Real.norm_eq_abs]
      have hx_range :
          0 ≤ ornsteinUhlenbeck' n t f (x_coords xy) ∧
          ornsteinUhlenbeck' n t f (x_coords xy) ≤ 1 :=
        ⟨le_of_lt (hPf_t xy).1, le_of_lt (hPf_t xy).2⟩
      have hy_range :
          0 ≤ ornsteinUhlenbeck' n t g (y_coords xy) ∧
          ornsteinUhlenbeck' n t g (y_coords xy) ≤ 1 :=
        ⟨le_of_lt (hPg_t xy).1, le_of_lt (hPg_t xy).2⟩
      have hb := borellJ_range _ _ ρ hx_range hy_range hρ
      rw [abs_le]
      constructor
      · linarith [hb.1]
      · calc borellJ _ _ ρ ≤ min _ _ := hb.2
          _ ≤ 1 := by
            apply min_le_of_left_le
            exact hx_range.2
    have h_F_meas : AEStronglyMeasurable (F t) μn := by
      simp only [F]
      exact aestronglymeasurable_borellJ_ornsteinUhlenbeck ρ hρ f g t
        hf hg
        (fun xy => ⟨ornsteinUhlenbeck'_pos (fun y => (hf_interior y).1) (fun y => (hf y).2) hf_meas,
                   ornsteinUhlenbeck'_lt_one (fun y => (hf_interior y).2) (fun y => (hf y).1) hf_meas⟩)
        (fun xy => ⟨ornsteinUhlenbeck'_pos (fun y => (hg_interior y).1) (fun y => (hg y).2) hg_meas,
                   ornsteinUhlenbeck'_lt_one (fun y => (hg_interior y).2) (fun y => (hg y).1) hg_meas⟩)
        hf_smooth hg_smooth μn
    exact MeasureTheory.Integrable.of_bound h_F_meas 1 (ae_of_all _ h_F_bound)
  · simp only [F']
    have hf_grad : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m) :=
      ⟨Cf, mf, hCf_pos, hmf_nonneg, hf_grad_bound⟩
    have hg_grad : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m) :=
      ⟨Cg, mg, hCg_pos, hmg_nonneg, hg_grad_bound⟩
    exact aestronglymeasurable_F'_integrand f g t ρ hρ hf hg hf_interior hg_interior
      hf_meas hg_meas ht hf_smooth hg_smooth hf_grad hg_grad μn
  · filter_upwards with xy
    intro s hs
    simp only [F', Real.norm_eq_abs, bound]
    have hs_ball : |s - t| < ε := Metric.mem_ball.mp hs
    have hs_pos : 0 < s := s_pos_of_ball t s ε ht rfl hs_ball
    have hs_ge : t / 2 ≤ s := s_ge_half_t t s ε rfl hs_ball
    exact R_t_deriv_helpers.F'_norm_le_bound f g s t ρ Cf Cg mf mg m hρ hf hg hf_interior hg_interior
      hf_meas hg_meas hf_smooth hg_smooth hCf_pos hCg_pos hmf_nonneg hmg_nonneg
      hf_grad_bound hg_grad_bound ht hs_pos hs_ge rfl xy
  · simp only [bound]
    have hm_nonneg' : 0 ≤ m + 1 := by
      have hm_nn : 0 ≤ m := le_max_iff.mpr (Or.inl hmf_nonneg)
      linarith
    have hK_nn : 0 ≤ K := K_nonneg Cf Cg m t hCf_pos ht
    simpa [K, CxConst_max, Cz_max, γn_unif, C0_max, kmax_max, σ_min, ρ_max, C, m]
      using bound_integrable_bivariateGaussian (n := n) ρ hρ K m hm_nonneg' hK_nn
  · filter_upwards with xy
    intro s hs
    exact h_pointwise xy s hs

end Gaussian
