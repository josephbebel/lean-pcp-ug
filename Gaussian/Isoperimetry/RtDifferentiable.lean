import Gaussian.Borell.RtPath.CoeffAlgebra
import Gaussian.Borell.RtPath.Norms
import Gaussian.Borell.RtPath.WindowControl
import Gaussian.Borell.RtPath.ConstantControl
import Gaussian.Borell.RtPath.Envelope
import Gaussian.Borell.RtPath.IntegrandBound
import Gaussian.Borell.RtPath.IntegralDeriv
import Gaussian.OU.Range

/-!
# Differentiability of the Borell path `R_t`

`R_t t f g ρ = E_ρ[J(P_t f(X), P_t g(Y))]` is the Mossel–Neeman interpolation path, with
`J = borellJ`, `P_t` the Ornstein–Uhlenbeck semigroup and `(X, Y)` a `ρ`-correlated Gaussian
pair. `R_t_differentiableOn_Ioi`: for `C³` functions `f, g` with values uniformly inside
`(0,1)` and polynomially growing gradients, `t ↦ R_t t f g ρ` is differentiable on `(0, ∞)`.
-/

open Finset
namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical


/-! ### Auxiliary lemma -/

/-- Convert uniform interior bounds to strict interior bounds. -/
lemma uniform_interior_to_strict {α : Type*} (f : α → ℝ) (ε : ℝ) (hε : 0 < ε)
    (h_uniform : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε) : ∀ x, 0 < f x ∧ f x < 1 := by
  intro x
  have hx := h_uniform x
  constructor
  · exact lt_of_lt_of_le hε hx.1
  · exact lt_of_le_of_lt hx.2 (by linarith [hε])

set_option maxHeartbeats 0 in
/-- **`R_t` is differentiable on `(0, ∞)`.** For `0 < ρ < 1` and `C³` functions `f, g` with
`ε ≤ f, g ≤ 1 - ε` for some `ε > 0` and gradients bounded by `C (1 + ‖y‖^m)`, the path
`t ↦ R_t t f g ρ` is differentiable on `(0, ∞)`.

The proof differentiates under the integral (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`)
on the ball of radius `t/2` around `t`: the pointwise `t`-derivative of the integrand comes from
`hasDerivAt_borellJ_ornsteinUhlenbeck`, the interior bounds keep `P_s f` and `P_s g` in `(0,1)`
where `borellJ` is smooth, and the dominating function `K (1 + Σᵢ (‖xᵢ‖ + ‖yᵢ‖))^(m+1)` is
supplied by `F'_norm_le_bound` and is integrable by `bound_integrable_bivariateGaussian`. -/
lemma R_t_differentiableOn_Ioi {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (εf : ℝ) (hεf : 0 < εf)
    (hf_uniform_interior : ∀ x, εf ≤ f x ∧ f x ≤ 1 - εf)
    (εg : ℝ) (hεg : 0 < εg)
    (hg_uniform_interior : ∀ x, εg ≤ g x ∧ g x ≤ 1 - εg)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_smooth : ContDiff ℝ 3 f) (hg_smooth : ContDiff ℝ 3 g)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m)) :
  DifferentiableOn ℝ (fun t => R_t t f g ρ) (Set.Ioi 0) := by
  classical
  intro t ht
  simp only [Set.mem_Ioi] at ht

  -- Convert uniform interior bounds into strict interior bounds.
  have hf_interior : ∀ x, 0 < f x ∧ f x < 1 := by
    intro x
    have hx := hf_uniform_interior x
    constructor
    · exact lt_of_lt_of_le hεf hx.1
    · exact lt_of_le_of_lt hx.2 (by linarith [hεf])
  have hg_interior : ∀ x, 0 < g x ∧ g x < 1 := by
    intro x
    have hx := hg_uniform_interior x
    constructor
    · exact lt_of_lt_of_le hεg hx.1
    · exact lt_of_le_of_lt hx.2 (by linarith [hεg])

  -- Set up notation for the bivariate Gaussian integral defining R_t.
  let μn : Measure (Fin n → ℝ × ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
  let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
  let F : ℝ → (Fin n → ℝ × ℝ) → ℝ := fun s xy =>
    borellJ (ornsteinUhlenbeck' n s f (x_coords xy))
            (ornsteinUhlenbeck' n s g (y_coords xy)) ρ

  -- Pointwise t-derivative integrand (chain rule).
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

  -- Bounds ensuring we stay in the smooth region (0,1) for borellJ.
  have hf_pos : ∀ y, 0 < f y := fun y => (hf_interior y).1
  have hf_lt : ∀ y, f y < 1 := fun y => (hf_interior y).2
  have hg_pos : ∀ y, 0 < g y := fun y => (hg_interior y).1
  have hg_lt : ∀ y, g y < 1 := fun y => (hg_interior y).2

  have hPf_bounds : ∀ s xy, 0 < s →
      0 < ornsteinUhlenbeck' n s f (x_coords xy) ∧ ornsteinUhlenbeck' n s f (x_coords xy) < 1 :=
    fun s xy _hs =>
      ⟨ornsteinUhlenbeck'_pos hf_pos (fun y => (hf y).2) hf_meas,
       ornsteinUhlenbeck'_lt_one hf_lt (fun y => (hf y).1) hf_meas⟩

  have hPg_bounds : ∀ s xy, 0 < s →
      0 < ornsteinUhlenbeck' n s g (y_coords xy) ∧ ornsteinUhlenbeck' n s g (y_coords xy) < 1 :=
    fun s xy _hs =>
      ⟨ornsteinUhlenbeck'_pos hg_pos (fun y => (hg y).2) hg_meas,
       ornsteinUhlenbeck'_lt_one hg_lt (fun y => (hg y).1) hg_meas⟩

  -- Correlation bound used for borellJ differentiability.
  have hρ_abs : |ρ| < 1 := abs_lt.mpr ⟨by linarith [hρ.1], hρ.2⟩

  -- HasDerivAt for the pointwise integrand F(·,xy) on a small neighborhood of t.
  let ε : ℝ := t / 2
  have hε_pos : 0 < ε := by simp only [ε]; linarith
  have h_hasDerivAt_F : ∀ xy, ∀ s ∈ Metric.ball t ε, HasDerivAt (F · xy) (F' s xy) s := by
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

  -- Apply Leibniz rule under the bivariate Gaussian product measure.
  have h_integral_hasDerivAt :
      HasDerivAt (fun s => ∫ xy, F s xy ∂μn) (∫ xy, F' t xy ∂μn) t := by
    -- Get polynomial growth constants for ∂/∂t of P_t f and P_t g.
    obtain ⟨Cf, mf, hCf_pos, hmf_nonneg, hf_grad_bound⟩ := hf_grad_growth
    obtain ⟨Cg, mg, hCg_pos, hmg_nonneg, hg_grad_bound⟩ := hg_grad_growth
    let m : ℝ := max mf mg
    have hmf_le : mf ≤ m := le_max_left _ _
    have hmg_le : mg ≤ m := le_max_right _ _
    have hm_nonneg : 0 ≤ m := le_trans hmf_nonneg (le_max_left _ _)
    let C : ℝ := max Cf Cg
    have hC_pos : 0 < C := lt_of_lt_of_le hCf_pos (le_max_left _ _)

    -- Uniform bounds for s-dependent factors over ball(t, t/2).
    let ρ_max := Real.exp (-t / 2)
    let σ_min := Real.sqrt (1 - Real.exp (-t))
    have hσ_min_pos : 0 < σ_min := by
      apply Real.sqrt_pos.mpr
      have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith : -t < 0)
      linarith
    let kmax_max := Real.exp (-t) / σ_min

    let C0_max := 1 + 2 * (2 : ℝ) ^ m
    let γn_unif := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    -- `Cz_max` is the Gaussian moment `∫ (1 + ‖z‖^(m+1)) dγₙ` that appears in the derivative
    -- bounds for `P_t f` and `P_t g`.
    let Cz_max := ∫ z, (1 + ‖z‖ ^ (m + 1)) ∂γn_unif
    let CxConst_max := 8 * (n : ℝ) * C * C0_max * (ρ_max + kmax_max)
    -- `K` and `bound` are the constant and dominating function of `F'_norm_le_bound`.
    let K := 2 * (CxConst_max * (2 * Cz_max + 1) + 1)
    let bound : (Fin n → ℝ × ℝ) → ℝ := fun xy =>
      K * (1 + (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖))) ^ (m + 1)

    -- Use the parametric differentiation lemma.
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := bound) (x₀ := t) (s := Metric.ball t ε) (hs := Metric.ball_mem_nhds t hε_pos) ?_ ?_ ?_ ?_ ?_ ?_).2

    · -- Condition 1: ∀ᶠ x in 𝓝 t, AEStronglyMeasurable (F x) μn
      apply Filter.eventually_of_mem (Metric.ball_mem_nhds t hε_pos)
      intro s hs
      have hs_pos : 0 < s := by
        have : |s - t| < ε := Metric.mem_ball.mp hs
        simp only [ε] at this
        have : s > t - t / 2 := by linarith [abs_sub_lt_iff.mp this]
        linarith
      exact aestronglymeasurable_borellJ_ornsteinUhlenbeck ρ hρ f g s hf hg
        (fun xy => hPf_bounds s xy hs_pos) (fun xy => hPg_bounds s xy hs_pos) hf_smooth hg_smooth μn

    · -- Condition 2: Integrable (F t) μn
      have h_F_meas : AEStronglyMeasurable (F t) μn := by
        exact aestronglymeasurable_borellJ_ornsteinUhlenbeck ρ hρ f g t hf hg
          (fun xy => hPf_bounds t xy ht) (fun xy => hPg_bounds t xy ht) hf_smooth hg_smooth μn
      have h_F_bound : ∀ xy, ‖F t xy‖ ≤ 1 := fun xy => by
        simp only [F, Real.norm_eq_abs]
        have hx_range : 0 ≤ ornsteinUhlenbeck' n t f (x_coords xy) ∧
            ornsteinUhlenbeck' n t f (x_coords xy) ≤ 1 :=
          (ornsteinUhlenbeck'_range_01 (n := n) f hf t (x_coords xy))
        have hy_range : 0 ≤ ornsteinUhlenbeck' n t g (y_coords xy) ∧
            ornsteinUhlenbeck' n t g (y_coords xy) ≤ 1 :=
          (ornsteinUhlenbeck'_range_01 (n := n) g hg t (y_coords xy))
        have hb := borellJ_range _ _ ρ hx_range hy_range hρ
        rw [abs_le]
        constructor
        · linarith [hb.1]
        · calc borellJ _ _ ρ ≤ min _ _ := hb.2
            _ ≤ 1 := by
              exact le_trans (min_le_left _ _) hx_range.2
      exact MeasureTheory.Integrable.of_bound h_F_meas 1 (ae_of_all _ h_F_bound)

    · -- Condition 3: AEStronglyMeasurable (F' t) μn
      have hf_grad : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
          ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m) :=
        ⟨Cf, mf, hCf_pos, hmf_nonneg, hf_grad_bound⟩
      have hg_grad : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
          ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖ ^ m) :=
        ⟨Cg, mg, hCg_pos, hmg_nonneg, hg_grad_bound⟩
      exact aestronglymeasurable_F'_integrand f g t ρ hρ hf hg hf_interior hg_interior
        hf_meas hg_meas ht hf_smooth hg_smooth hf_grad hg_grad μn

    · -- Condition 4: ∀ᵐ a ∂μn, ∀ x ∈ ball t ε, ‖F' x a‖ ≤ bound a
      -- by `F'_norm_le_bound` (in `Gaussian.Borell.RtPath.IntegrandBound`).
      filter_upwards with xy
      intro s hs
      simp only [F', Real.norm_eq_abs, bound]
      have hs_ball : |s - t| < ε := Metric.mem_ball.mp hs
      have hs_pos : 0 < s := s_pos_of_ball t s ε ht rfl hs_ball
      have hs_ge : t / 2 ≤ s := s_ge_half_t t s ε rfl hs_ball
      exact R_t_deriv_helpers.F'_norm_le_bound f g s t ρ Cf Cg mf mg m hρ hf hg hf_interior hg_interior
        hf_meas hg_meas hf_smooth hg_smooth hCf_pos hCg_pos hmf_nonneg hmg_nonneg
        hf_grad_bound hg_grad_bound ht hs_pos hs_ge rfl xy

    · -- Condition 5: Integrable bound μn
      have hm_bound : 0 ≤ m + 1 := by linarith [hm_nonneg]
      have hK_nonneg : 0 ≤ K := K_nonneg Cf Cg m t hCf_pos ht
      simpa [bound] using (bound_integrable_bivariateGaussian (n := n) ρ hρ K m hm_bound hK_nonneg)

    · -- Condition 6: pointwise HasDerivAt in the neighborhood
      refine ae_of_all _ ?_
      intro xy s hs
      exact h_hasDerivAt_F xy s hs

  -- Conclude differentiability for the original R_t path.
  have h_R_hasDerivAt :
      HasDerivAt (fun s => R_t s f g ρ) (∫ xy, F' t xy ∂μn) t := by
    simpa [h_R_eq] using h_integral_hasDerivAt
  exact h_R_hasDerivAt.differentiableAt.differentiableWithinAt



end Gaussian
