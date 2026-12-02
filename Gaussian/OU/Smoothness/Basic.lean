import Gaussian.OU.KernelDensity.Domination

/-!
# Continuity and first derivative of the Ornstein–Uhlenbeck semigroup

For `t > 0` and bounded measurable `g`, the Ornstein–Uhlenbeck semigroup
`P_t g(x) = ∫ g(y) K_t(x, y) dy` (`ornsteinUhlenbeck'`, with kernel density `ouKernelDensity`) is
continuous, has Fréchet derivative `∫ g(y) D_x K_t(x, y) dy`, and is `C¹`. Each proof
differentiates or passes to the limit under the integral, dominating `K_t(x, ·)` for `x` in the
unit ball around `x₀` by `A · ∏ᵢ exp(a |yᵢ|) · K_t(x₀, ·)`, which is integrable.

## Main results

* `ornsteinUhlenbeck'_continuous_of_bdd`
* `ornsteinUhlenbeck'_hasFDerivAt_of_bdd`
* `ornsteinUhlenbeck'_contDiff_one_of_bdd`
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Regularization

open KernelInterior

/-- For `t > 0`, `P_t g` is continuous when `g` is bounded and measurable.

The proof writes `P_t g(x) = ∫ g(y) K_t(x, y) dy` and applies `continuousAt_of_dominated` at each
`x₀`: for `x` in the unit ball around `x₀`, `|g(y) K_t(x, y)| ≤ M A ∏ᵢ exp(a |yᵢ|) K_t(x₀, y)`
(`ouKernelDensity_ball_domination`), an integrable function of `y`. -/
lemma ornsteinUhlenbeck'_continuous_of_bdd {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ M : ℝ, ∀ y, |g y| ≤ M) :
    Continuous (ornsteinUhlenbeck' n t g) := by
  -- Kernel representation `P_t g(x) = ∫ g(y) K_t(x,y) dy` and dominated convergence

  obtain ⟨M, hM⟩ := hg_bdd
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)

  have h_kernel_form : ∀ x, ornsteinUhlenbeck' n t g x = ∫ y, g y * ouKernelDensity t x y := by
    intro x
    exact ornsteinUhlenbeck'_eq_integral_ouKernelDensity ht hg_meas x
      (integrable_bdd_mul_ouKernelDensity ht hg_meas hM hM_nonneg x)

  have h_eq : ornsteinUhlenbeck' n t g = fun x => ∫ y, g y * ouKernelDensity t x y :=
    funext h_kernel_form
  rw [h_eq]

  let F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x y => g y * ouKernelDensity t x y

  rw [continuous_iff_continuousAt]
  intro x₀

  -- Exponential domination of the kernel ratio:
  -- for x ∈ ball(x₀,1), K_t(x,y) ≤ A(x₀) * (∏ᵢ exp(a * |yᵢ|)) * K_t(x₀,y).
  let a : ℝ := |ouRho t| / (ouSigma t)^2
  let A : ℝ :=
    (∏ i : Fin n, Real.exp ((|ouRho t|^2 / (2 * (ouSigma t)^2)) * (2 * |x₀ i| + 1)))

  apply MeasureTheory.continuousAt_of_dominated
      (bound := fun y =>
        M * A * (∏ i : Fin n, Real.exp (a * |y i|)) * ouKernelDensity t x₀ y)
  · -- measurability
    filter_upwards with x
    exact (hg_meas.mul (ouKernelDensity_measurable_snd t x)).aestronglyMeasurable
  · -- domination on the unit ball around x₀
    filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
    refine ae_of_all _ (fun y => ?_)
    have hKdom := ouKernelDensity_ball_domination (n := n) (t := t) ht x₀ x y hx
    have hKnonneg := ouKernelDensity_nonneg (n := n) t x y
    -- `‖g y * K‖ ≤ M * K`.
    have hg' : |g y| ≤ M := hM y
    have h1 : ‖g y * ouKernelDensity t x y‖ ≤ M * ouKernelDensity t x y := by
      -- `‖g y * K‖ = |g y| * K` since `K ≥ 0`.
      have : ‖g y * ouKernelDensity t x y‖ = |g y| * ouKernelDensity t x y := by
        simp [Real.norm_eq_abs, abs_of_nonneg hKnonneg]
      rw [this]
      exact mul_le_mul_of_nonneg_right hg' hKnonneg
    have hA_nonneg : 0 ≤ A := by
      have : ∀ i : Fin n, 0 ≤ Real.exp ((|ouRho t|^2 / (2 * (ouSigma t)^2)) * (2 * |x₀ i| + 1)) := by
        intro i; exact Real.exp_nonneg _
      simpa [A] using Finset.prod_nonneg (s := (Finset.univ : Finset (Fin n))) (fun i _ => this i)
    have hmul :
        M * ouKernelDensity t x y ≤
          M * (A * (∏ i : Fin n, Real.exp (a * |y i|)) * ouKernelDensity t x₀ y) := by
      have : ouKernelDensity t x y ≤ A * (∏ i : Fin n, Real.exp (a * |y i|)) * ouKernelDensity t x₀ y := by
        simpa [A, a, mul_assoc] using hKdom
      gcongr
    calc ‖g y * ouKernelDensity t x y‖
        ≤ M * ouKernelDensity t x y := h1
      _ ≤ M * (A * (∏ i : Fin n, Real.exp (a * |y i|)) * ouKernelDensity t x₀ y) := hmul
      _ = M * A * (∏ i : Fin n, Real.exp (a * |y i|)) * ouKernelDensity t x₀ y := by ring
  · -- integrability of the bound
    have h2 : Integrable (fun y : Fin n → ℝ => (∏ i : Fin n, Real.exp (a * |y i|)) *
        ouKernelDensity t x₀ y) volume :=
      integrable_prod_exp_mul_abs_mul_ouKernelDensity (n := n) (t := t) ht a x₀
    convert (h2.const_mul (M * A)) using 1
    ext y
    ring
  · -- continuity in x of the integrand, since K_t(·, y) is smooth
    filter_upwards with y
    have h_smooth : ContDiff ℝ ⊤ (fun x => ouKernelDensity t x y) :=
      ouKernelDensity_contDiff_fst y
    exact h_smooth.continuous.continuousAt.const_smul (g y)

/-- For `t > 0` and bounded measurable `g`, `P_t g` has Fréchet derivative
`D(P_t g)(x₀) = ∫ g(y) D_x K_t(x₀, y) dy`.

The proof applies `hasFDerivAt_integral_of_dominated_of_fderiv_le` on the unit ball around `x₀`,
with the bound `M C₁ (2 + ‖x₀‖) A ∏ᵢ exp((a + 1) |yᵢ|) K_t(x₀, y)` obtained from
`ouKernelDensity_fderiv_norm_bound` and `ouKernelDensity_ball_domination`. -/
lemma ornsteinUhlenbeck'_hasFDerivAt_of_bdd {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ M : ℝ, ∀ y, |g y| ≤ M) (x₀ : Fin n → ℝ) :
    HasFDerivAt (ornsteinUhlenbeck' n t g)
      (∫ y, g y • fderiv ℝ (fun x' => ouKernelDensity t x' y) x₀) x₀ := by
  obtain ⟨M, hM⟩ := hg_bdd
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)

  have h_kernel_form : ∀ x, ornsteinUhlenbeck' n t g x = ∫ y, g y * ouKernelDensity t x y := by
    intro x
    exact ornsteinUhlenbeck'_eq_integral_ouKernelDensity ht hg_meas x
      (integrable_bdd_mul_ouKernelDensity ht hg_meas hM hM_nonneg x)

  have h_eq : ornsteinUhlenbeck' n t g = fun x => ∫ y, g y * ouKernelDensity t x y :=
    funext h_kernel_form
  rw [h_eq]

  let F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x y => g y * ouKernelDensity t x y
  let F' : (Fin n → ℝ) → (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ) :=
    fun x y => g y • fderiv ℝ (fun x' => ouKernelDensity t x' y) x

  let ε : ℝ := 1
  have hε_pos : 0 < ε := one_pos

  -- Exponential domination parameters for comparing `K_t(x, ·)` to `K_t(x₀, ·)` on `ball x₀ 1`.
  let a : ℝ := |ouRho t| / (ouSigma t)^2
  let A : ℝ :=
    (∏ i : Fin n, Real.exp ((|ouRho t|^2 / (2 * (ouSigma t)^2)) * (2 * |x₀ i| + 1)))
  -- A kernel-derivative constant.
  let C₁ : ℝ := ((n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1)

  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (s := Metric.ball x₀ ε) (F := F)
      (F' := F')
      (bound := fun y =>
        M * C₁ * (1 + ‖x₀‖ + 1) * A *
          (∏ i : Fin n, Real.exp ((a + 1) * |y i|)) * ouKernelDensity t x₀ y)
      (hs := Metric.ball_mem_nhds x₀ hε_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · -- Condition 1: F(x,·) is AEStronglyMeasurable for x near x₀
    filter_upwards [Metric.ball_mem_nhds x₀ hε_pos] with x _hx
    exact (hg_meas.mul (ouKernelDensity_measurable_snd t x)).aestronglyMeasurable
  · -- Condition 2: F(x₀,·) is integrable
    exact integrable_bdd_mul_ouKernelDensity ht hg_meas hM hM_nonneg x₀
  · -- Condition 3: F'(x₀,·) is AEStronglyMeasurable
    apply AEStronglyMeasurable.smul hg_meas.aestronglyMeasurable
    -- explicit formula: fderiv K(x₀, y) = K(x₀, y) • ((ρ/σ²) • ∑_i (y_i - ρ x₀_i) • proj_i)
    have h_eq : ∀ y, fderiv ℝ (fun x' => ouKernelDensity t x' y) x₀ =
        ouKernelDensity t x₀ y • ((ouRho t / (ouSigma t)^2) •
          (∑ i : Fin n, (y i - ouRho t * x₀ i) •
            (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) := fun y =>
      ouKernelDensity_fderiv_eq ht x₀ y
    simp_rw [h_eq]
    have hK_meas : Measurable (fun y => ouKernelDensity t x₀ y) :=
      ouKernelDensity_measurable_snd t x₀
    -- The linear functional part is continuous in y
    have hL_cont : Continuous (fun (y : Fin n → ℝ) => (ouRho t / (ouSigma t)^2) •
        (∑ i : Fin n, (y i - ouRho t * x₀ i) •
          (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) := by
      change Continuous ((fun _ : Fin n → ℝ => ouRho t / (ouSigma t)^2) •
        (fun y : Fin n → ℝ => ∑ i : Fin n, (y i - ouRho t * x₀ i) •
          (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)))
      apply Continuous.smul continuous_const
      apply continuous_finsetSum
      intro i _
      change Continuous ((fun y : Fin n → ℝ => y i - ouRho t * x₀ i) •
        fun _ : Fin n → ℝ => (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))
      exact ((continuous_apply i).sub continuous_const).smul continuous_const
    exact (hK_meas.aestronglyMeasurable.smul hL_cont.aestronglyMeasurable)
  · -- Condition 4: ‖F'(x,y)‖ ≤ bound(y) uniformly for x ∈ ball(x₀, ε)
    refine ae_of_all _ (fun y => ?_)
    intro x hx
    have hgy : |g y| ≤ M := hM y
    have hKnonneg := ouKernelDensity_nonneg (n := n) t x y
    have hKdom := ouKernelDensity_ball_domination (n := n) (t := t) ht x₀ x y hx
    -- Bound `‖fderiv K‖` by `C₁ * K * (1 + ‖y‖ + ‖x‖)`.
    have hfderiv :
        ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ ≤
          C₁ * ouKernelDensity t x y * (1 + ‖y‖ + ‖x‖) := by
      simpa [C₁, mul_assoc, mul_left_comm, mul_comm] using ouKernelDensity_fderiv_norm_bound (n := n) (t := t) ht x y
    -- Replace `1 + ‖y‖ + ‖x‖` by a product bound and then by exponentials in the coordinates.
    have hxy :
        (1 + ‖y‖ + ‖x‖) ≤ (1 + ‖x₀‖ + 1) * (∏ i : Fin n, Real.exp (1 * |y i|)) := by
      have hx0 : ‖x‖ ≤ ‖x₀‖ + 1 := by
        have : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
          simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using (norm_add_le x₀ (x - x₀))
        have : ‖x‖ ≤ ‖x₀‖ + 1 := this.trans (by gcongr; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hx))
        exact this
      have hy_le : ‖y‖ ≤ ∑ i : Fin n, |y i| := by
        -- Use the sup-norm characterization: it suffices to bound each coordinate.
        have hr : 0 ≤ (∑ i : Fin n, |y i|) := by positivity
        refine (pi_norm_le_iff_of_nonneg (x := y) hr).2 ?_
        intro i
        have : |y i| ≤ ∑ j : Fin n, |y j| := by
          simpa using
            (Finset.single_le_sum (f := fun j : Fin n => |y j|)
              (fun j _ => abs_nonneg (y j)) (Finset.mem_univ i))
        simpa [Real.norm_eq_abs] using this
      have h1 : 1 + ‖y‖ ≤ Real.exp (‖y‖) := by
        simpa [add_comm, add_left_comm, add_assoc] using add_one_le_exp (‖y‖)
      have h2 : Real.exp (‖y‖) ≤ Real.exp (∑ i : Fin n, |y i|) := by
        exact Real.exp_le_exp.mpr hy_le
      have h3 : Real.exp (∑ i : Fin n, |y i|) = ∏ i : Fin n, Real.exp (1 * |y i|) := by
        simp [Real.exp_sum, mul_comm]
      have hy_exp : 1 + ‖y‖ ≤ ∏ i : Fin n, Real.exp (1 * |y i|) := by
        exact h1.trans (h2.trans_eq h3)
      -- `1 + ‖y‖ + ‖x‖ ≤ (1 + ‖x₀‖ + 1) * (1 + ‖y‖)` and then apply `hy_exp`.
      have hsum : 1 + ‖y‖ + ‖x‖ ≤ (1 + ‖x₀‖ + 1) * (1 + ‖y‖) := by
        -- `1 + ‖y‖ + ‖x‖ ≤ (1 + ‖x‖) * (1 + ‖y‖)` and bound `‖x‖`.
        have hmul : 1 + ‖y‖ + ‖x‖ ≤ (1 + ‖x‖) * (1 + ‖y‖) := by
          nlinarith [norm_nonneg x, norm_nonneg y]
        have hx' : (1 + ‖x‖) ≤ (1 + ‖x₀‖ + 1) := by linarith [hx0]
        have hmul' : (1 + ‖x‖) * (1 + ‖y‖) ≤ (1 + ‖x₀‖ + 1) * (1 + ‖y‖) := by
          gcongr
        exact hmul.trans hmul'
      have hx0' : 0 ≤ (1 + ‖x₀‖ + 1) := by nlinarith [norm_nonneg x₀]
      exact hsum.trans (mul_le_mul_of_nonneg_left hy_exp hx0')
    have hA_nonneg : 0 ≤ A := by
      have : ∀ i : Fin n, 0 ≤ Real.exp ((|ouRho t|^2 / (2 * (ouSigma t)^2)) * (2 * |x₀ i| + 1)) := by
        intro i; exact Real.exp_nonneg _
      simpa [A] using Finset.prod_nonneg (s := (Finset.univ : Finset (Fin n))) (fun i _ => this i)
    have h_exp_a_nonneg : 0 ≤ (∏ i : Fin n, Real.exp (a * |y i|)) := by
      have : ∀ i : Fin n, 0 ≤ Real.exp (a * |y i|) := by intro i; exact Real.exp_nonneg _
      simpa using Finset.prod_nonneg (s := (Finset.univ : Finset (Fin n))) (fun i _ => this i)
    have h_exp1_nonneg : 0 ≤ (∏ i : Fin n, Real.exp (1 * |y i|)) := by
      have : ∀ i : Fin n, 0 ≤ Real.exp (1 * |y i|) := by intro i; exact Real.exp_nonneg _
      simpa using Finset.prod_nonneg (s := (Finset.univ : Finset (Fin n))) (fun i _ => this i)
    have h_exp_a1 :
        (∏ i : Fin n, Real.exp (a * |y i|)) * (∏ i : Fin n, Real.exp (1 * |y i|)) =
          ∏ i : Fin n, Real.exp ((a + 1) * |y i|) := by
      classical
      -- pointwise: exp(a|y|) * exp(1|y|) = exp((a+1)|y|), then take product.
      simp [Real.exp_add, add_mul, Finset.prod_mul_distrib]
    have hKdom' :
        ouKernelDensity t x y ≤ A * (∏ i : Fin n, Real.exp (a * |y i|)) * ouKernelDensity t x₀ y := by
      simpa [A, a, mul_assoc] using hKdom
    have h_eqnorm : ‖F' x y‖ = |g y| * ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ := by
      simp [F', Real.norm_eq_abs, norm_smul]
    rw [h_eqnorm]
    have hC₁_nonneg : 0 ≤ C₁ := by
      have hC₁_ge_one : 1 ≤ C₁ := by
        dsimp [C₁]
        simpa using (ouKernelDensity_fderiv_const_ge_one (n := n) (t := t))
      exact (zero_le_one.trans hC₁_ge_one)
    have hS_nonneg : 0 ≤ (1 + ‖x₀‖ + 1) * (∏ i : Fin n, Real.exp (1 * |y i|)) := by
      have hconst : 0 ≤ (1 + ‖x₀‖ + 1) := by nlinarith [norm_nonneg x₀]
      exact mul_nonneg hconst h_exp1_nonneg
    have hCK_nonneg : 0 ≤ C₁ * ouKernelDensity t x y := mul_nonneg hC₁_nonneg hKnonneg
    have h1 :
        |g y| * ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ ≤
          M * ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ := by
      exact mul_le_mul_of_nonneg_right hgy (norm_nonneg _)
    have h2 :
        M * ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ ≤
          M * (C₁ * ouKernelDensity t x y * (1 + ‖y‖ + ‖x‖)) := by
      exact mul_le_mul_of_nonneg_left hfderiv hM_nonneg
    have h3 :
        C₁ * ouKernelDensity t x y * (1 + ‖y‖ + ‖x‖) ≤
          C₁ * ouKernelDensity t x y * ((1 + ‖x₀‖ + 1) * (∏ i : Fin n, Real.exp (1 * |y i|))) := by
      exact mul_le_mul_of_nonneg_left hxy hCK_nonneg
    have h3' :
        M * (C₁ * ouKernelDensity t x y * (1 + ‖y‖ + ‖x‖)) ≤
          M * (C₁ * ouKernelDensity t x y *
              ((1 + ‖x₀‖ + 1) * (∏ i : Fin n, Real.exp (1 * |y i|)))) := by
      exact mul_le_mul_of_nonneg_left h3 hM_nonneg
    have h4 :
        C₁ * ouKernelDensity t x y ≤
          C₁ * (A * (∏ i : Fin n, Real.exp (a * |y i|)) * ouKernelDensity t x₀ y) := by
      exact mul_le_mul_of_nonneg_left hKdom' hC₁_nonneg
    have h5 :
        C₁ * ouKernelDensity t x y *
            ((1 + ‖x₀‖ + 1) * (∏ i : Fin n, Real.exp (1 * |y i|))) ≤
          C₁ * (A * (∏ i : Fin n, Real.exp (a * |y i|)) * ouKernelDensity t x₀ y) *
            ((1 + ‖x₀‖ + 1) * (∏ i : Fin n, Real.exp (1 * |y i|))) := by
      exact mul_le_mul_of_nonneg_right h4 hS_nonneg
    have h5' :
        M * (C₁ * ouKernelDensity t x y *
              ((1 + ‖x₀‖ + 1) * (∏ i : Fin n, Real.exp (1 * |y i|)))) ≤
          M * (C₁ * (A * (∏ i : Fin n, Real.exp (a * |y i|)) * ouKernelDensity t x₀ y) *
              ((1 + ‖x₀‖ + 1) * (∏ i : Fin n, Real.exp (1 * |y i|)))) := by
      exact mul_le_mul_of_nonneg_left h5 hM_nonneg
    have h6 :
        M * (C₁ * (A * (∏ i : Fin n, Real.exp (a * |y i|)) * ouKernelDensity t x₀ y) *
              ((1 + ‖x₀‖ + 1) * (∏ i : Fin n, Real.exp (1 * |y i|)))) =
          M * C₁ * (1 + ‖x₀‖ + 1) * A *
            (∏ i : Fin n, Real.exp ((a + 1) * |y i|)) * ouKernelDensity t x₀ y := by
      classical
      rw [← h_exp_a1]
      ac_rfl
    calc
      |g y| * ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖
          ≤ M * ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ := h1
      _ ≤ M * (C₁ * ouKernelDensity t x y * (1 + ‖y‖ + ‖x‖)) := h2
      _ ≤ M * (C₁ * ouKernelDensity t x y * ((1 + ‖x₀‖ + 1) * (∏ i : Fin n, Real.exp (1 * |y i|)))) := h3'
      _ ≤ M * (C₁ * (A * (∏ i : Fin n, Real.exp (a * |y i|)) * ouKernelDensity t x₀ y) *
              ((1 + ‖x₀‖ + 1) * (∏ i : Fin n, Real.exp (1 * |y i|)))) := h5'
      _ = M * C₁ * (1 + ‖x₀‖ + 1) * A *
            (∏ i : Fin n, Real.exp ((a + 1) * |y i|)) * ouKernelDensity t x₀ y := h6
  · -- Condition 5: bound is integrable
    have h_int :
        Integrable (fun y : Fin n → ℝ =>
            (∏ i : Fin n, Real.exp ((a + 1) * |y i|)) * ouKernelDensity t x₀ y) volume :=
      integrable_prod_exp_mul_abs_mul_ouKernelDensity (n := n) (t := t) ht (a + 1) x₀
    convert (h_int.const_mul (M * C₁ * (1 + ‖x₀‖ + 1) * A)) using 1
    ext y
    ring
  · -- Condition 6: HasFDerivAt for each y and x near x₀
    filter_upwards with y
    intro x _hx
    -- K_t(·, y) is smooth, so g(y) * K_t(·, y) has derivative g(y) • fderiv K_t(·, y)
    have h_diff : Differentiable ℝ (fun x => ouKernelDensity t x y) :=
      (ouKernelDensity_contDiff_fst y).differentiable (by decide : (⊤ : WithTop ℕ∞) ≠ 0)
    exact (h_diff x).hasFDerivAt.const_smul (g y)


/-- Uniform bound on the derivative of the kernel integrand: for `|g| ≤ M` and `x` in the unit
ball around `x₀`, `|g(y)| ‖D_x K_t(x, y)‖` is at most
`M C (2 + ‖x₀‖) A ∏ᵢ exp((a + 1) |yᵢ|) K_t(x₀, y)`, with `C = ouKernelDerivConst t`,
`A = ouKernelDomConst t x₀` and `a = ouKernelDomRate t`. -/
lemma fderiv_domination_bound {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (M : ℝ) (hM : ∀ y, |g y| ≤ M) (hM_nonneg : 0 ≤ M)
    {x₀ x y : Fin n → ℝ} (hx : x ∈ Metric.ball x₀ 1) :
    |g y| * ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ ≤
      M * ouKernelDerivConst (n := n) t * (1 + ‖x₀‖ + 1) * ouKernelDomConst t x₀ *
        (∏ i : Fin n, Real.exp ((ouKernelDomRate t + 1) * |y i|)) * ouKernelDensity t x₀ y := by
  have hgy : |g y| ≤ M := hM y
  have hKnonneg := ouKernelDensity_nonneg (n := n) t x y
  have hKdom := ouKernelDensity_ball_domination' ht x₀ x y hx
  have hfderiv : ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ ≤
      ouKernelDerivConst (n := n) t * ouKernelDensity t x y * (1 + ‖y‖ + ‖x‖) := by
    simpa [ouKernelDerivConst, mul_assoc, mul_left_comm, mul_comm] using
      ouKernelDensity_fderiv_norm_bound ht x y
  have hxy := norm_poly_le_prod_exp_bound (y := y) hx
  have hC₁_nonneg : 0 ≤ ouKernelDerivConst (n := n) t := ouKernelDerivConst_nonneg t
  have hCK_nonneg : 0 ≤ ouKernelDerivConst (n := n) t * ouKernelDensity t x y :=
    mul_nonneg hC₁_nonneg hKnonneg
  have hS_nonneg : 0 ≤ (1 + ‖x₀‖ + 1) * ∏ i : Fin n, Real.exp (1 * |y i|) :=
    mul_nonneg (by nlinarith [norm_nonneg x₀]) (prod_exp_abs_nonneg 1 y)
  have hA_nonneg : 0 ≤ ouKernelDomConst t x₀ := ouKernelDomConst_nonneg t x₀
  calc |g y| * ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖
      ≤ M * ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ := by
          exact mul_le_mul_of_nonneg_right hgy (norm_nonneg _)
    _ ≤ M * (ouKernelDerivConst (n := n) t * ouKernelDensity t x y * (1 + ‖y‖ + ‖x‖)) := by
          exact mul_le_mul_of_nonneg_left hfderiv hM_nonneg
    _ ≤ M * (ouKernelDerivConst (n := n) t * ouKernelDensity t x y *
          ((1 + ‖x₀‖ + 1) * ∏ i : Fin n, Real.exp (1 * |y i|))) := by
          gcongr
    _ ≤ M * (ouKernelDerivConst (n := n) t *
          (ouKernelDomConst t x₀ * (∏ i : Fin n, Real.exp (ouKernelDomRate t * |y i|)) *
            ouKernelDensity t x₀ y) *
          ((1 + ‖x₀‖ + 1) * ∏ i : Fin n, Real.exp (1 * |y i|))) := by
          gcongr
    _ = M * ouKernelDerivConst (n := n) t * (1 + ‖x₀‖ + 1) * ouKernelDomConst t x₀ *
          (∏ i : Fin n, Real.exp ((ouKernelDomRate t + 1) * |y i|)) * ouKernelDensity t x₀ y := by
          have hprod : (∏ i : Fin n, Real.exp (ouKernelDomRate t * |y i|)) *
                       (∏ i : Fin n, Real.exp (1 * |y i|)) =
                       (∏ i : Fin n, Real.exp ((ouKernelDomRate t + 1) * |y i|)) :=
            prod_exp_abs_mul (ouKernelDomRate t) 1 y
          calc M * (ouKernelDerivConst (n := n) t *
                  (ouKernelDomConst t x₀ * (∏ i : Fin n, Real.exp (ouKernelDomRate t * |y i|)) *
                    ouKernelDensity t x₀ y) *
                  ((1 + ‖x₀‖ + 1) * ∏ i : Fin n, Real.exp (1 * |y i|)))
            _ = M * ouKernelDerivConst t * ouKernelDomConst t x₀ * ouKernelDensity t x₀ y *
                  (1 + ‖x₀‖ + 1) * ((∏ i : Fin n, Real.exp (ouKernelDomRate t * |y i|)) *
                    (∏ i : Fin n, Real.exp (1 * |y i|))) := by ring
            _ = M * ouKernelDerivConst t * ouKernelDomConst t x₀ * ouKernelDensity t x₀ y *
                  (1 + ‖x₀‖ + 1) * (∏ i : Fin n, Real.exp ((ouKernelDomRate t + 1) * |y i|)) := by
                  rw [hprod]
            _ = M * ouKernelDerivConst t * (1 + ‖x₀‖ + 1) * ouKernelDomConst t x₀ *
                  (∏ i : Fin n, Real.exp ((ouKernelDomRate t + 1) * |y i|)) * ouKernelDensity t x₀ y := by
                  ring

set_option maxSynthPendingDepth 2 in
/-- For `t > 0`, `P_t g` is `C¹` when `g` is bounded and measurable.

The derivative `x ↦ ∫ g(y) D_x K_t(x, y) dy` is given by `ornsteinUhlenbeck'_hasFDerivAt_of_bdd`;
its continuity follows from `continuousAt_of_dominated` with the same exponential bound. -/
lemma ornsteinUhlenbeck'_contDiff_one_of_bdd {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ M : ℝ, ∀ y, |g y| ≤ M) :
    ContDiff ℝ 1 (ornsteinUhlenbeck' n t g) := by
  rw [contDiff_one_iff_hasFDerivAt]
  let f' : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ) :=
    fun x => ∫ y, g y • fderiv ℝ (fun x' => ouKernelDensity t x' y) x
  use f'
  constructor
  · -- Continuity of f', by dominated convergence with the exponential bound
    classical
    obtain ⟨M, hM⟩ := hg_bdd
    have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
    rw [continuous_iff_continuousAt]
    intro x₀
    -- Exponential domination parameters for comparing `K_t(x, ·)` to `K_t(x₀, ·)` on `ball x₀ 1`.
    let a : ℝ := |ouRho t| / (ouSigma t)^2
    let A : ℝ :=
      (∏ i : Fin n, Real.exp ((|ouRho t|^2 / (2 * (ouSigma t)^2)) * (2 * |x₀ i| + 1)))
    -- A kernel-derivative constant.
    let C₁ : ℝ := ((n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1)
    -- `F x y = g(y) • fderiv_x K_t(x,y)`.
    let F : (Fin n → ℝ) → (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ) :=
      fun x y => g y • fderiv ℝ (fun x' => ouKernelDensity t x' y) x
    have h_cont : ∀ᵐ y : Fin n → ℝ, ContinuousAt (fun x => F x y) x₀ := by
      filter_upwards with y
      have hK_smooth : ContDiff ℝ ⊤ (fun x => ouKernelDensity t x y) :=
        ouKernelDensity_contDiff_fst y
      have hfderiv_cont :
          Continuous (fun x => fderiv ℝ (fun x' => ouKernelDensity t x' y) x) :=
        hK_smooth.continuous_fderiv (by decide : (⊤ : WithTop ℕ∞) ≠ 0)
      exact (hfderiv_cont.continuousAt.const_smul (g y))
    have hA_nonneg : 0 ≤ A := by
      have : ∀ i : Fin n, 0 ≤ Real.exp ((|ouRho t|^2 / (2 * (ouSigma t)^2)) * (2 * |x₀ i| + 1)) := by
        intro i; exact Real.exp_nonneg _
      simpa [A] using
        Finset.prod_nonneg (s := (Finset.univ : Finset (Fin n))) (fun i _ => this i)
    have hContAt :
        ContinuousAt (fun x => ∫ y, F x y) x₀ := by
      apply MeasureTheory.continuousAt_of_dominated
        (bound := fun y =>
          M * C₁ * (1 + ‖x₀‖ + 1) * A *
            (∏ i : Fin n, Real.exp ((a + 1) * |y i|)) * ouKernelDensity t x₀ y)
      · -- measurability near x₀
        filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x _hx
        -- `y ↦ g(y) • fderiv_x K(x,y)` is measurable by the explicit formula for `fderiv`.
        have h_eq : ∀ y, fderiv ℝ (fun x' => ouKernelDensity t x' y) x =
            ouKernelDensity t x y • ((ouRho t / (ouSigma t)^2) •
              (∑ i : Fin n, (y i - ouRho t * x i) •
                (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) := fun y =>
          ouKernelDensity_fderiv_eq ht x y
        simp_rw [F, h_eq]
        have hK_meas : Measurable (fun y => ouKernelDensity t x y) :=
          ouKernelDensity_measurable_snd t x
        have hL_cont : Continuous (fun (y : Fin n → ℝ) => (ouRho t / (ouSigma t)^2) •
            (∑ i : Fin n, (y i - ouRho t * x i) •
              (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) := by
          change Continuous ((fun _ : Fin n → ℝ => ouRho t / (ouSigma t)^2) •
            (fun y : Fin n → ℝ => ∑ i : Fin n, (y i - ouRho t * x i) •
              (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)))
          apply Continuous.smul continuous_const
          apply continuous_finsetSum
          intro i _
          change Continuous ((fun y : Fin n → ℝ => y i - ouRho t * x i) •
            fun _ : Fin n → ℝ => (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))
          exact ((continuous_apply i).sub continuous_const).smul continuous_const
        exact (hg_meas.aestronglyMeasurable.smul
          (hK_meas.aestronglyMeasurable.smul hL_cont.aestronglyMeasurable))
      · -- domination near x₀
        filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
        refine ae_of_all _ (fun y => ?_)
        have hgy : |g y| ≤ M := hM y
        have hKnonneg := ouKernelDensity_nonneg (n := n) t x y
        have hKdom := ouKernelDensity_ball_domination (n := n) (t := t) ht x₀ x y hx
        have hfderiv :
            ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ ≤
              C₁ * ouKernelDensity t x y * (1 + ‖y‖ + ‖x‖) := by
          simpa [C₁, mul_assoc, mul_left_comm, mul_comm] using
            ouKernelDensity_fderiv_norm_bound (n := n) (t := t) ht x y
        have hxy :
            (1 + ‖y‖ + ‖x‖) ≤ (1 + ‖x₀‖ + 1) * (∏ i : Fin n, Real.exp (1 * |y i|)) := by
          -- same estimate as in `ornsteinUhlenbeck'_hasFDerivAt_of_bdd`
          have hx0 : ‖x‖ ≤ ‖x₀‖ + 1 := by
            have : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
              simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
                (norm_add_le x₀ (x - x₀))
            have : ‖x‖ ≤ ‖x₀‖ + 1 :=
              this.trans (by gcongr; exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hx))
            exact this
          have hy_le : ‖y‖ ≤ ∑ i : Fin n, |y i| := by
            have hr : 0 ≤ (∑ i : Fin n, |y i|) := by positivity
            refine (pi_norm_le_iff_of_nonneg (x := y) hr).2 ?_
            intro i
            have : |y i| ≤ ∑ j : Fin n, |y j| := by
              simpa using
                (Finset.single_le_sum (f := fun j : Fin n => |y j|)
                  (fun j _ => abs_nonneg (y j)) (Finset.mem_univ i))
            simpa [Real.norm_eq_abs] using this
          have h1 : 1 + ‖y‖ ≤ Real.exp (‖y‖) := by
            simpa [add_comm, add_left_comm, add_assoc] using add_one_le_exp (‖y‖)
          have h2 : Real.exp (‖y‖) ≤ Real.exp (∑ i : Fin n, |y i|) :=
            Real.exp_le_exp.mpr hy_le
          have h3 : Real.exp (∑ i : Fin n, |y i|) = ∏ i : Fin n, Real.exp (1 * |y i|) := by
            simp [Real.exp_sum, mul_comm]
          have hy_exp : 1 + ‖y‖ ≤ ∏ i : Fin n, Real.exp (1 * |y i|) :=
            h1.trans (h2.trans_eq h3)
          have hsum : 1 + ‖y‖ + ‖x‖ ≤ (1 + ‖x₀‖ + 1) * (1 + ‖y‖) := by
            have hmul : 1 + ‖y‖ + ‖x‖ ≤ (1 + ‖x‖) * (1 + ‖y‖) := by
              nlinarith [norm_nonneg x, norm_nonneg y]
            have hx' : (1 + ‖x‖) ≤ (1 + ‖x₀‖ + 1) := by linarith [hx0]
            have hmul' :
                (1 + ‖x‖) * (1 + ‖y‖) ≤ (1 + ‖x₀‖ + 1) * (1 + ‖y‖) := by
              gcongr
            exact hmul.trans hmul'
          have hx0' : 0 ≤ (1 + ‖x₀‖ + 1) := by nlinarith [norm_nonneg x₀]
          exact hsum.trans (mul_le_mul_of_nonneg_left hy_exp hx0')
        have h_exp_a_nonneg : 0 ≤ (∏ i : Fin n, Real.exp (a * |y i|)) := by
          have : ∀ i : Fin n, 0 ≤ Real.exp (a * |y i|) := by intro i; exact Real.exp_nonneg _
          simpa using Finset.prod_nonneg (s := (Finset.univ : Finset (Fin n))) (fun i _ => this i)
        have h_exp1_nonneg : 0 ≤ (∏ i : Fin n, Real.exp (1 * |y i|)) := by
          have : ∀ i : Fin n, 0 ≤ Real.exp (1 * |y i|) := by intro i; exact Real.exp_nonneg _
          simpa using Finset.prod_nonneg (s := (Finset.univ : Finset (Fin n))) (fun i _ => this i)
        have h_exp_a1' :
            (∏ i : Fin n, Real.exp (a * |y i|)) * (∏ i : Fin n, Real.exp (1 * |y i|)) =
              ∏ i : Fin n, Real.exp ((a + 1) * |y i|) := by
          classical
          simp [Real.exp_add, add_mul, Finset.prod_mul_distrib]
        have hKdom' :
            ouKernelDensity t x y ≤ A * (∏ i : Fin n, Real.exp (a * |y i|)) * ouKernelDensity t x₀ y := by
          simpa [A, a, mul_assoc] using hKdom
        have hC₁_nonneg : 0 ≤ C₁ := by
          have hC₁_ge_one : 1 ≤ C₁ := by
            dsimp [C₁]
            simpa using (ouKernelDensity_fderiv_const_ge_one (n := n) (t := t))
          exact (zero_le_one.trans hC₁_ge_one)
        have hS_nonneg :
            0 ≤ (1 + ‖x₀‖ + 1) * (∏ i : Fin n, Real.exp (1 * |y i|)) := by
          have hconst : 0 ≤ (1 + ‖x₀‖ + 1) := by nlinarith [norm_nonneg x₀]
          exact mul_nonneg hconst h_exp1_nonneg
        have hCK_nonneg : 0 ≤ C₁ * ouKernelDensity t x y := mul_nonneg hC₁_nonneg hKnonneg
        have h1 :
            ‖F x y‖ = |g y| * ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ := by
          simp [F, Real.norm_eq_abs, norm_smul]
        rw [h1]
        have h2 :
            |g y| * ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ ≤
              M * ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ :=
          mul_le_mul_of_nonneg_right hgy (norm_nonneg _)
        have h3 :
            M * ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ ≤
              M * (C₁ * ouKernelDensity t x y * (1 + ‖y‖ + ‖x‖)) :=
          mul_le_mul_of_nonneg_left hfderiv hM_nonneg
        have h4 :
            C₁ * ouKernelDensity t x y * (1 + ‖y‖ + ‖x‖) ≤
              C₁ * ouKernelDensity t x y *
                ((1 + ‖x₀‖ + 1) * (∏ i : Fin n, Real.exp (1 * |y i|))) :=
          mul_le_mul_of_nonneg_left hxy hCK_nonneg
        have h4' :
            M * (C₁ * ouKernelDensity t x y * (1 + ‖y‖ + ‖x‖)) ≤
              M * (C₁ * ouKernelDensity t x y *
                ((1 + ‖x₀‖ + 1) * (∏ i : Fin n, Real.exp (1 * |y i|)))) :=
          mul_le_mul_of_nonneg_left h4 hM_nonneg
        have h5 :
            C₁ * ouKernelDensity t x y ≤
              C₁ * (A * (∏ i : Fin n, Real.exp (a * |y i|)) * ouKernelDensity t x₀ y) :=
          mul_le_mul_of_nonneg_left hKdom' hC₁_nonneg
        have h6 :
            C₁ * ouKernelDensity t x y *
                ((1 + ‖x₀‖ + 1) * (∏ i : Fin n, Real.exp (1 * |y i|))) ≤
              C₁ * (A * (∏ i : Fin n, Real.exp (a * |y i|)) * ouKernelDensity t x₀ y) *
                ((1 + ‖x₀‖ + 1) * (∏ i : Fin n, Real.exp (1 * |y i|))) :=
          mul_le_mul_of_nonneg_right h5 hS_nonneg
        have h6' :
            M * (C₁ * ouKernelDensity t x y *
                ((1 + ‖x₀‖ + 1) * (∏ i : Fin n, Real.exp (1 * |y i|)))) ≤
              M * (C₁ * (A * (∏ i : Fin n, Real.exp (a * |y i|)) * ouKernelDensity t x₀ y) *
                ((1 + ‖x₀‖ + 1) * (∏ i : Fin n, Real.exp (1 * |y i|)))) :=
          mul_le_mul_of_nonneg_left h6 hM_nonneg
        have h7 :
            M * (C₁ * (A * (∏ i : Fin n, Real.exp (a * |y i|)) * ouKernelDensity t x₀ y) *
                  ((1 + ‖x₀‖ + 1) * (∏ i : Fin n, Real.exp (1 * |y i|)))) =
              M * C₁ * (1 + ‖x₀‖ + 1) * A *
                (∏ i : Fin n, Real.exp ((a + 1) * |y i|)) * ouKernelDensity t x₀ y := by
          classical
          rw [← h_exp_a1']
          ac_rfl
        have :
            |g y| * ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ ≤
              M * C₁ * (1 + ‖x₀‖ + 1) * A *
                (∏ i : Fin n, Real.exp ((a + 1) * |y i|)) * ouKernelDensity t x₀ y := by
          calc
            |g y| * ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖
                ≤ M * ‖fderiv ℝ (fun x' => ouKernelDensity t x' y) x‖ := h2
            _ ≤ M * (C₁ * ouKernelDensity t x y * (1 + ‖y‖ + ‖x‖)) := h3
            _ ≤ M * (C₁ * ouKernelDensity t x y *
                  ((1 + ‖x₀‖ + 1) * (∏ i : Fin n, Real.exp (1 * |y i|)))) := h4'
            _ ≤ M * (C₁ * (A * (∏ i : Fin n, Real.exp (a * |y i|)) * ouKernelDensity t x₀ y) *
                  ((1 + ‖x₀‖ + 1) * (∏ i : Fin n, Real.exp (1 * |y i|)))) := h6'
            _ = M * C₁ * (1 + ‖x₀‖ + 1) * A *
                  (∏ i : Fin n, Real.exp ((a + 1) * |y i|)) * ouKernelDensity t x₀ y := h7
        exact this
      · -- integrability of the bound
        have h_int :
            Integrable (fun y : Fin n → ℝ =>
                (∏ i : Fin n, Real.exp ((a + 1) * |y i|)) * ouKernelDensity t x₀ y) volume :=
          integrable_prod_exp_mul_abs_mul_ouKernelDensity (n := n) (t := t) ht (a + 1) x₀
        convert (h_int.const_mul (M * C₁ * (1 + ‖x₀‖ + 1) * A)) using 1
        ext y
        ring
      · -- pointwise continuity of the integrand
        exact h_cont
    simpa [f', F] using hContAt
  · -- HasFDerivAt at each x
    intro x
    exact ornsteinUhlenbeck'_hasFDerivAt_of_bdd ht hg_meas hg_bdd x

end Regularization

end
end Gaussian
