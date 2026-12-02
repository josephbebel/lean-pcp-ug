import Gaussian.OU.Differentiation.Block
import Gaussian.OU.Differentiation.UnderIntegral
import Gaussian.Calculus.Arithmetic
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Gaussian.OU.PolynomialGrowth.TimesGaussian
import Gaussian.OU.Basic
import Gaussian.Calculus.ExpDecay
import Gaussian.Borell.Common  -- for one_add_rpow_le_two_rpow_mul'
import Gaussian.OU.Kernel  -- for norm_ou_path_pi_le
import Gaussian.IBP.PolyGrowth.Helpers
open Finset
namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-! # Polynomial-growth estimates along Ornstein–Uhlenbeck paths

For `ρ = exp(-t)` and `σ = sqrt(1-exp(-2t))` at positive time,
`|ρ|, |σ| ≤ 1`, so `‖ρ • x + σ • z‖ ≤ ‖x‖ + ‖z‖`. Polynomial-growth bounds
compose with this path estimate to give Gaussian-integrable dominating functions
for differentiation under the integral. The main results are the gradient formulas
`gradient_ornsteinUhlenbeck_poly` (polynomial growth) and `gradient_ornsteinUhlenbeck'`
(values in `[0, 1]`), both `∂_i (P_t g)(x) = ρ · E[∂_i g(ρx + σZ)]`, and the differentiability
of the semigroup, `ornsteinUhlenbeck'_differentiable`.
-/

set_option maxHeartbeats 1000000

/-! ## Polynomial-growth and local norm bounds -/

/-- `1 + A * (B * (1 + Z)) ≤ B * (1 + A) * (1 + Z)` when `B ≥ 1` and `A, Z ≥ 0`. -/
private lemma key_poly_growth_ineq (A B Z : ℝ) (_ : 0 ≤ A) (hB1 : 1 ≤ B) (hZ : 0 ≤ Z) :
    1 + A * (B * (1 + Z)) ≤ B * (1 + A) * (1 + Z) := by
  have hB0 : 0 ≤ B := le_trans (by norm_num) hB1
  nlinarith [hB1, hB0, hZ]

private lemma one_le_two_rpow (m : ℝ) (hm : 0 ≤ m) : 1 ≤ (2 : ℝ) ^ m :=
  Real.one_le_rpow (by norm_num) hm

private lemma norm_le_of_mem_ball_one {n : ℕ} (x y : Fin n → ℝ) (hy : y ∈ Metric.ball x 1) :
    ‖y‖ ≤ ‖x‖ + 1 := by
  have hyx : ‖y - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  calc ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa [sub_eq_add_neg, add_assoc] using norm_add_le (y - x) x
    _ ≤ ‖x‖ + 1 := by linarith

private lemma abs_le_norm_add_one_of_mem_ball {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (s : ℝ)
    (hs : s ∈ Metric.ball (x i) 1) : |s| ≤ ‖x‖ + 1 := by
  have hs' : |s - x i| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
  have hxi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
  have h_tri : |s| ≤ |s - x i| + |x i| := by
    have h := abs_add_le (s - x i) (x i)
    simpa [sub_eq_add_neg, add_assoc] using h
  linarith

private lemma norm_add_one_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ ‖x‖ + 1 := by
  linarith [norm_nonneg x]

private lemma norm_add_one_pos {n : ℕ} (x : Fin n → ℝ) : 0 < ‖x‖ + 1 := by
  linarith [norm_nonneg x]

private lemma one_le_norm_add_one {n : ℕ} (x : Fin n → ℝ) : 1 ≤ ‖x‖ + 1 := by
  linarith [norm_nonneg x]

private lemma two_mul_norm_add_one_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ 2 * (‖x‖ + 1) := by
  nlinarith [norm_nonneg x]

private lemma two_mul_norm_add_one_rpow_nonneg {n : ℕ} (x : Fin n → ℝ) (m : ℝ) :
    0 ≤ (2 * (‖x‖ + 1)) ^ m := Real.rpow_nonneg (two_mul_norm_add_one_nonneg x) m

/-- `‖ρ • x + σ • z‖ ≤ 2 * (‖x‖ + 1) * (1 + ‖z‖)` when `|ρ|, |σ| ≤ 1`. -/
private lemma norm_ou_path_le_two_mul {n : ℕ} (ρ σ : ℝ) (hρ : |ρ| ≤ 1) (hσ : |σ| ≤ 1)
    (x z : Fin n → ℝ) : ‖fun j => ρ * x j + σ * z j‖ ≤ 2 * (‖x‖ + 1) * (1 + ‖z‖) := by
  have h := norm_ou_path_pi_le ρ σ hρ hσ x z
  nlinarith [norm_nonneg x, norm_nonneg z]

/-- The Ornstein–Uhlenbeck coefficient `ρ = exp(-t)` satisfies `|ρ| ≤ 1` for `t > 0`. -/
private lemma rho_abs_le_one_of_t_pos (t : ℝ) (ht : 0 < t) : |Real.exp (-t)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)

/-- The Ornstein–Uhlenbeck coefficient `σ = sqrt(1 - exp(-2t))` satisfies `|σ| ≤ 1`. -/
private lemma sigma_abs_le_one_of_t_pos (t : ℝ) (_ : 0 < t) :
    |Real.sqrt (1 - Real.exp (-2 * t))| ≤ 1 := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [Real.sqrt_le_one]
  linarith [Real.exp_pos (-2 * t)]

/-- `‖Function.update x i s‖ ≤ ‖x‖ + 1` when `s ∈ ball (x i) 1`. -/
private lemma norm_update_le_norm_add_one {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (s : ℝ)
    (hs : s ∈ Metric.ball (x i) 1) : ‖Function.update x i s‖ ≤ ‖x‖ + 1 := by
  have hs_le := abs_le_norm_add_one_of_mem_ball x i s hs
  have hx1 : 0 ≤ ‖x‖ + 1 := norm_add_one_nonneg x
  rw [pi_norm_le_iff_of_nonneg hx1]
  intro j
  by_cases hj : j = i
  · subst hj; simpa [Function.update_self, Real.norm_eq_abs] using hs_le
  · have : ‖Function.update x i s j‖ = ‖x j‖ := by simp [Function.update_of_ne hj]
    rw [this]; exact le_trans (norm_le_pi_norm x j) (by linarith)

/-- The map `s ↦ f(ρ · update x i s + σ z)` has derivative `ρ · ∂_i f(ρ · update x i s + σ z)`
at `s`, for differentiable `f`. This is the pointwise derivative used to differentiate the
Ornstein–Uhlenbeck semigroup under the integral. -/
lemma hasDerivAt_ornstein_uhlenbeck_integrand {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (i : Fin n) (x z : Fin n → ℝ) (t s : ℝ)
    (hf_diff : Differentiable ℝ f) :
    let ρ := Real.exp (-t)
    let σ := Real.sqrt (1 - Real.exp (-2 * t))
    let F := fun s => f (fun j => ρ * Function.update x i s j + σ * z j)
    let F' := fun s => ρ * gradient' f (fun j => ρ * Function.update x i s j + σ * z j) i
    HasDerivAt F (F' s) s := by
  set ρ := Real.exp (-t)
  set σ := Real.sqrt (1 - Real.exp (-2 * t))
  let Path : ℝ → (Fin n → ℝ) := fun u j => ρ * (Function.update x i u) j + σ * z j
  have hPath_deriv : HasDerivAt Path (Pi.single i ρ) s := by
    rw [hasDerivAt_pi]
    intro j
    by_cases hj : j = i
    · subst hj
      simpa [Path, Function.update_self] using (hasDerivAt_id s).const_mul ρ
    · have hconst :
          HasDerivAt (fun u => ρ * (Function.update x i u) j + σ * z j) 0 s := by
        simpa [Function.update_of_ne hj] using (hasDerivAt_const s (ρ * x j + σ * z j))
      simpa [Path, Pi.single, hj] using hconst
  have hf_at : DifferentiableAt ℝ f (Path s) := hf_diff (Path s)
  have h_chain := hf_at.hasFDerivAt.comp_hasDerivAt s hPath_deriv
  have hgrad :
      fderiv ℝ f (Path s) (Pi.single i ρ) = ρ * gradient' f (Path s) i := by
    have : gradient' f (Path s) i = fderiv ℝ f (Path s) (Pi.single i 1) :=
      gradient_eq_fderiv i (hf_diff (Path s))
    have hsingle : (Pi.single i ρ : Fin n → ℝ) = ρ • (Pi.single i 1 : Fin n → ℝ) := by
      ext k
      by_cases hk : k = i
      · subst hk; simp [Pi.single]
      · simp [Pi.single, hk]
    rw [hsingle, ContinuousLinearMap.map_smul, this, smul_eq_mul]
  change HasDerivAt (f ∘ Path) (ρ * gradient' f (Path s) i) s
  simpa [hgrad] using h_chain

/-- If every partial derivative of `f` is bounded by `C_grad (1 + ‖y‖^m_grad)`, then for
`t > 0` and `s ∈ ball (x i) 1`, the derivative integrand `ρ · ∂_i f(ρ · update x i s + σ z)` is
bounded by `|ρ| C_grad 2^m_grad (1 + (2(‖x‖ + 1))^m_grad) (1 + ‖z‖^m_grad)`, uniformly in `s`. -/
lemma ornstein_uhlenbeck_gradient_bound {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (i : Fin n) (x : Fin n → ℝ) (t : ℝ) (C_grad m_grad : ℝ)
    (ht : 0 < t)
    (hC_pos : 0 < C_grad) (hm_nn : 0 ≤ m_grad)
    (h_grad_bound : ∀ i y, ‖gradient' f y i‖ ≤ C_grad * (1 + ‖y‖ ^ m_grad)) :
    let ρ := Real.exp (-t)
    let σ := Real.sqrt (1 - Real.exp (-2 * t))
    ∀ (z : Fin n → ℝ), ∀ s ∈ Metric.ball (x i) 1,
      ‖ρ * gradient' f (fun j => ρ * Function.update x i s j + σ * z j) i‖ ≤
        (|ρ| * C_grad * ((2 : ℝ) ^ m_grad) * (1 + (2 * (‖x‖ + 1)) ^ m_grad)) *
          (1 + ‖z‖ ^ m_grad) := by
  intro ρ σ z s hs
  have hρ_le_one : |ρ| ≤ 1 := rho_abs_le_one_of_t_pos t ht
  have hσ_le_one : |σ| ≤ 1 := sigma_abs_le_one_of_t_pos t ht
  have hupdate_norm : ‖Function.update x i s‖ ≤ ‖x‖ + 1 := norm_update_le_norm_add_one x i s hs
  have hY_norm : ‖fun j => ρ * (Function.update x i s) j + σ * z j‖ ≤
      2 * (‖x‖ + 1) * (1 + ‖z‖) := by
    have h_base := norm_ou_path_pi_le ρ σ hρ_le_one hσ_le_one (Function.update x i s) z
    calc ‖fun j => ρ * Function.update x i s j + σ * z j‖
        ≤ ‖Function.update x i s‖ + ‖z‖ := h_base
      _ ≤ (‖x‖ + 1) + ‖z‖ := by linarith [hupdate_norm]
      _ ≤ 2 * (‖x‖ + 1) * (1 + ‖z‖) := by nlinarith [one_le_norm_add_one x, norm_nonneg z]
  have h_grad :
      ‖gradient' f (fun j => ρ * Function.update x i s j + σ * z j) i‖ ≤
        C_grad * (1 + ‖fun j => ρ * Function.update x i s j + σ * z j‖ ^ m_grad) :=
    h_grad_bound i _
  have h_pow :
      ‖fun j => ρ * Function.update x i s j + σ * z j‖ ^ m_grad ≤
        (2 * (‖x‖ + 1)) ^ m_grad * (1 + ‖z‖) ^ m_grad := by
    have h0 : 0 ≤ ‖fun j => ρ * Function.update x i s j + σ * z j‖ := norm_nonneg _
    have hA : 0 ≤ 2 * (‖x‖ + 1) := by nlinarith [norm_nonneg x]
    have hB : 0 ≤ 1 + ‖z‖ := by positivity
    calc ‖fun j => ρ * Function.update x i s j + σ * z j‖ ^ m_grad
        ≤ (2 * (‖x‖ + 1) * (1 + ‖z‖)) ^ m_grad := by
            exact Real.rpow_le_rpow h0 hY_norm hm_nn
      _ = (2 * (‖x‖ + 1)) ^ m_grad * (1 + ‖z‖) ^ m_grad := by
            rw [mul_rpow hA hB]
  have h1z : (1 + ‖z‖) ^ m_grad ≤ (2 : ℝ) ^ m_grad * (1 + ‖z‖ ^ m_grad) :=
    one_add_rpow_le_two_rpow_mul' hm_nn (norm_nonneg z)
  have hA_nn : 0 ≤ (2 * (‖x‖ + 1)) ^ m_grad :=
    Real.rpow_nonneg (by nlinarith [norm_nonneg x]) m_grad
  have hY_pow_le :
      ‖fun j => ρ * Function.update x i s j + σ * z j‖ ^ m_grad ≤
        (2 * (‖x‖ + 1)) ^ m_grad * ((2 : ℝ) ^ m_grad * (1 + ‖z‖ ^ m_grad)) := by
    have h_mul :
        (2 * (‖x‖ + 1)) ^ m_grad * (1 + ‖z‖) ^ m_grad ≤
          (2 * (‖x‖ + 1)) ^ m_grad * ((2 : ℝ) ^ m_grad * (1 + ‖z‖ ^ m_grad)) := by
      exact mul_le_mul_of_nonneg_left h1z hA_nn
    exact h_pow.trans h_mul
  have hC_nn : 0 ≤ C_grad := le_of_lt hC_pos
  calc ‖ρ * gradient' f (fun j => ρ * Function.update x i s j + σ * z j) i‖
      = |ρ| * ‖gradient' f (fun j => ρ * Function.update x i s j + σ * z j) i‖ := by
          simp [norm_mul, norm_eq_abs]
    _ ≤ |ρ| * (C_grad * (1 + ‖fun j => ρ * Function.update x i s j + σ * z j‖ ^ m_grad)) := by
          exact mul_le_mul_of_nonneg_left h_grad (abs_nonneg ρ)
    _ ≤ |ρ| * (C_grad * (1 + (2 * (‖x‖ + 1)) ^ m_grad *
            ((2 : ℝ) ^ m_grad * (1 + ‖z‖ ^ m_grad)))) := by
          have h1 :
              C_grad * (1 + ‖fun j => ρ * Function.update x i s j + σ * z j‖ ^ m_grad) ≤
                C_grad * (1 + (2 * (‖x‖ + 1)) ^ m_grad *
                  ((2 : ℝ) ^ m_grad * (1 + ‖z‖ ^ m_grad))) := by
            have h_add :
                1 + ‖fun j => ρ * Function.update x i s j + σ * z j‖ ^ m_grad ≤
                  1 + (2 * (‖x‖ + 1)) ^ m_grad * ((2 : ℝ) ^ m_grad * (1 + ‖z‖ ^ m_grad)) :=
              by
                simpa [add_comm] using (add_le_add_left hY_pow_le 1)
            exact mul_le_mul_of_nonneg_left h_add hC_nn
          exact mul_le_mul_of_nonneg_left h1 (abs_nonneg ρ)
    _ ≤ (|ρ| * C_grad * ((2 : ℝ) ^ m_grad) * (1 + (2 * (‖x‖ + 1)) ^ m_grad)) *
          (1 + ‖z‖ ^ m_grad) := by
          set A : ℝ := (2 * (‖x‖ + 1)) ^ m_grad
          set B : ℝ := (2 : ℝ) ^ m_grad
          set Z : ℝ := ‖z‖ ^ m_grad
          have hA0 : 0 ≤ A := two_mul_norm_add_one_rpow_nonneg x m_grad
          have hB1 : 1 ≤ B := one_le_two_rpow m_grad hm_nn
          have hZ0 : 0 ≤ Z := Real.rpow_nonneg (norm_nonneg z) m_grad
          have h_key : 1 + A * (B * (1 + Z)) ≤ B * (1 + A) * (1 + Z) :=
            key_poly_growth_ineq A B Z hA0 hB1 hZ0
          have h_inner :
              |ρ| * (C_grad * (1 + A * (B * (1 + Z)))) ≤
                |ρ| * (C_grad * (B * (1 + A) * (1 + Z))) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_key hC_nn) (abs_nonneg ρ)
          simpa [A, B, Z, mul_assoc, mul_left_comm, mul_comm] using h_inner

/-- Gradient of the Ornstein–Uhlenbeck semigroup under polynomial growth: for `t > 0` and `g`
of class `C²` with `g` and all its partial derivatives bounded by `C (1 + ‖y‖^m)`,
`∂_i (P_t g)(x) = ρ · ∫ ∂_i g(ρx + σz) dγⁿ(z)`.

This is the version of `gradient_ornsteinUhlenbeck'` for functions with polynomial growth
bounds instead of values in `[0, 1]`. It applies to `gradient' f · i` (for the Hessian
relation), since partial derivatives of bounded functions need not be bounded.

The integrand `g(ρ · update x i (x i) + σz)` is integrable because
`‖g(Y z)‖ ≤ C * (1 + ‖Y z‖^m) ≤ C' * (1 + ‖z‖^m)`, which is integrable against `γⁿ`. -/
lemma gradient_ornsteinUhlenbeck_poly {n : ℕ} (g : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (ht : 0 < t)
    (hg_smooth : ContDiff ℝ 2 g)
    (hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (i : Fin n) :
    let ρ := Real.exp (-t)
    let σ := Real.sqrt (1 - Real.exp (-2 * t))
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let Y : (Fin n → ℝ) → (Fin n → ℝ) := fun z j => ρ * x j + σ * z j
    gradient' (ornsteinUhlenbeck' n t g) x i = ρ * ∫ z, gradient' g (Y z) i ∂γn := by
  classical
  set ρ : ℝ := Real.exp (-t) with hρ_def
  set σ : ℝ := Real.sqrt (1 - Real.exp (-2 * t)) with hσ_def
  let γn : Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let Y : (Fin n → ℝ) → (Fin n → ℝ) := fun z j => ρ * x j + σ * z j

  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hσ_sq_pos : 0 < 1 - Real.exp (-2 * t) := one_sub_exp_neg_two_t_pos t ht

  have hρ_sq : ρ ^ 2 = Real.exp (-2 * t) := by
    simp only [hρ_def, sq]
    rw [← Real.exp_add]
    congr 1
    ring

  have hσ_eq : Real.sqrt (1 - ρ ^ 2) = σ := by
    have : 1 - ρ ^ 2 = 1 - Real.exp (-2 * t) := by simp [hρ_sq]
    simp [hσ_def, this]

  have hg_cont : Continuous g := hg_smooth.continuous
  have hg_diff : Differentiable ℝ g := hg_smooth.differentiable (by decide)

  have hρ_le_one : |ρ| ≤ 1 := rho_abs_le_one_of_t_pos t ht

  -- Work with the 1D function `s ↦ P_t g(update x i s)`.
  let h : ℝ → ℝ := fun s => ornsteinUhlenbeck' n t g (Function.update x i s)

  have hh_eq : ∀ s, h s = ∫ z, g (fun j => ρ * (Function.update x i s) j + σ * z j) ∂γn := by
    intro s
    unfold h ornsteinUhlenbeck' gaussianNoiseOp
    have hσ_eq' : Real.sqrt (1 - Real.exp (-t) ^ 2) = σ := by
      simpa [hρ_def] using hσ_eq
    simp [hρ_def, hσ_eq', γn]

  -- Define the integrand for Leibniz.
  let F : ℝ → (Fin n → ℝ) → ℝ :=
    fun s z => g (fun j => ρ * (Function.update x i s) j + σ * z j)
  let F' : ℝ → (Fin n → ℝ) → ℝ :=
    fun s z => ρ * gradient' g (fun j => ρ * (Function.update x i s) j + σ * z j) i

  have hF_cont : ∀ s, Continuous (F s ·) := by
    intro s
    have hYsz_cont :
        Continuous (fun z : Fin n → ℝ => fun j => ρ * (Function.update x i s) j + σ * z j) := by
      refine continuous_pi ?_
      intro j
      exact continuous_const.add (continuous_const.mul (continuous_apply j))
    change Continuous (g ∘ fun z : Fin n → ℝ => fun j => ρ * Function.update x i s j + σ * z j)
    exact hg_cont.comp hYsz_cont

  -- Integrability via the polynomial growth bounds
  obtain ⟨C_g, m_g, hC_g_pos, hm_g_nn, h_g_bound⟩ := hg_growth
  have hF_int : Integrable (F (x i) ·) γn := by
    have h_meas : AEStronglyMeasurable (F (x i) ·) γn := (hF_cont (x i)).aestronglyMeasurable
    -- Bound: ‖g(Y z)‖ ≤ C_g * (1 + ‖Y z‖^m_g) ≤ K * (1 + ‖z‖^m_g)
    have hσ_le_one : |σ| ≤ 1 := sigma_abs_le_one_of_t_pos t ht
    -- ‖Y z‖ ≤ 2 * (‖x‖ + 1) * (1 + ‖z‖)
    have hY_norm : ∀ z, ‖Y z‖ ≤ 2 * (‖x‖ + 1) * (1 + ‖z‖) := fun z => by
      have h_base := norm_ou_path_pi_le ρ σ hρ_le_one hσ_le_one x z
      nlinarith [one_le_norm_add_one x, norm_nonneg z]
    -- Derive polynomial bound on F
    set K : ℝ := C_g * (2 : ℝ) ^ m_g * (1 + (2 * (‖x‖ + 1)) ^ m_g) with hK_def
    have hK_pos : 0 < K := by
      apply mul_pos (mul_pos hC_g_pos _) _
      · exact Real.rpow_pos_of_pos (by norm_num) m_g
      · have : 0 ≤ (2 * (‖x‖ + 1)) ^ m_g := Real.rpow_nonneg (by nlinarith [norm_nonneg x]) m_g
        linarith
    have h_F_bound : ∀ z, ‖F (x i) z‖ ≤ K * (1 + ‖z‖ ^ m_g) := by
      intro z
      have h_upd : Function.update x i (x i) = x := Function.update_eq_self i x
      have hg_at : ‖g (Y z)‖ ≤ C_g * (1 + ‖Y z‖ ^ m_g) := h_g_bound (Y z)
      have hY_le : ‖Y z‖ ^ m_g ≤ (2 * (‖x‖ + 1)) ^ m_g * (1 + ‖z‖) ^ m_g := by
        have hbase := hY_norm z
        have h0 : 0 ≤ ‖Y z‖ := norm_nonneg _
        have hA : 0 ≤ 2 * (‖x‖ + 1) := by nlinarith [norm_nonneg x]
        have hB : 0 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
        calc ‖Y z‖ ^ m_g ≤ (2 * (‖x‖ + 1) * (1 + ‖z‖)) ^ m_g :=
              Real.rpow_le_rpow h0 hbase hm_g_nn
          _ = (2 * (‖x‖ + 1)) ^ m_g * (1 + ‖z‖) ^ m_g := mul_rpow hA hB
      have h1z : (1 + ‖z‖) ^ m_g ≤ (2 : ℝ) ^ m_g * (1 + ‖z‖ ^ m_g) :=
        one_add_rpow_le_two_rpow_mul' hm_g_nn (norm_nonneg z)
      have hA_nn : 0 ≤ (2 * (‖x‖ + 1)) ^ m_g := Real.rpow_nonneg (by nlinarith [norm_nonneg x]) m_g
      have h2m_nn : 0 ≤ (2 : ℝ) ^ m_g := Real.rpow_nonneg (by linarith) m_g
      have hY_pow_le : ‖Y z‖ ^ m_g ≤ (2 * (‖x‖ + 1)) ^ m_g * ((2 : ℝ) ^ m_g * (1 + ‖z‖ ^ m_g)) := by
        calc ‖Y z‖ ^ m_g ≤ (2 * (‖x‖ + 1)) ^ m_g * (1 + ‖z‖) ^ m_g := hY_le
          _ ≤ (2 * (‖x‖ + 1)) ^ m_g * ((2 : ℝ) ^ m_g * (1 + ‖z‖ ^ m_g)) :=
              mul_le_mul_of_nonneg_left h1z hA_nn
      calc ‖F (x i) z‖ = ‖g (fun j => ρ * (Function.update x i (x i)) j + σ * z j)‖ := rfl
        _ = ‖g (Y z)‖ := by simp only [h_upd, Y]
        _ ≤ C_g * (1 + ‖Y z‖ ^ m_g) := hg_at
        _ ≤ C_g * (1 + (2 * (‖x‖ + 1)) ^ m_g * ((2 : ℝ) ^ m_g * (1 + ‖z‖ ^ m_g))) := by
            have hC_nn : 0 ≤ C_g := le_of_lt hC_g_pos
            have h1 : 1 + ‖Y z‖ ^ m_g ≤ 1 + (2 * (‖x‖ + 1)) ^ m_g * ((2 : ℝ) ^ m_g * (1 + ‖z‖ ^ m_g)) :=
              add_le_add_right hY_pow_le 1
            exact mul_le_mul_of_nonneg_left h1 hC_nn
        _ ≤ K * (1 + ‖z‖ ^ m_g) := by
            set A : ℝ := (2 * (‖x‖ + 1)) ^ m_g with hA_def
            set B : ℝ := (2 : ℝ) ^ m_g with hB_def
            set Z : ℝ := ‖z‖ ^ m_g with hZ_def
            have hB1 : 1 ≤ B := one_le_two_rpow m_g hm_g_nn
            have hZ0 : 0 ≤ Z := Real.rpow_nonneg (norm_nonneg z) m_g
            have hA0 : 0 ≤ A := two_mul_norm_add_one_rpow_nonneg x m_g
            have h_key : 1 + A * (B * (1 + Z)) ≤ B * (1 + A) * (1 + Z) :=
              key_poly_growth_ineq A B Z hA0 hB1 hZ0
            have hK_expand : K = C_g * B * (1 + A) := by simp only [hK_def, hA_def, hB_def]
            calc C_g * (1 + A * (B * (1 + Z)))
                ≤ C_g * (B * (1 + A) * (1 + Z)) := by nlinarith [hC_g_pos.le, h_key]
              _ = C_g * B * (1 + A) * (1 + Z) := by ring
              _ = K * (1 + Z) := by rw [hK_expand]
    have hdom : Integrable (fun z => K * (1 + ‖z‖ ^ m_g)) γn :=
      polynomial_times_gaussian_integrable K m_g hm_g_nn
    exact Integrable.mono' hdom h_meas (ae_of_all _ h_F_bound)

  -- Continuity of the derivative integrand at `s = x i`.
  obtain ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩ := hg_grad_growth
  have hF'_cont : Continuous (fun z => F' (x i) z) := by
    have h_fderiv_cont : Continuous (fderiv ℝ g) :=
      (hg_smooth.fderiv_right (m := 0) (by norm_num)).continuous
    have h_grad_i_cont : Continuous (fun y : Fin n → ℝ => gradient' g y i) := by
      have h_apply_cont : Continuous (fun y : Fin n → ℝ => fderiv ℝ g y (Pi.single i 1)) :=
        (h_fderiv_cont.clm_apply continuous_const)
      have h_eq : (fun y : Fin n → ℝ => gradient' g y i) = fun y => fderiv ℝ g y (Pi.single i 1) := by
        ext y
        exact gradient_eq_fderiv i (hg_diff y)
      simpa [h_eq] using h_apply_cont
    have hY_cont : Continuous Y := by
      refine continuous_pi ?_
      intro j
      exact continuous_const.add (continuous_const.mul (continuous_apply j))
    have hYxi_cont :
        Continuous (fun z : Fin n → ℝ =>
          fun j => ρ * Function.update x i (x i) j + σ * z j) := by
      refine continuous_pi ?_
      intro j
      exact continuous_const.add (continuous_const.mul (continuous_apply j))
    dsimp [F']
    exact continuous_const.mul (h_grad_i_cont.comp hYxi_cont)

  -- Polynomial domination for `F'` near `s = x i` (`ornstein_uhlenbeck_gradient_bound`)
  have h_bound : ∀ z, ∀ s ∈ Metric.ball (x i) 1, ‖F' s z‖ ≤
      (|ρ| * C_grad * ((2 : ℝ) ^ m_grad) * (1 + (2 * (‖x‖ + 1)) ^ m_grad)) * (1 + ‖z‖ ^ m_grad) := by
    intro z s hs
    have h_calc :=
      ornstein_uhlenbeck_gradient_bound g i x t C_grad m_grad ht hC_grad_pos hm_grad_nn h_grad_bound z s hs
    simpa [F', ρ, σ] using h_calc

  -- Differentiate under the integral in the coordinate `x i`
  have h_deriv_integral :
      HasDerivAt (fun s => ∫ z, F s z ∂γn) (∫ z, F' (x i) z ∂γn) (x i) := by
    have hε_pos : (0 : ℝ) < 1 := by norm_num
    have hF'_diff : ∀ z, ∀ s ∈ Metric.ball (x i) 1, HasDerivAt (F · z) (F' s z) s := by
      intro z s _
      exact hasDerivAt_ornstein_uhlenbeck_integrand g i x z t s hg_diff
    have h_bound_int : Integrable (fun z => (|ρ| * C_grad * ((2 : ℝ) ^ m_grad) *
        (1 + (2 * (‖x‖ + 1)) ^ m_grad)) * (1 + ‖z‖ ^ m_grad)) γn := by
      exact polynomial_times_gaussian_integrable
        (|ρ| * C_grad * ((2 : ℝ) ^ m_grad) * (1 + (2 * (‖x‖ + 1)) ^ m_grad)) m_grad hm_grad_nn
    simpa [γn] using
      (hasDerivAt_gaussianIntegral_of_polynomial_growth (n := n) (F := F) (F' := F')
        (t₀ := x i) (ε := 1)
        (C := |ρ| * C_grad * ((2 : ℝ) ^ m_grad) * (1 + (2 * (‖x‖ + 1)) ^ m_grad))
        (m := m_grad) hε_pos hm_grad_nn hF_cont hF_int hF'_cont h_bound hF'_diff)

  -- Convert the derivative statement into the gradient' identity.
  have hgrad_def : gradient' (ornsteinUhlenbeck' n t g) x i = fderiv ℝ h (x i) 1 := by
    unfold gradient' h
    rfl
  have hderiv_h : HasDerivAt h (∫ z, F' (x i) z ∂γn) (x i) := by
    have : (fun s => ∫ z, F s z ∂γn) = h := by
      ext s
      simp [F, hh_eq]
    simpa [this] using h_deriv_integral
  have : fderiv ℝ h (x i) 1 = ∫ z, F' (x i) z ∂γn := by
    calc
      fderiv ℝ h (x i) 1 = deriv h (x i) := by rw [fderiv_apply_one_eq_deriv]
      _ = ∫ z, F' (x i) z ∂γn := by simpa using hderiv_h.deriv
  have h_update : Function.update x i (x i) = x := Function.update_eq_self i x
  rw [hgrad_def, this]
  have := MeasureTheory.integral_const_mul (μ := γn) ρ (fun z => gradient' g (Y z) i)
  simpa [F', Y, h_update, mul_assoc] using this

/-- The operator norm of a linear functional on `Fin n → ℝ` (sup norm) is at most the sum of its
values' norms on the standard basis vectors: `‖L‖ ≤ ∑ i, ‖L (Pi.single i 1)‖`. -/
lemma opNorm_le_sum_apply_single {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ i : Fin n, ‖L (Pi.single i (1 : ℝ))‖ := by
  classical
  let M : ℝ := ∑ i : Fin n, ‖L (Pi.single i (1 : ℝ))‖
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    exact Finset.sum_nonneg (fun i _ => norm_nonneg (L (Pi.single i (1 : ℝ))))
  refine
    ContinuousLinearMap.opNorm_le_bound (f := (L : (Fin n → ℝ) →SL[RingHom.id ℝ] ℝ)) hM_nonneg ?_
  intro v
  have hv : v = ∑ i : Fin n, Pi.single i (v i) := by
    ext j
    simp [Finset.sum_pi_single]
  have hLsum : L (∑ i : Fin n, Pi.single i (v i)) = ∑ i : Fin n, L (Pi.single i (v i)) := by
    simp only [map_sum]
  calc
    ‖L v‖ = ‖L (∑ i : Fin n, Pi.single i (v i))‖ := by
      simpa using congrArg (fun w => ‖L w‖) hv
    _ = ‖∑ i : Fin n, L (Pi.single i (v i))‖ := by simp only [hLsum, norm_eq_abs]
    _ ≤ ∑ i : Fin n, ‖L (Pi.single i (v i))‖ := by
      simpa using (norm_sum_le (s := Finset.univ) (f := fun i : Fin n => L (Pi.single i (v i))))
    _ ≤ M * ‖v‖ := by
      have hterm :
          ∀ i : Fin n, ‖L (Pi.single i (v i))‖ ≤ ‖v‖ * ‖L (Pi.single i (1 : ℝ))‖ := by
        intro i
        have hsingle :
            (Pi.single i (v i) : Fin n → ℝ) = v i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
          ext j
          by_cases hj : j = i
          · subst hj
            simp [Pi.single]
          · simp [Pi.single, hj]
        calc
          ‖L (Pi.single i (v i))‖ = ‖L (v i • (Pi.single i (1 : ℝ) : Fin n → ℝ))‖ := by
              simp [hsingle]
          _ = ‖v i • L (Pi.single i (1 : ℝ) : Fin n → ℝ)‖ := by simp
          _ = ‖v i‖ * ‖L (Pi.single i (1 : ℝ) : Fin n → ℝ)‖ := by simp
          _ ≤ ‖v‖ * ‖L (Pi.single i (1 : ℝ) : Fin n → ℝ)‖ := by
              gcongr
              exact norm_le_pi_norm v i
      have hsum :
          (∑ i : Fin n, ‖L (Pi.single i (v i))‖) ≤ ∑ i : Fin n, ‖v‖ * ‖L (Pi.single i (1 : ℝ))‖ := by
        exact Finset.sum_le_sum (fun i _ => hterm i)
      calc
        (∑ i : Fin n, ‖L (Pi.single i (v i))‖)
            ≤ ∑ i : Fin n, ‖v‖ * ‖L (Pi.single i (1 : ℝ))‖ := hsum
        _ = ‖v‖ * M := by simp [M, Finset.mul_sum]
        _ = M * ‖v‖ := by ring

/-- The Ornstein–Uhlenbeck semigroup preserves differentiability: for `t > 0`, if `g` is `C²`
and `g` and its partial derivatives have polynomial growth, then `ornsteinUhlenbeck' n t g` is
differentiable at every `x`.

The proof differentiates under the integral with
`hasFDerivAt_integral_of_dominated_of_fderiv_le`, with derivative integrand
`ρ • fderiv ℝ g (ρ y + σ z)`; the operator norm of `fderiv ℝ g` is dominated through
`opNorm_le_sum_apply_single` by the sum of the partial-derivative bounds. -/
lemma ornsteinUhlenbeck'_differentiable {n : ℕ} (g : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (ht : 0 < t)
    (hg_smooth : ContDiff ℝ 2 g)
    (hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m)) :
    DifferentiableAt ℝ (ornsteinUhlenbeck' n t g) x := by
  classical
  set ρ : ℝ := Real.exp (-t) with hρ_def
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2) with hσ_def
  let γn : Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) := fun y z => ρ • y + σ • z
  let F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun y z => g (A y z)
  let F' : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ :=
    fun y z => ρ • fderiv ℝ g (A y z)

  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hρ_le_one : |ρ| ≤ 1 := rho_abs_le_one_of_t_pos t ht
  have hσ_le_one : |σ| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have h_sq : ρ ^ 2 ≤ 1 := by
      have := sq_abs ρ
      calc ρ ^ 2 = |ρ| ^ 2 := this.symm
        _ ≤ 1 ^ 2 := sq_le_sq' (by linarith [abs_nonneg ρ]) hρ_le_one
        _ = 1 := by norm_num
    have h_sub : 1 - ρ ^ 2 ≤ 1 := by linarith [sq_nonneg ρ]
    exact Real.sqrt_le_one.mpr h_sub

  have hg_cont : Continuous g := hg_smooth.continuous
  have hg_diff : Differentiable ℝ g := hg_smooth.differentiable (by decide)

  have hA_norm :
      ∀ {y}, y ∈ Metric.ball x 1 → ∀ z, ‖A y z‖ ≤ 2 * (‖x‖ + 1) * (1 + ‖z‖) := by
    intro y hy z
    have hy_norm : ‖y‖ ≤ ‖x‖ + 1 := norm_le_of_mem_ball_one x y hy
    have h_base := norm_ou_path_le_sum ρ σ hρ_le_one hσ_le_one y z
    calc ‖A y z‖ = ‖ρ • y + σ • z‖ := rfl
      _ ≤ ‖y‖ + ‖z‖ := h_base
      _ ≤ (‖x‖ + 1) + ‖z‖ := by linarith [hy_norm]
      _ ≤ 2 * (‖x‖ + 1) * (1 + ‖z‖) := by nlinarith [one_le_norm_add_one x, norm_nonneg z]

  have hF_cont : ∀ y, Continuous (F y ·) := by
    intro y
    have hAy : Continuous (fun z : Fin n → ℝ => A y z) := by
      refine continuous_pi ?_
      intro j
      exact continuous_const.add (continuous_const.mul (continuous_apply j))
    change Continuous (g ∘ fun z : Fin n → ℝ => A y z)
    exact hg_cont.comp hAy

  have hF_meas : ∀ᶠ y in nhds x, AEStronglyMeasurable (F y) γn :=
    Filter.Eventually.of_forall fun y => (hF_cont y).aestronglyMeasurable

  obtain ⟨C_g, m_g, hC_g_pos, hm_g_nn, h_g_bound⟩ := hg_growth
  have hF_int : Integrable (F x) γn := by
    have h_meas : AEStronglyMeasurable (F x) γn := (hF_cont x).aestronglyMeasurable
    have hx_mem : x ∈ Metric.ball x 1 := by
      simp only [Metric.mem_ball, dist_self, zero_lt_one]
    have hA_norm_x : ∀ z, ‖A x z‖ ≤ 2 * (‖x‖ + 1) * (1 + ‖z‖) := fun z => hA_norm hx_mem z
    have h1z : ∀ z : Fin n → ℝ, (1 + ‖z‖) ^ m_g ≤ (2 : ℝ) ^ m_g * (1 + ‖z‖ ^ m_g) := fun z =>
      one_add_rpow_le_two_rpow_mul' hm_g_nn (norm_nonneg z)
    let K : ℝ := C_g * ((2 : ℝ) ^ m_g) * (1 + (2 * (‖x‖ + 1)) ^ m_g)
    have h_dom : Integrable (fun z => K * (1 + ‖z‖ ^ m_g)) γn :=
      polynomial_times_gaussian_integrable K m_g hm_g_nn
    have h_bound : ∀ z, ‖F x z‖ ≤ K * (1 + ‖z‖ ^ m_g) := by
      intro z
      have hg_at : ‖g (A x z)‖ ≤ C_g * (1 + ‖A x z‖ ^ m_g) := by
        simpa using h_g_bound (A x z)
      have h_pow :
          ‖A x z‖ ^ m_g ≤ (2 * (‖x‖ + 1)) ^ m_g * (1 + ‖z‖) ^ m_g := by
        have h0 : 0 ≤ ‖A x z‖ := norm_nonneg _
        have hA0 : 0 ≤ 2 * (‖x‖ + 1) := by nlinarith [norm_nonneg x]
        have hB0 : 0 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
        calc ‖A x z‖ ^ m_g
            ≤ (2 * (‖x‖ + 1) * (1 + ‖z‖)) ^ m_g :=
              Real.rpow_le_rpow h0 (hA_norm_x z) hm_g_nn
          _ = (2 * (‖x‖ + 1)) ^ m_g * (1 + ‖z‖) ^ m_g := by
              rw [mul_rpow hA0 hB0]
      have hA_nn : 0 ≤ (2 * (‖x‖ + 1)) ^ m_g := Real.rpow_nonneg (by nlinarith [norm_nonneg x]) m_g
      have hY_pow_le :
          ‖A x z‖ ^ m_g ≤ (2 * (‖x‖ + 1)) ^ m_g * ((2 : ℝ) ^ m_g * (1 + ‖z‖ ^ m_g)) := by
        calc ‖A x z‖ ^ m_g ≤ (2 * (‖x‖ + 1)) ^ m_g * (1 + ‖z‖) ^ m_g := h_pow
          _ ≤ (2 * (‖x‖ + 1)) ^ m_g * ((2 : ℝ) ^ m_g * (1 + ‖z‖ ^ m_g)) :=
              mul_le_mul_of_nonneg_left (h1z z) hA_nn
      have hC_nn : 0 ≤ C_g := le_of_lt hC_g_pos
      have h_key :
          C_g * (1 + ‖A x z‖ ^ m_g) ≤ K * (1 + ‖z‖ ^ m_g) := by
        set A' : ℝ := (2 * (‖x‖ + 1)) ^ m_g with hA'_def
        set B' : ℝ := (2 : ℝ) ^ m_g with hB'_def
        set Z' : ℝ := ‖z‖ ^ m_g with hZ'_def
        have hY : ‖A x z‖ ^ m_g ≤ A' * (B' * (1 + Z')) := by
          simpa [A', B', Z', hA'_def, hB'_def, hZ'_def, mul_assoc] using hY_pow_le
        have hB1 : 1 ≤ B' := one_le_two_rpow m_g hm_g_nn
        have hZ0 : 0 ≤ Z' := Real.rpow_nonneg (norm_nonneg z) m_g
        have hA0 : 0 ≤ A' := two_mul_norm_add_one_rpow_nonneg x m_g
        have h_le : 1 + A' * (B' * (1 + Z')) ≤ B' * (1 + A') * (1 + Z') :=
          key_poly_growth_ineq A' B' Z' hA0 hB1 hZ0
        have h1 :
            C_g * (1 + ‖A x z‖ ^ m_g) ≤ C_g * (1 + A' * (B' * (1 + Z'))) := by
          have h1' : 1 + ‖A x z‖ ^ m_g ≤ 1 + A' * (B' * (1 + Z')) :=
            add_le_add_right hY 1
          exact mul_le_mul_of_nonneg_left h1' hC_nn
        have h2 :
            C_g * (1 + A' * (B' * (1 + Z'))) ≤ C_g * (B' * (1 + A') * (1 + Z')) := by
          exact mul_le_mul_of_nonneg_left h_le hC_nn
        have hK : K = C_g * B' * (1 + A') := by
          simp [K, hA'_def, hB'_def]
        calc
          C_g * (1 + ‖A x z‖ ^ m_g)
              ≤ C_g * (1 + A' * (B' * (1 + Z'))) := h1
          _ ≤ C_g * (B' * (1 + A') * (1 + Z')) := h2
          _ = K * (1 + Z') := by
              rw [hK]
              ring
          _ = K * (1 + ‖z‖ ^ m_g) := by simp [hZ'_def]
      calc ‖F x z‖ = ‖g (A x z)‖ := rfl
        _ ≤ C_g * (1 + ‖A x z‖ ^ m_g) := hg_at
        _ ≤ K * (1 + ‖z‖ ^ m_g) := h_key
    exact Integrable.mono' h_dom h_meas (ae_of_all _ h_bound)

  have hF'_meas : AEStronglyMeasurable (F' x) γn := by
    have hfderiv_cont : Continuous (fderiv ℝ g) :=
      (hg_smooth.fderiv_right (m := 0) (by norm_num)).continuous
    have hAx : Continuous (fun z : Fin n → ℝ => A x z) := by
      refine continuous_pi ?_
      intro j
      exact continuous_const.add (continuous_const.mul (continuous_apply j))
    have hcont : Continuous (fun z : Fin n → ℝ => F' x z) := by
      have hcomp_cont : Continuous (fun z : Fin n → ℝ => fderiv ℝ g (A x z)) :=
        hfderiv_cont.comp hAx
      dsimp [F']
      exact hcomp_cont.const_smul ρ
    exact hcont.aestronglyMeasurable

  obtain ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩ := hg_grad_growth
  let boundConst : ℝ := |ρ| * (n : ℝ) * C_grad * ((2 : ℝ) ^ m_grad) * (1 + (2 * (‖x‖ + 1)) ^ m_grad)
  let bound : (Fin n → ℝ) → ℝ := fun z => boundConst * (1 + ‖z‖ ^ m_grad)

  have h_bound :
      ∀ z, ∀ y ∈ Metric.ball x 1, ‖F' y z‖ ≤ bound z := by
    intro z y hy
    have hy_mem : y ∈ Metric.ball x 1 := hy
    have h1z : (1 + ‖z‖) ^ m_grad ≤ (2 : ℝ) ^ m_grad * (1 + ‖z‖ ^ m_grad) :=
      one_add_rpow_le_two_rpow_mul' hm_grad_nn (norm_nonneg z)
    have hA_pow :
        ‖A y z‖ ^ m_grad ≤ (2 * (‖x‖ + 1)) ^ m_grad * (1 + ‖z‖) ^ m_grad := by
      have h0 : 0 ≤ ‖A y z‖ := norm_nonneg _
      have hA0 : 0 ≤ 2 * (‖x‖ + 1) := by nlinarith [norm_nonneg x]
      have hB0 : 0 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
      calc ‖A y z‖ ^ m_grad
          ≤ (2 * (‖x‖ + 1) * (1 + ‖z‖)) ^ m_grad :=
            Real.rpow_le_rpow h0 (hA_norm hy_mem z) hm_grad_nn
        _ = (2 * (‖x‖ + 1)) ^ m_grad * (1 + ‖z‖) ^ m_grad := by
            rw [mul_rpow hA0 hB0]
    have hA_nn : 0 ≤ (2 * (‖x‖ + 1)) ^ m_grad := Real.rpow_nonneg (by nlinarith [norm_nonneg x]) m_grad
    have hY_pow_le :
        ‖A y z‖ ^ m_grad ≤ (2 * (‖x‖ + 1)) ^ m_grad * ((2 : ℝ) ^ m_grad * (1 + ‖z‖ ^ m_grad)) := by
      calc ‖A y z‖ ^ m_grad ≤ (2 * (‖x‖ + 1)) ^ m_grad * (1 + ‖z‖) ^ m_grad := hA_pow
        _ ≤ (2 * (‖x‖ + 1)) ^ m_grad * ((2 : ℝ) ^ m_grad * (1 + ‖z‖ ^ m_grad)) :=
            mul_le_mul_of_nonneg_left h1z hA_nn
    have hF'_norm :
        ‖F' y z‖ ≤ |ρ| * ∑ i : Fin n, ‖gradient' g (A y z) i‖ := by
      have :
          ‖F' y z‖ ≤ |ρ| * ‖fderiv ℝ g (A y z)‖ := by
        simp only [norm_smul, norm_eq_abs, le_refl, F']
      have h :
          ‖F' y z‖ = |ρ| * ‖fderiv ℝ g (A y z)‖ := by
        simpa [F', Real.norm_eq_abs] using (norm_smul ρ (fderiv ℝ g (A y z)))
      rw [h]
      have h_op :
          ‖fderiv ℝ g (A y z)‖ ≤ ∑ i : Fin n, ‖fderiv ℝ g (A y z) (Pi.single i (1 : ℝ))‖ :=
        opNorm_le_sum_apply_single (fderiv ℝ g (A y z))
      have hgrad :
          ∀ i : Fin n,
            ‖fderiv ℝ g (A y z) (Pi.single i (1 : ℝ))‖ = ‖gradient' g (A y z) i‖ := by
        intro i
        have hg_at : DifferentiableAt ℝ g (A y z) := hg_diff (A y z)
        simp only [norm_eq_abs, gradient_eq_fderiv i hg_at]
      calc
        |ρ| * ‖fderiv ℝ g (A y z)‖
            ≤ |ρ| * (∑ i : Fin n, ‖fderiv ℝ g (A y z) (Pi.single i (1 : ℝ))‖) := by
                exact mul_le_mul_of_nonneg_left h_op (abs_nonneg ρ)
        _ = |ρ| * ∑ i : Fin n, ‖gradient' g (A y z) i‖ := by
            congr 1; simp only [hgrad]
    have h_sum_bound :
        ∑ i : Fin n, ‖gradient' g (A y z) i‖ ≤ (n : ℝ) * C_grad * (1 + ‖A y z‖ ^ m_grad) := by
      have hC_nn : 0 ≤ C_grad := le_of_lt hC_grad_pos
      have h_each :
          ∀ i : Fin n, ‖gradient' g (A y z) i‖ ≤ C_grad * (1 + ‖A y z‖ ^ m_grad) := by
        intro i
        simpa using h_grad_bound i (A y z)
      have : ∑ i : Fin n, ‖gradient' g (A y z) i‖ ≤ ∑ _i : Fin n, C_grad * (1 + ‖A y z‖ ^ m_grad) :=
        Finset.sum_le_sum (fun i _ => h_each i)
      calc
        ∑ i : Fin n, ‖gradient' g (A y z) i‖
            ≤ ∑ _i : Fin n, C_grad * (1 + ‖A y z‖ ^ m_grad) := this
        _ = (n : ℝ) * (C_grad * (1 + ‖A y z‖ ^ m_grad)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (n : ℝ) * C_grad * (1 + ‖A y z‖ ^ m_grad) := by ring
    have hC_nn : 0 ≤ C_grad := le_of_lt hC_grad_pos
    have h_key :
        (n : ℝ) * C_grad * (1 + ‖A y z‖ ^ m_grad) ≤
          (n : ℝ) * C_grad * ((2 : ℝ) ^ m_grad * (1 + (2 * (‖x‖ + 1)) ^ m_grad)) *
            (1 + ‖z‖ ^ m_grad) := by
      set A' : ℝ := (2 * (‖x‖ + 1)) ^ m_grad with hA'_def
      set B' : ℝ := (2 : ℝ) ^ m_grad with hB'_def
      set Z' : ℝ := ‖z‖ ^ m_grad with hZ'_def
      have hB1 : 1 ≤ B' := by
        simpa [hB'_def] using Real.one_le_rpow (by norm_num) hm_grad_nn
      have hZ0 : 0 ≤ Z' := by simpa [hZ'_def] using Real.rpow_nonneg (norm_nonneg z) m_grad
      have hA0 : 0 ≤ A' := by
        simpa [hA'_def] using Real.rpow_nonneg (by nlinarith [norm_nonneg x] : 0 ≤ 2 * (‖x‖ + 1)) m_grad
      have hB0 : 0 ≤ B' := le_trans (by norm_num : (0 : ℝ) ≤ 1) hB1
      have h_le : 1 + A' * (B' * (1 + Z')) ≤ B' * (1 + A') * (1 + Z') := by
        nlinarith [hB1, hB0, hZ0, hA0]
      have hA_le : 1 + ‖A y z‖ ^ m_grad ≤ B' * (1 + A') * (1 + Z') := by
        have : ‖A y z‖ ^ m_grad ≤ A' * (B' * (1 + Z')) := by
          simpa [A', B', Z', hA'_def, hB'_def, hZ'_def, mul_assoc] using hY_pow_le
        have h1 : 1 + ‖A y z‖ ^ m_grad ≤ 1 + A' * (B' * (1 + Z')) := add_le_add_right this 1
        exact h1.trans h_le
      have hn0 : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
      have hmul0 : 0 ≤ (n : ℝ) * C_grad := mul_nonneg hn0 hC_nn
      have : (n : ℝ) * C_grad * (1 + ‖A y z‖ ^ m_grad) ≤ (n : ℝ) * C_grad * (B' * (1 + A') * (1 + Z')) := by
        exact mul_le_mul_of_nonneg_left hA_le hmul0
      simpa [A', B', Z', hA'_def, hB'_def, hZ'_def, mul_assoc, mul_left_comm, mul_comm] using this
    have h_main :
        ‖F' y z‖ ≤ boundConst * (1 + ‖z‖ ^ m_grad) := by
      have : ‖F' y z‖ ≤ |ρ| * ((n : ℝ) * C_grad * (1 + ‖A y z‖ ^ m_grad)) := by
        calc ‖F' y z‖ ≤ |ρ| * ∑ i : Fin n, ‖gradient' g (A y z) i‖ := hF'_norm
          _ ≤ |ρ| * ((n : ℝ) * C_grad * (1 + ‖A y z‖ ^ m_grad)) := by
              exact mul_le_mul_of_nonneg_left h_sum_bound (abs_nonneg ρ)
      have : ‖F' y z‖ ≤ |ρ| * ((n : ℝ) * C_grad * ((2 : ℝ) ^ m_grad * (1 + (2 * (‖x‖ + 1)) ^ m_grad)) *
            (1 + ‖z‖ ^ m_grad)) := by
        calc ‖F' y z‖ ≤ |ρ| * ((n : ℝ) * C_grad * (1 + ‖A y z‖ ^ m_grad)) := this
          _ ≤ |ρ| * ((n : ℝ) * C_grad * ((2 : ℝ) ^ m_grad * (1 + (2 * (‖x‖ + 1)) ^ m_grad)) *
              (1 + ‖z‖ ^ m_grad)) := by
              exact mul_le_mul_of_nonneg_left h_key (abs_nonneg ρ)
      simpa [boundConst, bound, mul_assoc, mul_left_comm, mul_comm] using this
    simpa [bound] using h_main

  have bound_integrable : Integrable (bound : (Fin n → ℝ) → ℝ) γn :=
    polynomial_times_gaussian_integrable boundConst m_grad hm_grad_nn

  have h_diff :
      ∀ z, ∀ y ∈ Metric.ball x 1, HasFDerivAt (F · z) (F' y z) y := by
    intro z y hy
    have hA_hasFDerivAt :
        HasFDerivAt (fun y : Fin n → ℝ => A y z) (ρ • ContinuousLinearMap.id ℝ (Fin n → ℝ)) y := by
      simpa [A] using ((ρ • ContinuousLinearMap.id ℝ (Fin n → ℝ)).hasFDerivAt.add_const (σ • z))
    have hg_at : HasFDerivAt g (fderiv ℝ g (A y z)) (A y z) := (hg_diff (A y z)).hasFDerivAt
    have hcomp :
        (fderiv ℝ g (A y z)).comp (ρ • ContinuousLinearMap.id ℝ (Fin n → ℝ)) = ρ • fderiv ℝ g (A y z) := by
      simp only [ContinuousLinearMap.comp_smulₛₗ, RingHom.id_apply, ContinuousLinearMap.comp_id]
    change HasFDerivAt (g ∘ fun y : Fin n → ℝ => A y z) (ρ • fderiv ℝ g (A y z)) y
    simpa [hcomp] using HasFDerivAt.comp y hg_at hA_hasFDerivAt

  have h_hasFDerivAt :
      HasFDerivAt (fun y => ∫ z, F y z ∂γn) (∫ z, F' x z ∂γn) x := by
    refine
      hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := γn) (s := Metric.ball x 1)
        (hs := Metric.ball_mem_nhds x (by norm_num)) (F := F) (F' := F') (bound := bound) hF_meas hF_int hF'_meas ?_ bound_integrable ?_
    · exact ae_of_all _ h_bound
    · exact ae_of_all _ h_diff

  -- Unfold the Ornstein–Uhlenbeck semigroup into the parametric integral.
  have h_fun :
      (fun y => ∫ z, F y z ∂γn) = ornsteinUhlenbeck' n t g := by
    ext y
    unfold ornsteinUhlenbeck' gaussianNoiseOp
    -- Reduce to pointwise equality of integrands.
    refine MeasureTheory.integral_congr_ae ?_
    refine ae_of_all _ ?_
    intro z
    rfl
  simpa [h_fun] using h_hasFDerivAt.differentiableAt

/-- Gradient of the Ornstein–Uhlenbeck semigroup for `f` with values in `[0, 1]`: for `t > 0`,
`f` of class `C²` with partial derivatives of polynomial growth,
`∂_i (P_t f)(x) = ρ · ∫ ∂_i f(ρx + σz) dγⁿ(z)`.

This is differentiation under the integral for the Ornstein–Uhlenbeck semigroup
`P_t f(x) = ∫ f(ρx + σz) dγⁿ(z)`. The factor `ρ` comes from the chain rule:
`∂/∂x_i [f(ρx + σz)] = ρ · (∂_i f)(ρx + σz)`. -/
lemma gradient_ornsteinUhlenbeck' {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (i : Fin n) :
    let ρ := Real.exp (-t)
    let σ := Real.sqrt (1 - Real.exp (-2 * t))
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let Y : (Fin n → ℝ) → (Fin n → ℝ) := fun z j => ρ * x j + σ * z j
    gradient' (ornsteinUhlenbeck' n t f) x i = ρ * ∫ z, gradient' f (Y z) i ∂γn := by
  classical
  set ρ : ℝ := Real.exp (-t) with hρ_def
  set σ : ℝ := Real.sqrt (1 - Real.exp (-2 * t)) with hσ_def
  let γn : Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let Y : (Fin n → ℝ) → (Fin n → ℝ) := fun z j => ρ * x j + σ * z j

  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hσ_sq_pos : 0 < 1 - Real.exp (-2 * t) := one_sub_exp_neg_two_t_pos t ht

  have hρ_sq : ρ ^ 2 = Real.exp (-2 * t) := by
    simp only [hρ_def, sq]
    rw [← Real.exp_add]
    congr 1
    ring

  have hσ_eq : Real.sqrt (1 - ρ ^ 2) = σ := by
    have : 1 - ρ ^ 2 = 1 - Real.exp (-2 * t) := by simp [hρ_sq]
    -- both sides are nonnegative square roots
    simp [hσ_def, this]

  have hf_cont : Continuous f := hf_smooth.continuous
  have hf_diff : Differentiable ℝ f := hf_smooth.differentiable (by decide)

  have hρ_le_one : |ρ| ≤ 1 := rho_abs_le_one_of_t_pos t ht

  -- Work with the 1D function `s ↦ P_t f(update x i s)`.
  let g : ℝ → ℝ := fun s => ornsteinUhlenbeck' n t f (Function.update x i s)

  have hg_eq : ∀ s, g s = ∫ z, f (fun j => ρ * (Function.update x i s) j + σ * z j) ∂γn := by
    intro s
    unfold g ornsteinUhlenbeck' gaussianNoiseOp
    -- rewrite the noise coefficient `sqrt (1 - exp(-t)^2)` as our `σ`
    have hσ_eq' : Real.sqrt (1 - Real.exp (-t) ^ 2) = σ := by
      simpa [hρ_def] using hσ_eq
    simp [hρ_def, hσ_eq', γn]

  -- Define the integrand for Leibniz.
  let F : ℝ → (Fin n → ℝ) → ℝ :=
    fun s z => f (fun j => ρ * (Function.update x i s) j + σ * z j)
  let F' : ℝ → (Fin n → ℝ) → ℝ :=
    fun s z => ρ * gradient' f (fun j => ρ * (Function.update x i s) j + σ * z j) i

  have hF_cont : ∀ s, Continuous (F s ·) := by
    intro s
    have hYsz_cont :
        Continuous (fun z : Fin n → ℝ => fun j => ρ * (Function.update x i s) j + σ * z j) := by
      refine continuous_pi ?_
      intro j
      exact continuous_const.add (continuous_const.mul (continuous_apply j))
    change Continuous (f ∘ fun z : Fin n → ℝ => fun j => ρ * Function.update x i s j + σ * z j)
    exact hf_cont.comp hYsz_cont

  have hF_int : Integrable (F (x i) ·) γn := by
    -- bounded integrand under a probability measure
    have h_meas : AEStronglyMeasurable (F (x i) ·) γn := (hF_cont (x i)).aestronglyMeasurable
    have : IsFiniteMeasure γn := by infer_instance
    refine Integrable.of_bound h_meas (1 : ℝ) (ae_of_all _ ?_)
    intro z
    set y : Fin n → ℝ := fun j => ρ * (Function.update x i (x i)) j + σ * z j
    have hy0 : 0 ≤ f y := (hf y).1
    have hy1 : f y ≤ 1 := (hf y).2
    have : ‖f y‖ ≤ (1 : ℝ) := by
      -- use `0 ≤ f y` to rewrite the norm as `f y`
      simpa [Real.norm_eq_abs, abs_of_nonneg hy0] using hy1
    simpa [F, y] using this

  -- Continuity of the derivative integrand at `s = x i`.
  have hF'_cont : Continuous (fun z => F' (x i) z) := by
    -- `y ↦ gradient' f y i` is continuous since `f` is C².
    have h_fderiv_cont : Continuous (fderiv ℝ f) :=
      (hf_smooth.fderiv_right (m := 0) (by norm_num)).continuous
    have h_grad_i_cont : Continuous (fun y : Fin n → ℝ => gradient' f y i) := by
      have h_apply_cont : Continuous (fun y : Fin n → ℝ => fderiv ℝ f y (Pi.single i 1)) :=
        (h_fderiv_cont.clm_apply continuous_const)
      have h_eq : (fun y : Fin n → ℝ => gradient' f y i) = fun y => fderiv ℝ f y (Pi.single i 1) := by
        ext y
        exact gradient_eq_fderiv i (hf_diff y)
      simpa [h_eq] using h_apply_cont
    have hY_cont : Continuous Y := by
      refine continuous_pi ?_
      intro j
      exact continuous_const.add (continuous_const.mul (continuous_apply j))
    have hYxi_cont :
        Continuous (fun z : Fin n → ℝ =>
          fun j => ρ * Function.update x i (x i) j + σ * z j) := by
      refine continuous_pi ?_
      intro j
      exact continuous_const.add (continuous_const.mul (continuous_apply j))
    dsimp [F']
    exact continuous_const.mul (h_grad_i_cont.comp hYxi_cont)

  -- Polynomial domination for `F'` near `s = x i` (`ornstein_uhlenbeck_gradient_bound`)
  obtain ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩ := hf_grad_growth
  have h_bound : ∀ z, ∀ s ∈ Metric.ball (x i) 1, ‖F' s z‖ ≤
      (|ρ| * C_grad * ((2 : ℝ) ^ m_grad) * (1 + (2 * (‖x‖ + 1)) ^ m_grad)) * (1 + ‖z‖ ^ m_grad) := by
    intro z s hs
    have h_calc :=
      ornstein_uhlenbeck_gradient_bound f i x t C_grad m_grad ht hC_grad_pos hm_grad_nn h_grad_bound z s hs
    simpa [F', ρ, σ] using h_calc

  -- Differentiate under the integral in the coordinate `x i`
  have h_deriv_integral :
      HasDerivAt (fun s => ∫ z, F s z ∂γn) (∫ z, F' (x i) z ∂γn) (x i) := by
    have hε_pos : (0 : ℝ) < 1 := by norm_num
    have hF'_diff : ∀ z, ∀ s ∈ Metric.ball (x i) 1, HasDerivAt (F · z) (F' s z) s := by
      intro z s _
      exact hasDerivAt_ornstein_uhlenbeck_integrand f i x z t s hf_diff
    have h_bound_int : Integrable (fun z => (|ρ| * C_grad * ((2 : ℝ) ^ m_grad) * (1 + (2 * (‖x‖ + 1)) ^ m_grad)) *
        (1 + ‖z‖ ^ m_grad)) γn := by
      exact (polynomial_times_gaussian_integrable (|ρ| * C_grad * ((2 : ℝ) ^ m_grad) *
        (1 + (2 * (‖x‖ + 1)) ^ m_grad))
        m_grad hm_grad_nn)
    simpa [γn] using
      (hasDerivAt_gaussianIntegral_of_polynomial_growth (n := n) (F := F) (F' := F')
        (t₀ := x i) (ε := 1)
        (C := |ρ| * C_grad * ((2 : ℝ) ^ m_grad) * (1 + (2 * (‖x‖ + 1)) ^ m_grad))
        (m := m_grad) hε_pos hm_grad_nn hF_cont hF_int hF'_cont h_bound hF'_diff)

  -- Convert the derivative statement into the gradient' identity.
  have hgrad_def : gradient' (ornsteinUhlenbeck' n t f) x i = fderiv ℝ g (x i) 1 := by
    unfold gradient' g
    rfl
  have hderiv_g : HasDerivAt g (∫ z, F' (x i) z ∂γn) (x i) := by
    -- rewrite `g` as integral, then use `h_deriv_integral`
    have : (fun s => ∫ z, F s z ∂γn) = g := by
      ext s
      simp [F, hg_eq]
    simpa [this] using h_deriv_integral
  have : fderiv ℝ g (x i) 1 = ∫ z, F' (x i) z ∂γn := by
    calc
      fderiv ℝ g (x i) 1 = deriv g (x i) := by rw [fderiv_apply_one_eq_deriv]
      _ = ∫ z, F' (x i) z ∂γn := by simpa using hderiv_g.deriv
  -- unfold `F'` at `x i` to get the target form
  have h_update : Function.update x i (x i) = x := Function.update_eq_self i x
  -- rewrite the integral and factor out `ρ`
  rw [hgrad_def, this]
  have :=
    (MeasureTheory.integral_const_mul (μ := γn) ρ (fun z => gradient' f (Y z) i))
  simpa [F', Y, h_update, mul_assoc] using this
end Gaussian
