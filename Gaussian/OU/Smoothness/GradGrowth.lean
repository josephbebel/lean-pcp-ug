import Gaussian.OU.Smoothness.Higher

/-!
# Polynomial growth of the gradient of `P_t g`

For `t > 0` and bounded measurable `g`, every partial derivative of `P_t g` has polynomial growth.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Regularization

open KernelInterior
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 600000

/-- For `t > 0` and bounded measurable `g`, the partial derivatives of `P_t g` grow at most
polynomially: there are `C > 0` and `m ≥ 0` with `|∂ᵢ(P_t g)(y)| ≤ C (1 + ‖y‖^m)` for all `i, y`
(the proof gives `m = 2`).

The proof bounds the operator norm of `D(P_t g)(y) = ∫ g(z) D_x K_t(y, z) dz` by
`M C₁ (1 + ‖y‖) ∫ (1 + ‖z‖) K_t(y, z) dz` and uses the first-moment bound for the kernel. -/
lemma ornsteinUhlenbeck'_grad_growth_of_bdd {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ M : ℝ, ∀ y, |g y| ≤ M) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i y, ‖gradient' (ornsteinUhlenbeck' n t g) y i‖ ≤ C * (1 + ‖y‖^m) := by
  classical
  obtain ⟨M, hM⟩ := hg_bdd
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  let C₁ : ℝ := (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1
  let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let K₁ : ℝ := ∫ z : Fin n → ℝ, (1 + ‖z‖ ^ (1 : ℝ)) ∂γn
  let A₁ : ℝ := (1 + 2 ^ (1 : ℝ) * (|ouRho t| ^ (1 : ℝ) + |ouSigma t| ^ (1 : ℝ)))
  let Cbase : ℝ := M * C₁ * A₁ * K₁
  have hK₁_nonneg : 0 ≤ K₁ := by
    have : 0 ≤ ∫ z : Fin n → ℝ, (1 + ‖z‖ ^ (1 : ℝ)) ∂γn :=
      MeasureTheory.integral_nonneg (fun _ => by positivity)
    simpa [K₁] using this
  have hC₁_nonneg : 0 ≤ C₁ := by
    dsimp [C₁]
    linarith [ouKernelDensity_fderiv_const_ge_one (n := n) (t := t)]
  have hA₁_nonneg : 0 ≤ A₁ := by
    dsimp [A₁]
    positivity
  have hCbase_nonneg : 0 ≤ Cbase := by
    dsimp [Cbase]
    have h0 : 0 ≤ M * C₁ := mul_nonneg hM_nonneg hC₁_nonneg
    have h1 : 0 ≤ (M * C₁) * A₁ := mul_nonneg h0 hA₁_nonneg
    have h2 : 0 ≤ ((M * C₁) * A₁) * K₁ := mul_nonneg h1 hK₁_nonneg
    simpa [mul_assoc] using h2
  refine ⟨1 + 2 * Cbase, (2 : ℝ), by linarith [hCbase_nonneg], by norm_num, ?_⟩
  intro i y
  let e_i : Fin n → ℝ := Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ)
  have hPt_c1 : ContDiff ℝ 1 (ornsteinUhlenbeck' n t g) :=
    ornsteinUhlenbeck'_contDiff_one_of_bdd (n := n) (t := t) ht hg_meas ⟨M, hM⟩
  have hdiff : DifferentiableAt ℝ (ornsteinUhlenbeck' n t g) y :=
    (hPt_c1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
  have hgrad_eq : gradient' (ornsteinUhlenbeck' n t g) y i =
      fderiv ℝ (ornsteinUhlenbeck' n t g) y e_i := by
    simpa [e_i] using
      (Gaussian.gradient_eq_fderiv (n := n) (f := ornsteinUhlenbeck' n t g) (y := y) i hdiff)
  have hfderiv_eq :
      fderiv ℝ (ornsteinUhlenbeck' n t g) y =
        ∫ z, g z • fderiv ℝ (fun x' => ouKernelDensity t x' z) y := by
    simpa using
      (ornsteinUhlenbeck'_hasFDerivAt_of_bdd (n := n) (t := t) ht hg_meas ⟨M, hM⟩ y).fderiv
  have hnorm_single : ‖e_i‖ = 1 := norm_pi_single_one i
  -- Bound the component by the operator norm of the derivative.
  have hcomp_le :
      ‖fderiv ℝ (ornsteinUhlenbeck' n t g) y e_i‖ ≤
        ‖fderiv ℝ (ornsteinUhlenbeck' n t g) y‖ := by
    simpa [hnorm_single] using
      (le_trans (ContinuousLinearMap.le_opNorm (fderiv ℝ (ornsteinUhlenbeck' n t g) y) _)
        (by nlinarith [norm_nonneg (fderiv ℝ (ornsteinUhlenbeck' n t g) y)]))
  -- Bound the operator norm by bounding the defining integral.
  have hint :
      Integrable (fun z =>
        g z • fderiv ℝ (fun x' => ouKernelDensity t x' z) y) volume :=
    integrable_bdd_smul_fderiv_ouKernelDensity (n := n) (t := t) ht hg_meas hM hM_nonneg y
  have hnorm_int :
      ‖∫ z, g z • fderiv ℝ (fun x' => ouKernelDensity t x' z) y‖ ≤
        ∫ z, ‖g z • fderiv ℝ (fun x' => ouKernelDensity t x' z) y‖ := by
    simpa using (norm_integral_le_integral_norm (f := fun z =>
      g z • fderiv ℝ (fun x' => ouKernelDensity t x' z) y) (μ := volume))
  have hpoint :
      ∀ z, ‖g z • fderiv ℝ (fun x' => ouKernelDensity t x' z) y‖ ≤
        (M * C₁) * (1 + ‖y‖) * ((1 + ‖z‖ ^ (1 : ℝ)) * ouKernelDensity t y z) := by
    intro z
    have hgz : |g z| ≤ M := hM z
    have hfd :
        ‖fderiv ℝ (fun x' => ouKernelDensity t x' z) y‖ ≤
          C₁ * ouKernelDensity t y z * (1 + ‖z‖ + ‖y‖) := by
      simpa [C₁, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using
        ouKernelDensity_fderiv_norm_bound (n := n) (t := t) ht y z
    have hpoly : 1 + ‖z‖ + ‖y‖ ≤ (1 + ‖y‖) * (1 + ‖z‖) := by
      nlinarith [norm_nonneg y, norm_nonneg z]
    have hz_rpow : (1 + ‖z‖) = (1 + ‖z‖ ^ (1 : ℝ)) := by
      simp [Real.rpow_one]
    calc
      ‖g z • fderiv ℝ (fun x' => ouKernelDensity t x' z) y‖
          = ‖g z‖ * ‖fderiv ℝ (fun x' => ouKernelDensity t x' z) y‖ := by
              simp [norm_smul]
      _ = |g z| * ‖fderiv ℝ (fun x' => ouKernelDensity t x' z) y‖ := by
              simp [Real.norm_eq_abs]
      _ ≤ M * ‖fderiv ℝ (fun x' => ouKernelDensity t x' z) y‖ := by
              gcongr
      _ ≤ M * (C₁ * ouKernelDensity t y z * (1 + ‖z‖ + ‖y‖)) := by
              gcongr
      _ ≤ M * (C₁ * ouKernelDensity t y z * ((1 + ‖y‖) * (1 + ‖z‖))) := by
              have hK_nonneg : 0 ≤ ouKernelDensity t y z := ouKernelDensity_nonneg t y z
              have hfac_nonneg : 0 ≤ C₁ * ouKernelDensity t y z := mul_nonneg hC₁_nonneg hK_nonneg
              have h1 :
                  C₁ * ouKernelDensity t y z * (1 + ‖z‖ + ‖y‖) ≤
                    C₁ * ouKernelDensity t y z * ((1 + ‖y‖) * (1 + ‖z‖)) := by
                have := mul_le_mul_of_nonneg_left hpoly hfac_nonneg
                simpa [mul_assoc, mul_left_comm, mul_comm] using this
              have h2 := mul_le_mul_of_nonneg_left h1 hM_nonneg
              simpa [mul_assoc, mul_left_comm, mul_comm] using h2
      _ = (M * C₁) * (1 + ‖y‖) * ((1 + ‖z‖) * ouKernelDensity t y z) := by ring
      _ = (M * C₁) * (1 + ‖y‖) * ((1 + ‖z‖ ^ (1 : ℝ)) * ouKernelDensity t y z) := by
              simp [hz_rpow]
  have hint_norm : Integrable (fun z =>
        ‖g z • fderiv ℝ (fun x' => ouKernelDensity t x' z) y‖) volume :=
    hint.norm
  have hrhs_int : Integrable (fun z =>
        (M * C₁) * (1 + ‖y‖) * ((1 + ‖z‖ ^ (1 : ℝ)) * ouKernelDensity t y z)) volume := by
    have hbase : Integrable (fun z => (1 + ‖z‖ ^ (1 : ℝ)) * ouKernelDensity t y z) volume := by
      -- `m = 1` in `integrable_poly_mul_ouKernelDensity`
      simpa using
        (integrable_poly_mul_ouKernelDensity (n := n) (t := t) ht (m := (1 : ℝ)) (by norm_num) y)
    simpa [mul_assoc, mul_left_comm, mul_comm, smul_eq_mul] using
      (hbase.const_mul ((M * C₁) * (1 + ‖y‖)))
  have h_int_le :
      (∫ z, ‖g z • fderiv ℝ (fun x' => ouKernelDensity t x' z) y‖ ∂volume) ≤
        (∫ z, (M * C₁) * (1 + ‖y‖) * ((1 + ‖z‖ ^ (1 : ℝ)) * ouKernelDensity t y z) ∂volume) := by
    refine MeasureTheory.integral_mono hint_norm hrhs_int ?_
    intro z
    have := hpoint z
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  have h_moment :
      (∫ z : Fin n → ℝ, (1 + ‖z‖ ^ (1 : ℝ)) * ouKernelDensity t y z ∂volume) ≤
        A₁ * (1 + ‖y‖ ^ (1 : ℝ)) * K₁ := by
    -- specialize the kernel moment bound at m = 1
    have h :=
      (integral_one_add_norm_rpow_mul_ouKernelDensity_le (n := n) (t := t) ht (m := (1 : ℝ)) (by norm_num) y)
    simpa [γn, K₁, A₁, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using h
  have hy_rpow : (1 + ‖y‖) = (1 + ‖y‖ ^ (1 : ℝ)) := by simp [Real.rpow_one]
  have h_deriv_norm :
      ‖fderiv ℝ (ornsteinUhlenbeck' n t g) y‖ ≤
        Cbase * (1 + ‖y‖) ^ 2 := by
    have h0 :
        ‖fderiv ℝ (ornsteinUhlenbeck' n t g) y‖ ≤
          (M * C₁) * (1 + ‖y‖) *
            (∫ z : Fin n → ℝ, (1 + ‖z‖ ^ (1 : ℝ)) * ouKernelDensity t y z ∂volume) := by
      rw [hfderiv_eq]
      calc
        ‖∫ z, g z • fderiv ℝ (fun x' => ouKernelDensity t x' z) y‖
            ≤ ∫ z, ‖g z • fderiv ℝ (fun x' => ouKernelDensity t x' z) y‖ := hnorm_int
        _ ≤ ∫ z, (M * C₁) * (1 + ‖y‖) * ((1 + ‖z‖ ^ (1 : ℝ)) * ouKernelDensity t y z) ∂volume :=
              h_int_le
        _ = ((M * C₁) * (1 + ‖y‖)) *
              (∫ z, (1 + ‖z‖ ^ (1 : ℝ)) * ouKernelDensity t y z ∂volume) := by
              -- move the constant outside the integral
              simpa [mul_assoc, mul_left_comm, mul_comm] using
                (MeasureTheory.integral_const_mul ((M * C₁) * (1 + ‖y‖))
                  (fun z : Fin n → ℝ => (1 + ‖z‖ ^ (1 : ℝ)) * ouKernelDensity t y z) (μ := volume))
    -- apply the moment bound
    calc
      ‖fderiv ℝ (ornsteinUhlenbeck' n t g) y‖
          ≤ (M * C₁) * (1 + ‖y‖) * (A₁ * (1 + ‖y‖ ^ (1 : ℝ)) * K₁) := by
              have hconst_nonneg : 0 ≤ (M * C₁) * (1 + ‖y‖) := by
                have : 0 ≤ M * C₁ := mul_nonneg hM_nonneg hC₁_nonneg
                exact mul_nonneg this (by positivity)
              have := mul_le_mul_of_nonneg_left h_moment hconst_nonneg
              simpa [mul_assoc, mul_left_comm, mul_comm] using (le_trans h0 this)
    _ = Cbase * (1 + ‖y‖) ^ 2 := by
          simp [Cbase, hy_rpow, pow_two, mul_assoc, mul_left_comm, mul_comm]
  -- (1 + ‖y‖)² ≤ 2 (1 + ‖y‖²)
  have hpow_le : (1 + ‖y‖) ^ 2 ≤ 2 * (1 + ‖y‖ ^ (2 : ℕ)) := by
    have : (1 + ‖y‖) * (1 + ‖y‖) ≤ 2 * (1 + ‖y‖ * ‖y‖) := by
      have hsq : 0 ≤ (‖y‖ - 1) ^ 2 := sq_nonneg (‖y‖ - 1)
      nlinarith [hsq]
    simpa [pow_two] using this
  have hpow_le' : (1 + ‖y‖) ^ 2 ≤ 2 * (1 + ‖y‖ ^ (2 : ℝ)) := by
    simpa [Real.rpow_natCast] using hpow_le
  calc
    ‖gradient' (ornsteinUhlenbeck' n t g) y i‖
        = ‖fderiv ℝ (ornsteinUhlenbeck' n t g) y e_i‖ := by
            simp [hgrad_eq]
    _ ≤ ‖fderiv ℝ (ornsteinUhlenbeck' n t g) y‖ := hcomp_le
    _ ≤ Cbase * (1 + ‖y‖) ^ 2 := h_deriv_norm
    _ ≤ Cbase * (2 * (1 + ‖y‖ ^ (2 : ℝ))) := by gcongr
    _ ≤ (1 + 2 * Cbase) * (1 + ‖y‖ ^ (2 : ℝ)) := by
          have hnonneg : 0 ≤ 1 + ‖y‖ ^ (2 : ℝ) := by positivity
          have hC : 2 * Cbase ≤ 1 + 2 * Cbase := by linarith
          have h' := mul_le_mul_of_nonneg_right hC hnonneg
          calc
            Cbase * (2 * (1 + ‖y‖ ^ (2 : ℝ)))
                = (2 * Cbase) * (1 + ‖y‖ ^ (2 : ℝ)) := by ring
            _ ≤ (1 + 2 * Cbase) * (1 + ‖y‖ ^ (2 : ℝ)) := h'

end Regularization

end
end Gaussian
