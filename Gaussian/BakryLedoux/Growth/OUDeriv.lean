import Gaussian.BakryLedoux.Growth.Integrability
import Gaussian.BakryLedoux.AffineTransport
import Gaussian.BakryLedoux.OUDifferentiation

/-!
# Derivatives of the Ornstein–Uhlenbeck semigroup

Smoothness and polynomial growth of the iterated derivatives of the Ornstein–Uhlenbeck semigroup:

* `ornsteinUhlenbeck'_contDiff_of_contDiff_succ`: `P_t` maps `C^{k+1}` functions to `C^k`
  functions;
* `iteratedFDeriv_ornsteinUhlenbeck'_norm_bound`: a polynomial bound for `‖D^k (P_t f)‖` with the
  explicit constant `ouDerivBoundConstant`;
* `polynomial_growth_lower_derivatives`: polynomial growth of the top derivative gives polynomial
  growth of all lower ones;
* `ornsteinUhlenbeckEuc_preserves_polynomial_growth_deriv`: the Euclidean-model version.
-/

open Finset

namespace Gaussian

open OUParameterHelpers
open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

set_option maxHeartbeats 1000000

/-- The Ornstein–Uhlenbeck semigroup maps `C^{k+1}` functions with polynomially growing derivatives
to `C^k` functions: if `g` is `ContDiff ℝ (k+1)` and `‖D^j g(y)‖ ≤ C_j (1 + ‖y‖^{m_j})` for every
`j ≤ k`, then `ornsteinUhlenbeck' n t g` is `ContDiff ℝ k` for `t > 0`.

The proof is by induction on `k`. For `k = 0`, `P_t g` is continuous as a Gaussian integral of a
continuous function of polynomial growth. For the inductive step, `∂ᵢ(P_t g) = e^{-t} P_t(∂ᵢ g)`
and the induction hypothesis applied to `∂ᵢ g` shows each partial derivative of `P_t g` is
`C^{k-1}`. -/

lemma ornsteinUhlenbeck'_contDiff_of_contDiff_succ {n : ℕ} {k : ℕ}
    (g : (Fin n → ℝ) → ℝ) (t : ℝ) (ht : 0 < t)
    (hg_smooth : ContDiff ℝ (k + 1) g)
    (hg_growth : ∀ j ≤ k, ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ C * (1 + ‖y‖^m)) :
    ContDiff ℝ k (ornsteinUhlenbeck' n t g) := by
  classical
  -- Induction on `k`, generalizing `g`.
  have hmain :
      ∀ k : ℕ, ∀ g : (Fin n → ℝ) → ℝ, ∀ t : ℝ, 0 < t →
        ContDiff ℝ (k + 1) g →
        (∀ j ≤ k, ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
          ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ C * (1 + ‖y‖^m)) →
        ContDiff ℝ k (ornsteinUhlenbeck' n t g) := by
    intro k
    induction k with
    | zero =>
      intro g t ht hg_smooth hg_growth
      obtain ⟨C₀, m₀, hC₀, hm₀, hg_val_growth⟩ := hg_growth 0 (Nat.zero_le _)
      have hg_growth_std : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖^m) := by
        refine ⟨C₀, m₀, hC₀, hm₀, ?_⟩
        exact growth_from_iteratedFDeriv_zero g hg_val_growth
      apply contDiff_zero.mpr
      exact ornsteinUhlenbeck'_continuous_poly t g hg_smooth.continuous hg_growth_std
    | succ k' ih =>
      intro g t ht hg_smooth hg_growth
      obtain ⟨C₀, m₀, hC₀, hm₀, hg_val_growth⟩ := hg_growth 0 (Nat.zero_le _)
      have hg_growth_std : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖^m) := by
        refine ⟨C₀, m₀, hC₀, hm₀, ?_⟩
        exact growth_from_iteratedFDeriv_zero g hg_val_growth
      have hg_c1 : ContDiff ℝ 1 g :=
        hg_smooth.of_le (by
          refine WithTop.coe_le_coe.2 ?_
          have hNat : (1 : ℕ) ≤ k' + 2 := Nat.succ_le_succ (Nat.zero_le (k' + 1))
          exact (ENat.natCast_le_natCast).2 hNat)
      have hg_c2 : ContDiff ℝ 2 g :=
        hg_smooth.of_le (by
          refine WithTop.coe_le_coe.2 ?_
          have hNat : (2 : ℕ) ≤ k' + 2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k'))
          exact (ENat.natCast_le_natCast).2 hNat)

      obtain ⟨C₁, m₁, hC₁, hm₁, hg_grad_growth⟩ :=
        hg_growth 1 (Nat.succ_le_succ (Nat.zero_le k'))
      have hg_grad_growth_std : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m) := by
        refine ⟨C₁, m₁, hC₁, hm₁, fun i y => ?_⟩
        have h_iter := hg_grad_growth y
        have h_grad_le_iter : ‖gradient' g y‖ ≤ ‖iteratedFDeriv ℝ 1 g y‖ :=
          norm_gradient_le_norm_iteratedFDeriv_one g hg_c1 y
        calc ‖gradient' g y i‖ ≤ ‖gradient' g y‖ := norm_le_pi_norm (gradient' g y) i
          _ ≤ ‖iteratedFDeriv ℝ 1 g y‖ := h_grad_le_iter
          _ ≤ C₁ * (1 + ‖y‖^m₁) := h_iter

      have h_grad_iter_growth :
          ∀ i, ∀ j ≤ k', ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
            ∀ y, ‖iteratedFDeriv ℝ j (fun x => gradient' g x i) y‖ ≤ C * (1 + ‖y‖^m) := by
        intro i j hj
        obtain ⟨Cj, mj, hCj, hmj, hbound⟩ := hg_growth (j + 1) (Nat.succ_le_succ hj)
        refine ⟨Cj, mj, hCj, hmj, fun y => ?_⟩
        have hg_j2 : ContDiff ℝ (j + 2) g := by
          have hj2 : j + 2 ≤ k' + 2 := Nat.add_le_add_right hj 2
          exact hg_smooth.of_le (by
            refine WithTop.coe_le_coe.2 ?_
            exact (ENat.natCast_le_natCast).2 hj2)
        have hle := norm_iteratedFDeriv_gradient_le_iteratedFDeriv_succ
          (k := j) g hg_j2 y i
        calc
          ‖iteratedFDeriv ℝ j (fun x => gradient' g x i) y‖
              ≤ ‖iteratedFDeriv ℝ (j + 1) g y‖ := hle
          _ ≤ Cj * (1 + ‖y‖^mj) := hbound y

      -- `P_t g` is `C^{k'+1}` because its derivative is `C^{k'}`.
      have h_goal : ContDiff ℝ (k' + 1 : ℕ) (ornsteinUhlenbeck' n t g) := by
        simp only [Nat.cast_succ, contDiff_succ_iff_fderiv]
        refine ⟨?h_diff, ?h_analytic, ?h_fderiv_smooth⟩
        case h_diff =>
          intro x
          exact ornsteinUhlenbeck'_differentiable g t x ht hg_c2 hg_growth_std hg_grad_growth_std
        case h_analytic =>
          intro h_eq
          simp only [WithTop.natCast_ne_top] at h_eq
        case h_fderiv_smooth =>
          -- `fderiv (P_t g)` is `C^{k'}` iff every application `x ↦ fderiv (P_t g) x v` is.
          refine (contDiff_clm_apply_iff (f := fun x => fderiv ℝ (ornsteinUhlenbeck' n t g) x)).2 ?_
          intro v
          -- Each gradient' component ∂ᵢ(P_t g) = ρ * P_t(∂ᵢ g) is C^{k'}.
          have h_grad_cont :
              ∀ i, ContDiff ℝ k' (fun x => gradient' (ornsteinUhlenbeck' n t g) x i) := by
            intro i
            have h_exp_sq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
              rw [← Real.exp_nat_mul, mul_comm]; ring_nf
            have h_eq : (fun x => gradient' (ornsteinUhlenbeck' n t g) x i) =
                fun x => Real.exp (-t) * ornsteinUhlenbeck' n t (fun y => gradient' g y i) x := by
              ext x
              have h := gradient_ornsteinUhlenbeck_poly g t x ht hg_c2 hg_growth_std hg_grad_growth_std i
              simp only [ornsteinUhlenbeck', gaussianNoiseOp, h_exp_sq] at h ⊢
              exact h
            -- induction hypothesis for `∂ᵢg`
            have hgi_smooth : ContDiff ℝ (k' + 1) (fun y => gradient' g y i) := by
              have hfderiv_ck1 : ContDiff ℝ (k' + 1) (fderiv ℝ g) :=
                hg_smooth.fderiv_right (by
                  change ((((k' + 1) + 1 : ℕ) : WithTop ℕ∞) ≤ (((k' + 1) + 1 : ℕ) : WithTop ℕ∞))
                  simp)
              let e_i : Fin n → ℝ := Pi.single i 1
              have h_apply : ContDiff ℝ (k' + 1) (fun y => fderiv ℝ g y e_i) :=
                hfderiv_ck1.clm_apply contDiff_const
              have hg_diff : Differentiable ℝ g := hg_smooth.differentiable (by
                intro h
                simp at h)
              have h_eq_grad : (fun y => gradient' g y i) = fun y => fderiv ℝ g y e_i := by
                ext y; exact gradient_eq_fderiv i (hg_diff y)
              simpa [h_eq_grad] using h_apply
            have hgi_growth : ∀ j ≤ k', ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
                ∀ y, ‖iteratedFDeriv ℝ j (fun x => gradient' g x i) y‖ ≤ C * (1 + ‖y‖^m) := by
              intro j hj
              exact h_grad_iter_growth i j hj
            have hPtgi : ContDiff ℝ k' (ornsteinUhlenbeck' n t (fun y => gradient' g y i)) :=
              ih (fun y => gradient' g y i) t ht hgi_smooth hgi_growth
            rw [h_eq]
            exact hPtgi.const_smul (Real.exp (-t))
          -- fderiv ℝ (P_t g) x v = ∑ᵢ ∂ᵢ(P_t g)(x) * vᵢ (only needs differentiability)
          have h_sum_eq : (fun x => fderiv ℝ (ornsteinUhlenbeck' n t g) x v) =
              fun x => ∑ i : Fin n, gradient' (ornsteinUhlenbeck' n t g) x i * v i := by
            ext x
            have hPt_diff : DifferentiableAt ℝ (ornsteinUhlenbeck' n t g) x :=
              ornsteinUhlenbeck'_differentiable g t x ht hg_c2 hg_growth_std hg_grad_growth_std
            have h_v : v = ∑ i : Fin n, v i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
              ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              rw [Finset.sum_eq_single j]
              · simp only [Pi.single_eq_same, mul_one]
              · intro i _ hi; simp only [Pi.single_eq_of_ne (Ne.symm hi), mul_zero]
              · intro hj; exact (hj (Finset.mem_univ j)).elim
            conv_lhs => rw [h_v]
            rw [map_sum]
            congr 1; ext i
            rw [ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm]
            exact congrArg (· * v i) (gradient_eq_fderiv i hPt_diff).symm
          have h_sum_cont : ContDiff ℝ k' (fun x => ∑ i : Fin n, gradient' (ornsteinUhlenbeck' n t g) x i * v i) :=
            ContDiff.sum (fun i _ => (h_grad_cont i).mul contDiff_const)
          rw [h_sum_eq]
          exact h_sum_cont
      exact h_goal
  exact hmain k g t ht hg_smooth hg_growth

/-- The explicit constant in the derivative bound for the Ornstein–Uhlenbeck semigroup:
`C · (1 + 2^m (|ρ|^m + |σ|^m)) · E[1 + ‖Z‖^m] + 1`, where `ρ = e^{-t}`, `σ = √(1 - ρ²)` and `Z` is
a standard Gaussian vector in `ℝⁿ`. If `‖D^k f(y)‖ ≤ C (1 + ‖y‖^m)`, then
`‖D^k(P_t f)(x)‖` is at most this constant times `1 + ‖x‖^m`
(`iteratedFDeriv_ornsteinUhlenbeck'_norm_bound`). -/
noncomputable def ouDerivBoundConstant {n : ℕ} (t : ℝ) (C m : ℝ) : ℝ :=
  let ρ := Real.exp (-t)
  let σ := Real.sqrt (1 - ρ^2)
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let C_affine := 1 + 2^m * (|ρ|^m + |σ|^m)
  let M := ∫ z : Fin n → ℝ, (1 + ‖z‖^m) ∂γn
  C * C_affine * M + 1

lemma ouDerivBoundConstant_pos {n : ℕ} {t C m : ℝ} (hC : 0 < C) :
    0 < ouDerivBoundConstant (n := n) t C m := by
  simp only [ouDerivBoundConstant]
  have h2m_nn : 0 ≤ (2:ℝ)^m := Real.rpow_nonneg (by norm_num) m
  have hρm_nn : 0 ≤ |Real.exp (-t)|^m := Real.rpow_nonneg (abs_nonneg _) m
  have hσm_nn : 0 ≤ |Real.sqrt (1 - (Real.exp (-t))^2)|^m := Real.rpow_nonneg (abs_nonneg _) m
  have hC_affine_pos : 0 < 1 + 2^m * (|Real.exp (-t)|^m + |Real.sqrt (1 - (Real.exp (-t))^2)|^m) := by
    exact ou_affine_constant_pos (Real.exp (-t)) (Real.sqrt (1 - (Real.exp (-t))^2)) m
  have hM_nn : 0 ≤ ∫ z : Fin n → ℝ, (1 + ‖z‖^m) ∂MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) := by
    apply MeasureTheory.integral_nonneg
    intro z
    exact one_add_norm_rpow_nonneg_of_nonneg z m
  have h_prod_nn : 0 ≤ C * (1 + 2^m * (|Real.exp (-t)|^m + |Real.sqrt (1 - (Real.exp (-t))^2)|^m)) *
      ∫ z : Fin n → ℝ, (1 + ‖z‖^m) ∂MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) := by
    apply mul_nonneg
    apply mul_nonneg (le_of_lt hC) (le_of_lt hC_affine_pos)
    exact hM_nn
  have h_one_le : (1 : ℝ) ≤ C * (1 + 2 ^ m * (|Real.exp (-t)| ^ m + |Real.sqrt (1 - (Real.exp (-t)) ^ 2)| ^ m)) *
      ∫ z : Fin n → ℝ, (1 + ‖z‖ ^ m) ∂MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) + 1 := by
    simpa [add_comm, add_left_comm, add_assoc] using Gaussian.Arithmetic.one_le_one_add h_prod_nn
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) h_one_le

lemma iteratedFDeriv_ornsteinUhlenbeck'_norm_bound_zero_dim {k : ℕ}
    (f : (Fin 0 → ℝ) → ℝ)
    (t : ℝ)
    (C m : ℝ) (hC : 0 < C) (hm : 0 ≤ m)
    (hf_growth : ∀ y, ‖iteratedFDeriv ℝ k f y‖ ≤ C * (1 + ‖y‖^m)) :
    ∀ x : Fin 0 → ℝ,
      ‖iteratedFDeriv ℝ k (ornsteinUhlenbeck' 0 t f) x‖ ≤
        ouDerivBoundConstant (n := 0) t C m * (1 + ‖x‖^m) := by
  intro x
  have hx : x = 0 := Subsingleton.elim x 0
  subst hx
  have h_eq : ornsteinUhlenbeck' 0 t f = f := by
    ext y
    have hy : y = 0 := Subsingleton.elim y 0
    subst hy
    simp only [ornsteinUhlenbeck', gaussianNoiseOp]
    have h_arg_eq : ∀ z : Fin 0 → ℝ, (fun i => rexp (-t) * (0 : Fin 0 → ℝ) i +
        √(1 - rexp (-t)^2) * z i) = (0 : Fin 0 → ℝ) := by
      intro z
      ext i
      exact i.elim0
    have h_integrand_const : ∀ z : Fin 0 → ℝ, f (fun i => rexp (-t) * (0 : Fin 0 → ℝ) i +
        √(1 - rexp (-t)^2) * z i) = f 0 := by
      intro z
      rw [h_arg_eq z]
    rw [MeasureTheory.integral_congr_ae (ae_of_all _ h_integrand_const)]
    rw [MeasureTheory.integral_const]
    simp only [MeasureTheory.probReal_univ, one_smul]
  rw [h_eq]
  have h_fg := hf_growth 0
  have hxm_nn : 0 ≤ 1 + ‖(0 : Fin 0 → ℝ)‖^m :=
    one_add_norm_rpow_nonneg_of_nonneg 0 m
  have hC_le : C ≤ ouDerivBoundConstant (n := 0) t C m := by
    simp only [ouDerivBoundConstant]
    have hC_nn : 0 ≤ C := le_of_lt hC
    have h2m_nn : 0 ≤ (2 : ℝ) ^ m := Real.rpow_nonneg (by norm_num) m
    have hρm_nn : 0 ≤ |Real.exp (-t)| ^ m := Real.rpow_nonneg (abs_nonneg _) m
    have hσm_nn : 0 ≤ |Real.sqrt (1 - (Real.exp (-t)) ^ 2)| ^ m :=
      Real.rpow_nonneg (abs_nonneg _) m
    have hA_ge_one :
        (1 : ℝ) ≤ 1 + 2 ^ m * (|Real.exp (-t)| ^ m +
          |Real.sqrt (1 - (Real.exp (-t)) ^ 2)| ^ m) :=
      Gaussian.Arithmetic.one_le_one_add (mul_nonneg h2m_nn (add_nonneg hρm_nn hσm_nn))
    let γ0 : Measure (Fin 0 → ℝ) :=
      MeasureTheory.Measure.pi (fun _ : Fin 0 => ProbabilityTheory.gaussianReal 0 1)
    have hM_int : Integrable (fun z : Fin 0 → ℝ => (1 : ℝ) + ‖z‖ ^ m) γ0 :=
      (integrable_const 1).add (gaussian_moment_norm_rpow_finite' (n := 0) hm)
    have hM_ge_one : (1 : ℝ) ≤ ∫ z : Fin 0 → ℝ, (1 + ‖z‖ ^ m) ∂γ0 := by
      simpa [γ0] using gaussian_integral_one_add_norm_rpow_ge_one (n := 0) hm
    have hCA_nn :
        0 ≤ C * (1 + 2 ^ m * (|Real.exp (-t)| ^ m +
          |Real.sqrt (1 - (Real.exp (-t)) ^ 2)| ^ m)) := by
      exact mul_nonneg hC_nn (le_trans (by norm_num) hA_ge_one)
    have hC_le_CA :
        C ≤ C * (1 + 2 ^ m * (|Real.exp (-t)| ^ m +
          |Real.sqrt (1 - (Real.exp (-t)) ^ 2)| ^ m)) :=
      le_mul_of_nonneg_of_one_le hC_nn hA_ge_one
    have hCA_le_CAM :
        C * (1 + 2 ^ m * (|Real.exp (-t)| ^ m +
          |Real.sqrt (1 - (Real.exp (-t)) ^ 2)| ^ m)) ≤
          C * (1 + 2 ^ m * (|Real.exp (-t)| ^ m +
            |Real.sqrt (1 - (Real.exp (-t)) ^ 2)| ^ m)) *
            (∫ z : Fin 0 → ℝ, (1 + ‖z‖ ^ m) ∂γ0) :=
      le_mul_of_nonneg_of_one_le hCA_nn hM_ge_one
    exact le_trans (le_trans hC_le_CA hCA_le_CAM) (self_le_self_add_one _)
  calc
    ‖iteratedFDeriv ℝ k f 0‖ ≤ C * (1 + ‖(0 : Fin 0 → ℝ)‖^m) := h_fg
    _ ≤ ouDerivBoundConstant (n := 0) t C m * (1 + ‖(0 : Fin 0 → ℝ)‖^m) :=
      mul_le_mul_of_nonneg_right hC_le hxm_nn

mutual

/-- Derivative bound for the Ornstein–Uhlenbeck semigroup on `Fin n → ℝ`: if `f` is `C^{k+1}` and
`‖D^k f(y)‖ ≤ C (1 + ‖y‖^m)` for all `y`, with `C > 0` and `m ≥ 0`, then for `t > 0`
`‖D^k(P_t f)(x)‖ ≤ ouDerivBoundConstant t C m · (1 + ‖x‖^m)` for all `x`.

The proof writes `P_t f(x) = ∫ f(ρx + σz) dγ(z)`, differentiates `k` times under the integral
(`iteratedFDeriv_ou_integral_CMM_eq`, with the lower derivatives controlled by
`polynomial_growth_lower_derivatives`), applies the affine chain rule
(`norm_iteratedFDeriv_comp_affine_le`) and integrates the affine growth bound
(`gaussian_expectation_ou_affine_polynomial_bound`). The case `n = 0` is handled separately. -/
lemma iteratedFDeriv_ornsteinUhlenbeck'_norm_bound {n : ℕ} (k : ℕ)
    (f : (Fin n → ℝ) → ℝ)
    (hf_smooth : ContDiff ℝ (k + 1) f)
    (t : ℝ) (ht : 0 < t)
    (C m : ℝ) (hC : 0 < C) (hm : 0 ≤ m)
    (hf_growth : ∀ y, ‖iteratedFDeriv ℝ k f y‖ ≤ C * (1 + ‖y‖^m)) :
    ∀ x : Fin n → ℝ,
      ‖iteratedFDeriv ℝ k (ornsteinUhlenbeck' n t f) x‖ ≤
        ouDerivBoundConstant (n := n) t C m * (1 + ‖x‖^m) := by
  -- In dimension `0` the bound is trivial.
  by_cases hn : n = 0
  case pos =>
    subst hn
    intro x
    exact iteratedFDeriv_ornsteinUhlenbeck'_norm_bound_zero_dim
      (k := k) f t C m hC hm hf_growth x
  case neg =>
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let ρ := Real.exp (-t)
    let σ := Real.sqrt (1 - ρ^2)
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    have hρ_pos : 0 < ρ := Real.exp_pos _
    have hρ_le_one : ρ ≤ 1 := by
      dsimp [ρ]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt ht))
    have hρ_abs_le : |ρ| ≤ 1 := by rwa [abs_of_pos hρ_pos]
    have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
    have hρk_le_one : |ρ|^k ≤ 1 := by
      rw [abs_of_pos hρ_pos]
      exact ou_rho_pow_le_one ht k
    have h_moment_int : Integrable (fun z : Fin n → ℝ => 1 + ‖z‖^m) γn :=
      (integrable_const 1).add (gaussian_moment_norm_rpow_finite' hm)
    let M := ∫ z, (1 + ‖z‖^m) ∂γn
    have hM_pos : 0 < M := by
      have : 1 ≤ M := by
        calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂γn := by
              rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ]; simp only [one_smul]
          _ ≤ ∫ z, (1 + ‖z‖^m) ∂γn := by
              apply MeasureTheory.integral_mono (integrable_const 1) h_moment_int
              intro z
              exact Gaussian.Arithmetic.one_le_one_add (Real.rpow_nonneg (norm_nonneg z) m)
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) this
    let C_affine := 1 + 2^m * (|ρ|^m + |σ|^m)
    have hC_affine_pos : 0 < C_affine := by
      simpa [C_affine] using ou_affine_constant_pos ρ σ m
    intro x
    -- The estimate:
    --   ‖D^k(P_t f)(x)‖ ≤ ∫ ‖D^k_x[f(ρx + σz)]‖ dγ(z)
    --                   ≤ ∫ |ρ|^k * ‖D^k f(ρx + σz)‖ dγ(z)  (chain rule)
    --                   ≤ |ρ|^k * C * ∫ (1 + ‖ρx + σz‖^m) dγ(z)  (growth)
    --                   ≤ C * C_affine * (1 + ‖x‖^m) * M  (affine + Gaussian bounds)
    have hxm_nn : 0 ≤ 1 + ‖x‖^m := one_add_norm_rpow_nonneg_of_nonneg x m
    let affine_z : (Fin n → ℝ) → (Fin n → ℝ) := fun z i => ρ * x i + σ * z i
    let F_z : (Fin n → ℝ) → ℝ := fun z => f (affine_z z)
    have h_ou_eq : ornsteinUhlenbeck' n t f x = ∫ z, F_z z ∂γn := rfl
    -- Differentiate under the integral, then integrate the affine growth bound.
    calc ‖iteratedFDeriv ℝ k (ornsteinUhlenbeck' n t f) x‖
        ≤ C * C_affine * M * (1 + ‖x‖^m) := by
          -- First bound the derivatives of the affine integrand.
          have h_chain_bound : ∀ z : Fin n → ℝ,
              ‖iteratedFDeriv ℝ k (fun y => f (fun i => ρ * y i + σ * z i)) x‖ ≤
              |ρ|^k * C * (1 + ‖affine_z z‖^m) := by
            intro z
            -- chain rule: `‖D^k[y ↦ f(ρy + σz)](x)‖ ≤ |ρ|^k ‖D^k f(ρx + σz)‖`
            have hf_k : ContDiff ℝ k f := hf_smooth.of_le (by simp only [self_le_add_right])
            have h_affine_chain := norm_iteratedFDeriv_comp_affine_le hn_pos f hf_k ρ (fun i => σ * z i) x
            -- growth: `‖D^k f(ρx + σz)‖ ≤ C (1 + ‖ρx + σz‖^m)`
            have h_eval_point : (fun i => ρ * x i + σ * z i) = affine_z z := rfl
            have h_growth_at_affine : ‖iteratedFDeriv ℝ k f (affine_z z)‖ ≤ C * (1 + ‖affine_z z‖^m) :=
              hf_growth (affine_z z)
            have h_fn_eq : (fun y => f (fun i => ρ * y i + σ * z i)) =
                (fun y => f (ρ • y + (fun i => σ * z i))) := by
              funext y; congr 1
            have h_pt_eq : ρ • x + (fun i => σ * z i) = affine_z z := by
              ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, affine_z]
            have hρk_nn : 0 ≤ |ρ|^k := by positivity
            calc ‖iteratedFDeriv ℝ k (fun y => f (fun i => ρ * y i + σ * z i)) x‖
                = ‖iteratedFDeriv ℝ k (fun y => f (ρ • y + (fun i => σ * z i))) x‖ := by rw [h_fn_eq]
              _ ≤ |ρ|^k * ‖iteratedFDeriv ℝ k f (ρ • x + (fun i => σ * z i))‖ := h_affine_chain
              _ = |ρ|^k * ‖iteratedFDeriv ℝ k f (affine_z z)‖ := by rw [h_pt_eq]
              _ ≤ |ρ|^k * (C * (1 + ‖affine_z z‖^m)) :=
                  mul_le_mul_of_nonneg_left h_growth_at_affine hρk_nn
              _ = |ρ|^k * C * (1 + ‖affine_z z‖^m) := by ring
          have h_gaussian_bound := gaussian_expectation_ou_affine_polynomial_bound ρ σ x m hm
          -- `∫ (1 + ‖ρx + σz‖^m) dγ(z) ≤ C_affine (1 + ‖x‖^m) M`

          have h_bound_int : Integrable (fun z => |ρ|^k * C * (1 + ‖affine_z z‖^m)) γn := by
            have h_affine_int : Integrable (fun z => 1 + ‖affine_z z‖^m) γn := by
              have h_cont : Continuous (fun z : Fin n → ℝ => 1 + ‖affine_z z‖^m) := by
                apply Continuous.add continuous_const
                apply Continuous.rpow_const
                · apply Continuous.norm
                  exact continuous_pi (fun i => Continuous.add continuous_const
                    (Continuous.mul continuous_const (continuous_apply i)))
                · intro _; right; exact hm
              have h2m_nn : 0 ≤ (2:ℝ)^m := Real.rpow_nonneg (by norm_num) m
              have hρm_nn : 0 ≤ |ρ|^m := Real.rpow_nonneg (abs_nonneg _) m
              have hσm_nn : 0 ≤ |σ|^m := Real.rpow_nonneg (abs_nonneg _) m
              have hC_affine_nn : 0 ≤ C_affine := by
                simpa [C_affine] using ou_affine_constant_nonneg ρ σ m
              refine Integrable.mono' (integrable_const_mul_one_add_norm_rpow
                  (n := n) (C_affine * (1 + ‖x‖^m)) m hm) h_cont.aestronglyMeasurable ?_
              filter_upwards with z
              have h_nonneg : 0 ≤ 1 + ‖affine_z z‖^m := by
                exact one_add_norm_rpow_nonneg_of_nonneg (affine_z z) m
              rw [Real.norm_of_nonneg h_nonneg]
              exact one_add_norm_ou_affine_rpow_le ρ σ x z m hm
            exact h_affine_int.const_mul (|ρ|^k * C)

          have h_int_bound : ∫ z, |ρ|^k * C * (1 + ‖affine_z z‖^m) ∂γn ≤
              |ρ|^k * C * C_affine * (1 + ‖x‖^m) * M := by
            calc ∫ z, |ρ|^k * C * (1 + ‖affine_z z‖^m) ∂γn
                = |ρ|^k * C * ∫ z, (1 + ‖affine_z z‖^m) ∂γn := by
                  simp only [← smul_eq_mul]; rw [← integral_smul]
              _ ≤ |ρ|^k * C * (C_affine * (1 + ‖x‖^m) * M) := by
                  apply mul_le_mul_of_nonneg_left h_gaussian_bound
                  positivity
              _ = |ρ|^k * C * C_affine * (1 + ‖x‖^m) * M := by ring

          have h_final : |ρ|^k * C * C_affine * (1 + ‖x‖^m) * M ≤ C * C_affine * M * (1 + ‖x‖^m) := by
            calc |ρ|^k * C * C_affine * (1 + ‖x‖^m) * M
                = |ρ|^k * (C * C_affine * (1 + ‖x‖^m) * M) := by ring
              _ ≤ 1 * (C * C_affine * (1 + ‖x‖^m) * M) := by
                  have hnn : 0 ≤ C * C_affine * (1 + ‖x‖^m) * M := by positivity
                  exact mul_le_mul_of_nonneg_right hρk_le_one hnn
              _ = C * C_affine * M * (1 + ‖x‖^m) := by ring

          -- Differentiation under the integral: D^k(∫ F(·,z) dγ)(x) = ∫ D^k_x F(x,z) dγ(z).

          have h_integrand_bound : ∀ z,
              ‖iteratedFDeriv ℝ k (fun y => f (fun i => ρ * y i + σ * z i)) x‖ ≤
              |ρ|^k * C * (1 + ‖affine_z z‖^m) := h_chain_bound

          have h_norm_integrand_int : Integrable (fun z =>
              ‖iteratedFDeriv ℝ k (fun y => f (fun i => ρ * y i + σ * z i)) x‖) γn := by
            refine Integrable.mono' h_bound_int ?_ ?_
            · -- measurability of the integrand
              have hf_k : ContDiff ℝ k f := hf_smooth.of_le (by simp only [self_le_add_right])
              exact aestronglyMeasurable_norm_iteratedFDeriv_ou_integrand k f hf_k ρ σ x γn
            · filter_upwards with z
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact h_chain_bound z

          -- ‖D^k ∫‖ ≤ ∫ ‖D^k‖: differentiation under the integral, then
          -- `norm_integral_le_integral_norm`.
          have h_deriv_under_integral :
              ‖iteratedFDeriv ℝ k (fun y => ∫ z, f (fun i => ρ * y i + σ * z i) ∂γn) x‖ ≤
              ∫ z, ‖iteratedFDeriv ℝ k (fun y => f (fun i => ρ * y i + σ * z i)) x‖ ∂γn := by
            have hf_growth_all :
                ∀ j ≤ k, ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧
                  ∀ y, ‖iteratedFDeriv ℝ j f y‖ ≤ C' * (1 + ‖y‖^m') :=
              polynomial_growth_lower_derivatives f hf_smooth C m hC hm hf_growth
            have h_bound_all :
                ∀ j ≤ k, ∃ C' m' : ℝ, 0 ≤ m' ∧
                  Integrable (fun z : Fin n → ℝ => C' * (1 + ‖z‖^m')) γn ∧
                  ∀ z : Fin n → ℝ, ∀ y ∈ Metric.ball x 1,
                    ‖iteratedFDeriv ℝ j (fun u => f (fun i => ρ * u i + σ * z i)) y‖ ≤
                      C' * (1 + ‖z‖^m') := by
              intro j hj
              obtain ⟨Cj, mj, hCj_pos, hmj_nn, hfj_bound⟩ := hf_growth_all j hj
              let K : ℝ := |ρ| * (‖x‖ + 1) + |σ| + 1
              have hK_ge_one : 1 ≤ K := by
                simpa [K] using ou_aux_K_ge_one (n := n) ρ σ x
              let C' : ℝ := |ρ| ^ j * Cj * (2 * (2 * K) ^ mj)
              have h_dom_int :
                  Integrable (fun z : Fin n → ℝ => C' * (1 + ‖z‖^mj)) γn :=
                integrable_const_mul_one_add_norm_rpow (n := n) C' mj hmj_nn
              refine ⟨C', mj, hmj_nn, h_dom_int, ?_⟩
              intro z y hy
              have hf_j : ContDiff ℝ j f :=
                hf_smooth.of_le (by
                  refine WithTop.coe_le_coe.2 ?_
                  have hNat : j ≤ k + 1 := Nat.le_trans hj (Nat.le_succ k)
                  have hENat : (j : ℕ∞) ≤ (k + 1 : ℕ∞) := (ENat.natCast_le_natCast).2 hNat
                  simpa using hENat)
              have h_ball_bound := ou_affine_iteratedFDeriv_bound_on_ball
                (n := n) (j := j) hn_pos f hf_j ρ σ x y z Cj mj hCj_pos hmj_nn hfj_bound hy
              simpa [K, C'] using h_ball_bound
            have h_comm :
                iteratedFDeriv ℝ k (fun y => ∫ z, f (fun i => ρ * y i + σ * z i) ∂γn) x =
                  ∫ z, iteratedFDeriv ℝ k (fun y => f (fun i => ρ * y i + σ * z i)) x ∂γn :=
              iteratedFDeriv_ou_integral_CMM_eq k f hf_smooth ρ σ x γn h_bound_all
            calc
              ‖iteratedFDeriv ℝ k (fun y => ∫ z, f (fun i => ρ * y i + σ * z i) ∂γn) x‖
                  = ‖∫ z, iteratedFDeriv ℝ k (fun y => f (fun i => ρ * y i + σ * z i)) x ∂γn‖ := by
                        simp only [h_comm]
              _ ≤ ∫ z, ‖iteratedFDeriv ℝ k (fun y => f (fun i => ρ * y i + σ * z i)) x‖ ∂γn :=
                        MeasureTheory.norm_integral_le_integral_norm _

          calc ‖iteratedFDeriv ℝ k (ornsteinUhlenbeck' n t f) x‖
              = ‖iteratedFDeriv ℝ k (fun y => ∫ z, f (fun i => ρ * y i + σ * z i) ∂γn) x‖ := rfl
            _ ≤ ∫ z, ‖iteratedFDeriv ℝ k (fun y => f (fun i => ρ * y i + σ * z i)) x‖ ∂γn :=
                h_deriv_under_integral
            _ ≤ ∫ z, |ρ|^k * C * (1 + ‖affine_z z‖^m) ∂γn := by
                apply MeasureTheory.integral_mono h_norm_integrand_int h_bound_int
                intro z; exact h_chain_bound z
            _ ≤ |ρ|^k * C * C_affine * (1 + ‖x‖^m) * M := h_int_bound
            _ ≤ C * C_affine * M * (1 + ‖x‖^m) := h_final
      _ ≤ (C * C_affine * M + 1) * (1 + ‖x‖^m) := by
          have h_bound : C * C_affine * M ≤ C * C_affine * M + 1 := self_le_self_add_one _
          exact mul_le_mul_of_nonneg_right h_bound hxm_nn
      _ = ouDerivBoundConstant (n := n) t C m * (1 + ‖x‖^m) := by
          simp only [abs_exp, mul_assoc, mul_comm, ouDerivBoundConstant, C_affine, ρ, σ, M, γn]

/-- **Polynomial growth of lower derivatives from top derivative**.

If a smooth function has polynomial growth for its k-th derivative, then all lower derivatives
also have polynomial growth (with possibly higher degree).

The proof proceeds by downward induction on the derivative order:
- Base case: j = k uses the given bound directly.
- Inductive step: Given a bound for D^{j+1} f, derive a bound for D^j f using the triangle
  inequality and the mean value inequality. -/
lemma polynomial_growth_lower_derivatives {n : ℕ} {k : ℕ}
    (f : (Fin n → ℝ) → ℝ)
    (hf_smooth : ContDiff ℝ (k + 1) f)
    (C m : ℝ) (hC : 0 < C) (hm : 0 ≤ m)
    (hf_growth : ∀ y, ‖iteratedFDeriv ℝ k f y‖ ≤ C * (1 + ‖y‖^m)) :
    ∀ j ≤ k, ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧
      ∀ y, ‖iteratedFDeriv ℝ j f y‖ ≤ C' * (1 + ‖y‖^m') := by
  -- Downward induction on `d = k - j`.
  suffices aux : ∀ d ≤ k, ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧
      ∀ y, ‖iteratedFDeriv ℝ (k - d) f y‖ ≤ C' * (1 + ‖y‖^m') by
    intro j hj
    obtain ⟨C', m', hC', hm', h_bound⟩ := aux (k - j) (Nat.sub_le k j)
    refine ⟨C', m', hC', hm', fun y => ?_⟩
    have h_eq : k - (k - j) = j := Nat.sub_sub_self hj
    rw [← h_eq]
    exact h_bound y
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    exact ⟨C, m, hC, hm, hf_growth⟩
  | succ d ih =>
    intro hd_succ
    have hd : d ≤ k := Nat.le_of_succ_le hd_succ
    obtain ⟨C_next, m_next, hC_next_pos, hm_next_nn, h_next_growth⟩ := ih hd
    have hkd_pos : 0 < k - d := Nat.sub_pos_of_lt (Nat.lt_of_succ_le hd_succ)
    have hj_eq : k - (d + 1) = k - d - 1 := Nat.sub_succ k d
    have h_smooth_kd : ContDiff ℝ ((k - d : ℕ) + 1) f :=
      hf_smooth.of_le (by
        refine WithTop.coe_le_coe.2 ?_
        have hNat : k - d + 1 ≤ k + 1 := Nat.succ_le_succ (Nat.sub_le k d)
        have hENat : ((k - d + 1 : ℕ) : ℕ∞) ≤ (k + 1 : ℕ∞) := (ENat.natCast_le_natCast).2 hNat
        simp only [ENat.natCast_sub, ne_eq, ENat.one_ne_top, not_false_eq_true,
          add_le_add_iff_left_of_ne_top, tsub_le_iff_right, self_le_add_right])
    have h_kd_1_eq : k - d - 1 + 1 = k - d :=
      Nat.sub_add_cancel (Nat.succ_le_of_lt hkd_pos)
    have h_diff : Differentiable ℝ (iteratedFDeriv ℝ (k - d - 1) f) := by
      have h_lt : ((k - d - 1 : ℕ) : WithTop ℕ∞) < ((k : ℕ) : WithTop ℕ∞) + 1 := by
        have hle : k - d - 1 ≤ k := by
          exact le_trans (Nat.sub_le (k - d) 1) (Nat.sub_le k d)
        refine WithTop.coe_lt_coe.2 ?_
        have hNat : k - d - 1 < k + 1 := Nat.lt_succ_of_le hle
        have hENat : (k - d - 1 : ℕ∞) < (k + 1 : ℕ∞) := (ENat.natCast_lt_natCast).2 hNat
        simpa using hENat
      exact hf_smooth.differentiable_iteratedFDeriv h_lt
    let m' := m_next + 1
    let C' := ‖iteratedFDeriv ℝ (k - d - 1) f 0‖ + 3 * C_next + 1
    have hm'_nn : 0 ≤ m' := Gaussian.Arithmetic.add_one_nonneg hm_next_nn
    have hC'_pos : 0 < C' := by simp only [C']; positivity
    refine ⟨C', m', hC'_pos, hm'_nn, fun y => ?_⟩
    rw [hj_eq]
    by_cases hy0 : y = 0
    case pos =>
      subst hy0
      have h0m : (0 : ℝ)^m' = 0 := Real.zero_rpow (Gaussian.Arithmetic.add_one_ne_zero hm_next_nn)
      have hle : ‖iteratedFDeriv ℝ (k - d - 1) f 0‖ ≤ C' := by
        calc ‖iteratedFDeriv ℝ (k - d - 1) f 0‖
            ≤ ‖iteratedFDeriv ℝ (k - d - 1) f 0‖ + 3 * C_next + 1 :=
              Gaussian.Arithmetic.self_le_add_add_one (mul_nonneg (by norm_num) (le_of_lt hC_next_pos))
          _ = C' := rfl
      have hR : C' * (1 + ‖(0 : Fin n → ℝ)‖ ^ m') = C' := by
        have hnorm0 : (‖(0 : Fin n → ℝ)‖ : ℝ) = 0 := by simp
        rw [hnorm0]
        simp [h0m]
      rw [hR]
      exact hle
    case neg =>
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hy_nn : 0 ≤ ‖y‖ := le_of_lt hy_pos
      have h_triangle : ‖iteratedFDeriv ℝ (k - d - 1) f y‖ ≤
          ‖iteratedFDeriv ℝ (k - d - 1) f 0‖ +
          ‖iteratedFDeriv ℝ (k - d - 1) f y - iteratedFDeriv ℝ (k - d - 1) f 0‖ := by
        have := norm_add_le (iteratedFDeriv ℝ (k - d - 1) f 0)
            (iteratedFDeriv ℝ (k - d - 1) f y - iteratedFDeriv ℝ (k - d - 1) f 0)
        simp only [add_sub_cancel] at this
        exact this
      -- Mean value inequality on the segment `[0, y]`.
      have h_diff_bound : ‖iteratedFDeriv ℝ (k - d - 1) f y - iteratedFDeriv ℝ (k - d - 1) f 0‖ ≤
          ‖y‖ * C_next * (1 + ‖y‖^m_next) := by
        -- The fderiv of iteratedFDeriv (k-d-1) f equals iteratedFDeriv (k-d) f (up to isometry)
        have h_fderiv_bound : ∀ x, ‖fderiv ℝ (iteratedFDeriv ℝ (k - d - 1) f) x‖ ≤
            ‖iteratedFDeriv ℝ (k - d) f x‖ := by
          intro x
          rw [norm_fderiv_iteratedFDeriv, h_kd_1_eq]
        have h_segment_bound : ∀ x ∈ segment ℝ (0 : Fin n → ℝ) y,
            ‖fderiv ℝ (iteratedFDeriv ℝ (k - d - 1) f) x‖ ≤ C_next * (1 + ‖y‖^m_next) := by
          intro x hx
          obtain ⟨a, b, ha, hb, hab, hx_eq⟩ := hx
          have hx_norm : ‖x‖ ≤ ‖y‖ := by
            simp only [smul_zero, zero_add] at hx_eq
            rw [← hx_eq]
            calc ‖b • y‖ = b * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hb]
              _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right
                  (Gaussian.Arithmetic.le_one_of_add_eq_one hab ha) hy_nn
              _ = ‖y‖ := one_mul _
          calc ‖fderiv ℝ (iteratedFDeriv ℝ (k - d - 1) f) x‖
              ≤ ‖iteratedFDeriv ℝ (k - d) f x‖ := h_fderiv_bound x
            _ ≤ C_next * (1 + ‖x‖^m_next) := h_next_growth x
            _ ≤ C_next * (1 + ‖y‖^m_next) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hC_next_pos)
              have h_rpow : ‖x‖^m_next ≤ ‖y‖^m_next :=
                Real.rpow_le_rpow (norm_nonneg _) hx_norm hm_next_nn
              exact Gaussian.Arithmetic.one_add_le_one_add h_rpow
        have h_diff_at : ∀ x ∈ segment ℝ (0 : Fin n → ℝ) y,
            DifferentiableAt ℝ (iteratedFDeriv ℝ (k - d - 1) f) x := fun x _ => h_diff x
        calc ‖iteratedFDeriv ℝ (k - d - 1) f y - iteratedFDeriv ℝ (k - d - 1) f 0‖
            ≤ (C_next * (1 + ‖y‖^m_next)) * ‖y - 0‖ := by
              exact Convex.norm_image_sub_le_of_norm_fderiv_le h_diff_at h_segment_bound
                  (convex_segment 0 y) (left_mem_segment ℝ 0 y) (right_mem_segment ℝ 0 y)
          _ = C_next * (1 + ‖y‖^m_next) * ‖y‖ := by simp only [sub_zero]
          _ = ‖y‖ * C_next * (1 + ‖y‖^m_next) := by ring
      have hym_nn : 0 ≤ ‖y‖ ^ m_next := Real.rpow_nonneg hy_nn m_next
      have h_poly_bound : ‖y‖ * (1 + ‖y‖^m_next) ≤ 1 + ‖y‖ + ‖y‖^(m_next + 1) := by
        have h2 : ‖y‖ * ‖y‖^m_next = ‖y‖^(m_next + 1) := by
          rw [mul_comm, ← Real.rpow_add_one (ne_of_gt hy_pos)]
        calc ‖y‖ * (1 + ‖y‖^m_next) = ‖y‖ + ‖y‖ * ‖y‖^m_next := by ring
          _ = ‖y‖ + ‖y‖^(m_next + 1) := by rw [h2]
          _ ≤ 1 + ‖y‖ + ‖y‖^(m_next + 1) := Gaussian.Arithmetic.add_le_one_add_add _ _
      have h_final : 1 + ‖y‖ + ‖y‖^(m_next + 1) ≤ 3 * (1 + ‖y‖^m') := by
        simp only [m']
        by_cases hy1 : ‖y‖ ≤ 1
        · have h1 : ‖y‖ ^ (m_next + 1) ≤ 1 :=
            Real.rpow_le_one hy_nn hy1 (Gaussian.Arithmetic.add_one_nonneg hm_next_nn)
          have h2 : 1 + ‖y‖ + ‖y‖ ^ (m_next + 1) ≤ 3 :=
            Gaussian.Arithmetic.one_add_add_le_three hy1 h1
          have h3 : (1 : ℝ) ≤ 1 + ‖y‖ ^ (m_next + 1) :=
            Gaussian.Arithmetic.one_le_one_add (Real.rpow_nonneg hy_nn (m_next + 1))
          exact Gaussian.Arithmetic.le_three_mul_of_le_three h2 h3
        · push Not at hy1
          have h1 : ‖y‖ ≤ ‖y‖ ^ (m_next + 1) := by
            conv_lhs => rw [← Real.rpow_one ‖y‖]
            exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hy1)
              (Gaussian.Arithmetic.one_le_add_one hm_next_nn)
          calc 1 + ‖y‖ + ‖y‖ ^ (m_next + 1)
              ≤ 1 + ‖y‖ ^ (m_next + 1) + ‖y‖ ^ (m_next + 1) :=
                Gaussian.Arithmetic.one_add_add_le_one_add_add h1
            _ = 1 + 2 * ‖y‖ ^ (m_next + 1) := by ring
            _ ≤ 3 * (1 + ‖y‖ ^ (m_next + 1)) :=
              Gaussian.Arithmetic.one_add_two_mul_le_three_mul_one_add
                (Real.rpow_nonneg hy_nn (m_next + 1))
      calc ‖iteratedFDeriv ℝ (k - d - 1) f y‖
          ≤ ‖iteratedFDeriv ℝ (k - d - 1) f 0‖ +
            ‖iteratedFDeriv ℝ (k - d - 1) f y - iteratedFDeriv ℝ (k - d - 1) f 0‖ := h_triangle
        _ ≤ ‖iteratedFDeriv ℝ (k - d - 1) f 0‖ + ‖y‖ * C_next * (1 + ‖y‖^m_next) :=
          Gaussian.Arithmetic.add_le_add_of_le_right h_diff_bound
        _ = ‖iteratedFDeriv ℝ (k - d - 1) f 0‖ + C_next * (‖y‖ * (1 + ‖y‖^m_next)) := by ring
        _ ≤ ‖iteratedFDeriv ℝ (k - d - 1) f 0‖ + C_next * (1 + ‖y‖ + ‖y‖^(m_next + 1)) :=
          Gaussian.Arithmetic.add_mul_le_add_mul h_poly_bound (le_of_lt hC_next_pos)
        _ ≤ ‖iteratedFDeriv ℝ (k - d - 1) f 0‖ + C_next * (3 * (1 + ‖y‖^m')) :=
          Gaussian.Arithmetic.add_mul_le_add_mul h_final (le_of_lt hC_next_pos)
        _ = ‖iteratedFDeriv ℝ (k - d - 1) f 0‖ + 3 * C_next * (1 + ‖y‖^m') := by ring
        _ ≤ (‖iteratedFDeriv ℝ (k - d - 1) f 0‖ + 3 * C_next + 1) * (1 + ‖y‖^m') := by
          have h1ym'_ge1 : 1 ≤ 1 + ‖y‖^m' :=
            Gaussian.Arithmetic.one_le_one_add (Real.rpow_nonneg hy_nn m')
          exact Gaussian.Arithmetic.poly_growth_factor_bound (norm_nonneg _) h1ym'_ge1
        _ = C' * (1 + ‖y‖^m') := rfl

end

/-- Derivative bound for the Ornstein–Uhlenbeck semigroup on `GaussianSpaceEuc n` (Euclidean
norm): for `k ≥ 1`, `t > 0`, `C > 0`, `m ≥ 0`, if `f` is `C^{k+1}` and
`‖D^k f(y)‖ ≤ C (1 + ‖y‖^m)` for all `y`, then
`‖D^k(P_t f)(x)‖ ≤ ouDerivBoundConstant t (√n^k · √n^m · C) m · (1 + ‖x‖^m)` for all `x`.

The proof transfers `f` to the coordinate model `Fin n → ℝ` (sup norm), where comparing the norms
costs the factors `√n^k` and `√n^m`, and applies
`iteratedFDeriv_ornsteinUhlenbeck'_norm_bound`. For `n = 0` the `k`-th derivative vanishes. -/
lemma ornsteinUhlenbeckEuc_preserves_polynomial_growth_deriv {n : ℕ} (k : ℕ) (hk : 0 < k)
    (f : GaussianSpaceEuc n → ℝ)
    (hf_smooth : ContDiff ℝ (k + 1) f)
    (t : ℝ) (ht : 0 < t)
    (C m : ℝ) (hC : 0 < C) (hm : 0 ≤ m)
    (hf_growth : ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C * (1 + ‖x‖^m)) :
    ∀ x,
      ‖iteratedFDeriv ℝ k (ornsteinUhlenbeckEuc n t f) x‖ ≤
        ouDerivBoundConstant (n := n) t (Real.sqrt n ^ k * Real.sqrt n ^ m * C) m *
          (1 + ‖x‖^m) := by
  classical
  intro x
  by_cases hn : n = 0
  · subst hn
    have hk0 : k ≠ 0 := Nat.ne_of_gt hk
    have h_dim_zero : iteratedFDeriv ℝ k (ornsteinUhlenbeckEuc 0 t f) x = 0 := by
      ext v
      have hv : ∀ i, v i = 0 := fun i => Subsingleton.elim _ _
      have h0 : v ⟨0, hk⟩ = 0 := hv _
      rw [ContinuousMultilinearMap.map_coord_zero
        (iteratedFDeriv ℝ k (ornsteinUhlenbeckEuc 0 t f) x) ⟨0, hk⟩]
      · rfl
      · exact h0
    have hxm_nonneg : 0 ≤ 1 + ‖x‖^m := by
      exact add_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (Real.rpow_nonneg (norm_nonneg x) m)
    have h_rhs_nonneg :
        (0 : ℝ) ≤
          ouDerivBoundConstant (n := 0) t (Real.sqrt 0 ^ k * Real.sqrt 0 ^ m * C) m *
            (1 + ‖x‖ ^ m) := by
      -- In dimension 0 with `k ≠ 0`, `ouDerivBoundConstant` simplifies to `1`.
      simpa [ouDerivBoundConstant, hk0] using hxm_nonneg
    -- LHS is 0 in dimension 0, so the bound is trivial.
    have hnorm0 :
        ‖iteratedFDeriv ℝ k (ornsteinUhlenbeckEuc 0 t f) x‖ = 0 := by
      simp only [h_dim_zero, norm_eq_zero]
    rw [hnorm0]
    simpa using h_rhs_nonneg
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
    have hg_smooth : ContDiff ℝ (k + 1) g := by
      simp only [g]
      have h_eq : (fun y => f (WithLp.toLp 2 y)) = f ∘ WithLp.toLp 2 := rfl
      rw [h_eq]
      exact hf_smooth.comp PiLp.contDiff_toLp

    -- Convert the L² growth bound to a sup-norm bound on the coordinate model.
    have hf_k : ContDiff ℝ k f := hf_smooth.of_le (by simp only [self_le_add_right])
    have hg_growth_sup : ∀ y : Fin n → ℝ, ‖iteratedFDeriv ℝ k g y‖ ≤
        Real.sqrt n ^ k * Real.sqrt n ^ m * C * (1 + ‖y‖^m) :=
      growth_L2_to_sup_norm hk hC hm f hf_k hf_growth

    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
    have hC_new_pos : 0 < Real.sqrt n ^ k * Real.sqrt n ^ m * C := by
      have hk_pos : 0 < Real.sqrt n ^ k := pow_pos hsqrt_pos k
      have hm_pos : 0 < Real.sqrt n ^ m := Real.rpow_pos_of_pos hsqrt_pos m
      exact mul_pos (mul_pos hk_pos hm_pos) hC

    have h_coord_bound :=
      iteratedFDeriv_ornsteinUhlenbeck'_norm_bound k g hg_smooth t ht
        (Real.sqrt n ^ k * Real.sqrt n ^ m * C) m hC_new_pos hm hg_growth_sup
    let C_coord : ℝ :=
      ouDerivBoundConstant (n := n) t (Real.sqrt n ^ k * Real.sqrt n ^ m * C) m

    -- Transfer from coordinate model to `GaussianSpaceEuc n`.
    have h_norm_le : ‖x.ofLp‖ ≤ ‖x‖ := by
      have h_each : ∀ i : Fin n, ‖x.ofLp i‖ ≤ ‖x‖ := fun i => PiLp.norm_apply_le x i
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 h_each
    have h_growth_transfer : 1 + ‖x.ofLp‖^m ≤ 1 + ‖x‖^m := by
      have h := Real.rpow_le_rpow (norm_nonneg _) h_norm_le hm
      exact Gaussian.Arithmetic.one_add_le_one_add h

    let h_fn : (Fin n → ℝ) → ℝ := ornsteinUhlenbeck' n t g
    have h_smooth : ContDiff ℝ k h_fn := by
      simp only [h_fn]
      apply ornsteinUhlenbeck'_contDiff_of_contDiff_succ g t ht hg_smooth
      intro j hj
      obtain ⟨Cj, mj, hCj_pos, hmj_nn, hj_bound⟩ := polynomial_growth_lower_derivatives g hg_smooth
          (Real.sqrt n ^ k * Real.sqrt n ^ m * C) m hC_new_pos hm hg_growth_sup j hj
      exact ⟨Cj, mj, hCj_pos, hmj_nn, hj_bound⟩

    have h_eq_comp : (fun z : GaussianSpaceEuc n => h_fn z.ofLp) = ornsteinUhlenbeckEuc n t f := by
      ext z; rfl

    have h_transfer := norm_iteratedFDeriv_comp_ofLp_le h_fn h_smooth x
    have h_at_ofLp := h_coord_bound x.ofLp

    calc ‖iteratedFDeriv ℝ k (ornsteinUhlenbeckEuc n t f) x‖
        = ‖iteratedFDeriv ℝ k (fun z => h_fn z.ofLp) x‖ := by rw [h_eq_comp]
      _ ≤ ‖iteratedFDeriv ℝ k h_fn x.ofLp‖ := h_transfer
      _ ≤ C_coord * (1 + ‖x.ofLp‖^m) := by
        simpa [C_coord, h_fn] using h_at_ofLp
      _ ≤ C_coord * (1 + ‖x‖^m) := by
        have hC_coord_pos : 0 < C_coord := ouDerivBoundConstant_pos (n := n) (t := t) hC_new_pos
        exact mul_le_mul_of_nonneg_left h_growth_transfer (le_of_lt hC_coord_pos)

end Gaussian
