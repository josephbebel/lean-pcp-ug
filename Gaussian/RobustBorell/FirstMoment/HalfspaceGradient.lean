import Gaussian.RobustBorell.FirstMoment.HalfspaceLayerCake
import Gaussian.RobustBorell.FirstMoment.HalfspaceConditioning

/-!
# Gradient bound for the Ornstein–Uhlenbeck semigroup via first moments

For a `[0,1]`-valued `C²` function `g` with polynomially growing gradient and `t > 0`, this file
proves `|∂ᵢ P_t g(x)| ≤ k_t(t) · I(P_t g(x))`, where `k_t(t) = 1/√(e^{2t}-1)` and `I` is the
Gaussian isoperimetric profile (`gradient_ornsteinUhlenbeck_le_k_t_mul_gaussianIsoProfile_smooth`).
By Gaussian integration by parts the derivative is `(ρ/σ)` times the first moment `E[g(Y)·Zᵢ]`
(`gradient_ou_eq_scaled_firstMoment_smooth`), which `abs_nDimFirstMoment_le` bounds by
`I(P_t g(x))`. With the chain rule this gives the coordinate bound `|∂ᵢ v_t| ≤ k_t` for
`v_t = Φ⁻¹ ∘ P_t f`, and a Lipschitz bound with constant `n · k_t` for the sup norm on `ℝⁿ`
(`lipschitzWith_v_t_of_halfspace_extremality_smooth`).
-/

open Finset

namespace Gaussian.RobustBorell

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open Classical BobkovHelpers

noncomputable section

namespace HalfspaceFirstMoment

/-! ### Operator norm of `fderiv` from coordinate bounds -/

/-- If `g` is `C¹` and every gradient component at `y` satisfies `‖gradient' g y j‖ ≤ B`,
then `‖fderiv ℝ g y‖ ≤ n · B` for the sup norm on `Fin n → ℝ`. -/
lemma norm_fderiv_le_of_gradient_bound {g : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ} {B : ℝ}
    (hg_smooth : ContDiff ℝ 1 g)
    (hB_nn : 0 ≤ B)
    (hgrad : ∀ j, ‖gradient' g y j‖ ≤ B) :
    ‖fderiv ℝ g y‖ ≤ n * B := by
  have hM_nn : 0 ≤ (n : ℝ) * B := mul_nonneg (Nat.cast_nonneg n) hB_nn
  refine ContinuousLinearMap.opNorm_le_bound _ hM_nn ?_
  intro v
  -- `fderiv g y v = ∑_j (gradient' g y j) * (v j)`
  have h_inner := inner_gradient'_eq_fderiv g hg_smooth y v
  have h_bound : ‖fderiv ℝ g y v‖ ≤ ∑ j : Fin n, ‖gradient' g y j‖ * ‖v‖ := by
    rw [← h_inner]
    -- triangle inequality and the component bounds
    calc ‖∑ j : Fin n, gradient' g y j * v j‖
        ≤ ∑ j : Fin n, ‖gradient' g y j * v j‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, ‖gradient' g y j‖ * ‖v j‖ := by
          congr 1; ext j; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin n, ‖gradient' g y j‖ * ‖v‖ := by
          apply Finset.sum_le_sum; intro j _
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact norm_le_pi_norm v j
  calc ‖fderiv ℝ g y v‖
      ≤ ∑ j : Fin n, ‖gradient' g y j‖ * ‖v‖ := h_bound
    _ ≤ ∑ j : Fin n, B * ‖v‖ := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_right (hgrad j) (norm_nonneg v)
    _ = n * B * ‖v‖ := by simp [Finset.sum_const, mul_assoc]

/-! ### Arithmetic lemmas for the polynomial growth bound -/

set_option maxHeartbeats 400000 in
/-- `2nσ ≤ (n+1)(1+σ)` for `0 ≤ σ ≤ 1`. -/
private lemma coeff_bound_aux (n : ℕ) (σ : ℝ) (hσ_nn : 0 ≤ σ) (hσ_le1 : σ ≤ 1) :
    2 * (n : ℝ) * σ ≤ (n + 1) * (1 + σ) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

set_option maxHeartbeats 400000 in
/-- `σ * z ≤ σ` for `σ ≥ 0` and `z ≤ 1`. -/
private lemma mul_le_of_le_one_right_aux (σ z : ℝ) (hσ_nn : 0 ≤ σ) (hz_le1 : z ≤ 1) :
    σ * z ≤ σ := mul_le_of_le_one_right hσ_nn hz_le1

set_option maxHeartbeats 400000 in
/-- `ρx ≤ ρx * z` for `ρx ≥ 0` and `z ≥ 1`. -/
private lemma base_z_bound_aux (ρx z : ℝ) (hρx_nn : 0 ≤ ρx) (hz_ge1 : 1 ≤ z) :
    ρx ≤ ρx * z := by
  nlinarith

set_option maxHeartbeats 400000 in
/-- If `Y ≤ ρx + σz`, `ρx ≥ 0` and `z ≥ 1`, then `Y ≤ (1 + ρx + σ) * z`. -/
private lemma Y_bound_large_z_aux (ρx σ z Y : ℝ) (hρx_nn : 0 ≤ ρx) (hz_ge1 : 1 ≤ z) (hY_bound : Y ≤ ρx + σ * z) :
    Y ≤ (1 + ρx + σ) * z := by
  have hρxz : ρx ≤ ρx * z := base_z_bound_aux ρx z hρx_nn hz_ge1
  nlinarith

set_option maxHeartbeats 400000 in
/-- `a*b ≤ c*d` when `a ≤ c`, `b ≤ d`, `0 ≤ b` and `0 ≤ c`. -/
private lemma prod_le_prod_aux (a b c d : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hac : a ≤ c) (hbd : b ≤ d) : a * b ≤ c * d := by
  nlinarith

set_option maxHeartbeats 400000 in
/-- Bound on the left-hand factor in the case `‖z‖ ≤ 1`. -/
private lemma LHS_bound_small_aux (n : ℕ) (C σ Ym basem : ℝ)
    (hC_nn : 0 ≤ C) (hσ_nn : 0 ≤ σ)
    (h1Ym_le : 1 + Ym ≤ 2 * basem) :
    (n : ℝ) * (C * (1 + Ym)) * σ ≤ 2 * n * σ * C * basem := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : C * (1 + Ym) ≤ C * (2 * basem) := by gcongr
  calc (n : ℝ) * (C * (1 + Ym)) * σ
      ≤ (n : ℝ) * (C * (2 * basem)) * σ := by gcongr
    _ = 2 * n * σ * C * basem := by ring

set_option maxHeartbeats 400000 in
/-- Middle step of the bound in the case `‖z‖ ≤ 1`. -/
private lemma MID_bound_small_aux (n : ℕ) (C σ basem basem1 : ℝ)
    (hC_nn : 0 ≤ C) (hσ_nn : 0 ≤ σ) (hbasem_nn : 0 ≤ basem) (hbasem1_nn : 0 ≤ basem1)
    (hbasem_le : basem ≤ basem1) (hcoeff : 2 * (n : ℝ) * σ ≤ (n + 1) * (1 + σ)) :
    2 * n * σ * C * basem ≤ (n + 1) * (1 + σ) * C * basem1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hCbasem : 0 ≤ C * basem := mul_nonneg hC_nn hbasem_nn
  have hCbasem1 : 0 ≤ C * basem1 := mul_nonneg hC_nn hbasem1_nn
  have hCbase_le : C * basem ≤ C * basem1 := by gcongr
  calc 2 * n * σ * C * basem
      = (2 * n * σ) * (C * basem) := by ring
    _ ≤ ((n + 1) * (1 + σ)) * (C * basem) := by gcongr
    _ ≤ ((n + 1) * (1 + σ)) * (C * basem1) := by gcongr
    _ = (n + 1) * (1 + σ) * C * basem1 := by ring

set_option maxHeartbeats 400000 in
/-- Bound on the right-hand factor in the case `‖z‖ ≤ 1`. -/
private lemma RHS_bound_small_aux (n : ℕ) (C σ basem1 K zm1 : ℝ)
    (hC_nn : 0 ≤ C) (hσ_nn : 0 ≤ σ) (hbasem1_nn : 0 ≤ basem1)
    (hK_lower : C * (n + 1) * (1 + σ) * basem1 ≤ K) (h1z_ge1 : 1 ≤ 1 + zm1) :
    (n + 1) * (1 + σ) * C * basem1 ≤ K * (1 + zm1) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1σ_nn : 0 ≤ 1 + σ := by linarith
  have hn1_nn : 0 ≤ (n : ℝ) + 1 := by linarith
  have hK_nn : 0 ≤ K := le_trans (mul_nonneg (mul_nonneg (mul_nonneg hC_nn hn1_nn) h1σ_nn) hbasem1_nn) hK_lower
  calc (n + 1) * (1 + σ) * C * basem1
      = C * (n + 1) * (1 + σ) * basem1 := by ring
    _ ≤ K := hK_lower
    _ = K * 1 := by ring
    _ ≤ K * (1 + zm1) := by gcongr

set_option maxHeartbeats 400000 in
/-- Bound on the left-hand factor in the case `‖z‖ > 1`. -/
private lemma LHS_bound_large_aux (n : ℕ) (C σ Ym basem1 zm1 : ℝ)
    (hC_nn : 0 ≤ C) (hσ_nn : 0 ≤ σ)
    (h1Ym_le : 1 + Ym ≤ 2 * basem1 * zm1) :
    (n : ℝ) * (C * (1 + Ym)) * σ ≤ 2 * n * σ * C * basem1 * zm1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : C * (1 + Ym) ≤ C * (2 * basem1 * zm1) := by gcongr
  calc (n : ℝ) * (C * (1 + Ym)) * σ
      ≤ (n : ℝ) * (C * (2 * basem1 * zm1)) * σ := by gcongr
    _ = 2 * n * σ * C * basem1 * zm1 := by ring

set_option maxHeartbeats 400000 in
/-- Middle step of the bound in the case `‖z‖ > 1`. -/
private lemma MID_bound_large_aux (n : ℕ) (C σ basem1 zm1 : ℝ)
    (hC_nn : 0 ≤ C) (hbasem1_nn : 0 ≤ basem1) (hzm1_nn : 0 ≤ zm1)
    (hcoeff : 2 * (n : ℝ) * σ ≤ (n + 1) * (1 + σ)) :
    2 * n * σ * C * basem1 * zm1 ≤ (n + 1) * (1 + σ) * C * basem1 * zm1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hCbasem1zm1 : 0 ≤ C * basem1 * zm1 := mul_nonneg (mul_nonneg hC_nn hbasem1_nn) hzm1_nn
  calc 2 * n * σ * C * basem1 * zm1
      = (2 * n * σ) * (C * basem1 * zm1) := by ring
    _ ≤ ((n + 1) * (1 + σ)) * (C * basem1 * zm1) := by gcongr
    _ = (n + 1) * (1 + σ) * C * basem1 * zm1 := by ring

set_option maxHeartbeats 400000 in
/-- Bound on the right-hand factor in the case `‖z‖ > 1`. -/
private lemma RHS_bound_large_aux (n : ℕ) (C σ basem1 K zm1 : ℝ)
    (hC_nn : 0 ≤ C) (hσ_nn : 0 ≤ σ) (hbasem1_nn : 0 ≤ basem1)
    (hK_lower : C * (n + 1) * (1 + σ) * basem1 ≤ K) (hzm1_ge1 : 1 ≤ zm1) :
    (n + 1) * (1 + σ) * C * basem1 * zm1 ≤ K * (1 + zm1) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1σ_nn : 0 ≤ 1 + σ := by linarith
  have hn1_nn : 0 ≤ (n : ℝ) + 1 := by linarith
  have hK_nn : 0 ≤ K := le_trans (mul_nonneg (mul_nonneg (mul_nonneg hC_nn hn1_nn) h1σ_nn) hbasem1_nn) hK_lower
  have hKzm1 : C * (n + 1) * (1 + σ) * basem1 * zm1 ≤ K * zm1 := by gcongr
  have hKzm1_le : K * zm1 ≤ K * (1 + zm1) := by gcongr; linarith
  calc (n + 1) * (1 + σ) * C * basem1 * zm1
      = C * (n + 1) * (1 + σ) * basem1 * zm1 := by ring
    _ ≤ K * zm1 := hKzm1
    _ ≤ K * (1 + zm1) := hKzm1_le

set_option maxHeartbeats 400000 in
/-- `basem * zm ≤ basem1 * zm1` when `basem ≤ basem1`, `zm ≤ zm1`, and `zm`, `basem1` are
nonnegative. -/
private lemma prod_ge1_bound_aux (basem zm basem1 zm1 : ℝ)
    (hzm_nn : 0 ≤ zm) (hbasem1_nn : 0 ≤ basem1)
    (hbasem_le : basem ≤ basem1) (hzm_le : zm ≤ zm1) :
    basem * zm ≤ basem1 * zm1 := by
  nlinarith

/-- Polynomial growth of `fderiv` for `h = g ∘ ou_coupling t x`: if `g` is `C²` with
`‖gradient' g y j‖ ≤ C(1 + ‖y‖^m)`, then `‖fderiv h z‖ ≤ K(1 + ‖z‖^(m+1))` for some `K > 0`.
Since `ou_coupling t x` is affine in `z`, the chain rule gives
`fderiv h z = (fderiv g Y).comp (σ • id)` with `Y = ou_coupling t x z`.
-/
lemma fderiv_composition_ou_coupling_growth {n : ℕ} (g : (Fin n → ℝ) → ℝ)
    (hg_smooth : ContDiff ℝ 2 g)
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' g y j‖ ≤ C * (1 + ‖y‖^m))
    (t : ℝ) (ht : 0 < t) (x : Fin n → ℝ) :
    let h : (Fin n → ℝ) → ℝ := fun z => g (ou_coupling t x z)
    ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧ ∀ z, ‖fderiv ℝ h z‖ ≤ C' * (1 + ‖z‖^m') := by
  intro h
  let ρ := ou_rho t
  let σ := ou_sigma t
  have hσ_pos : 0 < σ := ou_sigma_pos t ht
  have hg_diff : Differentiable ℝ g := hg_smooth.differentiable two_ne_zero
  obtain ⟨C, m, hC_pos, hm_nn, hgrad_bound⟩ := hg_grad_growth
  -- a constant of the form `1 + (nonnegative terms)`, positive also for `n = 0`
  let K : ℝ := 1 + C * (n + 1) * (1 + |σ|) * (1 + |ρ| * ‖x‖ + |σ|)^(m + 1)
  use K, m + 1
  constructor
  · have hnn : 0 ≤ C * (n + 1) * (1 + |σ|) * (1 + |ρ| * ‖x‖ + |σ|)^(m + 1) := by
      apply mul_nonneg
      apply mul_nonneg
      apply mul_nonneg
      · exact le_of_lt hC_pos
      · positivity
      · have : 0 ≤ |σ| := abs_nonneg σ; linarith
      · apply Real.rpow_nonneg; have : 0 ≤ |ρ| := abs_nonneg ρ; have : 0 ≤ |σ| := abs_nonneg σ
        have : 0 ≤ ‖x‖ := norm_nonneg x; nlinarith
    linarith
  constructor
  · linarith
  intro z
  -- Chain rule: fderiv h z = (fderiv g Y).comp (fderiv (ou_coupling t x) z)
  let Y := ou_coupling t x z
  have hY_diff : DifferentiableAt ℝ (ou_coupling t x) z := by
    unfold ou_coupling
    apply DifferentiableAt.add
    · exact differentiableAt_const _
    · exact (differentiable_id.const_smul σ).differentiableAt
  have h_chain : fderiv ℝ h z = (fderiv ℝ g Y).comp (fderiv ℝ (ou_coupling t x) z) := by
    exact fderiv_comp z (hg_diff Y) hY_diff
  -- The derivative of ou_coupling t x is σ • id
  have h_affine_fderiv : fderiv ℝ (ou_coupling t x) z = σ • ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    have h_const : HasFDerivAt (fun _ : Fin n → ℝ => ρ • x)
        (0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) z := hasFDerivAt_const (ρ • x) z
    have h_linear : HasFDerivAt (fun w : Fin n → ℝ => σ • w)
        (σ • ContinuousLinearMap.id ℝ (Fin n → ℝ)) z := hasFDerivAt_id z |>.const_smul σ
    have h_sum := h_const.add h_linear
    simp only [zero_add] at h_sum
    have h_eq : ou_coupling t x = fun w => ρ • x + σ • w := by
      ext w j
      simp only [ou_coupling, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h_eq]
    exact h_sum.fderiv
  -- ‖fderiv (ou_coupling t x) z‖ ≤ |σ|
  have h_affine_norm : ‖fderiv ℝ (ou_coupling t x) z‖ ≤ |σ| := by
    rw [h_affine_fderiv]
    calc ‖σ • ContinuousLinearMap.id ℝ (Fin n → ℝ)‖
        ≤ ‖σ‖ * ‖ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ := ContinuousLinearMap.opNorm_smul_le σ _
      _ ≤ |σ| * 1 := by
          apply mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg σ)
      _ = |σ| := mul_one _
  -- norm of the composition
  have h_comp_norm : ‖fderiv ℝ h z‖ ≤ ‖fderiv ℝ g Y‖ * |σ| := by
    rw [h_chain]
    calc ‖(fderiv ℝ g Y).comp (fderiv ℝ (ou_coupling t x) z)‖
        ≤ ‖fderiv ℝ g Y‖ * ‖fderiv ℝ (ou_coupling t x) z‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ g Y‖ * |σ| := by
          apply mul_le_mul_of_nonneg_left h_affine_norm (norm_nonneg _)
  -- ‖fderiv g Y‖ from the gradient bounds
  have hY_grad_bound : ∀ j, ‖gradient' g Y j‖ ≤ C * (1 + ‖Y‖^m) := fun j => hgrad_bound j Y
  have hB_nn : 0 ≤ C * (1 + ‖Y‖^m) := by
    apply mul_nonneg (le_of_lt hC_pos)
    have : 0 ≤ ‖Y‖^m := Real.rpow_nonneg (norm_nonneg Y) m
    linarith
  have h_fderiv_g_bound : ‖fderiv ℝ g Y‖ ≤ n * (C * (1 + ‖Y‖^m)) :=
    norm_fderiv_le_of_gradient_bound (hg_smooth.of_le one_le_two) hB_nn hY_grad_bound
  -- ‖Y‖ = ‖ρx + σz‖ ≤ |ρ|‖x‖ + |σ|‖z‖
  have h_Y_bound : ‖Y‖ ≤ |ρ| * ‖x‖ + |σ| * ‖z‖ := by
    unfold Y ou_coupling
    calc ‖ρ • x + σ • z‖ ≤ ‖ρ • x‖ + ‖σ • z‖ := norm_add_le _ _
      _ = |ρ| * ‖x‖ + |σ| * ‖z‖ := by simp [norm_smul]
  -- Combine into polynomial growth in ‖z‖
  let base := 1 + |ρ| * ‖x‖ + |σ|
  have hρx_nn : (0 : ℝ) ≤ |ρ| * ‖x‖ := mul_nonneg (abs_nonneg ρ) (norm_nonneg x)
  have hσ_nn : (0 : ℝ) ≤ |σ| := abs_nonneg σ
  have hbase_pos : 0 < base := by linarith
  have hbase_ge_one : 1 ≤ base := by linarith
  have hbase_rpow_nn : (0 : ℝ) ≤ base^(m + 1) := Real.rpow_nonneg (le_of_lt hbase_pos) (m + 1)
  have hbase_rpow_m_nn : (0 : ℝ) ≤ base^m := Real.rpow_nonneg (le_of_lt hbase_pos) m
  have hz_rpow_nn : (0 : ℝ) ≤ ‖z‖^(m + 1) := Real.rpow_nonneg (norm_nonneg z) (m + 1)
  have hz_rpow_m_nn : (0 : ℝ) ≤ ‖z‖^m := Real.rpow_nonneg (norm_nonneg z) m
  have h1z_nn : 0 ≤ 1 + ‖z‖^(m + 1) := by linarith
  have h1z_ge1 : 1 ≤ 1 + ‖z‖^(m + 1) := by linarith
  have hC_nn : (0 : ℝ) ≤ C := le_of_lt hC_pos
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hσ1_nn : (0 : ℝ) ≤ 1 + |σ| := by linarith
  have hK_prod_nn : (0 : ℝ) ≤ C * ((n : ℝ) + 1) * (1 + |σ|) * base^(m + 1) := by
    apply mul_nonneg
    apply mul_nonneg
    apply mul_nonneg hC_nn hn_nn
    exact hσ1_nn
    exact hbase_rpow_nn
  have hK_lower : C * (n + 1) * (1 + |σ|) * base^(m + 1) ≤ K := by linarith
  have hσ_le1 : |σ| ≤ 1 := by rw [abs_of_pos hσ_pos]; exact ou_sigma_le_one t
  have hcoeff : 2 * (n : ℝ) * |σ| ≤ (n + 1) * (1 + |σ|) := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have h1_le_basem : (1 : ℝ) ≤ base^m := Real.one_le_rpow hbase_ge_one hm_nn
  have hbasem_le : base^m ≤ base^(m + 1) :=
    Real.rpow_le_rpow_of_exponent_le hbase_ge_one (by linarith)
  have h1_le_basem1 : (1 : ℝ) ≤ base^(m + 1) := Real.one_le_rpow hbase_ge_one (by linarith)
  by_cases hz : ‖z‖ ≤ 1
  · -- case ‖z‖ ≤ 1: ‖Y‖ ≤ base
    have hσz_le : |σ| * ‖z‖ ≤ |σ| := mul_le_of_le_one_right hσ_nn hz
    have hY_le : ‖Y‖ ≤ base := by linarith [h_Y_bound]
    have hYm_le : ‖Y‖^m ≤ base^m := Real.rpow_le_rpow (norm_nonneg Y) hY_le hm_nn
    have h1Ym_le : 1 + ‖Y‖^m ≤ 2 * base^m := by linarith
    calc ‖fderiv ℝ h z‖
        ≤ ‖fderiv ℝ g Y‖ * |σ| := h_comp_norm
      _ ≤ (n * (C * (1 + ‖Y‖^m))) * |σ| := by
          apply mul_le_mul_of_nonneg_right h_fderiv_g_bound (abs_nonneg σ)
      _ ≤ (n : ℝ) * (C * (2 * base^m)) * |σ| := by gcongr
      _ = 2 * n * |σ| * C * base^m := by ring
      _ ≤ ((n : ℝ) + 1) * (1 + |σ|) * C * base^m := by
          have hCbasem : 0 ≤ C * base^m := mul_nonneg hC_nn hbase_rpow_m_nn
          calc 2 * n * |σ| * C * base^m
              = (2 * n * |σ|) * (C * base^m) := by ring
            _ ≤ ((n + 1) * (1 + |σ|)) * (C * base^m) := by gcongr
            _ = (n + 1) * (1 + |σ|) * C * base^m := by ring
      _ ≤ ((n : ℝ) + 1) * (1 + |σ|) * C * base^(m + 1) := by gcongr
      _ = C * (n + 1) * (1 + |σ|) * base^(m + 1) := by ring
      _ ≤ K := hK_lower
      _ ≤ K * (1 + ‖z‖^(m + 1)) := by
          calc K = K * 1 := by ring
            _ ≤ K * (1 + ‖z‖^(m + 1)) := by gcongr
  · -- case ‖z‖ > 1
    push Not at hz
    have hz_ge1 : 1 ≤ ‖z‖ := le_of_lt hz
    have hzm1_ge1 : 1 ≤ ‖z‖^(m + 1) := Real.one_le_rpow hz_ge1 (by linarith)
    have hzm_ge1 : 1 ≤ ‖z‖^m := Real.one_le_rpow hz_ge1 hm_nn
    have hzm_le_zm1 : ‖z‖^m ≤ ‖z‖^(m + 1) :=
      Real.rpow_le_rpow_of_exponent_le hz_ge1 (by linarith)
    have hY_le : ‖Y‖ ≤ base * ‖z‖ := by
      have hρxz : |ρ| * ‖x‖ ≤ |ρ| * ‖x‖ * ‖z‖ := by
        calc |ρ| * ‖x‖ = |ρ| * ‖x‖ * 1 := by ring
          _ ≤ |ρ| * ‖x‖ * ‖z‖ := by gcongr
      linarith [h_Y_bound]
    have hYm_le : ‖Y‖^m ≤ base^m * ‖z‖^m := by
      calc ‖Y‖^m ≤ (base * ‖z‖)^m := Real.rpow_le_rpow (norm_nonneg Y) hY_le hm_nn
        _ = base^m * ‖z‖^m := Real.mul_rpow (le_of_lt hbase_pos) (norm_nonneg z)
    have h1Ym_le : 1 + ‖Y‖^m ≤ 2 * base^(m + 1) * ‖z‖^(m + 1) := by
      have h1 : (1 : ℝ) ≤ base^(m + 1) * ‖z‖^(m + 1) :=
        one_le_mul_of_one_le_of_one_le h1_le_basem1 hzm1_ge1
      have hYm_le2 : base^m * ‖z‖^m ≤ base^(m + 1) * ‖z‖^(m + 1) := by
        apply mul_le_mul hbasem_le hzm_le_zm1 hz_rpow_m_nn hbase_rpow_nn
      linarith [hYm_le]
    have hK_nn : 0 ≤ K := by linarith [hK_prod_nn]
    calc ‖fderiv ℝ h z‖
        ≤ ‖fderiv ℝ g Y‖ * |σ| := h_comp_norm
      _ ≤ (n * (C * (1 + ‖Y‖^m))) * |σ| := by
          apply mul_le_mul_of_nonneg_right h_fderiv_g_bound (abs_nonneg σ)
      _ ≤ (n : ℝ) * (C * (2 * base^(m + 1) * ‖z‖^(m + 1))) * |σ| := by gcongr
      _ = 2 * n * |σ| * C * base^(m + 1) * ‖z‖^(m + 1) := by ring
      _ ≤ ((n : ℝ) + 1) * (1 + |σ|) * C * base^(m + 1) * ‖z‖^(m + 1) := by
          have hfactor : 0 ≤ C * base^(m + 1) * ‖z‖^(m + 1) :=
            mul_nonneg (mul_nonneg hC_nn hbase_rpow_nn) hz_rpow_nn
          calc 2 * n * |σ| * C * base^(m + 1) * ‖z‖^(m + 1)
              = (2 * n * |σ|) * (C * base^(m + 1) * ‖z‖^(m + 1)) := by ring
            _ ≤ ((n + 1) * (1 + |σ|)) * (C * base^(m + 1) * ‖z‖^(m + 1)) := by gcongr
            _ = (n + 1) * (1 + |σ|) * C * base^(m + 1) * ‖z‖^(m + 1) := by ring
      _ = C * (n + 1) * (1 + |σ|) * base^(m + 1) * ‖z‖^(m + 1) := by ring
      _ ≤ K * ‖z‖^(m + 1) := by gcongr
      _ ≤ K * (1 + ‖z‖^(m + 1)) := by
          calc K * ‖z‖^(m + 1) ≤ K * (1 + ‖z‖^(m + 1)) := by gcongr; linarith

/-! ### The derivative as a first moment -/

/-- The derivative of the Ornstein–Uhlenbeck semigroup is `ρ/σ` times the first moment:
`∂ᵢ P_t g(x) = (ρ/σ) · E[g(Y) · Zᵢ]`, with `ρ = e^{-t}`, `σ = √(1-e^{-2t})`, `Y = ρx + σZ`, for
`[0,1]`-valued `C²` functions `g` with polynomially growing gradient and `t > 0`.

Proof outline:
1. `gradient_ornsteinUhlenbeck'`: `∂ᵢ(P_t g)(x) = ρ · ∫ (∂ᵢ g)(Y z) dγⁿ`.
2. With `h(z) = g(Y z)`, the chain rule gives `∂_{z_i} h = σ · (∂ᵢ g)(Y)`.
3. Gaussian integration by parts (`gaussianIBP_poly`): `∫ zᵢ · h(z) dγⁿ = ∫ ∂_{z_i} h dγⁿ`.
4. Hence `∫ (∂ᵢ g)(Y) dγⁿ = (1/σ) · ∫ zᵢ · g(Y) dγⁿ`, and `∂ᵢ(P_t g)(x) = (ρ/σ) · E[g(Y)·Zᵢ]`.
-/
lemma gradient_ou_eq_scaled_firstMoment_smooth (g : (Fin n → ℝ) → ℝ)
    (hg_bound : ∀ y, g y ∈ Set.Icc 0 1)
    (hg_smooth : ContDiff ℝ 2 g)
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' g y j‖ ≤ C * (1 + ‖y‖^m))
    (t : ℝ) (ht : 0 < t) (x : Fin n → ℝ) (i : Fin n) :
    gradient' (ornsteinUhlenbeck' n t g) x i =
    (ou_rho t / ou_sigma t) * nDimFirstMoment g t x i := by
  let γn := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  let ρ := ou_rho t
  let σ := ou_sigma t
  have hσ_pos : 0 < σ := ou_sigma_pos t ht
  have hσ_ne : σ ≠ 0 := hσ_pos.ne'

  -- ∂ᵢ(P_t g)(x) = ρ * ∫ (∂ᵢ g)(Y z) dγn
  have hf_bound : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := fun y => ⟨(hg_bound y).1, (hg_bound y).2⟩
  have h_grad_ou := gradient_ornsteinUhlenbeck' g t x hf_bound ht hg_smooth hg_grad_growth i
  rw [h_grad_ou]

  -- h(z) = g(ou_coupling t x z)
  let h : (Fin n → ℝ) → ℝ := fun z => g (ou_coupling t x z)

  have hg_diff : Differentiable ℝ g := hg_smooth.differentiable two_ne_zero

  have h_diff : Differentiable ℝ h := by
    intro z
    unfold h ou_coupling
    apply DifferentiableAt.comp
    · exact hg_diff _
    · apply DifferentiableAt.add
      · exact differentiableAt_const _
      · exact (differentiable_id.const_smul σ).differentiableAt

  -- ou_coupling t x (update z i s) = update (ou_coupling t x z) i (ρ * x i + σ * s)
  have ou_coupling_update : ∀ z s,
      ou_coupling t x (Function.update z i s) = Function.update (ou_coupling t x z) i (ρ * x i + σ * s) := by
    intro z s
    ext j
    simp only [ou_coupling]
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self]
      rfl
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]
      rfl

  -- chain rule: gradient' h z i = σ * gradient' g (ou_coupling t x z) i
  have h_grad_eq : ∀ z, gradient' h z i = σ * gradient' g (ou_coupling t x z) i := by
    intro z
    unfold gradient' h
    let Y := ou_coupling t x z
    -- s ↦ h(update z i s) is s ↦ g(update Y i (ρxᵢ + σs))
    have h_eq : ∀ s, g (ou_coupling t x (Function.update z i s)) =
        g (Function.update Y i (ρ * x i + σ * s)) := fun s => by rw [ou_coupling_update]
    have h_lhs_eq : (fun z => g (ou_coupling t x z)) ∘ (fun s => Function.update z i s) =
        fun s => g (ou_coupling t x (Function.update z i s)) := rfl
    have h_fderiv_eq : fderiv ℝ (fun s => g (ou_coupling t x (Function.update z i s))) (z i) =
        fderiv ℝ (fun s => g (Function.update Y i (ρ * x i + σ * s))) (z i) := by
      have heq : (fun s => g (ou_coupling t x (Function.update z i s))) =ᶠ[nhds (z i)]
          (fun s => g (Function.update Y i (ρ * x i + σ * s))) := by
        filter_upwards with s using h_eq s
      exact heq.fderiv_eq
    simp only [h_lhs_eq, h_fderiv_eq]
    -- which factors as (g ∘ update Y i) ∘ (s ↦ ρxᵢ + σs)
    let φ : ℝ → ℝ := fun s => ρ * x i + σ * s
    have hφ_diff : DifferentiableAt ℝ φ (z i) := by unfold φ; fun_prop
    have hφ_fderiv : fderiv ℝ φ (z i) = σ • ContinuousLinearMap.id ℝ ℝ := by
      unfold φ
      have h1 : HasFDerivAt (fun _ : ℝ => ρ * x i) (0 : ℝ →L[ℝ] ℝ) (z i) := hasFDerivAt_const (ρ * x i) (z i)
      have h2 : HasFDerivAt (fun s : ℝ => σ * s) (σ • ContinuousLinearMap.id ℝ ℝ) (z i) := by
        have hid : HasFDerivAt (fun s : ℝ => s) (ContinuousLinearMap.id ℝ ℝ) (z i) := hasFDerivAt_id (z i)
        have := hid.const_mul σ
        convert this using 2
      have hadd := h1.add h2
      simp only [zero_add] at hadd
      exact hadd.fderiv
    have hφ_eval : φ (z i) = Y i := by unfold φ Y ou_coupling; ring
    have hg_update_diff : DifferentiableAt ℝ (fun u => g (Function.update Y i u)) (φ (z i)) := by
      apply DifferentiableAt.comp
      · exact hg_diff _
      · exact (hasFDerivAt_update Y (φ (z i))).differentiableAt
    -- chain rule
    have h_comp_eq : (fun s => g (Function.update Y i (ρ * x i + σ * s))) =
        (fun u => g (Function.update Y i u)) ∘ φ := rfl
    rw [h_comp_eq, fderiv_comp (z i) hg_update_diff hφ_diff]
    simp only [hφ_fderiv, ContinuousLinearMap.coe_comp, Function.comp_apply,
               smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
    rw [hφ_eval]
    -- a linear map `F : ℝ →L[ℝ] ℝ` satisfies `F σ = σ * F 1`
    have hY_eq : Y i = ou_coupling t x z i := rfl
    simp only [hY_eq]
    have hfunc_eq : (fun u => g (Function.update Y i u)) =
        (g ∘ fun t_1 => Function.update (ou_coupling t x z) i t_1) := rfl
    rw [hfunc_eq]
    rw [← smul_eq_mul, ← ContinuousLinearMap.map_smul]
    simp only [smul_eq_mul, mul_one]

  -- Gaussian integration by parts, after growth bounds on h and its derivative
  -- h is bounded by 1
  have h_growth : ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧ ∀ z, ‖h z‖ ≤ C' * (1 + ‖z‖^m') := by
    use 1, 0, one_pos, le_rfl
    intro z
    simp only [Real.rpow_zero]
    calc ‖h z‖ ≤ 1 := norm_le_one_of_mem_Icc_zero_one (hg_bound (ou_coupling t x z))
      _ ≤ 1 * (1 + 1) := by norm_num

  -- the derivative of h grows polynomially
  have h_grad_growth : ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧ ∀ z, ‖fderiv ℝ h z‖ ≤ C' * (1 + ‖z‖^m') :=
    fderiv_composition_ou_coupling_growth g hg_smooth hg_grad_growth t ht x

  -- ∫ zᵢ * h(z) dγn = ∫ gradient' h z i dγn
  have h_ibp := gaussianIBP_poly h i h_diff h_growth h_grad_growth

  -- ∫ gradient' h z i dγn = σ * ∫ gradient' g (Y z) i dγn
  have h_grad_integral_eq : ∫ z, gradient' h z i ∂γn = σ * ∫ z, gradient' g (ou_coupling t x z) i ∂γn := by
    conv_lhs => rw [show (fun z => gradient' h z i) = (fun z => σ * gradient' g (ou_coupling t x z) i)
                    from funext h_grad_eq]
    exact integral_const_mul σ _


  have hσ_eq : σ = Real.sqrt (1 - Real.exp (-2 * t)) := rfl

  have h_coupling_eq : ∀ z, ou_coupling t x z = fun j => Real.exp (-t) * x j + σ * z j := by
    intro z; ext j; simp only [ou_coupling, ou_rho, ou_sigma, ouRho, ouSigma]; rw [← hσ_eq]

  have h_grad_integral_eq' : ∫ z, gradient' h z i ∂γn =
      σ * ∫ z, gradient' g (fun j => Real.exp (-t) * x j + σ * z j) i ∂γn := by
    simp only [h_coupling_eq] at h_grad_integral_eq
    exact h_grad_integral_eq

  simp only [nDimFirstMoment, gaussianPi, div_eq_mul_inv, ou_rho, ou_sigma]

  simp only [← hσ_eq]

  -- ∫ ∂ᵢg(Y) dγn = σ⁻¹ * σ * ∫ ∂ᵢg(Y) dγn = σ⁻¹ * ∫ ∂ᵢh dγn = σ⁻¹ * ∫ zᵢ * h dγn

  rw [← inv_mul_cancel_left₀ hσ_ne (∫ z, gradient' g (fun j => Real.exp (-t) * x j + σ * z j) i ∂γn)]
  rw [← h_grad_integral_eq']
  rw [← h_ibp]
  ring_nf
  rfl

/-! ### The coordinate gradient bound -/

/-- **Gradient bound for the Ornstein–Uhlenbeck semigroup.** For `g : ℝⁿ → [0,1]` that is
`C²` with polynomially growing gradient, and `t > 0`,
`|∂ᵢ P_t g(x)| ≤ k_t(t) · I(P_t g(x))`, where `k_t(t) = 1/√(e^{2t} - 1)`. -/
theorem gradient_ornsteinUhlenbeck_le_k_t_mul_gaussianIsoProfile_smooth
    {n : ℕ} (g : (Fin n → ℝ) → ℝ) (t : ℝ) (ht : 0 < t)
    (hg_smooth : ContDiff ℝ 2 g)
    (hg_bound : ∀ x, g x ∈ Set.Icc 0 1)
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' g y j‖ ≤ C * (1 + ‖y‖^m))
    (x : Fin n → ℝ) (i : Fin n) :
    |gradient' (ornsteinUhlenbeck' n t g) x i| ≤
    k_t t * gaussianIsoProfile (ornsteinUhlenbeck' n t g x) := by
  -- the derivative as a first moment
  rw [gradient_ou_eq_scaled_firstMoment_smooth g hg_bound hg_smooth hg_grad_growth t ht x i]
  rw [abs_mul]
  -- ρ/σ = k_t(t) > 0
  have hρσ_pos : 0 < ou_rho t / ou_sigma t := by
    apply div_pos
    · exact ou_rho_pos t
    · exact ou_sigma_pos t ht
  rw [abs_of_pos hρσ_pos]
  rw [ou_rho_div_sigma_eq_k_t t ht]
  -- the first-moment bound (conditioning and Jensen)
  have hg_meas : Measurable g := hg_smooth.continuous.measurable
  have h_moment_le := abs_nDimFirstMoment_le g hg_meas hg_bound t x i
  apply mul_le_mul_of_nonneg_left h_moment_le
  exact le_of_lt (k_t_pos t ht)

/-- `|∂ᵢ P_t g(x)| ≤ k_t(t) · I(P_t g(x))` for `[0,1]`-valued `C²` functions `g` with
polynomially growing gradient, at `t > 0`. Same statement and hypotheses as
`gradient_ornsteinUhlenbeck_le_k_t_mul_gaussianIsoProfile_smooth`, from which it follows. -/
theorem gradient_ornsteinUhlenbeck_le_k_t_mul_gaussianIsoProfile
    {n : ℕ} (g : (Fin n → ℝ) → ℝ) (t : ℝ) (ht : 0 < t)
    (hg_smooth : ContDiff ℝ 2 g) (hg_bound : ∀ x, g x ∈ Set.Icc 0 1)
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' g y j‖ ≤ C * (1 + ‖y‖^m))
    (x : Fin n → ℝ) (i : Fin n) :
    |gradient' (ornsteinUhlenbeck' n t g) x i| ≤
    k_t t * gaussianIsoProfile (ornsteinUhlenbeck' n t g x) := by
  exact gradient_ornsteinUhlenbeck_le_k_t_mul_gaussianIsoProfile_smooth g t ht hg_smooth hg_bound
    hg_grad_growth x i

/-! ## Lipschitz bound for `v_t = Φ⁻¹ ∘ P_t f`

The gradient bound combined with the chain rule for `v_t = Φ⁻¹(P_t f)`. -/

/-- For `f : ℝⁿ → [0,1]` that is `C²` with polynomially growing gradient, `t > 0`, and
`P_t f` taking values in `(0,1)`, the function `v_t = Φ⁻¹ ∘ P_t f` is Lipschitz with constant
`n · k_t(t)` for the sup norm on `ℝⁿ`, where `k_t(t) = 1/√(e^{2t} - 1)`.

Proof outline:
1. `gradient_ornsteinUhlenbeck_le_k_t_mul_gaussianIsoProfile_smooth`:
   `|∂ᵢ(P_t f)(x)| ≤ k_t(t) · I(P_t f(x))`.
2. Chain rule: `∂ᵢ v_t(x) = I(P_t f(x))⁻¹ · ∂ᵢ(P_t f)(x)`, so `|∂ᵢ v_t(x)| ≤ k_t(t)`.
3. For the sup norm, `‖fderiv v_t x‖` is at most the sum of the coordinate bounds, `n · k_t(t)`;
   `lipschitzWith_of_nnnorm_fderiv_le` gives the Lipschitz bound.

The Euclidean Lipschitz constant `k_t(t)` is `lipschitzWith_v_t_smooth_sharp_euc`. -/
theorem lipschitzWith_v_t_of_halfspace_extremality_smooth
    {n : ℕ} (t : ℝ) (ht : 0 < t) (f : (Fin n → ℝ) → ℝ)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_bound : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' f y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo 0 1) :
    LipschitzWith ⟨(n : ℝ) * k_t t, mul_nonneg (Nat.cast_nonneg n) (k_t_pos t ht).le⟩ (v_t t f) := by
  -- bounds and measurability of f
  have hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x => ⟨(hf_bound x).1, (hf_bound x).2⟩
  have hf_meas : Measurable f := hf_smooth.continuous.measurable
  have hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖^m) := by
    refine ⟨1, 0, one_pos, le_refl 0, fun y => ?_⟩
    simp only [Real.rpow_zero]
    calc ‖f y‖ ≤ 1 := norm_le_one_of_mem_Icc_zero_one (hf_bound y)
      _ ≤ 1 * (1 + 1) := by norm_num

  -- v_t is differentiable, since P_t f takes values in (0,1)
  have hv_diff : Differentiable ℝ (v_t t f) := fun x => by
    have hPt_diff : DifferentiableAt ℝ (ornsteinUhlenbeck' n t f) x :=
      ornsteinUhlenbeck'_differentiable f t x ht hf_smooth hf_growth hf_grad_growth
    have hPt_mem := hf_interior x
    have hPt_pos : 0 < ornsteinUhlenbeck' n t f x := hPt_mem.1
    have hPt_lt1 : ornsteinUhlenbeck' n t f x < 1 := hPt_mem.2
    have h_quant_diff : DifferentiableAt ℝ stdNormalQuantile (ornsteinUhlenbeck' n t f x) :=
      (stdNormalQuantile_hasDerivAt hPt_pos hPt_lt1).differentiableAt
    change DifferentiableAt ℝ (stdNormalQuantile ∘ ornsteinUhlenbeck' n t f) x
    exact h_quant_diff.comp x hPt_diff

  -- |∂ᵢ v_t| ≤ k_t: by the chain rule ∂ᵢ v_t = (1/φ(v_t)) · ∂ᵢ(P_t f),
  -- and |∂ᵢ(P_t f)| ≤ k_t · I(P_t f) = k_t · φ(v_t)
  have hgrad_bound : ∀ x i, |gradient' (v_t t f) x i| ≤ k_t t := fun x i => by
    have hPt_mem : ornsteinUhlenbeck' n t f x ∈ Set.Ioo 0 1 := hf_interior x
    have hPt_pos : 0 < ornsteinUhlenbeck' n t f x := hPt_mem.1
    have hPt_lt1 : ornsteinUhlenbeck' n t f x < 1 := hPt_mem.2

    -- the gradient bound for P_t f
    have h_L4 := HalfspaceFirstMoment.gradient_ornsteinUhlenbeck_le_k_t_mul_gaussianIsoProfile_smooth
      f t ht hf_smooth hf_bound hf_grad_growth x i

    -- I(P_t f x) = φ(Φ⁻¹(P_t f x)) = stdNormalPDF (v_t t f x)
    have hI_eq : gaussianIsoProfile (ornsteinUhlenbeck' n t f x) =
        stdNormalPDF (stdNormalQuantile (ornsteinUhlenbeck' n t f x)) := by
      rw [gaussianIsoProfile_of_mem_Ioo hPt_mem]

    have hPt_diff : DifferentiableAt ℝ (ornsteinUhlenbeck' n t f) x :=
      ornsteinUhlenbeck'_differentiable f t x ht hf_smooth hf_growth hf_grad_growth

    have hq_diff : DifferentiableAt ℝ stdNormalQuantile (ornsteinUhlenbeck' n t f x) :=
      (stdNormalQuantile_hasDerivAt hPt_pos hPt_lt1).differentiableAt

    -- chain rule for stdNormalQuantile ∘ P_t f
    have h_v_eq : v_t t f = stdNormalQuantile ∘ (ornsteinUhlenbeck' n t f) := by
      ext y; simp only [v_t, v_t', Function.comp_apply]
    rw [h_v_eq]
    have h_chain := gradient_comp stdNormalQuantile (ornsteinUhlenbeck' n t f) x i hq_diff hPt_diff
    rw [h_chain]

    -- The derivative of stdNormalQuantile at p ∈ (0,1) is 1/φ(Φ⁻¹(p))
    have h_deriv_eq : deriv stdNormalQuantile (ornsteinUhlenbeck' n t f x) =
        (stdNormalPDF (stdNormalQuantile (ornsteinUhlenbeck' n t f x)))⁻¹ := by
      rw [stdNormalQuantile_deriv_eq hPt_pos hPt_lt1]
      simp only [stdNormalPDF]
      have h2π_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      have h2π_ne : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt h2π_pos
      have hexp_pos : 0 < Real.exp (-stdNormalQuantile (ornsteinUhlenbeck' n t f x) ^ 2 / 2) :=
        Real.exp_pos _
      have hexp_ne : Real.exp (-stdNormalQuantile (ornsteinUhlenbeck' n t f x) ^ 2 / 2) ≠ 0 :=
        ne_of_gt hexp_pos
      rw [mul_inv, inv_inv]
      congr 1
      rw [← Real.exp_neg]
      congr 1; ring

    have hφ_pos : 0 < stdNormalPDF (stdNormalQuantile (ornsteinUhlenbeck' n t f x)) :=
      stdNormalPDF_pos _
    have hφ_ne : stdNormalPDF (stdNormalQuantile (ornsteinUhlenbeck' n t f x)) ≠ 0 :=
      ne_of_gt hφ_pos

    rw [h_deriv_eq]
    rw [abs_mul]
    have h_abs_inv : |(stdNormalPDF (stdNormalQuantile (ornsteinUhlenbeck' n t f x)))⁻¹| =
        (stdNormalPDF (stdNormalQuantile (ornsteinUhlenbeck' n t f x)))⁻¹ := by
      rw [abs_eq_self]
      exact le_of_lt (inv_pos_of_pos hφ_pos)
    rw [h_abs_inv]

    -- combine with the gradient bound
    rw [hI_eq] at h_L4
    calc (stdNormalPDF (stdNormalQuantile (ornsteinUhlenbeck' n t f x)))⁻¹ *
          |gradient' (ornsteinUhlenbeck' n t f) x i|
        ≤ (stdNormalPDF (stdNormalQuantile (ornsteinUhlenbeck' n t f x)))⁻¹ *
          (k_t t * stdNormalPDF (stdNormalQuantile (ornsteinUhlenbeck' n t f x))) := by
            apply mul_le_mul_of_nonneg_left h_L4
            exact le_of_lt (inv_pos_of_pos hφ_pos)
      _ = k_t t := by field_simp

  -- From coordinate bounds to the Lipschitz bound: for the sup norm on `Fin n → ℝ`,
  -- `‖fderiv v_t x‖ ≤ ∑ᵢ |∂ᵢ v_t| ≤ n * k_t`.
  refine lipschitzWith_of_nnnorm_fderiv_le hv_diff ?_
  intro x
  have hM_nn : 0 ≤ (n : ℝ) * k_t t := mul_nonneg (Nat.cast_nonneg n) (k_t_pos t ht).le
  apply (NNReal.coe_le_coe).1
  -- bound the operator norm via the standard basis
  refine ContinuousLinearMap.opNorm_le_bound (fderiv ℝ (v_t t f) x) hM_nn ?_
  intro v
  -- Decompose `v` in the standard basis.
  have hv_decomp :
      v = ∑ i : Fin n, v i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [Pi.single_eq_same]
    · intro i _ hij
      simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  -- Each coordinate derivative is bounded by `k_t t`.
  have h_basis :
      ∀ i : Fin n, ‖fderiv ℝ (v_t t f) x (Pi.single i (1 : ℝ))‖ ≤ k_t t := by
    intro i
    have hx_diff : DifferentiableAt ℝ (v_t t f) x := hv_diff x
    have hgrad_eq :
        gradient' (v_t t f) x i = fderiv ℝ (v_t t f) x (Pi.single i 1) := by
      simpa using (Gaussian.gradient_eq_fderiv (n := n) (f := v_t t f) (y := x) i hx_diff)
    have hgrad_norm : ‖gradient' (v_t t f) x i‖ ≤ k_t t := by
      simpa [Real.norm_eq_abs] using hgrad_bound x i
    simpa [hgrad_eq] using hgrad_norm
  calc
    ‖fderiv ℝ (v_t t f) x v‖
        = ‖fderiv ℝ (v_t t f) x (∑ i : Fin n, v i • (Pi.single i (1 : ℝ) : Fin n → ℝ))‖ := by
            simpa using congrArg (fun u => ‖fderiv ℝ (v_t t f) x u‖) hv_decomp
    _ = ‖∑ i : Fin n, v i • fderiv ℝ (v_t t f) x (Pi.single i (1 : ℝ))‖ := by
          -- `fderiv` is linear, so it commutes with finite sums and scalar multiplication.
          have h_map :
              fderiv ℝ (v_t t f) x (∑ i : Fin n, v i • (Pi.single i (1 : ℝ) : Fin n → ℝ)) =
                ∑ i : Fin n, v i • fderiv ℝ (v_t t f) x (Pi.single i (1 : ℝ)) := by
            classical
            simp [map_sum]
          simp [h_map]
    _ ≤ ∑ i : Fin n, ‖v i • fderiv ℝ (v_t t f) x (Pi.single i (1 : ℝ))‖ := by
          classical
          simpa using
            (norm_sum_le (s := (Finset.univ : Finset (Fin n)))
              (f := fun i : Fin n =>
                v i • fderiv ℝ (v_t t f) x (Pi.single i (1 : ℝ))))
    _ = ∑ i : Fin n, ‖v i‖ * ‖fderiv ℝ (v_t t f) x (Pi.single i (1 : ℝ))‖ := by
          simp
    _ ≤ ∑ i : Fin n, ‖v i‖ * (k_t t) := by
          refine Finset.sum_le_sum ?_
          intro i _
          exact mul_le_mul_of_nonneg_left (h_basis i) (norm_nonneg _)
    _ = (∑ i : Fin n, ‖v i‖) * (k_t t) := by
          simp [Finset.sum_mul]
    _ ≤ ((n : ℝ) * ‖v‖) * (k_t t) := by
          have hv_sum :
              (∑ i : Fin n, ‖v i‖) ≤ (n : ℝ) * ‖v‖ := by
            -- `‖·‖` on `Fin n → ℝ` is the `L^∞` norm, so the `L^1` bound holds.
            simpa [Fintype.card_fin, nsmul_eq_mul] using
              (Pi.sum_norm_apply_le_norm (ι := Fin n) (G := fun _ : Fin n => ℝ) v)
          exact mul_le_mul_of_nonneg_right hv_sum (k_t_pos t ht).le
    _ = ((n : ℝ) * k_t t) * ‖v‖ := by
          ring_nf

end HalfspaceFirstMoment

end

end Gaussian.RobustBorell
