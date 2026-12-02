import Gaussian.OU.Basic
import Gaussian.IBP.PolyGrowth.OUPaths
import Gaussian.OU.Differentiation.Block
import Gaussian.Borell.BivariateIBP.Measurability
import Gaussian.Calculus.Gradient.Basic

/-!
# Smoothness of the Ornstein–Uhlenbeck semigroup

`P_t g` is `C²` when `g` is `C³` and `g`, its gradient and its Hessian have polynomial growth,
by differentiating under the integral sign.
-/

namespace Gaussian
open Gaussian
/-- The Ornstein–Uhlenbeck semigroup `P_t g` is `C²` when `g` is `C³` and `g`, its gradient and
its Hessian have polynomial growth.

For `t ≤ 0` the noise coefficient vanishes and `P_t g = g(e^{-t} ·)`. For `t > 0` the proof
differentiates under the integral sign: `∂ᵢ(P_t g) = e^{-t} P_t(∂ᵢ g)`, applied twice. -/
lemma ornsteinUhlenbeck'_contDiff {n : ℕ} (g : (Fin n → ℝ) → ℝ) (t : ℝ)
    (hg_smooth : ContDiff ℝ 3 g)
    (hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i j y, ‖gradient' (fun z => gradient' g z i) y j‖ ≤ C * (1 + ‖y‖^m)) :
    ContDiff ℝ 2 (ornsteinUhlenbeck' n t g) := by
  -- The proof uses that P_t g(x) = ∫ g(ρx + σz) dγ(z) where ρ = e^{-t}, σ = √(1-ρ²)
  -- Case analysis on t:
  -- - t ≤ 0: σ = 0 (sqrt of non-positive), so P_t g(x) = g(ρx), C² by composition
  -- - t > 0: Use differentiation under the integral sign
  by_cases ht : 0 < t
  case neg =>
    -- When t ≤ 0, we have ρ = e^{-t} ≥ 1, so 1 - ρ² ≤ 0
    -- Real.sqrt of non-positive is 0, so σ = 0
    -- Thus P_t g(x) = ∫ g(ρx + 0·z) dγ(z) = g(ρx)
    push Not at ht
    have hρ_ge_one : Real.exp (-t) ≥ 1 := Real.one_le_exp (by linarith : 0 ≤ -t)
    have hσ_zero : Real.sqrt (1 - (Real.exp (-t))^2) = 0 := by
      apply Real.sqrt_eq_zero'.mpr
      have h1 : 1 ≤ (Real.exp (-t))^2 := by
        rw [one_le_sq_iff_one_le_abs]
        simp only [abs_of_pos (Real.exp_pos _)]
        exact hρ_ge_one
      linarith
    -- Show P_t g = g ∘ (ρ • ·)
    have h_eq : ornsteinUhlenbeck' n t g = fun x => g (Real.exp (-t) • x) := by
      ext x
      unfold ornsteinUhlenbeck' gaussianNoiseOp
      simp only [hσ_zero, zero_mul, add_zero]
      -- The integrand is constant g(ρx), and integral over probability measure = value
      have h_fn_eq : (fun i => Real.exp (-t) * x i) = Real.exp (-t) • x := by
        ext i; simp [Pi.smul_apply, smul_eq_mul]
      simp only [h_fn_eq, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    rw [h_eq]
    -- g ∘ (ρ • ·) is C² when g is C³
    have h_smul : ContDiff ℝ 2 (fun (x : Fin n → ℝ) => Real.exp (-t) • x) := by
      change ContDiff ℝ 2 ((fun _ : Fin n → ℝ => Real.exp (-t)) •
        fun x : Fin n → ℝ => x)
      exact (contDiff_const (c := (Real.exp (-t) : ℝ))).smul contDiff_id
    have h23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
    exact (hg_smooth.of_le h23).comp h_smul
  case pos =>
    -- When t > 0, use the gradient' formula and iterate
    -- Strategy: Each gradient' component ∂ᵢ(P_t g) = ρ * P_t(∂ᵢ g) is C¹
    -- since ∂ᵢ g is C² (g is C³) with polynomial growth
    have h23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
    have h3_ne : (3 : WithTop ℕ∞) ≠ 0 := by decide
    have hg_c2 : ContDiff ℝ 2 g := hg_smooth.of_le h23
    have hg_diff : Differentiable ℝ g := hg_smooth.differentiable h3_ne
    have hfderiv_c2 : ContDiff ℝ 2 (fderiv ℝ g) := hg_smooth.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
    set ρ := Real.exp (-t) with hρ_def
    -- `gᵢ = ∂ᵢ g` is `C²` with polynomial growth of `gᵢ` and its gradient
    have hgi_setup : ∀ i, ∃ (gi : (Fin n → ℝ) → ℝ),
        (gi = fun y => gradient' g y i) ∧
        ContDiff ℝ 2 gi ∧
        (∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖gi y‖ ≤ C * (1 + ‖y‖^m)) ∧
        (∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' gi y j‖ ≤ C * (1 + ‖y‖^m)) := by
      intro i
      let gi : (Fin n → ℝ) → ℝ := fun y => gradient' g y i
      use gi, rfl
      constructor
      · have h := hfderiv_c2.clm_apply (contDiff_const (c := Pi.single i 1))
        convert h using 1
        ext y; exact gradient_eq_fderiv i (hg_diff y)
      obtain ⟨C_grad, m_grad, hC_pos, hm_nn, h_grad_bd⟩ := hg_grad_growth
      obtain ⟨C_hess, m_hess, hC_hess_pos, hm_hess_nn, h_hess_bd⟩ := hg_hess_growth
      exact ⟨⟨C_grad, m_grad, hC_pos, hm_nn, fun y => h_grad_bd i y⟩,
             ⟨C_hess, m_hess, hC_hess_pos, hm_hess_nn, fun j y => h_hess_bd i j y⟩⟩
    -- `∂ᵢ(P_t g) = ρ · P_t(∂ᵢ g)`
    have h_grad_eq : ∀ i y, gradient' (ornsteinUhlenbeck' n t g) y i =
        ρ * ornsteinUhlenbeck' n t (fun z => gradient' g z i) y := by
      intro i y
      have h := gradient_ornsteinUhlenbeck_poly g t y ht hg_c2 hg_growth hg_grad_growth i
      simp only [hρ_def] at h ⊢
      -- `exp(-t)² = exp(-2t)` matches the two forms of the noise coefficient
      have h_exp_sq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
        rw [← Real.exp_nat_mul, mul_comm]; ring_nf
      show gradient' (ornsteinUhlenbeck' n t g) y i =
           Real.exp (-t) * ornsteinUhlenbeck' n t (fun z => gradient' g z i) y
      simp only [ornsteinUhlenbeck', gaussianNoiseOp, h_exp_sq]
      exact h
    -- Each gradient' component of P_t g is continuous
    have hPt_grad_cont : ∀ i, Continuous (fun y => gradient' (ornsteinUhlenbeck' n t g) y i) := by
      intro i
      obtain ⟨gi, hgi_eq, hgi_c2, hgi_growth, _⟩ := hgi_setup i
      have h_fn_eq : (fun y => gradient' (ornsteinUhlenbeck' n t g) y i) =
          fun y => ρ * ornsteinUhlenbeck' n t gi y := by
        ext y; rw [h_grad_eq i y, hgi_eq]
      rw [h_fn_eq]
      have hgi_cont : Continuous gi := hgi_c2.continuous
      exact continuous_const.mul (ornsteinUhlenbeck'_continuous_poly t gi hgi_cont hgi_growth)
    -- P_t g is differentiable
    have hPt_diff : Differentiable ℝ (ornsteinUhlenbeck' n t g) := fun y =>
      ornsteinUhlenbeck'_differentiable g t y ht hg_c2 hg_growth hg_grad_growth
    -- P_t g is C¹ (differentiable + continuous fderiv)
    have hPt_c1 : ContDiff ℝ 1 (ornsteinUhlenbeck' n t g) := by
      rw [contDiff_one_iff_fderiv]
      refine ⟨hPt_diff, ?_⟩
      -- fderiv is continuous: y ↦ (v ↦ ∑_j gradient' (P_t g) y j * v j)
      -- `fderiv f y v = ∑ᵢ ∂ᵢ f(y) · vᵢ`, by linearity from `v = ∑ᵢ vᵢ eᵢ`
      have h_fderiv_eq : ∀ y v, fderiv ℝ (ornsteinUhlenbeck' n t g) y v =
          ∑ j, gradient' (ornsteinUhlenbeck' n t g) y j * v j := by
        intro y v
        have hPt_at_diff : DifferentiableAt ℝ (ornsteinUhlenbeck' n t g) y := hPt_diff y
        -- `v = ∑ᵢ vᵢ eᵢ`, so `fderiv f y v = ∑ᵢ vᵢ · fderiv f y eᵢ`
        have h_decomp : ∀ w : Fin n → ℝ, w = ∑ i : Fin n, w i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
          intro w; ext j
          simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
          rw [Finset.sum_eq_single j]
          · simp only [ite_true, mul_one]
          · intro b _ hbj; simp only [Ne.symm hbj, ite_false, mul_zero]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        conv_lhs => rw [h_decomp v]
        rw [map_sum]
        congr 1; ext i
        rw [ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm]
        congr 1
        rw [← gradient_eq_fderiv i hPt_at_diff]
      -- In finite dimension, f is continuous iff all applies are continuous
      apply continuous_clm_apply.mpr
      intro v
      simp only [fun y => h_fderiv_eq y v]
      apply continuous_finsetSum
      intro j _
      exact (hPt_grad_cont j).mul continuous_const
    -- Each ∂ᵢ(P_t g) is C¹
    have hPt_c1_grad : ∀ i, ContDiff ℝ 1 (fun y => gradient' (ornsteinUhlenbeck' n t g) y i) := by
      intro i
      obtain ⟨gi, hgi_eq, hgi_c2, hgi_growth, hgi_grad_growth⟩ := hgi_setup i
      have h_fn_eq : (fun y => gradient' (ornsteinUhlenbeck' n t g) y i) =
          fun y => ρ * ornsteinUhlenbeck' n t gi y := by
        ext y; rw [h_grad_eq i y, hgi_eq]
      rw [h_fn_eq]
      -- P_t(gi) is C¹ since gi is C² with polynomial growth
      have hPtgi_diff : Differentiable ℝ (ornsteinUhlenbeck' n t gi) := fun y =>
        ornsteinUhlenbeck'_differentiable gi t y ht hgi_c2 hgi_growth hgi_grad_growth
      have hPtgi_grad_cont : ∀ j, Continuous (fun y => gradient' (ornsteinUhlenbeck' n t gi) y j) := by
        intro j
        -- Extract the growth bound for gradient' gi at coordinate j
        have ⟨C_hess, m_hess, hC_pos, hm_nn, h_hess_bd⟩ := hgi_grad_growth
        have hgij_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖gradient' gi y j‖ ≤ C * (1 + ‖y‖^m) :=
          ⟨C_hess, m_hess, hC_pos, hm_nn, fun y => h_hess_bd j y⟩
        have h_deriv_cont : Continuous (fun z => gradient' gi z j) :=
          continuous_gradient'' j hgi_c2
        have h : ∀ y, gradient' (ornsteinUhlenbeck' n t gi) y j =
            ρ * ornsteinUhlenbeck' n t (fun z => gradient' gi z j) y := by
          intro y
          have h_formula := gradient_ornsteinUhlenbeck_poly gi t y ht hgi_c2 hgi_growth hgi_grad_growth j
          simp only [ornsteinUhlenbeck', gaussianNoiseOp] at h_formula ⊢
          have h_exp_sq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
            rw [← Real.exp_nat_mul, mul_comm]; ring_nf
          simp_rw [h_exp_sq] at h_formula ⊢
          exact h_formula
        have h_fn : (fun y => gradient' (ornsteinUhlenbeck' n t gi) y j) =
            fun y => ρ * ornsteinUhlenbeck' n t (fun z => gradient' gi z j) y := by
          ext y; exact h y
        rw [h_fn]
        exact continuous_const.mul (ornsteinUhlenbeck'_continuous_poly t _ h_deriv_cont hgij_growth)
      have hPtgi_c1 : ContDiff ℝ 1 (ornsteinUhlenbeck' n t gi) := by
        rw [contDiff_one_iff_fderiv]
        refine ⟨hPtgi_diff, ?_⟩
        -- fderiv is continuous because each gradient' component is continuous
        apply continuous_clm_apply.mpr
        intro v
        have h_eq : ∀ y, fderiv ℝ (ornsteinUhlenbeck' n t gi) y v =
            ∑ j, gradient' (ornsteinUhlenbeck' n t gi) y j * v j := by
          intro y
          have hPtgi_at_diff : DifferentiableAt ℝ (ornsteinUhlenbeck' n t gi) y := hPtgi_diff y
          have h_decomp : ∀ w : Fin n → ℝ, w = ∑ k : Fin n, w k • (Pi.single k (1 : ℝ) : Fin n → ℝ) := by
            intro w; ext l
            simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
            rw [Finset.sum_eq_single l]
            · simp only [ite_true, mul_one]
            · intro b _ hbl; simp only [Ne.symm hbl, ite_false, mul_zero]
            · intro hl; exact (hl (Finset.mem_univ l)).elim
          conv_lhs => rw [h_decomp v]
          rw [map_sum]
          congr 1; ext k
          rw [ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm]
          congr 1
          rw [← gradient_eq_fderiv k hPtgi_at_diff]
        simp only [h_eq]
        apply continuous_finsetSum
        intro j _
        exact (hPtgi_grad_cont j).mul continuous_const
      exact contDiff_const.mul hPtgi_c1
    -- Show ContDiff ℝ 2 by showing differentiable and fderiv is ContDiff ℝ 1
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
    refine ⟨hPt_diff, fun h => absurd h (by decide), ?_⟩
    -- fderiv is C¹ because fderiv (P_t g) y = ∑ i, gradient' (P_t g) y i • proj i
    have h_fderiv_eq : fderiv ℝ (ornsteinUhlenbeck' n t g) =
        fun y => ∑ i : Fin n, (gradient' (ornsteinUhlenbeck' n t g) y i) • ContinuousLinearMap.proj i := by
      ext y v
      simp only [_root_.sum_apply, smul_apply, ContinuousLinearMap.proj_apply]
      rw [← inner_gradient'_eq_fderiv _ hPt_c1]
      simp only [smul_eq_mul, mul_comm]
    rw [h_fderiv_eq]
    exact ContDiff.sum fun i _ => (hPt_c1_grad i).smul contDiff_const
end Gaussian
