import Gaussian.BakryLedoux.CoefficientIntegrated
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-!
# Fourth-order regularity of the Ornstein–Uhlenbeck semigroup

`ornsteinUhlenbeck'_contDiff` shows that `P_t g` is `C²` when `g` is `C³`. This file proves that
`P_t g` is `C⁴` when `g` is `C⁵` and `g` and its partial derivatives up to order four have
polynomial growth (`ornsteinUhlenbeck'_contDiff_higher`), by applying the gradient formula
`∂ᵢ(P_t g) = e^{-t} · P_t(∂ᵢ g)` twice, and transfers the result to `GaussianSpaceEuc n`
(`ornsteinUhlenbeckEuc_contDiff_higher`). The `C⁴` regularity is needed for the curvature
argument in `bobkov_velocity_integral_nonpos`.

The file also transfers the polynomial growth bound for the gradient of `P_t f` to
`GaussianSpaceEuc n` (`eGrad_ornsteinUhlenbeckEuc_polynomial_growth`).
-/

/-- The Ornstein–Uhlenbeck semigroup `P_t g` is `C⁴`, for every real `t`, when `g` is `C⁵` and `g`
and its partial derivatives up to order four have polynomial growth.

For `t > 0` the proof applies the gradient formula `∂ᵢ(P_t g) = e^{-t} · P_t(∂ᵢ g)` twice and
uses `ornsteinUhlenbeck'_contDiff` on the second partial derivatives `∂ⱼ∂ᵢ g`; for `t ≤ 0`,
`P_t g(x) = g(e^{-t} x)`. -/
lemma ornsteinUhlenbeck'_contDiff_higher {n : ℕ} (g : (Fin n → ℝ) → ℝ) (t : ℝ)
    (hg_smooth : ContDiff ℝ 5 g)
    (hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (fun z => gradient' g z i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hg_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (fun z => gradient' (fun w => gradient' g w i) z j) y k‖ ≤ C * (1 + ‖y‖^m))
    (hg_fourth_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k l y, ‖gradient' (fun z => gradient' (fun w => gradient' (fun v => gradient' g v i) w j) z k) y l‖ ≤ C * (1 + ‖y‖^m)) :
    ContDiff ℝ 4 (ornsteinUhlenbeck' n t g) := by
  -- The proof uses the gradient' formula: ∂ᵢ(P_t g) = e^{-t} · P_t(∂ᵢ g)
  -- Since ∂ᵢ g is C⁴ when g is C⁵, and P_t preserves smoothness with loss of 1 derivative,
  -- we get that ∂ᵢ(P_t g) is C³. Iterating, P_t g is C⁴.
  -- Case analysis on t: for t ≤ 0, the semigroup is just composition with scaling.
  by_cases ht : 0 < t
  case neg =>
    -- For t ≤ 0, P_t g(x) = g(e^{-t} · x) which is C⁴ when g is C⁵
    push Not at ht
    have hρ_ge_one : Real.exp (-t) ≥ 1 := Real.one_le_exp (by linarith : 0 ≤ -t)
    have hσ_zero : Real.sqrt (1 - (Real.exp (-t))^2) = 0 := by
      apply Real.sqrt_eq_zero'.mpr
      have h1 : 1 ≤ (Real.exp (-t))^2 := by
        rw [one_le_sq_iff_one_le_abs]
        simp only [abs_of_pos (Real.exp_pos _)]
        exact hρ_ge_one
      linarith
    have h_eq : ornsteinUhlenbeck' n t g = fun x => g (Real.exp (-t) • x) := by
      ext x
      unfold ornsteinUhlenbeck' gaussianNoiseOp
      simp only [hσ_zero, zero_mul, add_zero]
      have h_fn_eq : (fun i => Real.exp (-t) * x i) = Real.exp (-t) • x := by
        ext i; simp [Pi.smul_apply, smul_eq_mul]
      simp only [h_fn_eq, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    rw [h_eq]
    have h_smul : ContDiff ℝ 4 (fun (x : Fin n → ℝ) => Real.exp (-t) • x) := by
      change ContDiff ℝ 4 ((fun _ : Fin n → ℝ => Real.exp (-t)) •
        fun x : Fin n → ℝ => x)
      exact (contDiff_const (c := (Real.exp (-t) : ℝ))).smul contDiff_id
    exact (hg_smooth.of_le (by norm_num : (4 : WithTop ℕ∞) ≤ 5)).comp h_smul
  case pos =>
    -- For t > 0, iterate the gradient' formula: ∂ᵢ(P_t g) = ρ * P_t(∂ᵢ g)
    set ρ := Real.exp (-t) with hρ_def

    -- Each `∂ᵢ g` is `C⁴` with polynomially growing derivatives

    have hg_c4 : ContDiff ℝ 4 g := hg_smooth.of_le (by norm_num)
    have hg_c3 : ContDiff ℝ 3 g := hg_smooth.of_le (by norm_num)
    have hg_c2 : ContDiff ℝ 2 g := hg_smooth.of_le (by norm_num)
    have hg_diff : Differentiable ℝ g := hg_smooth.differentiable (by decide : (5 : WithTop ℕ∞) ≠ 0)

    have hgi_setup : ∀ i, ∃ (gi : (Fin n → ℝ) → ℝ),
        (gi = fun y => gradient' g y i) ∧
        ContDiff ℝ 4 gi ∧
        (∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖gi y‖ ≤ C * (1 + ‖y‖^m)) ∧
        (∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' gi y j‖ ≤ C * (1 + ‖y‖^m)) ∧
        (∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j k y, ‖gradient' (fun z => gradient' gi z j) y k‖ ≤ C * (1 + ‖y‖^m)) ∧
        (∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j k l y, ‖gradient' (fun z => gradient' (fun w => gradient' gi w j) z k) y l‖ ≤ C * (1 + ‖y‖^m)) := by
      intro i
      let gi : (Fin n → ℝ) → ℝ := fun y => gradient' g y i
      use gi, rfl
      have hfderiv_c4 : ContDiff ℝ 4 (fderiv ℝ g) := hg_smooth.fderiv_right (by norm_num : (4 : WithTop ℕ∞) + 1 ≤ 5)
      constructor
      · have h := hfderiv_c4.clm_apply (contDiff_const (c := Pi.single i 1))
        convert h using 1
        ext y; exact gradient_eq_fderiv i (hg_diff y)
      obtain ⟨C_grad, m_grad, hC_pos, hm_nn, h_grad_bd⟩ := hg_grad_growth
      obtain ⟨C_hess, m_hess, hC_hess_pos, hm_hess_nn, h_hess_bd⟩ := hg_hess_growth
      obtain ⟨C_third, m_third, hC_third_pos, hm_third_nn, h_third_bd⟩ := hg_third_growth
      obtain ⟨C_fourth, m_fourth, hC_fourth_pos, hm_fourth_nn, h_fourth_bd⟩ := hg_fourth_growth
      exact ⟨⟨C_grad, m_grad, hC_pos, hm_nn, fun y => h_grad_bd i y⟩,
             ⟨C_hess, m_hess, hC_hess_pos, hm_hess_nn, fun j y => h_hess_bd i j y⟩,
             ⟨C_third, m_third, hC_third_pos, hm_third_nn, fun j k y => h_third_bd i j k y⟩,
             ⟨C_fourth, m_fourth, hC_fourth_pos, hm_fourth_nn, fun j k l y => h_fourth_bd i j k l y⟩⟩

    -- The gradient formula `∂ᵢ(P_t g) = ρ * P_t(∂ᵢ g)`

    have h_grad_eq : ∀ i y, gradient' (ornsteinUhlenbeck' n t g) y i =
        ρ * ornsteinUhlenbeck' n t (fun z => gradient' g z i) y := by
      intro i y
      have h := gradient_ornsteinUhlenbeck_poly g t y ht hg_c2 hg_growth hg_grad_growth i
      simp only [hρ_def] at h ⊢
      have h_exp_sq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
        rw [← Real.exp_nat_mul, mul_comm]; ring_nf
      simp only [ornsteinUhlenbeck', gaussianNoiseOp, h_exp_sq]
      exact h

    -- `P_t(∂ᵢ g)` is `C³` for each `i`: apply `ornsteinUhlenbeck'_contDiff`
    -- (`C³ → C²`) on each `∂ⱼ∂ᵢ g`

    have hPtgi_c3 : ∀ i, ContDiff ℝ 3 (ornsteinUhlenbeck' n t (fun z => gradient' g z i)) := by
      intro i
      obtain ⟨gi, hgi_eq, hgi_c4, hgi_growth, hgi_grad_growth, hgi_hess_growth, hgi_third_growth⟩ := hgi_setup i

      have hgi_c3 : ContDiff ℝ 3 gi := hgi_c4.of_le (by norm_num)
      have hgi_c2 : ContDiff ℝ 2 gi := hgi_c4.of_le (by norm_num)
      have hgi_diff : Differentiable ℝ gi := hgi_c4.differentiable (by decide)

      have hgij_setup : ∀ j, ∃ (gij : (Fin n → ℝ) → ℝ),
          (gij = fun y => gradient' gi y j) ∧
          ContDiff ℝ 3 gij ∧
          (∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖gij y‖ ≤ C * (1 + ‖y‖^m)) ∧
          (∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ k y, ‖gradient' gij y k‖ ≤ C * (1 + ‖y‖^m)) ∧
          (∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ k l y, ‖gradient' (fun z => gradient' gij z k) y l‖ ≤ C * (1 + ‖y‖^m)) := by
        intro j
        let gij : (Fin n → ℝ) → ℝ := fun y => gradient' gi y j
        use gij, rfl
        have hfderiv_gi_c3 : ContDiff ℝ 3 (fderiv ℝ gi) := hgi_c4.fderiv_right (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4)
        constructor
        · have h := hfderiv_gi_c3.clm_apply (contDiff_const (c := Pi.single j 1))
          convert h using 1
          ext y; exact gradient_eq_fderiv j (hgi_diff y)
        obtain ⟨C_hess, m_hess, hC_hess, hm_hess, h_hess_bd⟩ := hgi_grad_growth
        obtain ⟨C_third, m_third, hC_third, hm_third, h_third_bd⟩ := hgi_hess_growth
        obtain ⟨C_fourth, m_fourth, hC_fourth, hm_fourth, h_fourth_bd⟩ := hgi_third_growth
        exact ⟨⟨C_hess, m_hess, hC_hess, hm_hess, fun y => h_hess_bd j y⟩,
               ⟨C_third, m_third, hC_third, hm_third, fun k y => h_third_bd j k y⟩,
               ⟨C_fourth, m_fourth, hC_fourth, hm_fourth, fun k l y => h_fourth_bd j k l y⟩⟩

      have hPtgij_c2 : ∀ j, ContDiff ℝ 2 (ornsteinUhlenbeck' n t (fun z => gradient' gi z j)) := by
        intro j
        obtain ⟨gij, hgij_eq, hgij_c3, hgij_growth, hgij_grad_growth, hgij_hess_growth⟩ := hgij_setup j
        have h_eq : (fun z => gradient' gi z j) = gij := by ext z; simp only [hgij_eq]
        rw [h_eq]
        exact ornsteinUhlenbeck'_contDiff gij t hgij_c3 hgij_growth hgij_grad_growth hgij_hess_growth

      have h_grad_gi_eq : ∀ j y, gradient' (ornsteinUhlenbeck' n t gi) y j =
          ρ * ornsteinUhlenbeck' n t (fun z => gradient' gi z j) y := by
        intro j y
        have h := gradient_ornsteinUhlenbeck_poly gi t y ht hgi_c2 hgi_growth hgi_grad_growth j
        simp only [hρ_def] at h ⊢
        have h_exp_sq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
          rw [← Real.exp_nat_mul, mul_comm]; ring_nf
        simp only [ornsteinUhlenbeck', gaussianNoiseOp, h_exp_sq]
        exact h

      have hPtgi_c2_grad : ∀ j, ContDiff ℝ 2 (fun y => gradient' (ornsteinUhlenbeck' n t gi) y j) := by
        intro j
        have h_fn_eq : (fun y => gradient' (ornsteinUhlenbeck' n t gi) y j) =
            fun y => ρ * ornsteinUhlenbeck' n t (fun z => gradient' gi z j) y := by
          ext y; exact h_grad_gi_eq j y
        rw [h_fn_eq]
        exact contDiff_const.mul (hPtgij_c2 j)

      have hPtgi_diff : Differentiable ℝ (ornsteinUhlenbeck' n t gi) := fun y =>
        ornsteinUhlenbeck'_differentiable gi t y ht hgi_c2 hgi_growth hgi_grad_growth

      have h_gi_eq : gi = fun z => gradient' g z i := hgi_eq
      have h_Pt_gi_eq : ornsteinUhlenbeck' n t gi = ornsteinUhlenbeck' n t (fun z => gradient' g z i) := by
        rw [h_gi_eq]

      -- `P_t gi` is `C³` by `contDiff_succ_iff_fderiv`
      rw [← h_Pt_gi_eq]
      rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num, contDiff_succ_iff_fderiv]
      refine ⟨hPtgi_diff, fun h => absurd h (by decide), ?_⟩
      have h_fderiv_eq : fderiv ℝ (ornsteinUhlenbeck' n t gi) =
          fun y => ∑ j : Fin n, (gradient' (ornsteinUhlenbeck' n t gi) y j) • ContinuousLinearMap.proj j := by
        ext y v
        simp only [_root_.sum_apply, smul_apply, ContinuousLinearMap.proj_apply]
        have hPtgi_c1 : ContDiff ℝ 1 (ornsteinUhlenbeck' n t gi) := by
          rw [contDiff_one_iff_fderiv]
          refine ⟨hPtgi_diff, ?_⟩
          apply continuous_clm_apply.mpr
          intro v'
          have h_sum : ∀ y, fderiv ℝ (ornsteinUhlenbeck' n t gi) y v' =
              ∑ k, gradient' (ornsteinUhlenbeck' n t gi) y k * v' k := by
            intro y'
            have h_decomp : ∀ w : Fin n → ℝ, w = ∑ k : Fin n, w k • (Pi.single k (1 : ℝ) : Fin n → ℝ) := by
              intro w; ext l
              simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
              rw [Finset.sum_eq_single l]
              · simp only [ite_true, mul_one]
              · intro b _ hbl; simp only [Ne.symm hbl, ite_false, mul_zero]
              · intro hl; exact (hl (Finset.mem_univ l)).elim
            conv_lhs => rw [h_decomp v']
            rw [map_sum]
            congr 1; ext k
            rw [ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm]
            congr 1
            rw [← gradient_eq_fderiv k (hPtgi_diff y')]
          simp only [h_sum]
          apply continuous_finsetSum
          intro k _
          have hPtgi_grad_cont : Continuous (fun y => gradient' (ornsteinUhlenbeck' n t gi) y k) := by
            have := (hPtgij_c2 k).continuous
            have h_fn : (fun y => gradient' (ornsteinUhlenbeck' n t gi) y k) =
                fun y => ρ * ornsteinUhlenbeck' n t (fun z => gradient' gi z k) y := by
              ext y; exact h_grad_gi_eq k y
            rw [h_fn]
            exact continuous_const.mul this
          exact hPtgi_grad_cont.mul continuous_const
        rw [← inner_gradient'_eq_fderiv _ hPtgi_c1]
        simp only [smul_eq_mul, mul_comm]
      rw [h_fderiv_eq]
      exact ContDiff.sum fun j _ => (hPtgi_c2_grad j).smul contDiff_const

    -- Each gradient component of `P_t g` is `C³`

    have hPt_c3_grad : ∀ i, ContDiff ℝ 3 (fun y => gradient' (ornsteinUhlenbeck' n t g) y i) := by
      intro i
      have h_fn_eq : (fun y => gradient' (ornsteinUhlenbeck' n t g) y i) =
          fun y => ρ * ornsteinUhlenbeck' n t (fun z => gradient' g z i) y := by
        ext y; exact h_grad_eq i y
      rw [h_fn_eq]
      exact contDiff_const.mul (hPtgi_c3 i)

    -- Hence `P_t g` is `C⁴`

    have hPt_diff : Differentiable ℝ (ornsteinUhlenbeck' n t g) := fun y =>
      ornsteinUhlenbeck'_differentiable g t y ht hg_c2 hg_growth hg_grad_growth

    rw [show (4 : WithTop ℕ∞) = 3 + 1 by norm_num, contDiff_succ_iff_fderiv]
    refine ⟨hPt_diff, fun h => absurd h (by decide), ?_⟩
    have hPt_c1 : ContDiff ℝ 1 (ornsteinUhlenbeck' n t g) := by
      rw [contDiff_one_iff_fderiv]
      refine ⟨hPt_diff, ?_⟩
      apply continuous_clm_apply.mpr
      intro v'
      have h_sum : ∀ y, fderiv ℝ (ornsteinUhlenbeck' n t g) y v' =
          ∑ k, gradient' (ornsteinUhlenbeck' n t g) y k * v' k := by
        intro y'
        have h_decomp : ∀ w : Fin n → ℝ, w = ∑ k : Fin n, w k • (Pi.single k (1 : ℝ) : Fin n → ℝ) := by
          intro w; ext l
          simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
          rw [Finset.sum_eq_single l]
          · simp only [ite_true, mul_one]
          · intro b _ hbl; simp only [Ne.symm hbl, ite_false, mul_zero]
          · intro hl; exact (hl (Finset.mem_univ l)).elim
        conv_lhs => rw [h_decomp v']
        rw [map_sum]
        congr 1; ext k
        rw [ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm]
        congr 1
        rw [← gradient_eq_fderiv k (hPt_diff y')]
      simp only [h_sum]
      apply continuous_finsetSum
      intro k _
      exact (hPt_c3_grad k).continuous.mul continuous_const

    have h_fderiv_eq : fderiv ℝ (ornsteinUhlenbeck' n t g) =
        fun y => ∑ i : Fin n, (gradient' (ornsteinUhlenbeck' n t g) y i) • ContinuousLinearMap.proj i := by
      ext y v
      simp only [_root_.sum_apply, smul_apply, ContinuousLinearMap.proj_apply]
      rw [← inner_gradient'_eq_fderiv _ hPt_c1]
      simp only [smul_eq_mul, mul_comm]
    rw [h_fderiv_eq]
    exact ContDiff.sum fun i _ => (hPt_c3_grad i).smul contDiff_const

/-- The Ornstein–Uhlenbeck semigroup `P_t f` on `GaussianSpaceEuc n` is `C⁴`, for every real `t`,
when `f` is `C⁵` and `f` and its partial derivatives `eGrad` up to order four have polynomial
growth.

This follows from `ornsteinUhlenbeck'_contDiff_higher` by translating through the linear
isomorphism between `GaussianSpaceEuc n` and `Fin n → ℝ`. -/
lemma ornsteinUhlenbeckEuc_contDiff_higher {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_smooth : ContDiff ℝ 5 f)
    (hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖eGrad (fun z => eGrad f z i) y j‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_fourth_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k l y, ‖eGrad (fun z => eGrad (fun w => eGrad (fun v => eGrad f v i) w j) z k) y l‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (t : ℝ) :
    ContDiff ℝ 4 (ornsteinUhlenbeckEuc n t f) := by
  -- `ornsteinUhlenbeckEuc n t f x = ornsteinUhlenbeck' n t g x.ofLp` with `g = f ∘ toLp`,
  -- and composition with the smooth map `ofLp` preserves `C⁴`.
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)

  have hg_smooth : ContDiff ℝ 5 g := hf_smooth.comp PiLp.contDiff_toLp

  -- Transfer the growth bounds through `toLp`
  have hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖^m) := by
    obtain ⟨C, m, hC, hm, hbound⟩ := hf_growth
    refine ⟨C, m, hC, hm, fun y => ?_⟩
    calc ‖g y‖ = ‖f (WithLp.toLp 2 y)‖ := rfl
      _ ≤ C * (1 + ‖(WithLp.toLp 2 y).ofLp‖^m) := hbound (WithLp.toLp 2 y)
      _ = C * (1 + ‖y‖^m) := by simp only

  have hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m) := by
    -- `gradient' g y i = eGrad f (toLp y) i` by unfolding `eGrad`
    obtain ⟨C, m, hC, hm, hbound⟩ := hf_grad_growth
    refine ⟨C, m, hC, hm, fun i y => ?_⟩
    have h_eq : gradient' g y i = eGrad f (WithLp.toLp 2 y) i := by
      simp only [eGrad, g]
    rw [h_eq]
    calc ‖eGrad f (WithLp.toLp 2 y) i‖ ≤ C * (1 + ‖(WithLp.toLp 2 y).ofLp‖^m) :=
           hbound i (WithLp.toLp 2 y)
      _ = C * (1 + ‖y‖^m) := by simp only

  have hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (fun z => gradient' g z i) y j‖ ≤ C * (1 + ‖y‖^m) := by
    -- `gradient' (fun z => gradient' g z i) y j = eGrad (fun w => eGrad f w i) (toLp y) j`
    obtain ⟨C, m, hC, hm, hbound⟩ := hf_hess_growth
    refine ⟨C, m, hC, hm, fun i j y => ?_⟩
    have h_eq : gradient' (fun z => gradient' g z i) y j =
        eGrad (fun w => eGrad f w i) (WithLp.toLp 2 y) j := by
      simp only [eGrad, g]
    rw [h_eq]
    calc ‖eGrad (fun w => eGrad f w i) (WithLp.toLp 2 y) j‖
        ≤ C * (1 + ‖(WithLp.toLp 2 y).ofLp‖^m) := hbound i j (WithLp.toLp 2 y)
      _ = C * (1 + ‖y‖^m) := by simp only

  have hg_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (fun z => gradient' (fun w => gradient' g w i) z j) y k‖ ≤ C * (1 + ‖y‖^m) := by
    obtain ⟨C, m, hC, hm, hbound⟩ := hf_third_growth
    refine ⟨C, m, hC, hm, fun i j k y => ?_⟩
    have h_eq : gradient' (fun z => gradient' (fun w => gradient' g w i) z j) y k =
        eGrad (fun z => eGrad (fun w => eGrad f w i) z j) (WithLp.toLp 2 y) k := by
      simp only [eGrad, g]
    rw [h_eq]
    calc ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) (WithLp.toLp 2 y) k‖
        ≤ C * (1 + ‖(WithLp.toLp 2 y).ofLp‖^m) := hbound i j k (WithLp.toLp 2 y)
      _ = C * (1 + ‖y‖^m) := by simp only

  have hg_fourth_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k l y, ‖gradient' (fun z => gradient' (fun w => gradient' (fun v => gradient' g v i) w j) z k) y l‖ ≤ C * (1 + ‖y‖^m) := by
    obtain ⟨C, m, hC, hm, hbound⟩ := hf_fourth_growth
    refine ⟨C, m, hC, hm, fun i j k l y => ?_⟩
    have h_eq : gradient' (fun z => gradient' (fun w => gradient' (fun v => gradient' g v i) w j) z k) y l =
        eGrad (fun z => eGrad (fun w => eGrad (fun v => eGrad f v i) w j) z k) (WithLp.toLp 2 y) l := by
      simp only [eGrad, g]
    rw [h_eq]
    calc ‖eGrad (fun z => eGrad (fun w => eGrad (fun v => eGrad f v i) w j) z k) (WithLp.toLp 2 y) l‖
        ≤ C * (1 + ‖(WithLp.toLp 2 y).ofLp‖^m) := hbound i j k l (WithLp.toLp 2 y)
      _ = C * (1 + ‖y‖^m) := by simp only

  have hPt_c4 : ContDiff ℝ 4 (ornsteinUhlenbeck' n t g) :=
    ornsteinUhlenbeck'_contDiff_higher g t hg_smooth hg_growth hg_grad_growth
      hg_hess_growth hg_third_growth hg_fourth_growth

  -- `ornsteinUhlenbeckEuc` is `ornsteinUhlenbeck'` composed with `ofLp`
  have h_ofLp_smooth : ContDiff ℝ 4 (WithLp.ofLp (p := 2) (V := Fin n → ℝ)) :=
    PiLp.contDiff_ofLp.of_le (withTopNatInf_le_top (4 : WithTop ℕ∞))

  have h_comp : ContDiff ℝ 4 (fun x : GaussianSpaceEuc n => ornsteinUhlenbeck' n t g x.ofLp) :=
    hPt_c4.comp h_ofLp_smooth

  change ContDiff ℝ 4 (fun x : GaussianSpaceEuc n => ornsteinUhlenbeck' n t g x.ofLp)
  exact h_comp

/-- Polynomial growth of the gradient of the Ornstein–Uhlenbeck semigroup on `GaussianSpaceEuc n`.

If `f` is `C²` with values in `[0, 1]`, `t > 0`, and `‖eGrad f y i‖ ≤ C (1 + ‖y.ofLp‖^m)` with
`C > 0`, `m ≥ 0`, then there is `C' > 1` with
`‖eGrad (ornsteinUhlenbeckEuc n t f) x i‖ ≤ C' (1 + ‖x.ofLp‖^m)`, with the same exponent `m`.

This is `gradient_ornsteinUhlenbeck'_polynomial_growth` transferred from `Fin n → ℝ`. -/
lemma eGrad_ornsteinUhlenbeckEuc_polynomial_growth {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_smooth : ContDiff ℝ 2 f)
    (t : ℝ) (ht : 0 < t)
    (C m : ℝ) (hC : 0 < C) (hm : 0 ≤ m)
    (hf_grad : ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖^m)) :
    ∃ C' : ℝ, 1 < C' ∧ ∀ i x, ‖eGrad (ornsteinUhlenbeckEuc n t f) x i‖ ≤ C' * (1 + ‖x.ofLp‖^m) := by
  -- Pass to the coordinate model `g = f ∘ toLp`
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)

  have hg_smooth : ContDiff ℝ 2 g := hf_smooth.comp PiLp.contDiff_toLp

  have hg_bounded : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := fun y => hf_range (WithLp.toLp 2 y)

  -- Transfer the gradient bounds: `gradient' g y i = eGrad f (toLp y) i`
  have hg_grad : ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m) := fun i y => by
    have h_eq : gradient' g y i = eGrad f (WithLp.toLp 2 y) i := by simp only [eGrad, g]
    rw [h_eq]
    calc ‖eGrad f (WithLp.toLp 2 y) i‖
        ≤ C * (1 + ‖(WithLp.toLp 2 y).ofLp‖^m) := hf_grad i (WithLp.toLp 2 y)
      _ = C * (1 + ‖y‖^m) := by simp only

  obtain ⟨C', hC'_gt_one, hC'_bound⟩ :=
    gradient_ornsteinUhlenbeck'_polynomial_growth t ht g hg_bounded hg_smooth C m hC hm hg_grad

  -- Translate back to `EuclideanSpace`
  refine ⟨C', hC'_gt_one, fun i x => ?_⟩

  have h_eq : eGrad (ornsteinUhlenbeckEuc n t f) x i = gradient' (ornsteinUhlenbeck' n t g) x.ofLp i := by
    simp only [eGrad, ornsteinUhlenbeckEuc, g]

  rw [h_eq]
  calc ‖gradient' (ornsteinUhlenbeck' n t g) x.ofLp i‖
      ≤ C' * (1 + ‖x.ofLp‖^m) := hC'_bound i x.ofLp




end Gaussian
