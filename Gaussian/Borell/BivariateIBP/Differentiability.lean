import Gaussian.Borell.BivariateIBP.Measurability
import Gaussian.Borell.RtDeriv.GradientContinuity
import Gaussian.OU.ContDiff
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-!
# Differentiability of `v_t` and of the conditional-CDF arguments

Regularity of `v_t = Φ⁻¹ ∘ P_t f` (differentiable, `C¹`, and `C²` under the corresponding
hypotheses on `f`) and differentiability of `x ↦ Φ((v_t g(y) - ρ v_t f(x))/σ)` and its
`y`-analogue. These lemmas factor out the differentiability arguments shared by
`borell_IBP_term1` and `borell_IBP_term2`.

See also: `Gaussian.Borell.RtDeriv.Differentiability`,
`Gaussian.Borell.Common`, and `Gaussian.Borell.CommonAdvanced`.
-/

/-- A function with values in `[0, 1]` has polynomial growth, with `C = 1` and exponent `0`. -/
lemma bounded_has_poly_growth {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖^m) := by
  refine ⟨1, 0, one_pos, le_rfl, ?_⟩
  intro y
  have hfy := hf y
  have hnorm : ‖f y‖ ≤ 1 := by
    have hnonneg : 0 ≤ f y := hfy.1
    have hle : f y ≤ 1 := hfy.2
    have habs : |f y| = f y := abs_of_nonneg hnonneg
    simpa [Real.norm_eq_abs, habs] using hle
  calc
    ‖f y‖ ≤ 1 := hnorm
    _ ≤ 2 := by linarith
    _ = 1 * (1 + ‖y‖ ^ (0 : ℝ)) := by simp [Real.rpow_zero]; ring

/-- For `t > 0` and `f` of class `C²` with values in `(0, 1)` and polynomially bounded
gradient, `v_t t f = Φ⁻¹ ∘ P_t f` is differentiable. -/
lemma differentiable_v_t {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m)) :
    Differentiable ℝ (v_t t f) := by
  intro x
  have hf_meas : Measurable f := hf_smooth.continuous.measurable
  have hf_growth := bounded_has_poly_growth f hf
  have hPt_diff : DifferentiableAt ℝ (ornsteinUhlenbeck' n t f) x :=
    ornsteinUhlenbeck'_differentiable f t x ht hf_smooth hf_growth hf_grad_growth
  have hPt_pos : 0 < ornsteinUhlenbeck' n t f x :=
    ornsteinUhlenbeck'_pos (fun y => (hf_interior y).1) (fun y => (hf y).2) hf_meas
  have hPt_lt1 : ornsteinUhlenbeck' n t f x < 1 :=
    ornsteinUhlenbeck'_lt_one (fun y => (hf_interior y).2) (fun y => (hf y).1) hf_meas
  have h_quant_diff : DifferentiableAt ℝ stdNormalQuantile (ornsteinUhlenbeck' n t f x) :=
    (stdNormalQuantile_hasDerivAt hPt_pos hPt_lt1).differentiableAt
  change DifferentiableAt ℝ (stdNormalQuantile ∘ ornsteinUhlenbeck' n t f) x
  exact h_quant_diff.comp x hPt_diff

/-- For `t > 0` and `f` of class `C²` with values in `(0, 1)` and polynomially bounded
gradient, `v_t t f = Φ⁻¹ ∘ P_t f` is `C¹`. -/
lemma contDiff_v_t {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m)) :
    ContDiff ℝ 1 (v_t t f) := by
  -- v_t = Φ⁻¹ ∘ P_t f, where P_t f is C¹ with values in (0, 1) and Φ⁻¹ is smooth on (0, 1)
  have hf_meas : Measurable f := hf_smooth.continuous.measurable
  have hf_growth := bounded_has_poly_growth f hf
  -- P_t f is C¹
  have hPt_c1 : ContDiff ℝ 1 (ornsteinUhlenbeck' n t f) := by
    rw [contDiff_one_iff_fderiv]
    constructor
    · exact fun y => ornsteinUhlenbeck'_differentiable f t y ht hf_smooth hf_growth hf_grad_growth
    · -- Continuity of the fderiv, through the gradient formula
      apply continuous_clm_apply.mpr
      intro v
      have h_fderiv_eq : ∀ y, fderiv ℝ (ornsteinUhlenbeck' n t f) y v =
          ∑ j, gradient' (ornsteinUhlenbeck' n t f) y j * v j := by
        intro y
        have hPt_at_diff : DifferentiableAt ℝ (ornsteinUhlenbeck' n t f) y :=
          ornsteinUhlenbeck'_differentiable f t y ht hf_smooth hf_growth hf_grad_growth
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
        rw [← gradient_eq_fderiv k hPt_at_diff]
      simp only [h_fderiv_eq]
      apply continuous_finsetSum
      intro j _
      have hj_cont : Continuous (fun y => gradient' (ornsteinUhlenbeck' n t f) y j) := by
        exact gradient_ornsteinUhlenbeck'_continuous t ht f hf hf_smooth hf_grad_growth j
      exact hj_cont.mul (continuous_const (y := v j))
  -- P_t f takes values in (0, 1)
  have hPt_interior : ∀ x, 0 < ornsteinUhlenbeck' n t f x ∧ ornsteinUhlenbeck' n t f x < 1 := fun x =>
    ⟨ornsteinUhlenbeck'_pos (fun y => (hf_interior y).1) (fun y => (hf y).2) hf_meas,
     ornsteinUhlenbeck'_lt_one (fun y => (hf_interior y).2) (fun y => (hf y).1) hf_meas⟩
  -- Compose with Φ⁻¹
  have hv_def : v_t t f = stdNormalQuantile ∘ ornsteinUhlenbeck' n t f := by
    ext x; rfl
  rw [hv_def]
  rw [contDiff_one_iff_fderiv]
  constructor
  · -- Differentiability
    intro x
    have hPt_pos : 0 < ornsteinUhlenbeck' n t f x := (hPt_interior x).1
    have hPt_lt1 : ornsteinUhlenbeck' n t f x < 1 := (hPt_interior x).2
    have hq_diff : DifferentiableAt ℝ stdNormalQuantile (ornsteinUhlenbeck' n t f x) :=
      (stdNormalQuantile_hasDerivAt hPt_pos hPt_lt1).differentiableAt
    have hPt_diff : DifferentiableAt ℝ (ornsteinUhlenbeck' n t f) x :=
      hPt_c1.differentiable (by norm_num) x
    exact hq_diff.comp x hPt_diff
  · -- Continuity of fderiv
    apply continuous_clm_apply.mpr
    intro v
    -- Chain rule: fderiv (Φ⁻¹ ∘ P_t f) x v = (Φ⁻¹)'(P_t f x) · fderiv (P_t f) x v
    have h_eq : ∀ x, fderiv ℝ (stdNormalQuantile ∘ ornsteinUhlenbeck' n t f) x v =
        deriv stdNormalQuantile (ornsteinUhlenbeck' n t f x) * fderiv ℝ (ornsteinUhlenbeck' n t f) x v := by
      intro x
      have hPt_pos : 0 < ornsteinUhlenbeck' n t f x := (hPt_interior x).1
      have hPt_lt1 : ornsteinUhlenbeck' n t f x < 1 := (hPt_interior x).2
      have hq_diff : DifferentiableAt ℝ stdNormalQuantile (ornsteinUhlenbeck' n t f x) :=
        (stdNormalQuantile_hasDerivAt hPt_pos hPt_lt1).differentiableAt
      have hPt_diff : DifferentiableAt ℝ (ornsteinUhlenbeck' n t f) x :=
        hPt_c1.differentiable (by norm_num) x
      rw [fderiv_comp x hq_diff hPt_diff]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
      -- For ℝ → ℝ functions, fderiv ℝ f x = toSpanSingleton (deriv f x)
      rw [← toSpanSingleton_deriv]
      simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      ring
    simp only [h_eq]
    apply Continuous.mul
      (f := fun x => deriv stdNormalQuantile (ornsteinUhlenbeck' n t f x))
      (g := fun x => fderiv ℝ (ornsteinUhlenbeck' n t f) x v)
    · -- Continuity of (Φ⁻¹)' ∘ P_t f
      -- (Φ⁻¹)'(p) = 1 / φ(Φ⁻¹(p)) = √(2π) exp((Φ⁻¹(p))²/2)
      have h_deriv_eq : ∀ x, deriv stdNormalQuantile (ornsteinUhlenbeck' n t f x) =
          Real.sqrt (2 * Real.pi) * Real.exp ((stdNormalQuantile (ornsteinUhlenbeck' n t f x))^2 / 2) := by
        intro x
        exact stdNormalQuantile_deriv_eq (hPt_interior x).1 (hPt_interior x).2
      simp only [h_deriv_eq]
      apply Continuous.mul continuous_const
      -- exp ∘ (·²/2) ∘ stdNormalQuantile ∘ P_t f is continuous
      have hPt_cont : Continuous (ornsteinUhlenbeck' n t f) :=
        ornsteinUhlenbeck'_continuous_poly t f hf_smooth.continuous hf_growth
      have hQ_cont : Continuous (stdNormalQuantile ∘ ornsteinUhlenbeck' n t f) := by
        -- stdNormalQuantile is continuous at each point in (0,1), and P_t f maps into (0,1)
        rw [continuous_iff_continuousAt]
        intro y
        have h_at : ContinuousAt stdNormalQuantile (ornsteinUhlenbeck' n t f y) :=
          stdNormalQuantile_continuousAt (hPt_interior y).1 (hPt_interior y).2
        exact h_at.comp (hPt_cont.continuousAt)
      exact Real.continuous_exp.comp (hQ_cont.pow 2 |>.div_const 2)
    · -- Continuity of fderiv P_t f · v
      have hPt_fderiv_cont := hPt_c1.continuous_fderiv (by norm_num)
      exact hPt_fderiv_cont.clm_apply continuous_const

/-- For `t > 0` and `f` of class `C³` with values in `(0, 1)`, polynomially bounded gradient and
polynomially bounded Hessian, `v_t t f = Φ⁻¹ ∘ P_t f` is `C²`. -/
lemma contDiff_v_t_order2 {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (fun z => gradient' f z i) y j‖ ≤ C * (1 + ‖y‖^m)) :
    ContDiff ℝ 2 (v_t t f) := by
  -- v_t = Φ⁻¹ ∘ P_t f, where P_t f is C² (`ornsteinUhlenbeck'_contDiff`) and Φ⁻¹ is smooth
  -- on (0, 1)
  have hf_meas : Measurable f := hf_smooth.continuous.measurable
  have hf_growth := bounded_has_poly_growth f hf
  -- P_t f is C²
  have hPt_c2 : ContDiff ℝ 2 (ornsteinUhlenbeck' n t f) :=
    ornsteinUhlenbeck'_contDiff f t hf_smooth hf_growth hf_grad_growth hf_hess_growth
  -- P_t f takes values in (0, 1)
  have hPt_interior : ∀ x, 0 < ornsteinUhlenbeck' n t f x ∧ ornsteinUhlenbeck' n t f x < 1 := fun x =>
    ⟨ornsteinUhlenbeck'_pos (fun y => (hf_interior y).1) (fun y => (hf y).2) hf_meas,
     ornsteinUhlenbeck'_lt_one (fun y => (hf_interior y).2) (fun y => (hf y).1) hf_meas⟩
  have hv_def : v_t t f = stdNormalQuantile ∘ ornsteinUhlenbeck' n t f := by ext x; rfl
  rw [hv_def]
  -- C² means: differentiable, with C¹ fderiv (`contDiff_succ_iff_fderiv`)
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiff_succ_iff_fderiv]
  constructor
  · -- Differentiability of the composition
    intro x
    have hPt_pos : 0 < ornsteinUhlenbeck' n t f x := (hPt_interior x).1
    have hPt_lt1 : ornsteinUhlenbeck' n t f x < 1 := (hPt_interior x).2
    have hq_diff : DifferentiableAt ℝ stdNormalQuantile (ornsteinUhlenbeck' n t f x) :=
      (stdNormalQuantile_hasDerivAt hPt_pos hPt_lt1).differentiableAt
    have hPt_diff : DifferentiableAt ℝ (ornsteinUhlenbeck' n t f) x :=
      hPt_c2.differentiable (by decide) x
    exact hq_diff.comp x hPt_diff
  · -- The fderiv is C¹
    constructor
    · intro h_omega; exact absurd h_omega (WithTop.coe_ne_top (a := (1 : ℕ∞)))
    · -- Chain rule: fderiv (Φ⁻¹ ∘ P_t f) x = (Φ⁻¹)'(P_t f x) • fderiv (P_t f) x
      have hPt_c1 : ContDiff ℝ 1 (ornsteinUhlenbeck' n t f) := hPt_c2.of_le (by norm_num)
      have hfderiv_Pt_c1 : ContDiff ℝ 1 (fderiv ℝ (ornsteinUhlenbeck' n t f)) :=
        hPt_c2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      -- (Φ⁻¹)'(p) = √(2π) exp((Φ⁻¹(p))²/2)
      have h_fderiv_eq : ∀ x, fderiv ℝ (stdNormalQuantile ∘ ornsteinUhlenbeck' n t f) x =
          deriv stdNormalQuantile (ornsteinUhlenbeck' n t f x) •
            fderiv ℝ (ornsteinUhlenbeck' n t f) x := by
        intro x
        have hPt_pos : 0 < ornsteinUhlenbeck' n t f x := (hPt_interior x).1
        have hPt_lt1 : ornsteinUhlenbeck' n t f x < 1 := (hPt_interior x).2
        have hq_diff : DifferentiableAt ℝ stdNormalQuantile (ornsteinUhlenbeck' n t f x) :=
          (stdNormalQuantile_hasDerivAt hPt_pos hPt_lt1).differentiableAt
        have hPt_diff : DifferentiableAt ℝ (ornsteinUhlenbeck' n t f) x :=
          hPt_c2.differentiable (by decide) x
        rw [fderiv_comp x hq_diff hPt_diff, ← toSpanSingleton_deriv]
        ext v
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
          FunLike.coe_smul, Pi.smul_apply]
        ring
      -- x ↦ (Φ⁻¹)'(P_t f x) is C¹
      have h_cont_deriv : ContDiff ℝ 1 (fun x => deriv stdNormalQuantile (ornsteinUhlenbeck' n t f x)) := by
        have h_deriv_formula : ∀ x, deriv stdNormalQuantile (ornsteinUhlenbeck' n t f x) =
            Real.sqrt (2 * Real.pi) * Real.exp ((stdNormalQuantile (ornsteinUhlenbeck' n t f x))^2 / 2) := by
          intro x; exact stdNormalQuantile_deriv_eq (hPt_interior x).1 (hPt_interior x).2
        simp only [h_deriv_formula]
        apply ContDiff.mul contDiff_const
        apply Real.contDiff_exp.comp
        apply ContDiff.div_const
        -- x ↦ v_t(x)² is C¹, since v_t is C¹ (`contDiff_v_t`)
        have hv_c1 : ContDiff ℝ 1 (v_t t f) :=
          contDiff_v_t f t hf hf_interior ht (hf_smooth.of_le (by norm_num)) hf_grad_growth
        exact (hv_c1.pow 2)
      -- The fderiv (Φ⁻¹)'(P_t f x) • fderiv (P_t f) x is C¹
      have h_result : ContDiff ℝ 1 (fun x => deriv stdNormalQuantile (ornsteinUhlenbeck' n t f x) •
          fderiv ℝ (ornsteinUhlenbeck' n t f) x) :=
        h_cont_deriv.smul hfderiv_Pt_c1
      have hfun :
          fderiv ℝ (stdNormalQuantile ∘ ornsteinUhlenbeck' n t f) =
            fun x => deriv stdNormalQuantile (ornsteinUhlenbeck' n t f x) •
              fderiv ℝ (ornsteinUhlenbeck' n t f) x := by
        funext x
        exact h_fderiv_eq x
      rw [hfun]
      exact h_result


/-- For `|ρ| < 1`, `σ = √(1 - ρ²)` and `f` as in `differentiable_v_t`, the map
`x ↦ (v_t t g y - ρ · v_t t f x) / σ` is differentiable. -/
lemma differentiable_cdf_inner_arg_x {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (y : Fin n → ℝ) (x : Fin n → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hρ : |ρ| < 1) :
    let σ := Real.sqrt (1 - ρ^2)
    DifferentiableAt ℝ (fun x' => (v_t t g y - ρ * v_t t f x') / σ) x := by
  intro σ
  have hv_diff : DifferentiableAt ℝ (v_t t f) x := by
    have hf_meas : Measurable f := hf_smooth.continuous.measurable
    have hf_growth := bounded_has_poly_growth f hf
    have hPt_diff : DifferentiableAt ℝ (ornsteinUhlenbeck' n t f) x :=
      ornsteinUhlenbeck'_differentiable f t x ht hf_smooth hf_growth hf_grad_growth
    have hPt_pos : 0 < ornsteinUhlenbeck' n t f x :=
      ornsteinUhlenbeck'_pos (fun y => (hf_interior y).1) (fun y => (hf y).2) hf_meas
    have hPt_lt1 : ornsteinUhlenbeck' n t f x < 1 :=
      ornsteinUhlenbeck'_lt_one (fun y => (hf_interior y).2) (fun y => (hf y).1) hf_meas
    have h_quant_diff : DifferentiableAt ℝ stdNormalQuantile (ornsteinUhlenbeck' n t f x) :=
      (stdNormalQuantile_hasDerivAt hPt_pos hPt_lt1).differentiableAt
    change DifferentiableAt ℝ (stdNormalQuantile ∘ ornsteinUhlenbeck' n t f) x
    exact h_quant_diff.comp x hPt_diff
  have hconst : DifferentiableAt ℝ (fun _ : Fin n → ℝ => v_t t g y) x :=
    differentiableAt_const _
  have hmul : DifferentiableAt ℝ (fun x' => ρ * v_t t f x') x := hv_diff.const_mul ρ
  have h_sub : DifferentiableAt ℝ (fun x' => v_t t g y - ρ * v_t t f x') x := hconst.sub hmul
  have hσ_ne : σ ≠ 0 := by
    simp only [σ]
    apply ne_of_gt
    apply Real.sqrt_pos_of_pos
    have hρ_sq : ρ^2 < 1 := (sq_lt_one_iff_abs_lt_one ρ).mpr hρ
    linarith
  have h_as_smul : (fun x' => (v_t t g y - ρ * v_t t f x') / σ) =
      fun x' => σ⁻¹ * (v_t t g y - ρ * v_t t f x') := by ext x'; ring
  simpa [h_as_smul] using h_sub.const_mul σ⁻¹

/-- Under the hypotheses of `differentiable_cdf_inner_arg_x`,
`x ↦ Φ((v_t t g y - ρ · v_t t f x) / σ)` is differentiable. -/
lemma differentiable_cdf_of_v_t_x {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (y : Fin n → ℝ) (x : Fin n → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hρ : |ρ| < 1) :
    let σ := Real.sqrt (1 - ρ^2)
    DifferentiableAt ℝ (fun x' => stdNormalCDF ((v_t t g y - ρ * v_t t f x') / σ)) x := by
  intro σ
  have h_inner_diff := @differentiable_cdf_inner_arg_x n f g t ρ y x hf hf_interior ht hf_smooth
    hf_grad_growth hρ
  apply DifferentiableAt.comp
  · exact (stdNormalCDF_hasDerivAt _).differentiableAt
  · exact h_inner_diff

/-- For `|ρ| < 1`, `σ = √(1 - ρ²)` and `g` as in `differentiable_v_t`, the map
`y ↦ (v_t t g y - ρ · v_val) / σ` is differentiable. -/
lemma differentiable_cdf_inner_arg_y {n : ℕ} (g : (Fin n → ℝ) → ℝ) (t ρ v_val : ℝ)
    (y : Fin n → ℝ)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (ht : 0 < t)
    (hg_smooth : ContDiff ℝ 2 g)
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (hρ : |ρ| < 1) :
    let σ := Real.sqrt (1 - ρ^2)
    DifferentiableAt ℝ (fun y' => (v_t t g y' - ρ * v_val) / σ) y := by
  intro σ
  have hw_diff : DifferentiableAt ℝ (v_t t g) y := by
    have hg_meas : Measurable g := hg_smooth.continuous.measurable
    have hg_growth := bounded_has_poly_growth g hg
    have hPt_diff : DifferentiableAt ℝ (ornsteinUhlenbeck' n t g) y :=
      ornsteinUhlenbeck'_differentiable g t y ht hg_smooth hg_growth hg_grad_growth
    have hPt_pos : 0 < ornsteinUhlenbeck' n t g y :=
      ornsteinUhlenbeck'_pos (fun z => (hg_interior z).1) (fun z => (hg z).2) hg_meas
    have hPt_lt1 : ornsteinUhlenbeck' n t g y < 1 :=
      ornsteinUhlenbeck'_lt_one (fun z => (hg_interior z).2) (fun z => (hg z).1) hg_meas
    have h_quant_diff : DifferentiableAt ℝ stdNormalQuantile (ornsteinUhlenbeck' n t g y) :=
      (stdNormalQuantile_hasDerivAt hPt_pos hPt_lt1).differentiableAt
    change DifferentiableAt ℝ (stdNormalQuantile ∘ ornsteinUhlenbeck' n t g) y
    exact h_quant_diff.comp y hPt_diff
  have hconst : DifferentiableAt ℝ (fun _ : Fin n → ℝ => ρ * v_val) y :=
    differentiableAt_const _
  have h_sub : DifferentiableAt ℝ (fun y' => v_t t g y' - ρ * v_val) y := hw_diff.sub hconst
  have hσ_ne : σ ≠ 0 := by
    simp only [σ]
    apply ne_of_gt
    apply Real.sqrt_pos_of_pos
    have hρ_sq : ρ^2 < 1 := (sq_lt_one_iff_abs_lt_one ρ).mpr hρ
    linarith
  have h_as_smul : (fun y' => (v_t t g y' - ρ * v_val) / σ) =
      fun y' => σ⁻¹ * (v_t t g y' - ρ * v_val) := by ext y'; ring
  simpa [h_as_smul] using h_sub.const_mul σ⁻¹

/-- Under the hypotheses of `differentiable_cdf_inner_arg_y`,
`y ↦ Φ((v_t t g y - ρ · v_val) / σ)` is differentiable. -/
lemma differentiable_cdf_of_v_t_y {n : ℕ} (g : (Fin n → ℝ) → ℝ) (t ρ v_val : ℝ)
    (y : Fin n → ℝ)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (ht : 0 < t)
    (hg_smooth : ContDiff ℝ 2 g)
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (hρ : |ρ| < 1) :
    let σ := Real.sqrt (1 - ρ^2)
    DifferentiableAt ℝ (fun y' => stdNormalCDF ((v_t t g y' - ρ * v_val) / σ)) y := by
  intro σ
  have h_inner_diff := differentiable_cdf_inner_arg_y g t ρ v_val y hg hg_interior ht hg_smooth
    hg_grad_growth hρ
  apply DifferentiableAt.comp
  · exact (stdNormalCDF_hasDerivAt _).differentiableAt
  · exact h_inner_diff

end Gaussian
