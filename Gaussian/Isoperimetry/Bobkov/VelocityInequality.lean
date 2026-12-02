import Gaussian.Isoperimetry.Bobkov.VelocityIntegral
import Gaussian.BakryLedoux.Integrability
import Gaussian.BakryLedoux.Growth.Term
import Gaussian.BakryLedoux.Growth.EHessOU
import Gaussian.BakryLedoux.Growth.EThirdDerivOU
import Gaussian.BakryLedoux.Growth.EFourthDerivOU
import Gaussian.BakryLedoux.Derivatives.IteratedThirdBound
import Gaussian.BakryLedoux.Derivatives.IteratedFourthBound
import Gaussian.BakryLedoux.Velocity
import Gaussian.OU.Range
open Finset

/-!
# The integrated velocity inequality in the semigroup proof of Bobkov's inequality

Let `u = P_t f` be the Ornstein–Uhlenbeck (OU) evolution of a smooth `f` with values in a
compact subinterval of `(0, 1)`, let `I = gaussianIsoProfile` be the Gaussian isoperimetric
profile, and let `W = 1 / √(I(u)² + ‖∇u‖²)`. The time derivative of the integrand
`√(I(u)² + ‖∇u‖²)` of Bobkov's functional is `bobkovVelocity f t · W`. This file proves
`velocity_weight_le_carreduChamp_ae`: `∫ bobkovVelocity f t · W dγ ≤ 0`, the Bakry–Ledoux
monotonicity step of the semigroup proof of Bobkov's inequality.

With `v = Φ⁻¹(u)`, the proof rewrites the integrand (`weighted_velocity_term_eq`), integrates by
parts (`weighted_velocity_ibp`), cancels the `Γ₂(u)` integrals (`integral_bakryLedouxGap_eq`,
`integral_carreduChampEuc_ouGenerator`), and concludes with the pointwise inequality
`quarter_gapCoeff1_mul_gammaGamma_le_gapCoeff2_mul_hessNormSq`.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- The integrated velocity inequality of the semigroup proof of Bobkov's inequality.

Let `t > 0` and let `f` be `C⁵` with `ε ≤ f ≤ 1 - ε` for some `0 < ε ≤ 1/2`, and with `f` and its
derivatives up to order four of polynomial growth. Let `u = P_t f` and
`W = 1 / √(I(u)² + ‖∇u‖²)` (set to `0` where the radicand vanishes). Then
`∫ bobkovVelocity f t · W dγ ≤ 0`.

The integrand has no pointwise sign; the `Γ₂` terms cancel only after integration. With
`v = Φ⁻¹(u)`:
- `Gaussian.weighted_velocity_term_eq` rewrites the integrand as
  `-(weightedQuantile v)·Lu + Γ(u,Lu)·W`;
- `Gaussian.weighted_velocity_ibp` turns the first integral into a carré-du-champ integral, and
  the result is `∫ Γ(u,Lu) - ∫ bakryLedouxGap u v W`;
- `Gaussian.integral_bakryLedouxGap_eq` and `Gaussian.integral_carreduChampEuc_ouGenerator`
  cancel `∫ Γ₂(u)`, leaving the deficit integral
  `∫ [(1/4)*gapCoeff1*Γ(Γv) - gapCoeff2*‖Hess v‖²]` (`velocity_weight_integral_eq_deficit`);
- the deficit integrand is pointwise nonpositive by
  `Gaussian.quarter_gapCoeff1_mul_gammaGamma_le_gapCoeff2_mul_hessNormSq`. -/
lemma velocity_weight_le_carreduChamp_ae {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    -- `f` stays uniformly away from `0` and `1`; this bounds `v = Φ⁻¹(u)` and `W`.
    (hf_uniform_interior : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε)
    (hf_smooth : ContDiff ℝ 5 f)
    (t : ℝ) (ht : 0 < t)
    (hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖eGrad (fun z => eGrad f z i) y j‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_fourth_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k l y, ‖eGrad (fun z => eGrad (fun w => eGrad (fun v => eGrad f v i) w j) z k) y l‖ ≤
        C * (1 + ‖y.ofLp‖^m)) :
    let u := ornsteinUhlenbeckEuc n t f
    let velocity := fun x => bobkovVelocity f t x
    let weight := fun x =>
      let I := gaussianIsoProfile (u x)
      let gradNorm := eGradNorm u x
      if I^2 + gradNorm^2 > 0 then 1 / Real.sqrt (I^2 + gradNorm^2) else 0
    ∫ x, velocity x * weight x ∂gaussianMeasureEuc n ≤ 0 := by
  intro u velocity weight

  -- `v = Φ⁻¹(u)`
  let v := fun x => stdNormalQuantile (u x)

  -- Smoothness of `u = P_t f`
  have hu_smooth : ContDiff ℝ 4 u :=
    ornsteinUhlenbeckEuc_contDiff_higher f hf_smooth hf_growth hf_grad_growth
      hf_hess_growth hf_third_growth hf_fourth_growth t


  -- Polynomial growth of `u` and of its derivatives up to order four
  have hu_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖u x‖ ≤ C * (1 + ‖x‖^m) := by
    -- `0 ≤ u ≤ 1` since `0 ≤ f ≤ 1`, so `‖u x‖ ≤ 1 * (1 + ‖x‖^0)`.
    refine ⟨1, 0, one_pos, le_refl 0, fun x => ?_⟩
    simp only [u, ornsteinUhlenbeckEuc]
    let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
    have hg_range : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := fun y => hf_range (WithLp.toLp 2 y)
    have hg_01 := ornsteinUhlenbeck'_range_01 g hg_range t x.ofLp
    rw [Real.norm_eq_abs, abs_of_nonneg hg_01.1]
    have h1 : ‖x‖ ^ (0 : ℝ) = 1 := Real.rpow_zero ‖x‖
    calc ornsteinUhlenbeck' n t g x.ofLp ≤ 1 := hg_01.2
      _ ≤ 1 * (1 + 1) := by norm_num
      _ = 1 * (1 + ‖x‖ ^ (0 : ℝ)) := by rw [h1]

  have hu_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖fderiv ℝ u x‖ ≤ C * (1 + ‖x‖^m) := by
    -- Coordinatewise gradient bounds for `u`, then the operator-norm bound.
    obtain ⟨Cf, mf, hCf, hmf, hf_grad_bd⟩ := hf_grad_growth
    have hf_range01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x =>
      ⟨le_of_lt (hf_interior x).1, le_of_lt (hf_interior x).2⟩
    have hf_c2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
    obtain ⟨Cu, hCu_gt_one, hu_egrad_bd⟩ := eGrad_ornsteinUhlenbeckEuc_polynomial_growth f
      hf_range01 hf_c2 t ht Cf mf hCf hmf hf_grad_bd
    have hCu_pos : 0 < Cu := lt_trans zero_lt_one hCu_gt_one
    -- Pass from the sup norm `‖x.ofLp‖` to the Euclidean norm `‖x‖`.
    have h_egrad_bound : ∀ x k, |eGrad u x k| ≤ Cu * (1 + ‖x‖^mf) := fun x k => by
      have h := hu_egrad_bd k x
      rw [Real.norm_eq_abs] at h
      calc |eGrad u x k| ≤ Cu * (1 + ‖x.ofLp‖^mf) := h
        _ ≤ Cu * (1 + ‖x‖^mf) := polyGrowth_upgrade_ofLp x (le_of_lt hCu_pos) hmf
    have hu_diff : ∀ x, DifferentiableAt ℝ u x :=
      fun x => (hu_smooth.differentiable (by decide : (4 : WithTop ℕ∞) ≠ 0)).differentiableAt
    exact fderiv_polynomial_growth_of_components u hu_diff Cu mf hCu_pos hmf h_egrad_bound

  have hu_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (1 + ‖x‖^m) := by
    -- Entrywise Hessian bounds for `u`, then the bound on `iteratedFDeriv ℝ 2 u`.
    obtain ⟨Cf, mf, hCf, hmf, hf_grad⟩ := hf_grad_growth
    obtain ⟨Ch, mh, hCh, hmh, hf_hess⟩ := hf_hess_growth
    have hf_range01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x =>
      ⟨le_of_lt (hf_interior x).1, le_of_lt (hf_interior x).2⟩
    have hf_c3 : ContDiff ℝ 3 f := hf_smooth.of_le (by norm_num)
    have hf_grad_growth' : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖^m) :=
      ⟨Cf, mf, hCf, hmf, hf_grad⟩
    obtain ⟨C', hC'_pos, hu_hess_bound⟩ := eHess_ornsteinUhlenbeckEuc_polynomial_growth f
      hf_range01 hf_c3 t ht hf_grad_growth' Ch mh hCh hmh hf_hess
    refine ⟨↑n * C' + 1, mh, by positivity, hmh, ?_⟩
    intro x
    have hu_c2 : ContDiff ℝ 2 u := hu_smooth.of_le (by norm_num)
    have h_eHess_bound : ∀ i j, |eHess u x i j| ≤ C' * (1 + ‖x.ofLp‖^mh) := fun i j => by
      simp only [eHess, u]
      calc |eGrad (fun z => eGrad (ornsteinUhlenbeckEuc n t f) z i) x j|
          = ‖eGrad (fun z => eGrad (ornsteinUhlenbeckEuc n t f) z i) x j‖ := (Real.norm_eq_abs _).symm
        _ ≤ C' * (1 + ‖x.ofLp‖^mh) := hu_hess_bound i j x
    calc ‖iteratedFDeriv ℝ 2 u x‖
        ≤ n * (C' * (1 + ‖x.ofLp‖^mh)) := iteratedFDeriv_2_le_n_mul_max_eHess u hu_c2 x
            (C' * (1 + ‖x.ofLp‖^mh)) (by positivity) h_eHess_bound
      _ ≤ n * (C' * (1 + ‖x‖^mh)) := mul_le_mul_of_nonneg_left
            (polyGrowth_upgrade_ofLp x (le_of_lt hC'_pos) hmh) (Nat.cast_nonneg n)
      _ = ↑n * C' * (1 + ‖x‖^mh) := by ring
      _ ≤ (↑n * C' + 1) * (1 + ‖x‖^mh) := by nlinarith [Real.rpow_nonneg (norm_nonneg x) mh]

  have hu_iteratedFDeriv3_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ 3 u x‖ ≤ C * (1 + ‖x‖^m) := by
    obtain ⟨C3, m3, hC3, hm3, hf_third⟩ := hf_third_growth
    have hf_range01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x =>
      ⟨le_of_lt (hf_interior x).1, le_of_lt (hf_interior x).2⟩
    have hf_growth_ex : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y.ofLp‖^m) := by
      refine ⟨1, 0, one_pos, le_refl 0, fun y => ?_⟩
      have h := (hf_range01 y).2
      simp only [Real.rpow_zero, one_mul]
      calc ‖f y‖ = |f y| := Real.norm_eq_abs _
        _ = f y := abs_of_nonneg (hf_range01 y).1
        _ ≤ 1 := h
        _ ≤ 1 + 1 := by linarith
    have hf_third_growth' : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j k y, ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤ C * (1 + ‖y.ofLp‖^m) :=
      ⟨C3, m3, hC3, hm3, hf_third⟩
    obtain ⟨C', hC'_pos, hu_third_bound⟩ := eThirdDeriv_ornsteinUhlenbeckEuc_polynomial_growth f
      hf_range01 hf_smooth t ht hf_growth_ex hf_grad_growth hf_hess_growth hf_third_growth' hf_fourth_growth
      C3 m3 hC3 hm3 hf_third
    refine ⟨↑n^2 * C' + 1, m3, by positivity, hm3, ?_⟩
    intro x
    have hu_c3 : ContDiff ℝ 3 u := hu_smooth.of_le (by norm_num)
    have h_eThird_bound : ∀ i j k, |eThirdDeriv u x i j k| ≤ C' * (1 + ‖x.ofLp‖^m3) := fun i j k => by
      simp only [u]
      exact hu_third_bound i j k x
    calc ‖iteratedFDeriv ℝ 3 u x‖
        ≤ n^2 * (C' * (1 + ‖x.ofLp‖^m3)) := iteratedFDeriv_3_le_n_sq_mul_max_eThirdDeriv u hu_c3 x
            (C' * (1 + ‖x.ofLp‖^m3)) (by positivity) h_eThird_bound
      _ ≤ n^2 * (C' * (1 + ‖x‖^m3)) := mul_le_mul_of_nonneg_left
            (polyGrowth_upgrade_ofLp x (le_of_lt hC'_pos) hm3) (by positivity)
      _ = ↑n^2 * C' * (1 + ‖x‖^m3) := by ring
      _ ≤ (↑n^2 * C' + 1) * (1 + ‖x‖^m3) := by nlinarith [Real.rpow_nonneg (norm_nonneg x) m3]

  have hu_iteratedFDeriv4_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ 4 u x‖ ≤ C * (1 + ‖x‖^m) := by
    obtain ⟨C4, m4, hC4, hm4, hf_fourth⟩ := hf_fourth_growth
    have hf_range01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x =>
      ⟨le_of_lt (hf_interior x).1, le_of_lt (hf_interior x).2⟩
    have hf_third_growth' : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j k y, ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤ C * (1 + ‖y.ofLp‖^m) :=
      hf_third_growth
    obtain ⟨C', hC'_pos, hu_fourth_bound⟩ := eFourthDeriv_ornsteinUhlenbeckEuc_polynomial_growth f
      hf_range01 hf_smooth t ht hf_grad_growth hf_hess_growth hf_third_growth'
      C4 m4 hC4 hm4 hf_fourth
    refine ⟨↑n^3 * C' + 1, m4, by positivity, hm4, ?_⟩
    intro x
    have hu_c4 : ContDiff ℝ 4 u := hu_smooth
    have h_eFourth_bound : ∀ i j k l, |eFourthDeriv u x i j k l| ≤ C' * (1 + ‖x.ofLp‖^m4) := fun i j k l => by
      simp only [u]
      exact hu_fourth_bound i j k l x
    calc ‖iteratedFDeriv ℝ 4 u x‖
        ≤ n^3 * (C' * (1 + ‖x.ofLp‖^m4)) := iteratedFDeriv_4_le_n_cubed_mul_max_eFourthDeriv u hu_c4 x
            (C' * (1 + ‖x.ofLp‖^m4)) (by positivity) h_eFourth_bound
      _ ≤ n^3 * (C' * (1 + ‖x‖^m4)) := mul_le_mul_of_nonneg_left
            (polyGrowth_upgrade_ofLp x (le_of_lt hC'_pos) hm4) (by positivity)
      _ = ↑n^3 * C' * (1 + ‖x‖^m4) := by ring
      _ ≤ (↑n^3 * C' + 1) * (1 + ‖x‖^m4) := by nlinarith [Real.rpow_nonneg (norm_nonneg x) m4]

  have hu_deriv_growth : ∀ k : ℕ, k ≤ 4 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ C * (1 + ‖x‖^m) := by
    intro k hk
    interval_cases k
    · obtain ⟨C, m, hC, hm, hbd⟩ := hu_growth
      refine ⟨C, m, hC, hm, fun x => ?_⟩
      rw [norm_iteratedFDeriv_zero]
      exact hbd x
    · obtain ⟨C, m, hC, hm, hbd⟩ := hu_grad_growth
      refine ⟨C, m, hC, hm, fun x => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv (f := u) (n := 0), norm_iteratedFDeriv_zero]
      exact hbd x
    · exact hu_hess_growth
    · exact hu_iteratedFDeriv3_growth
    · exact hu_iteratedFDeriv4_growth

  -- `0 < u < 1`, since `0 < f < 1`
  have hu_interior : ∀ x, 0 < u x ∧ u x < 1 := fun x => by
    simp only [u, ornsteinUhlenbeckEuc]
    set g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y) with hg_def
    have hg_pos : ∀ y, 0 < g y := fun y => (hf_interior (WithLp.toLp 2 y)).1
    have hg_lt : ∀ y, g y < 1 := fun y => (hf_interior (WithLp.toLp 2 y)).2
    have hg_nonneg : ∀ y, 0 ≤ g y := fun y => le_of_lt (hg_pos y)
    have hg_le : ∀ y, g y ≤ 1 := fun y => le_of_lt (hg_lt y)
    have hg_meas : Measurable g := by
      have h_toLp_meas : Measurable (WithLp.toLp (p := 2) (V := Fin n → ℝ)) := by
        apply Continuous.measurable
        exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.continuous
      exact hf_smooth.continuous.measurable.comp h_toLp_meas
    constructor
    · exact ornsteinUhlenbeck'_pos hg_pos hg_le hg_meas
    · exact ornsteinUhlenbeck'_lt_one hg_lt hg_nonneg hg_meas

  -- `v = Φ⁻¹ ∘ u` is `C³`, since `Φ⁻¹` is smooth on `(0, 1)`
  have hv_smooth : ContDiff ℝ 3 v := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hux_mem : u x ∈ Set.Ioo (0 : ℝ) 1 := ⟨(hu_interior x).1, (hu_interior x).2⟩
    have hq_at : ContDiffAt ℝ 3 stdNormalQuantile (u x) := stdNormalQuantile_contDiffAt hux_mem 3
    have hu_at : ContDiffAt ℝ 3 u x := hu_smooth.contDiffAt.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
    exact hq_at.comp x hu_at

  -- Polynomial growth of `v` and of its first two derivatives

  -- `ε ≤ u ≤ 1 - ε`, since `P_t` averages `f` against a Gaussian
  obtain ⟨ε, hε, hε_half, hf_uni⟩ := hf_uniform_interior
  have hu_uniform_interior : ∀ x, ε ≤ u x ∧ u x ≤ 1 - ε := fun x => by
    simp only [u, ornsteinUhlenbeckEuc]
    set g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y) with hg_def
    have hg_uni : ∀ y, ε ≤ g y ∧ g y ≤ 1 - ε := fun y => hf_uni (WithLp.toLp 2 y)
    have hf_meas : Measurable g := hf_smooth.continuous.measurable.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.continuous.measurable
    exact ornsteinUhlenbeck'_uniform_interior_preserving t g ε hε hg_uni hf_meas x.ofLp

  have hv_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖v x‖ ≤ C * (1 + ‖x‖^m) :=
    stdNormalQuantile_comp_polynomial_growth u ε hε hε_half hu_uniform_interior

  have hv_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖fderiv ℝ v x‖ ≤ C * (1 + ‖x‖^m) :=
    stdNormalQuantile_comp_fderiv_polynomial_growth u hu_smooth ε hε hε_half
      hu_uniform_interior hu_grad_growth

  have hv_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ 2 v x‖ ≤ C * (1 + ‖x‖^m) :=
    stdNormalQuantile_comp_hess_polynomial_growth u hu_smooth ε hε hε_half
      hu_uniform_interior hu_grad_growth hu_hess_growth


  -- `bobkovVelocity = I(u)·(-v)·Lu + Γ(u, Lu)`, since `I'(u) = -Φ⁻¹(u)`
  have h_velocity_decomp : ∀ x, velocity x =
      gaussianIsoProfile (u x) * (-v x) * ouGeneratorEuc u x +
      carreduChampEuc u (ouGeneratorEuc u) x := fun x => by
    simp only [velocity, bobkovVelocity, u, v]
    rfl

  -- The weight factor W = 1/√(I² + |∇u|²) is non-negative
  have h_weight_nonneg : ∀ x, 0 ≤ weight x := fun x => by
    simp only [weight]
    split_ifs with h
    · apply div_nonneg one_pos.le (Real.sqrt_nonneg _)
    · exact le_refl 0

  -- `I(u)·(-v)·Lu·W = -(weightedQuantile v)·Lu`, where
  -- `weightedQuantile v = v / √(1 + ‖∇v‖²)` (`weighted_velocity_term_eq`)
  have h_weighted_term :
      ∀ x,
        gaussianIsoProfile (u x) * (-v x) * ouGeneratorEuc u x * weight x =
          -(weightedQuantile v x) * ouGeneratorEuc u x := fun x => by
    simp only [weight]
    split_ifs with h
    · -- Case: I² + |∇u|² > 0
      have hu_int_x := hu_interior x
      -- Rewrite the `gradNorm` term in `weight` into the sum-of-squares form used by
      -- `weighted_velocity_term_eq`.
      set gradNorm_sq : ℝ := ∑ i : Fin n, (eGrad u x i)^2
      have hgradNorm_sq_nonneg : 0 ≤ gradNorm_sq :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hgradNorm_sq : (eGradNorm u x)^2 = gradNorm_sq := by
        simpa [eGradNorm, gradNorm_sq] using (Real.sq_sqrt hgradNorm_sq_nonneg)
      have h_pos' : (gaussianIsoProfile (u x))^2 + gradNorm_sq > 0 := by
        simpa [hgradNorm_sq, gradNorm_sq] using h
      have hwvt :=
        weighted_velocity_term_eq (n := n) (f := f) (t := t) (x := x)
          hf_smooth hf_growth hf_grad_growth hf_hess_growth hf_third_growth hf_fourth_growth
          hu_int_x
      have hwvt' :
          gaussianIsoProfile (u x) * (-v x) * ouGeneratorEuc u x *
              (1 / Real.sqrt ((gaussianIsoProfile (u x))^2 + gradNorm_sq)) =
            -v x * ouGeneratorEuc u x / Real.sqrt (1 + ∑ i : Fin n, (eGrad v x i)^2) := by
        -- `weighted_velocity_term_eq` is stated with `W := if ... then ... else 0`
        simpa [u, v, gradNorm_sq, ite_eq_left h_pos'] using hwvt
      -- `weightedQuantile v x = v x / sqrt (1 + ∑ i, (eGrad v x i)^2)`.
      have h_wq :
          -(weightedQuantile v x) * ouGeneratorEuc u x =
            -v x * ouGeneratorEuc u x / Real.sqrt (1 + ∑ i : Fin n, (eGrad v x i)^2) := by
        simp only [weightedQuantile, div_eq_mul_inv, neg_mul]
        ring
      simpa [hgradNorm_sq, h_wq, gradNorm_sq, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
        using hwvt'
    · -- Case: I² + |∇u|² = 0 (degenerate, weight = 0)
      -- This case cannot occur: `I(u x) > 0` for `u x ∈ (0,1)`.
      have hu_int_x := hu_interior x
      have hI_pos : gaussianIsoProfile (u x) > 0 := by
        have hu_mem : u x ∈ Set.Ioo 0 1 := ⟨hu_int_x.1, hu_int_x.2⟩
        rw [gaussianIsoProfile_of_mem_Ioo hu_mem]
        exact stdNormalPDF_pos _
      have h_sum_pos :
          (gaussianIsoProfile (u x))^2 + (eGradNorm u x)^2 > 0 := by
        have hI_sq_pos : (gaussianIsoProfile (u x))^2 > 0 := sq_pos_of_pos hI_pos
        have h_grad_sq_nonneg : 0 ≤ (eGradNorm u x)^2 := sq_nonneg _
        linarith
      exact absurd h_sum_pos (not_lt.mpr (le_of_not_gt h))

  -- Integration by parts: `∫ (weightedQuantile v)·Lu dγ = -∫ Γ(weightedQuantile v, u) dγ`
  have hu_c2 : ContDiff ℝ 2 u := hu_smooth.of_le (by norm_num)

  have h_ibp := weighted_velocity_ibp u v hv_smooth hu_c2
    hv_growth hv_grad_growth hv_hess_growth hu_growth hu_grad_growth hu_hess_growth


  -- The radicand `I(u)² + ‖∇u‖²` is positive, since `I(u) > 0` on `(0, 1)`.

  have h_weight_pos : ∀ x, (gaussianIsoProfile (u x))^2 + (eGradNorm u x)^2 > 0 := fun x => by
    have hu_int_x := hu_interior x
    have hI_pos : gaussianIsoProfile (u x) > 0 := by
      have hu_mem : u x ∈ Set.Ioo 0 1 := ⟨hu_int_x.1, hu_int_x.2⟩
      rw [gaussianIsoProfile_of_mem_Ioo hu_mem]
      exact stdNormalPDF_pos _
    have hI_sq_pos : (gaussianIsoProfile (u x))^2 > 0 := sq_pos_of_pos hI_pos
    have h_grad_sq_nonneg : 0 ≤ (eGradNorm u x)^2 := sq_nonneg _
    linarith

  have h_weight_eq : ∀ x, weight x = 1 / Real.sqrt ((gaussianIsoProfile (u x))^2 + (eGradNorm u x)^2) :=
    fun x => by simp only [weight]; rw [ite_eq_left (h_weight_pos x)]

  -- `0 ≤ W ≤ 1 / I(u)`. (The bound `W ≤ 1` fails in general: `I(u)² + ‖∇u‖² < 1` is
  -- possible, e.g. for `u ≈ 1/2` with small gradient.)
  have h_weight_nonneg : ∀ x, 0 ≤ weight x := fun x => by
    rw [h_weight_eq]
    apply div_nonneg one_pos.le (Real.sqrt_nonneg _)

  have h_weight_le_inv_I : ∀ x, weight x ≤ 1 / gaussianIsoProfile (u x) := fun x => by
    rw [h_weight_eq]
    have hu_int_x := hu_interior x
    have hu_mem : u x ∈ Set.Ioo 0 1 := ⟨hu_int_x.1, hu_int_x.2⟩
    have hI_pos : 0 < gaussianIsoProfile (u x) := by
      rw [gaussianIsoProfile_of_mem_Ioo hu_mem]
      exact stdNormalPDF_pos _
    have hI_nonneg : 0 ≤ gaussianIsoProfile (u x) := le_of_lt hI_pos
    have h_le_sqrt : gaussianIsoProfile (u x) ≤
        Real.sqrt (gaussianIsoProfile (u x) ^ 2 + eGradNorm u x ^ 2) := by
      have hsq_le :
          gaussianIsoProfile (u x) ^ 2 ≤ gaussianIsoProfile (u x) ^ 2 + eGradNorm u x ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      have hsqrt_le := Real.sqrt_le_sqrt hsq_le
      -- `sqrt(I^2) = |I| = I` since `I ≥ 0`.
      simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg hI_nonneg] using hsqrt_le
      -- If `0 < I ≤ sqrt(...)`, then `1/sqrt(...) ≤ 1/I`.
    exact one_div_le_one_div_of_le hI_pos h_le_sqrt

  -- `∇u = φ(v) ∇v`, by the chain rule for `v = Φ⁻¹ ∘ u` and `(Φ⁻¹)'(u) = 1/φ(v)`

  have h_egrad_rel : ∀ x i, eGrad u x i = stdNormalPDF (v x) * eGrad v x i := fun x i => by
    have hu_int_x := hu_interior x
    have hu_mem : u x ∈ Set.Ioo 0 1 := ⟨hu_int_x.1, hu_int_x.2⟩
    have hv_eq : v x = stdNormalQuantile (u x) := rfl
    have hφ_pos : stdNormalPDF (v x) > 0 := stdNormalPDF_pos (v x)
    have hφ_ne : stdNormalPDF (v x) ≠ 0 := ne_of_gt hφ_pos

    -- deriv stdNormalQuantile (u x) = 1/φ(v x)
    have hderiv_quant : deriv stdNormalQuantile (u x) =
        Real.sqrt (2 * Real.pi) * Real.exp ((v x)^2 / 2) :=
      stdNormalQuantile_deriv_eq hu_int_x.1 hu_int_x.2
    have hderiv_eq_inv : deriv stdNormalQuantile (u x) = 1 / stdNormalPDF (v x) := by
      rw [hderiv_quant]
      simp only [stdNormalPDF]
      rw [one_div, inv_eq_one_div]
      field_simp
      rw [← Real.exp_add]
      norm_num

    -- Chain rule: eGrad v = (1/φ(v)) * eGrad u
    have hu_c1 : ContDiff ℝ 1 u := hu_smooth.of_le (by norm_num)
    have hquant_diffAt : DifferentiableAt ℝ stdNormalQuantile (u x) :=
      (stdNormalQuantile_contDiffAt hu_mem 1).differentiableAt (by simp)
    have h_toLp_smooth : ContDiff ℝ ⊤ (WithLp.toLp (p := 2) (V := Fin n → ℝ)) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff
    have hg_c1 : ContDiff ℝ 1 (fun y : Fin n → ℝ => u (WithLp.toLp 2 y)) :=
      hu_c1.comp (h_toLp_smooth.of_le (by
        -- `WithTop ℕ∞` has `Top` but no `OrderTop`, so `le_top` doesn't elaborate here.
        have hlt : ((↑(1 : ℕ∞) : WithTop ℕ∞) < (⊤ : WithTop ℕ∞)) :=
          WithTop.coe_lt_top (a := (1 : ℕ∞))
        exact le_of_lt (by simp)))
    have hg_diffAt : DifferentiableAt ℝ (fun y : Fin n → ℝ => u (WithLp.toLp 2 y)) x.ofLp :=
      (hg_c1.differentiable (by simp)) x.ofLp
    have hchain_grad :
        gradient' (fun y : Fin n → ℝ => stdNormalQuantile (u (WithLp.toLp 2 y))) x.ofLp i =
          deriv stdNormalQuantile (u x) *
            gradient' (fun y : Fin n → ℝ => u (WithLp.toLp 2 y)) x.ofLp i := by
      simpa [Function.comp_def] using
        (gradient_comp (n := n) stdNormalQuantile (fun y : Fin n → ℝ => u (WithLp.toLp 2 y))
          x.ofLp i (by simpa using hquant_diffAt) hg_diffAt)
    have hchain : eGrad v x i = deriv stdNormalQuantile (u x) * eGrad u x i := by
      simpa [v, eGrad, Function.comp] using hchain_grad
    have hchain' : eGrad v x i = (1 / stdNormalPDF (v x)) * eGrad u x i := by
      simpa [hderiv_eq_inv] using hchain
    have hmul : stdNormalPDF (v x) * eGrad v x i = eGrad u x i := by
      calc stdNormalPDF (v x) * eGrad v x i
          = stdNormalPDF (v x) * ((1 / stdNormalPDF (v x)) * eGrad u x i) := by rw [hchain']
        _ = (stdNormalPDF (v x) * (1 / stdNormalPDF (v x))) * eGrad u x i := by ring
        _ = eGrad u x i := by simp [one_div, hφ_ne]
    exact hmul.symm

  -- `I(u) = φ(v)`

  have h_I_eq_phi : ∀ x, gaussianIsoProfile (u x) = stdNormalPDF (v x) := fun x => by
    have hu_int_x := hu_interior x
    have hu_mem : u x ∈ Set.Ioo 0 1 := ⟨hu_int_x.1, hu_int_x.2⟩
    rw [gaussianIsoProfile_of_mem_Ioo hu_mem]

  have hv_abs_bound : ∀ x, |v x| ≤ |stdNormalQuantile ε| := by
    intro x
    have hu_uni_x := hu_uniform_interior x
    have hε_lt_one : ε < 1 := lt_of_le_of_lt hε_half (by norm_num)
    have h1mε_pos : 0 < 1 - ε := by linarith
    have hε_mem : ε ∈ Set.Ioo 0 1 := ⟨hε, hε_lt_one⟩
    have h1mε_mem : 1 - ε ∈ Set.Ioo 0 1 := ⟨h1mε_pos, by linarith⟩
    have hux_mem : u x ∈ Set.Ioo 0 1 := ⟨lt_of_lt_of_le hε hu_uni_x.1, lt_of_le_of_lt hu_uni_x.2 (by linarith)⟩
    have hv_lower : stdNormalQuantile ε ≤ v x :=
      stdNormalQuantile_strictMono_on.monotoneOn hε_mem hux_mem hu_uni_x.1
    have hv_upper : v x ≤ stdNormalQuantile (1 - ε) :=
      stdNormalQuantile_strictMono_on.monotoneOn hux_mem h1mε_mem hu_uni_x.2
    have h_sym : stdNormalQuantile (1 - ε) = -stdNormalQuantile ε :=
      stdNormalQuantile_one_sub ε hε hε_lt_one
    rw [h_sym] at hv_upper
    rw [abs_le]
    exact ⟨le_trans (neg_abs_le _) hv_lower, le_trans hv_upper (neg_le_abs _)⟩

  have hweight_abs_le_of_v_bound (vB : ℝ) (hvB : ∀ x, |v x| ≤ vB) :
      ∀ x, |weight x| ≤ 1 / stdNormalPDF vB := by
    intro x
    have h_phi_v_ge : stdNormalPDF (v x) ≥ stdNormalPDF vB := by
      have hvx_le : |v x| ≤ vB := hvB x
      have hvx_sq_le : (v x)^2 ≤ vB^2 := by
        calc (v x)^2 = |v x|^2 := by rw [sq_abs]
          _ ≤ vB^2 := sq_le_sq' (by linarith [hvx_le, abs_nonneg (v x)]) hvx_le
      unfold stdNormalPDF
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      linarith
    calc |weight x| = weight x := abs_of_nonneg (h_weight_nonneg x)
      _ ≤ 1 / gaussianIsoProfile (u x) := h_weight_le_inv_I x
      _ = 1 / stdNormalPDF (v x) := by rw [h_I_eq_phi]
      _ ≤ 1 / stdNormalPDF vB := by
          apply div_le_div_of_nonneg_left _ (stdNormalPDF_pos _) h_phi_v_ge
          norm_num
  -- `Γ(u) = φ(v)² Γ(v)`

  have h_gamma_self_rel : ∀ x, carreduChampSelfEuc u x = (stdNormalPDF (v x))^2 * carreduChampSelfEuc v x := fun x => by
    simp only [carreduChampSelfEuc, carreduChampEuc]
    conv_lhs => arg 2; ext i; rw [h_egrad_rel x i]
    simp only [mul_mul_mul_comm]
    rw [← Finset.mul_sum]
    ring_nf


  -- Pointwise: `velocity·W = -(weightedQuantile v)·Lu + Γ(u, Lu)·W`
  have h_velocity_weight_split : ∀ x, velocity x * weight x =
      -(weightedQuantile v x) * ouGeneratorEuc u x +
      carreduChampEuc u (ouGeneratorEuc u) x * weight x := fun x => by
    have hvd := h_velocity_decomp x
    have hwt := h_weighted_term x
    calc velocity x * weight x
        = (gaussianIsoProfile (u x) * (-v x) * ouGeneratorEuc u x +
            carreduChampEuc u (ouGeneratorEuc u) x) * weight x := by rw [hvd]
      _ = gaussianIsoProfile (u x) * (-v x) * ouGeneratorEuc u x * weight x +
          carreduChampEuc u (ouGeneratorEuc u) x * weight x := by ring
      _ = -(weightedQuantile v x) * ouGeneratorEuc u x +
          carreduChampEuc u (ouGeneratorEuc u) x * weight x := by rw [hwt]


  -- `∫ Γ(u, Lu) dγ ≤ -∫ Γ(u) dγ` (the curvature condition `CD(1, ∞)` of the OU semigroup)
  have h_curvature_bound :
      ∫ x, carreduChampEuc u (ouGeneratorEuc u) x ∂gaussianMeasureEuc n ≤
        -∫ x, carreduChampSelfEuc u x ∂gaussianMeasureEuc n := by
    exact integral_carreduChampEuc_ouGenerator_le u hu_smooth hu_deriv_growth

  -- Cancellation of the `Γ₂` terms. With `gap = bakryLedouxGap u v W`,
  --   `∫ velocity·W = ∫ Γ(u, Lu) - ∫ gap`,   `∫ Γ(u, Lu) = -∫ Γ₂(u)`,
  --   `∫ gap = ∫ [gapCoeff2·‖Hess v‖² - Γ₂(u) - (1/4)·gapCoeff1·Γ(Γv)]`,
  -- so `∫ velocity·W = ∫ [(1/4)·gapCoeff1·Γ(Γv) - gapCoeff2·‖Hess v‖²]`, whose integrand is
  -- pointwise `≤ 0`. The cancellation needs the integrals: `gap` is not pointwise nonnegative,
  -- since expanding `Γ(u, Lu) = (1/2) L(Γ(u)) - Γ₂(u)` leaves a term `(1 - W)·L(Γ(u))` that is
  -- removed only by integration by parts.




  -- Polynomial growth of `iteratedFDeriv ℝ k v` for `k ≤ 2`
  have hv_deriv_growth : ∀ k : ℕ, k ≤ 2 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤ C * (1 + ‖x‖^m) := by
    intro k hk
    interval_cases k
    · obtain ⟨C, m, hC, hm, hbd⟩ := hv_growth
      refine ⟨C, m, hC, hm, fun x => ?_⟩
      rw [norm_iteratedFDeriv_zero]; exact hbd x
    · obtain ⟨C, m, hC, hm, hbd⟩ := hv_grad_growth
      refine ⟨C, m, hC, hm, fun x => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv (f := v) (n := 0), norm_iteratedFDeriv_zero]; exact hbd x
    · exact hv_hess_growth

  -- `W` is `C¹`: it is `1 / √(I(u)² + ‖∇u‖²)` with a positive `C¹` radicand.
  have hweight_smooth : ContDiff ℝ 1 weight := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hu_int_x := hu_interior x
    have hI_pos : 0 < gaussianIsoProfile (u x) := by
      have hu_mem : u x ∈ Set.Ioo 0 1 := ⟨hu_int_x.1, hu_int_x.2⟩
      rw [gaussianIsoProfile_of_mem_Ioo hu_mem]
      exact stdNormalPDF_pos _
    have h_denom_pos : 0 < (gaussianIsoProfile (u x))^2 + (eGradNorm u x)^2 := by
      have hI_sq_pos : 0 < (gaussianIsoProfile (u x))^2 := sq_pos_of_pos hI_pos
      linarith [sq_nonneg (eGradNorm u x)]
    have h_weight_at_x : weight x = 1 / Real.sqrt ((gaussianIsoProfile (u x))^2 + (eGradNorm u x)^2) :=
      h_weight_eq x
    -- The radicand is `C¹` at `x`.
    have h_denom_smooth : ContDiffAt ℝ 1 (fun y => (gaussianIsoProfile (u y))^2 + (eGradNorm u y)^2) x := by
      apply ContDiffAt.add
      · -- (gaussianIsoProfile ∘ u)² is smooth
        have hI_smooth : ContDiffAt ℝ 1 (fun y => gaussianIsoProfile (u y)) x := by
          have hu_at : ContDiffAt ℝ 1 u x := hu_smooth.contDiffAt.of_le (by norm_num)
          -- On `(0, 1)`, `I = φ ∘ Φ⁻¹`, a composition of smooth functions.
          have hgip_at : ContDiffAt ℝ 1 gaussianIsoProfile (u x) := by
            have hu_int_x' := hu_interior x
            have hu_mem : u x ∈ Set.Ioo 0 1 := ⟨hu_int_x'.1, hu_int_x'.2⟩
            have hpdf : ContDiff ℝ 1 stdNormalPDF :=
              contDiff_stdNormalPDF.of_le (by
                have hlt : ((↑(1 : ℕ∞) : WithTop ℕ∞) < (⊤ : WithTop ℕ∞)) :=
                  WithTop.coe_lt_top (a := (1 : ℕ∞))
                exact le_of_lt (by simp))
            have hquant : ContDiffAt ℝ 1 stdNormalQuantile (u x) :=
              stdNormalQuantile_contDiffAt hu_mem 1
            have h_comp := hpdf.contDiffAt.comp (u x) hquant
            apply h_comp.congr_of_eventuallyEq
            filter_upwards [Ioo_mem_nhds hu_int_x'.1 hu_int_x'.2] with p hp
            simp only [Function.comp_apply]
            exact gaussianIsoProfile_of_mem_Ioo hp
          exact hgip_at.comp x hu_at
        exact hI_smooth.pow 2
      · -- (eGradNorm u)² is smooth
        -- `(eGradNorm u)² = ∑ᵢ (∂ᵢu)²`, which is `C¹` since `u` is `C²`
        have hgrad_sq_smooth : ContDiffAt ℝ 1 (fun y => (eGradNorm u y)^2) x := by
          have h_eq : ∀ y, (eGradNorm u y)^2 = ∑ i, (eGrad u y i)^2 := fun y => by
            simp only [eGradNorm]
            rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
          simp_rw [h_eq]
          have hu_c2 : ContDiff ℝ 2 u := hu_smooth.of_le (by norm_num)
          have h_sum_smooth : ContDiff ℝ 1 (fun y => ∑ i, (eGrad u y i)^2) := by
            apply ContDiff.sum
            intro i _
            -- `eGrad_contDiff` turns `C^(1+1)` regularity of `u` into `C¹` regularity of `eGrad u`.
            have hu_c2' : ContDiff ℝ ((1 : ℕ∞) + 1) u := hu_smooth.of_le (by norm_num)
            exact (eGrad_contDiff u hu_c2' i).pow 2
          exact h_sum_smooth.contDiffAt
        exact hgrad_sq_smooth
    have h_sqrt_smooth : ContDiffAt ℝ 1 (fun y => Real.sqrt ((gaussianIsoProfile (u y))^2 + (eGradNorm u y)^2)) x := by
      apply ContDiffAt.sqrt h_denom_smooth
      exact ne_of_gt h_denom_pos
    have h_one_smooth : ContDiffAt ℝ 1 (fun _ : GaussianSpaceEuc n => (1 : ℝ)) x := contDiffAt_const
    have h_div_smooth : ContDiffAt ℝ 1 (fun y => 1 / Real.sqrt ((gaussianIsoProfile (u y))^2 + (eGradNorm u y)^2)) x := by
      apply ContDiffAt.div h_one_smooth h_sqrt_smooth
      exact Real.sqrt_ne_zero'.mpr h_denom_pos
    -- `W` agrees with `1 / √(radicand)` everywhere (`h_weight_eq`).
    apply h_div_smooth.congr_of_eventuallyEq
    filter_upwards [IsOpen.mem_nhds isOpen_univ (Set.mem_univ x)] with y _
    exact h_weight_eq y

  -- `W` is bounded, hence of polynomial growth: `W ≤ 1/I(u)` and `I(u)` is bounded below.
  have hweight_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖weight x‖ ≤ C * (1 + ‖x‖^m) := by
    have hε_bound : ∃ C : ℝ, 0 < C ∧ ∀ x, weight x ≤ C := by
      have hε_pos : 0 < ε := hε
      have hε_lt_half : ε ≤ 1/2 := hε_half
      -- `|v| ≤ |Φ⁻¹(ε)|`, since `Φ⁻¹(ε) ≤ v ≤ Φ⁻¹(1 - ε) = -Φ⁻¹(ε)`; hence
      -- `φ(v) ≥ φ(|Φ⁻¹(ε)|) > 0`.
      let v_bound := |stdNormalQuantile ε|
      have hφ_bound_pos : 0 < stdNormalPDF v_bound := stdNormalPDF_pos v_bound
      refine ⟨1 / stdNormalPDF v_bound, by positivity, fun x => ?_⟩
      have hw_abs := hweight_abs_le_of_v_bound v_bound (by
        intro y
        simpa [v_bound] using hv_abs_bound y) x
      have hw_nonneg : 0 ≤ weight x := h_weight_nonneg x
      calc weight x = |weight x| := by symm; exact abs_of_nonneg hw_nonneg
        _ ≤ 1 / stdNormalPDF v_bound := hw_abs
    obtain ⟨C, hC, h_bound⟩ := hε_bound
    refine ⟨C, 0, hC, le_refl 0, fun x => ?_⟩
    simp only [Real.rpow_zero]
    rw [Real.norm_eq_abs, abs_of_nonneg (h_weight_nonneg x)]
    calc weight x ≤ C := h_bound x
      _ ≤ C + C := by linarith
      _ = C * 2 := by ring
      _ = C * (1 + 1) := by ring

  -- Polynomial growth of `fderiv ℝ W` (`bobkovWeight_fderiv_polynomial_growth`)
  have hu_uniform_interior_ex : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ∀ x, ε ≤ u x ∧ u x ≤ 1 - ε :=
    ⟨ε, hε, hε_half, hu_uniform_interior⟩
  have hweight_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖fderiv ℝ weight x‖ ≤ C * (1 + ‖x‖^m) :=
    bobkovWeight_fderiv_polynomial_growth u hu_smooth hu_interior hu_uniform_interior_ex
      hu_grad_growth hu_hess_growth


  -- `v` is `C³` (the regularity `integral_bakryLedouxGap_eq` takes)
  have hv_c3 : ContDiff ℝ 3 v := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hux := hu_uniform_interior x
    have hux_mem : u x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hux.1], by linarith [hux.2]⟩
    have hq_at : ContDiffAt ℝ 3 stdNormalQuantile (u x) := stdNormalQuantile_contDiffAt hux_mem 3
    have hu_at : ContDiffAt ℝ 3 u x := hu_smooth.contDiffAt.of_le (by norm_num)
    exact hq_at.comp x hu_at

  -- The gap integral identity (`integral_bakryLedouxGap_eq`)
  have h_gap_integral := integral_bakryLedouxGap_eq u v weight
    hu_smooth hv_c3 hweight_smooth hu_interior
    (fun x => rfl) h_egrad_rel h_weight_eq h_I_eq_phi
    hweight_growth hweight_grad_growth hu_deriv_growth hv_deriv_growth

  -- `∫ Γ(u, Lu) = -∫ Γ₂(u)` (`integral_carreduChampEuc_ouGenerator`)
  have h_gamma_Lu := integral_carreduChampEuc_ouGenerator u hu_smooth hu_deriv_growth


  -- Pointwise: `(1/4)·gapCoeff1·Γ(Γv) - gapCoeff2·‖Hess v‖² ≤ 0`
  have hv_c2 : ContDiff ℝ 2 v := hv_c3.of_le (by norm_num)
  have h_pointwise : ∀ x, (1/4 : ℝ) * gapCoeff1 v x * carreduChampSelfEuc (carreduChampSelfEuc v) x -
      gapCoeff2 v x * eHessNormSq v x ≤ 0 := fun x => by
    have h := quarter_gapCoeff1_mul_gammaGamma_le_gapCoeff2_mul_hessNormSq v hv_c2 x
    linarith



  have h_final_integrand_nonpos : ∀ x,
      (1/4 : ℝ) * gapCoeff1 v x * carreduChampSelfEuc (carreduChampSelfEuc v) x -
        gapCoeff2 v x * eHessNormSq v x ≤ 0 := h_pointwise


  let deficit := fun x =>
    (1/4 : ℝ) * gapCoeff1 v x * carreduChampSelfEuc (carreduChampSelfEuc v) x -
      gapCoeff2 v x * eHessNormSq v x

  have h_deficit_nonpos : ∀ᵐ x ∂gaussianMeasureEuc n, deficit x ≤ 0 := by
    filter_upwards with x
    exact h_final_integrand_nonpos x


  -- Pointwise: `Γ(weightedQuantile v, u) = Γ(u, Lu) - Γ(u, Lu)·W - gap`
  have h_gap_rearrange : ∀ x, carreduChamp_weightedQuantile_u u v x =
      carreduChampEuc u (ouGeneratorEuc u) x - carreduChampEuc u (ouGeneratorEuc u) x * weight x -
        bakryLedouxGap u v weight x := fun x => by
    simp only [bakryLedouxGap]
    ring



  obtain ⟨Cu0, mu0, hCu0, hmu0, hu_bd0⟩ := hu_deriv_growth 0 (by norm_num)
  obtain ⟨Cu1, mu1, hCu1, hmu1, hu_bd1⟩ := hu_deriv_growth 1 (by norm_num)
  obtain ⟨Cu2, mu2, hCu2, hmu2, hu_bd2⟩ := hu_deriv_growth 2 (by norm_num)
  obtain ⟨Cu3, mu3, hCu3, hmu3, hu_bd3⟩ := hu_deriv_growth 3 (by norm_num)
  obtain ⟨Cv0, mv0, hCv0, hmv0, hv_bd0⟩ := hv_deriv_growth 0 (by norm_num)
  obtain ⟨Cv1, mv1, hCv1, hmv1, hv_bd1⟩ := hv_deriv_growth 1 (by norm_num)
  obtain ⟨Cv2, mv2, hCv2, hmv2, hv_bd2⟩ := hv_deriv_growth 2 (by norm_num)
  obtain ⟨Cw, mw, hCw, hmw, hw_bd⟩ := hweight_growth

  -- Integrability of the terms of the identity `velocity_weight_integral_eq_deficit`: each has
  -- polynomial growth, and `W` is bounded.

  -- `v` is bounded.
  have hv_bounded : ∃ B : ℝ, ∀ x, |v x| ≤ B := by
    refine ⟨|stdNormalQuantile ε|, ?_⟩
    intro x
    exact hv_abs_bound x

  -- `W` is bounded: `W ≤ 1/I(u) = 1/φ(v)` and `v` is bounded.
  have hweight_bounded : ∃ B : ℝ, ∀ x, |weight x| ≤ B := by
    obtain ⟨vB, hvB⟩ := hv_bounded
    refine ⟨1 / stdNormalPDF vB, fun x => ?_⟩
    exact hweight_abs_le_of_v_bound vB hvB x

  -- Polynomial growth of the derivatives of `u` up to order three
  have hu_deriv_growth_3 : ∀ k : ℕ, k ≤ 3 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ C * (1 + ‖x‖^m) :=
    fun k hk => hu_deriv_growth k (Nat.le_of_lt_succ (Nat.lt_of_le_of_lt hk (by norm_num)))

  have h_int_wQ_Lu := integrable_weightedQuantile_mul_ouGeneratorEuc u v
    (hu_smooth.of_le (by norm_num)) (hv_c3.of_le (by norm_num)) hv_bounded
    (fun k hk => hu_deriv_growth k (Nat.le_of_lt_succ (Nat.lt_of_le_of_lt hk (by norm_num))))

  have hweight_meas : AEStronglyMeasurable weight (gaussianMeasureEuc n) :=
    hweight_smooth.continuous.aestronglyMeasurable

  have h_int_gamma_W := integrable_carreduChampEuc_ouGenerator_mul_weight u weight
    hu_smooth hweight_meas hweight_bounded hu_deriv_growth_3

  have h_int_gamma := integrable_carreduChampEuc_ouGenerator u hu_smooth hu_deriv_growth_3

  have h_int_gap := integrable_bakryLedouxGap u v weight hu_smooth hv_c3
    hweight_meas hweight_bounded hu_deriv_growth_3 hv_deriv_growth

  have h_int_gamma2 := integrable_carreduChamp2Euc u hu_smooth hu_deriv_growth

  have h_int_hess := integrable_gapCoeff2_mul_eHessNormSq v hv_c2 hv_deriv_growth

  have h_int_gammagamma := integrable_gapCoeff1_mul_gammaGamma v hv_c2 hv_deriv_growth

  have h_integral_eq := velocity_weight_integral_eq_deficit u v weight velocity
    h_velocity_weight_split h_ibp h_gamma_Lu h_gap_integral
    h_int_wQ_Lu h_int_gamma_W h_int_gamma h_int_gap h_int_gamma2
    h_int_hess h_int_gammagamma

  -- `∫ velocity·W = ∫ deficit ≤ 0`
  rw [h_integral_eq]
  exact MeasureTheory.integral_nonpos_of_ae h_deficit_nonpos

end Gaussian
