import Gaussian.Isoperimetry.Bobkov.VelocityInequality
open Finset

/-!
# Nonpositivity of the Bobkov velocity integral

The last step of the Bakry–Ledoux semigroup proof of Bobkov's inequality. Write `P_t` for the
Ornstein–Uhlenbeck semigroup, `I` for the Gaussian isoperimetric profile, and
`F(t) = ∫ √(I(P_t f)² + |∇P_t f|²) dγ` for the Bobkov functional.

## Main results

* `bobkov_velocity_integral_nonpos`: for `t > 0`, the velocity integral
  `∫ bobkovVelocity f t x / √(I(P_t f x)² + |∇P_t f(x)|²) dγ` is `≤ 0`.
* `bobkov_functional_deriv_nonpos_of_deriv_eq_velocity`: if `F'(t)` equals that integral, then
  `F'(t) ≤ 0`.

The identification of `F'(t)` with the velocity integral, which differentiates under the
Gaussian integral, is `bobkov_functional_deriv_eq_velocity_integral` in
`Gaussian.Isoperimetry.Bobkov.FunctionalDerivative`; monotonicity of `F` is
`bobkov_functional_antitone` there.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- The Bobkov velocity integral is nonpositive: for `t > 0`,
`∫ bobkovVelocity f t x * weight x dγ ≤ 0`, where `weight x = 1 / √(I(u x)² + |∇u(x)|²)` with
`u = P_t f` (and `0` where the radicand vanishes). The function `f` is `C⁵` with values in
`[ε, 1 - ε]` for some `ε > 0`, and it and its derivatives up to order four grow at most
polynomially.

This is `velocity_weight_le_carreduChamp_ae` with the same hypotheses. -/
lemma bobkov_velocity_integral_nonpos {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    -- Interior bound: f stays strictly in (0,1) for composition with stdNormalQuantile
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    -- Uniform interior: `f` takes values in `[ε, 1 - ε]`
    (hf_uniform_interior : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε)
    -- `C⁵` regularity, so that `P_t f` is `C⁴` (`ornsteinUhlenbeckEuc_contDiff_higher`)
    (hf_smooth : ContDiff ℝ 5 f)
    (t : ℝ) (ht : 0 < t)
    -- Polynomial growth bounds on f and all derivatives up to order 4
    (hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖eGrad (fun z => eGrad f z i) y j‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_fourth_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k l y, ‖eGrad (fun z => eGrad (fun w => eGrad (fun v => eGrad f v i) w j) z k) y l‖ ≤ C * (1 + ‖y.ofLp‖^m)) :
    let velocity := fun x => bobkovVelocity f t x
    let weight := fun x =>
      let I := gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x)
      let gradNorm := eGradNorm (ornsteinUhlenbeckEuc n t f) x
      if I^2 + gradNorm^2 > 0 then 1 / Real.sqrt (I^2 + gradNorm^2) else 0
    ∫ x, velocity x * weight x ∂gaussianMeasureEuc n ≤ 0 := by
  intro velocity weight


  -- u = P_t f is the O-U semigroup applied to f
  let u : GaussianSpaceEuc n → ℝ := ornsteinUhlenbeckEuc n t f

  -- v = Φ⁻¹(u) is the quantile transform (when u ∈ (0,1))
  let v : GaussianSpaceEuc n → ℝ := fun x => stdNormalQuantile (u x)




  have hu_range : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    simp only [u, ornsteinUhlenbeckEuc]
    have hf' : ∀ y : Fin n → ℝ, 0 ≤ f (WithLp.toLp 2 y) ∧ f (WithLp.toLp 2 y) ≤ 1 := fun y =>
      hf_range (WithLp.toLp 2 y)
    have h := ornsteinUhlenbeck'_range_01 (fun y => f (WithLp.toLp 2 y)) hf' t x.ofLp
    exact ⟨h.1, h.2⟩

  have hu_interior : ∀ x, u x ∈ Set.Ioo (0 : ℝ) 1 ∨ u x = 0 ∨ u x = 1 := fun x => by
    have h := hu_range x
    rcases lt_trichotomy (u x) 0 with h0 | h0 | h0
    · exact absurd h0 (not_lt.mpr h.1)
    · right; left; exact h0
    rcases lt_trichotomy (u x) 1 with h1 | h1 | h1
    · left; exact ⟨h0, h1⟩
    · right; right; exact h1
    · exact absurd h1 (not_lt.mpr h.2)















  have h_ibp_key : ∀ g : GaussianSpaceEuc n → ℝ, ContDiff ℝ 4 g →
      (∀ k : ℕ, k ≤ 4 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ C * (1 + ‖x‖^m)) →
      ∫ x, carreduChampEuc g (ouGeneratorEuc g) x ∂gaussianMeasureEuc n =
        -∫ x, carreduChamp2Euc g x ∂gaussianMeasureEuc n := fun g hg hg_growth =>
    integral_carreduChampEuc_ouGenerator g hg hg_growth



  have h_curvature : ∀ g : GaussianSpaceEuc n → ℝ, ContDiff ℝ 3 g →
      ∀ x, carreduChamp2Euc g x ≥ carreduChampSelfEuc g x := fun g hg x =>
    carreduChamp2Euc_ge_carreduChampSelfEuc g hg x

  have h_curvature_integral : ∀ g : GaussianSpaceEuc n → ℝ, ContDiff ℝ 4 g →
      (∀ k : ℕ, k ≤ 4 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ C * (1 + ‖x‖^m)) →
      ∫ x, carreduChampEuc g (ouGeneratorEuc g) x ∂gaussianMeasureEuc n ≤
        -∫ x, carreduChampSelfEuc g x ∂gaussianMeasureEuc n := fun g hg hg_growth =>
    integral_carreduChampEuc_ouGenerator_le g hg hg_growth


  have h_cs := @cauchy_schwarz_2d



  have h_chain_rule : ∀ (Φ : ℝ → ℝ) (g : GaussianSpaceEuc n → ℝ),
      ContDiff ℝ 2 Φ → ContDiff ℝ 2 g → ∀ x,
      ouGeneratorEuc (Φ ∘ g) x = deriv Φ (g x) * ouGeneratorEuc g x +
        iteratedDeriv 2 Φ (g x) * carreduChampSelfEuc g x := fun Φ g hΦ hg x =>
    ouGeneratorEuc_comp Φ g hΦ hg x



  let φ : ℝ → ℝ := stdNormalPDF


  let gradV_sq : GaussianSpaceEuc n → ℝ := fun x => carreduChampSelfEuc v x



  let V_in_v : GaussianSpaceEuc n → ℝ := fun x =>
    let vx := v x
    let φv := φ vx
    let Lv := ouGeneratorEuc v x
    let gradV2 := gradV_sq x
    let term1 := -vx * φv^2 * Lv
    let term2 := vx^2 * φv^2 * gradV2
    let gradU_dot_gradLu := ∑ i : Fin n, eGrad u x i * eGrad (ouGeneratorEuc u) x i
    term1 + term2 + gradU_dot_gradLu

  let V_weighted : GaussianSpaceEuc n → ℝ := fun x =>
    let vx := v x
    let φv := φ vx
    let gradV2 := gradV_sq x
    let denom := φv * Real.sqrt (1 + gradV2)
    if denom > 0 then V_in_v x / denom else 0



  let w : GaussianSpaceEuc n → ℝ := fun x =>
    let vx := v x
    let φv := φ vx
    let gradV2 := gradV_sq x
    if 1 + gradV2 > 0 then φv / Real.sqrt (1 + gradV2) else 0







  have hu_interior : ∀ x, 0 < u x ∧ u x < 1 := by
    intro x
    simp only [u, ornsteinUhlenbeckEuc]
    have hf' : ∀ y : Fin n → ℝ, 0 < f (WithLp.toLp 2 y) ∧ f (WithLp.toLp 2 y) < 1 := fun y =>
      hf_interior (WithLp.toLp 2 y)
    have hf_bdd : ∀ y : Fin n → ℝ, f (WithLp.toLp 2 y) ≤ 1 := fun y => (hf_range (WithLp.toLp 2 y)).2
    have hf_nonneg : ∀ y : Fin n → ℝ, 0 ≤ f (WithLp.toLp 2 y) := fun y => (hf_range (WithLp.toLp 2 y)).1
    have hf_meas : Measurable (fun y => f (WithLp.toLp 2 y)) :=
      hf_smooth.continuous.measurable.comp (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable
    exact ⟨ornsteinUhlenbeck'_pos (fun y => (hf' y).1) hf_bdd hf_meas,
           ornsteinUhlenbeck'_lt_one (fun y => (hf' y).2) hf_nonneg hf_meas⟩

  have hu_C4 : ContDiff ℝ 4 u := by
    simp only [u]
    exact ornsteinUhlenbeckEuc_contDiff_higher f hf_smooth hf_growth hf_grad_growth
      hf_hess_growth hf_third_growth hf_fourth_growth t






  have h_cross_bound : ∀ a b c d : ℝ,
      a * c + b * d ≤ Real.sqrt (a^2 + b^2) * Real.sqrt (c^2 + d^2) :=
    h_cs


  have h_velocity_has_gamma : ∀ x,
      bobkovVelocity f t x = gaussianIsoProfile (u x) * (-v x) * ouGeneratorEuc u x +
        carreduChampEuc u (ouGeneratorEuc u) x := by
    intro x
    simp only [bobkovVelocity, u, v]
    rfl



  have hu_smooth : ContDiff ℝ 3 u := hu_C4.of_le (by norm_num)

  have hu_deriv_growth : ∀ k : ℕ, k ≤ 4 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ C * (1 + ‖x‖^m) := by
    intro k hk
    interval_cases k
    · -- k = 0: u ∈ [0,1], so ‖u x‖ ≤ 1 ≤ 2 * (1 + ‖x‖^0)
      refine ⟨2, 0, by norm_num, le_refl 0, ?_⟩
      intro x
      rw [norm_iteratedFDeriv_zero, Real.rpow_zero]
      have hu_bd := hu_range x
      rw [Real.norm_eq_abs, abs_of_nonneg hu_bd.1]
      linarith [hu_bd.2]
    · -- k = 1: gradient growth of `P_t f`, from `eGrad_ornsteinUhlenbeckEuc_polynomial_growth`
      obtain ⟨Cf, mf, hCf, hmf, hf_grad⟩ := hf_grad_growth

      have hf_range01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x =>
        ⟨le_of_lt (hf_interior x).1, le_of_lt (hf_interior x).2⟩
      have hf_c2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
      obtain ⟨Cu, hCu_gt_one, hu_grad_bound⟩ :=
        eGrad_ornsteinUhlenbeckEuc_polynomial_growth f hf_range01 hf_c2 t ht Cf mf hCf hmf hf_grad

      -- Use constant Cu * √n + 1 to account for the fderiv norm bound
      refine ⟨Cu * Real.sqrt n + 1, mf, by positivity, hmf, ?_⟩
      intro x
      rw [norm_iteratedFDeriv_one]

      -- Each coordinate is bounded, and we can convert to ‖x‖ bound
      have h_coord_bound : ∀ i, |eGrad u x i| ≤ Cu * (1 + ‖x‖^mf) := fun i => by
        simp only [u]
        calc |eGrad (ornsteinUhlenbeckEuc n t f) x i|
            = ‖eGrad (ornsteinUhlenbeckEuc n t f) x i‖ := (Real.norm_eq_abs _).symm
          _ ≤ Cu * (1 + ‖x.ofLp‖^mf) := hu_grad_bound i x
          _ ≤ Cu * (1 + ‖x‖^mf) := polyGrowth_upgrade_ofLp x (by linarith : 0 ≤ Cu) hmf

      -- Sum of squared gradients bounded by n * Cu² * (1 + ‖x‖^mf)²
      have h_sum_bound : ∑ i : Fin n, (eGrad u x i)^2 ≤ n * (Cu * (1 + ‖x‖^mf))^2 := by
        calc ∑ i : Fin n, (eGrad u x i)^2
            ≤ ∑ _i : Fin n, (Cu * (1 + ‖x‖^mf))^2 := by
              apply Finset.sum_le_sum; intro i _
              have hi := h_coord_bound i
              have hpos : 0 ≤ Cu * (1 + ‖x‖^mf) := by positivity
              calc (eGrad u x i)^2
                  = |eGrad u x i|^2 := (sq_abs _).symm
                _ ≤ (Cu * (1 + ‖x‖^mf))^2 := sq_le_sq' (by linarith [abs_nonneg (eGrad u x i)]) hi
          _ = n * (Cu * (1 + ‖x‖^mf))^2 := by simp [Finset.sum_const]

      have hu_diff : DifferentiableAt ℝ u x :=
        (hu_C4.differentiable (by decide : (4 : WithTop ℕ∞) ≠ 0)).differentiableAt

      -- For scalar functions on EuclideanSpace, ‖fderiv‖ ≤ √(∑ᵢ (∂ᵢf)²) by Cauchy-Schwarz
      -- The fderiv acts as v ↦ ∑ᵢ (eGrad u x i) * vᵢ, and by CS: |∑ᵢ aᵢ vᵢ| ≤ ‖a‖ ‖v‖
      have h_fderiv_bound : ‖fderiv ℝ u x‖ ≤ Real.sqrt (∑ i : Fin n, (eGrad u x i)^2) := by
        rw [ContinuousLinearMap.opNorm_le_iff (Real.sqrt_nonneg _)]
        intro v
        -- fderiv ℝ u x v = ∑ᵢ (eGrad u x i) * (v i) by linearity
        have h_fderiv_sum : fderiv ℝ u x v = ∑ i : Fin n, eGrad u x i * v.ofLp i := by
          rw [fderiv_eq_sum_eGrad u x hu_diff v]
        rw [h_fderiv_sum]
        -- Apply Cauchy-Schwarz: ∑ᵢ aᵢbᵢ ≤ √(∑ᵢ aᵢ²) * √(∑ᵢ bᵢ²)
        have hCS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
            (fun i => eGrad u x i) (fun i => v.ofLp i)
        calc |∑ i : Fin n, eGrad u x i * v.ofLp i|
            ≤ Real.sqrt (∑ i : Fin n, (eGrad u x i)^2) * Real.sqrt (∑ i : Fin n, (v.ofLp i)^2) := by
              have hCS' : ∑ i : Fin n, eGrad u x i * v.ofLp i ≤
                  Real.sqrt (∑ i : Fin n, (eGrad u x i)^2) * Real.sqrt (∑ i : Fin n, (v.ofLp i)^2) := hCS
              have hCS_neg : ∑ i : Fin n, (-eGrad u x i) * v.ofLp i ≤
                  Real.sqrt (∑ i : Fin n, (-eGrad u x i)^2) * Real.sqrt (∑ i : Fin n, (v.ofLp i)^2) :=
                Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
              simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at hCS_neg
              exact abs_le.mpr ⟨by linarith [hCS_neg], hCS'⟩
          _ = Real.sqrt (∑ i : Fin n, (eGrad u x i)^2) * ‖v‖ := by
              congr 1
              rw [EuclideanSpace.norm_eq]
              congr 1
              apply Finset.sum_congr rfl
              intro i _
              rw [Real.norm_eq_abs, sq_abs]

      calc ‖fderiv ℝ u x‖
          ≤ Real.sqrt (∑ i : Fin n, (eGrad u x i)^2) := h_fderiv_bound
        _ ≤ Real.sqrt (n * (Cu * (1 + ‖x‖^mf))^2) := Real.sqrt_le_sqrt h_sum_bound
        _ = Real.sqrt n * (Cu * (1 + ‖x‖^mf)) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg n)]
            rw [Real.sqrt_sq (by positivity : 0 ≤ Cu * (1 + ‖x‖^mf))]
        _ = Cu * Real.sqrt n * (1 + ‖x‖^mf) := by ring
        _ ≤ (Cu * Real.sqrt n + 1) * (1 + ‖x‖^mf) := by
            nlinarith [Real.rpow_nonneg (norm_nonneg x) mf, Real.sqrt_nonneg n, hCu_gt_one.le]
    · -- k = 2: Hessian growth, from `eHess_ornsteinUhlenbeckEuc_polynomial_growth`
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
      have hu_c2 : ContDiff ℝ 2 u := hu_C4.of_le (by norm_num)
      have h_eHess_bound : ∀ i j, |eHess u x i j| ≤ C' * (1 + ‖x.ofLp‖^mh) := fun i j => by
        simp only [eHess, u]
        calc |eGrad (fun z => eGrad (ornsteinUhlenbeckEuc n t f) z i) x j|
            = ‖eGrad (fun z => eGrad (ornsteinUhlenbeckEuc n t f) z i) x j‖ := (Real.norm_eq_abs _).symm
          _ ≤ C' * (1 + ‖x.ofLp‖^mh) := hu_hess_bound i j x
      -- Apply iteratedFDeriv_2_le_n_mul_max_eHess
      calc ‖iteratedFDeriv ℝ 2 u x‖
          ≤ n * (C' * (1 + ‖x.ofLp‖^mh)) := iteratedFDeriv_2_le_n_mul_max_eHess u hu_c2 x
              (C' * (1 + ‖x.ofLp‖^mh)) (by positivity) h_eHess_bound
        _ ≤ n * (C' * (1 + ‖x‖^mh)) := mul_le_mul_of_nonneg_left
              (polyGrowth_upgrade_ofLp x (le_of_lt hC'_pos) hmh) (Nat.cast_nonneg n)
        _ = ↑n * C' * (1 + ‖x‖^mh) := by ring
        _ ≤ (↑n * C' + 1) * (1 + ‖x‖^mh) := by nlinarith [Real.rpow_nonneg (norm_nonneg x) mh]
    · -- k = 3: the entries of the third derivative grow polynomially
      -- (`eThirdDeriv_ornsteinUhlenbeckEuc_polynomial_growth`), and the operator norm is at most
      -- `n²` times the largest entry
      obtain ⟨C3, m3, hC3, hm3, hf_third⟩ := hf_third_growth
      have hu_c3 : ContDiff ℝ 3 u := hu_C4.of_le (by norm_num)
      have hf_range01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x =>
        ⟨le_of_lt (hf_interior x).1, le_of_lt (hf_interior x).2⟩
      obtain ⟨C3', hC3'_pos, h_third_entry_bound'⟩ := eThirdDeriv_ornsteinUhlenbeckEuc_polynomial_growth
        f hf_range01 hf_smooth t ht hf_growth hf_grad_growth hf_hess_growth
        ⟨C3, m3, hC3, hm3, hf_third⟩ hf_fourth_growth C3 m3 hC3 hm3 hf_third
      refine ⟨(n : ℝ)^2 * C3' + 1, m3, by positivity, hm3, ?_⟩
      intro x
      have h_third_entry_bound : ∀ i j k, |eThirdDeriv u x i j k| ≤ C3' * (1 + ‖x.ofLp‖^m3) := by
        intro i j k
        simp only [u]
        exact h_third_entry_bound' i j k x
      -- Use the entry bounds to bound the operator norm
      calc ‖iteratedFDeriv ℝ 3 u x‖
          ≤ (n : ℝ)^2 * (C3' * (1 + ‖x.ofLp‖^m3)) :=
              iteratedFDeriv_3_le_n_sq_mul_max_eThirdDeriv u hu_c3 x
                (C3' * (1 + ‖x.ofLp‖^m3)) (by positivity) h_third_entry_bound
        _ ≤ (n : ℝ)^2 * (C3' * (1 + ‖x‖^m3)) := mul_le_mul_of_nonneg_left
              (polyGrowth_upgrade_ofLp x (le_of_lt hC3'_pos) hm3) (by positivity)
        _ = (n : ℝ)^2 * C3' * (1 + ‖x‖^m3) := by ring
        _ ≤ ((n : ℝ)^2 * C3' + 1) * (1 + ‖x‖^m3) := by nlinarith [Real.rpow_nonneg (norm_nonneg x) m3]
    · -- k = 4: fourth-derivative growth, from `fourthDeriv_ornsteinUhlenbeck'_polynomial_growth`
      obtain ⟨C4, m4, hC4_pos, hm4, hf_fourth⟩ := hf_fourth_growth
      have hu_c4' : ContDiff ℝ 4 u := hu_C4

      let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
      have hg_bounded : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := fun y =>
        ⟨le_of_lt (hf_interior (WithLp.toLp 2 y)).1, le_of_lt (hf_interior (WithLp.toLp 2 y)).2⟩
      have hg_smooth : ContDiff ℝ 5 g := hf_smooth.comp PiLp.contDiff_toLp

      obtain ⟨Cf, mf, hCf, hmf, hf_grad_bound⟩ := hf_grad_growth
      have hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m) := by
        refine ⟨Cf, mf, hCf, hmf, fun i y => ?_⟩
        have h := hf_grad_bound i (WithLp.toLp 2 y)
        simp only [eGrad, g] at h ⊢
        convert h using 2

      obtain ⟨Ch, mh, hCh, hmh, hf_hess_bound⟩ := hf_hess_growth
      have hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
          ∀ i j y, ‖gradient' (fun x => gradient' g x i) y j‖ ≤ C * (1 + ‖y‖^m) := by
        refine ⟨Ch, mh, hCh, hmh, fun i j y => ?_⟩
        have h := hf_hess_bound i j (WithLp.toLp 2 y)
        simp only [eGrad, g] at h ⊢
        convert h using 2

      obtain ⟨C3, m3', hC3', hm3', hf_third_bound⟩ := hf_third_growth
      have hg_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
          ∀ i j k y, ‖gradient' (fun z => gradient' (fun w => gradient' g w i) z j) y k‖ ≤ C * (1 + ‖y‖^m) := by
        refine ⟨C3, m3', hC3', hm3', fun i j k y => ?_⟩
        have h := hf_third_bound i j k (WithLp.toLp 2 y)
        simp only [eGrad, g] at h ⊢
        convert h using 2

      have hg_fourth : ∀ i j k l y,
          ‖gradient' (fun s => gradient' (fun z => gradient' (fun w => gradient' g w i) z j) s k) y l‖ ≤
            C4 * (1 + ‖y‖^m4) := by
        intro i j k l y
        have h := hf_fourth i j k l (WithLp.toLp 2 y)
        simp only [eGrad, g] at h ⊢
        convert h using 2

      obtain ⟨C4', hC4'_pos, h_fourth_grad_bound⟩ := fourthDeriv_ornsteinUhlenbeck'_polynomial_growth
        t ht g hg_bounded hg_smooth hg_grad_growth hg_hess_growth hg_third_growth C4 m4 hC4_pos hm4 hg_fourth

      refine ⟨(n : ℝ)^3 * C4' + 1, m4, by positivity, hm4, ?_⟩
      intro x

      -- The operator norm of the fourth derivative is at most `n³` times the largest entry

      -- Entry bounds for `eFourthDeriv`, via the nested coordinate derivatives of `P_t g`
      have h_fourth_entry_bound : ∀ i j k l, |eFourthDeriv u x i j k l| ≤ C4' * (1 + ‖x.ofLp‖^m4) := by
        intro i j k l
        have h := h_fourth_grad_bound i j k l x.ofLp
        calc |eFourthDeriv u x i j k l|
            = |gradient' (fun l' => gradient' (fun k' => gradient' (fun j' =>
                gradient' (ornsteinUhlenbeck' n t g) j' i) k' j) l' k) x.ofLp l| := by
              simp only [eFourthDeriv, u, ornsteinUhlenbeckEuc]
              congr 1
          _ = ‖gradient' (fun l' => gradient' (fun k' => gradient' (fun j' =>
                gradient' (ornsteinUhlenbeck' n t g) j' i) k' j) l' k) x.ofLp l‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ C4' * (1 + ‖x.ofLp‖^m4) := h

      have h_fourth_entry_bound' : ∀ i j k l, |eFourthDeriv u x i j k l| ≤ C4' * (1 + ‖x‖^m4) := by
        intro i j k l
        calc |eFourthDeriv u x i j k l|
            ≤ C4' * (1 + ‖x.ofLp‖^m4) := h_fourth_entry_bound i j k l
          _ ≤ C4' * (1 + ‖x‖^m4) := polyGrowth_upgrade_ofLp x hC4'_pos.le hm4

      -- Quadrilinear operator norm bound
      calc ‖iteratedFDeriv ℝ 4 u x‖
          ≤ (n : ℝ)^3 * (C4' * (1 + ‖x‖^m4)) :=
            iteratedFDeriv_4_le_n_cubed_mul_max_eFourthDeriv u hu_c4' x
              (C4' * (1 + ‖x‖^m4)) (by positivity) h_fourth_entry_bound'
        _ = (n : ℝ)^3 * C4' * (1 + ‖x‖^m4) := by ring
        _ ≤ ((n : ℝ)^3 * C4' + 1) * (1 + ‖x‖^m4) := by nlinarith [Real.rpow_nonneg (norm_nonneg x) m4]

  have h_gamma_u_Lu_bound : ∫ x, carreduChampEuc u (ouGeneratorEuc u) x ∂gaussianMeasureEuc n ≤
      -∫ x, carreduChampSelfEuc u x ∂gaussianMeasureEuc n :=
    h_curvature_integral u hu_C4 hu_deriv_growth

  have h_integral_bound : ∫ x, velocity x * weight x ∂gaussianMeasureEuc n ≤ 0 :=
    velocity_weight_le_carreduChamp_ae f hf_range hf_interior hf_uniform_interior hf_smooth t ht
      hf_growth hf_grad_growth hf_hess_growth hf_third_growth hf_fourth_growth

  exact h_integral_bound

/-- If `F'(t)` equals the Bobkov velocity integral, then `F'(t) ≤ 0`, where
`F(s) = ∫ √(I(P_s f)² + |∇P_s f|²) dγ`. The hypotheses on `f` are those of
`bobkov_velocity_integral_nonpos`, which gives the sign of the integral. -/
lemma bobkov_functional_deriv_nonpos_of_deriv_eq_velocity {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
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
    let F : ℝ → ℝ := fun s =>
      ∫ x, Real.sqrt ((gaussianIsoProfile (ornsteinUhlenbeckEuc n s f x))^2 +
        (eGradNorm (ornsteinUhlenbeckEuc n s f) x)^2) ∂gaussianMeasureEuc n
    let u := ornsteinUhlenbeckEuc n t f
    let weight := fun x =>
      let I := gaussianIsoProfile (u x)
      let gradNorm := eGradNorm u x
      if I^2 + gradNorm^2 > 0 then 1 / Real.sqrt (I^2 + gradNorm^2) else 0
    (h_deriv_eq : deriv F t = ∫ x, bobkovVelocity f t x * weight x ∂gaussianMeasureEuc n) →
    deriv F t ≤ 0 := by
  intro F u weight h_deriv_eq
  -- Nonpositivity of the velocity integral, `bobkov_velocity_integral_nonpos`
  have h_integral_nonpos :
      ∫ x, bobkovVelocity f t x * weight x ∂gaussianMeasureEuc n ≤ 0 := by
    simpa [u, weight] using
      (bobkov_velocity_integral_nonpos (n := n) (f := f) hf_range hf_interior hf_uniform_interior
        hf_smooth t ht hf_growth hf_grad_growth hf_hess_growth hf_third_growth hf_fourth_growth)
  -- Rewrite `F'(t)` as the velocity integral
  simpa [h_deriv_eq] using h_integral_nonpos


end Gaussian
