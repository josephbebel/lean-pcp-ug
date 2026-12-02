import Gaussian.Isoperimetry.GaussianIntegrability
import Gaussian.BakryLedoux.Growth.Term
import Gaussian.BakryLedoux.Gap.Nonneg
open Finset

/-!
# Integrability of the terms of the Bakry–Ledoux argument

Integrability, with respect to the Gaussian measure on `GaussianSpaceEuc n`, of the terms that
appear in the Bakry–Ledoux semigroup proof. Each term has polynomial growth, or is a bounded
function times a function of polynomial growth:

- `integrable_weightedQuantile_mul_ouGeneratorEuc`
- `integrable_carreduChampEuc_ouGenerator`
- `integrable_carreduChampEuc_ouGenerator_mul_weight`
- `integrable_bakryLedouxGap`
- `integrable_carreduChamp2Euc`
- `integrable_gapCoeff2_mul_eHessNormSq`
- `integrable_gapCoeff1_mul_gammaGamma`
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- Integrability of `weightedQuantile v * ouGeneratorEuc u`, for `u` of class `C³` whose
derivatives of order at most 2 have polynomial growth and `v` of class `C¹` and bounded.

The weighted quantile `v/√(1+|∇v|²)` is bounded by `|v|`, while the Ornstein–Uhlenbeck generator
`Lu = Δu - x·∇u` has polynomial growth. -/
lemma integrable_weightedQuantile_mul_ouGeneratorEuc {n : ℕ}
    (u v : GaussianSpaceEuc n → ℝ)
    (hu_smooth : ContDiff ℝ 3 u)
    (hv_smooth : ContDiff ℝ 1 v)
    (hv_bounded : ∃ B : ℝ, ∀ x, |v x| ≤ B)
    (hu_deriv_growth : ∀ k : ℕ, k ≤ 2 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ C * (1 + ‖x‖^m)) :
    Integrable (fun x => weightedQuantile v x * ouGeneratorEuc u x) (gaussianMeasureEuc n) := by
  -- `weightedQuantile v` is bounded.
  obtain ⟨B, hvB⟩ := hv_bounded
  have h_wQ_bounded : ∀ x, ‖weightedQuantile v x‖ ≤ max B 1 := fun x => by
    calc ‖weightedQuantile v x‖ ≤ ‖v x‖ := weightedQuantile_norm_bound v x
      _ = |v x| := Real.norm_eq_abs _
      _ ≤ B := hvB x
      _ ≤ max B 1 := le_max_left B 1

  -- `‖Lu‖ ≤ n ‖D²u‖ + n ‖x‖ ‖Du‖` (`ouGeneratorEuc_norm_le`)
  obtain ⟨C₁, m₁, hC₁, hm₁, h1_bound⟩ := hu_deriv_growth 1 (by norm_num)
  obtain ⟨C₂, m₂, hC₂, hm₂, h2_bound⟩ := hu_deriv_growth 2 (by norm_num)

  -- Use a quadratic exponent to absorb the drift factor `‖x‖`.
  have h_Lu_poly_growth : ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧
      ∀ x, ‖ouGeneratorEuc u x‖ ≤ C' * (1 + ‖x‖^m') := by
    classical
    set M : ℝ := max m₁ m₂ + 1
    have hM_ge_one : (1 : ℝ) ≤ M := by
      have hmax_nn : 0 ≤ max m₁ m₂ := le_max_of_le_left hm₁
      have : 0 ≤ max m₁ m₂ + 1 := by linarith
      simpa [M] using (by linarith [hmax_nn] : (1 : ℝ) ≤ max m₁ m₂ + 1)
    have hM_nn : 0 ≤ M := le_trans (by norm_num : (0 : ℝ) ≤ 1) hM_ge_one
    set m' : ℝ := 2 * M
    have hm'_nn : 0 ≤ m' := by nlinarith [hM_nn]
    refine ⟨4 * (n + 1) * (C₁ + C₂ + 1), m', by positivity, hm'_nn, ?_⟩
    intro x
    have ht : 0 ≤ ‖x‖ := norm_nonneg x

    have hDu : ‖fderiv ℝ u x‖ ≤ C₁ * (1 + ‖x‖^m₁) := by
      simpa [norm_iteratedFDeriv_one] using h1_bound x
    have hD2 : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C₂ * (1 + ‖x‖^m₂) := by
      have hnorm :
          ‖iteratedFDeriv ℝ 2 u x‖ = ‖fderiv ℝ (fderiv ℝ u) x‖ := by
        rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
      simpa [hnorm] using h2_bound x

    -- Lift both bounds to the common exponent `M`.
    have hm1_le : m₁ ≤ M := by
      have : m₁ ≤ max m₁ m₂ := le_max_left m₁ m₂
      simpa [M] using (by linarith : m₁ ≤ max m₁ m₂ + 1)
    have hm2_le : m₂ ≤ M := by
      have : m₂ ≤ max m₁ m₂ := le_max_right m₁ m₂
      simpa [M] using (by linarith : m₂ ≤ max m₁ m₂ + 1)
    have hDu_M : ‖fderiv ℝ u x‖ ≤ 2 * C₁ * (1 + ‖x‖^M) :=
      polyGrowth_lift_exponent hDu ht (le_of_lt hC₁) hm₁ hM_nn hm1_le
    have hD2_M : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 2 * C₂ * (1 + ‖x‖^M) :=
      polyGrowth_lift_exponent hD2 ht (le_of_lt hC₂) hm₂ hM_nn hm2_le

    have h_one_add_M_le : 1 + ‖x‖^M ≤ 2 * (1 + ‖x‖^(2 * M)) := by
      have : (1 + ‖x‖^M) ≤ 2 * (1 : ℝ) * (1 + ‖x‖^(2 * M)) :=
        polyGrowth_lift_exponent (a := 1 + ‖x‖^M) (C := (1 : ℝ)) (t := ‖x‖) (m₁ := M) (m := 2 * M)
          (by simp only [one_mul, le_refl])
          ht (by norm_num) hM_nn (by nlinarith [hM_nn]) (by nlinarith [hM_nn])
      simpa [mul_assoc] using this

    have h_drift : ‖x‖ * (1 + ‖x‖^M) ≤ 2 * (1 + ‖x‖^(2 * M)) := by
      have hm'_ge_one : (1 : ℝ) ≤ 2 * M := by nlinarith [hM_ge_one]
      have hx_le : ‖x‖ ≤ 1 + ‖x‖^(2 * M) :=
        rpow_le_one_add_rpow_of_exponent_ge_one (t := ‖x‖) ht hm'_ge_one
      have hxm_le : ‖x‖^(M + 1) ≤ 1 + ‖x‖^(2 * M) := by
        have h_exp : M + 1 ≤ 2 * M := by nlinarith [hM_ge_one]
        by_cases hx1 : ‖x‖ ≤ 1
        · have : ‖x‖^(M + 1) ≤ 1 := Real.rpow_le_one ht hx1 (by linarith [hM_nn])
          linarith [this, Real.rpow_nonneg ht (2 * M)]
        · have hx1' : 1 ≤ ‖x‖ := le_of_lt (lt_of_not_ge hx1)
          have : ‖x‖^(M + 1) ≤ ‖x‖^(2 * M) :=
            Real.rpow_le_rpow_of_exponent_le hx1' h_exp
          linarith [this, Real.rpow_nonneg ht (2 * M)]
      have hx_mul : ‖x‖ * ‖x‖^M = ‖x‖^(M + 1) := by
        by_cases hx0 : ‖x‖ = 0
        ·
          have hne : M + 1 ≠ 0 := by nlinarith [hM_ge_one]
          simp [hx0, Real.zero_rpow hne]
        · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne ht (Ne.symm hx0)
          calc ‖x‖ * ‖x‖^M
              = ‖x‖^(1 : ℝ) * ‖x‖^M := by simp [Real.rpow_one]
            _ = ‖x‖^(1 + M) := by
                simpa [Real.rpow_one] using (Real.rpow_add hxpos (1 : ℝ) M).symm
            _ = ‖x‖^(M + 1) := by ring_nf
      calc ‖x‖ * (1 + ‖x‖^M)
          = ‖x‖ + ‖x‖ * ‖x‖^M := by ring
        _ = ‖x‖ + ‖x‖^(M + 1) := by simp [hx_mul]
        _ ≤ (1 + ‖x‖^(2 * M)) + (1 + ‖x‖^(2 * M)) := by gcongr
        _ = 2 * (1 + ‖x‖^(2 * M)) := by ring

    have hu1 : ContDiff ℝ 1 u := hu_smooth.of_le (by norm_num)
    have hu_diff : DifferentiableAt ℝ u x :=
      (hu1.differentiable one_ne_zero).differentiableAt
    have hL := ouGeneratorEuc_norm_le u x hu_diff
    calc ‖ouGeneratorEuc u x‖
        ≤ n * ‖fderiv ℝ (fderiv ℝ u) x‖ + n * ‖x‖ * ‖fderiv ℝ u x‖ := hL
      _ ≤ n * (2 * C₂ * (1 + ‖x‖^M)) + n * ‖x‖ * (2 * C₁ * (1 + ‖x‖^M)) := by
          gcongr
      _ ≤ (4 * n * C₂) * (1 + ‖x‖^(2 * M)) + (4 * n * C₁) * (1 + ‖x‖^(2 * M)) := by
          have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
          have hC1 : 0 ≤ C₁ := le_of_lt hC₁
          have hC2 : 0 ≤ C₂ := le_of_lt hC₂
          have h1' :
              n * (2 * C₂ * (1 + ‖x‖^M)) ≤ (4 * n * C₂) * (1 + ‖x‖^(2 * M)) := by
            have hfac : 0 ≤ n * (2 * C₂) := by positivity
            have := mul_le_mul_of_nonneg_left h_one_add_M_le hfac
            nlinarith
          have h2' :
              n * ‖x‖ * (2 * C₁ * (1 + ‖x‖^M)) ≤ (4 * n * C₁) * (1 + ‖x‖^(2 * M)) := by
            have hfac : 0 ≤ n * (2 * C₁) := by positivity
            have := mul_le_mul_of_nonneg_left h_drift hfac
            nlinarith
          linarith [h1', h2']
      _ ≤ (4 * (n + 1) * (C₁ + C₂ + 1)) * (1 + ‖x‖^(2 * M)) := by
          have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
          have hcoef : 4 * n * C₂ + 4 * n * C₁ ≤ 4 * (n + 1) * (C₁ + C₂ + 1) := by
            nlinarith [hC₁.le, hC₂.le, hn]
          have hxnonneg : 0 ≤ 1 + ‖x‖^(2 * M) := by
            have := Real.rpow_nonneg (norm_nonneg x) (2 * M)
            linarith
          nlinarith [hcoef, hxnonneg]
      _ = (4 * (n + 1) * (C₁ + C₂ + 1)) * (1 + ‖x‖^m') := by
          simp [m']

  obtain ⟨C', m', hC', hm', hLu_bound⟩ := h_Lu_poly_growth
  have h_Lu_int : Integrable (fun x => ouGeneratorEuc u x) (gaussianMeasureEuc n) := by
    have h_meas : AEStronglyMeasurable (fun x => ouGeneratorEuc u x) (gaussianMeasureEuc n) := by
      have h_cont : Continuous (ouGeneratorEuc u) := by
        have hu2 : ContDiff ℝ 2 u := hu_smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
        simpa using (ouGeneratorEuc_contDiff (k := (0 : ℕ∞)) u (by simpa using hu2)).continuous
      exact h_cont.aestronglyMeasurable
    have h_bound : ∀ x, |ouGeneratorEuc u x| ≤ C' * (1 + ‖x‖^m') := fun x => by
      calc |ouGeneratorEuc u x| = ‖ouGeneratorEuc u x‖ := (Real.norm_eq_abs _).symm
        _ ≤ C' * (1 + ‖x‖^m') := hLu_bound x
    exact polynomial_growth_integrable_gaussianMeasureEuc (fun x => ouGeneratorEuc u x) hm' h_meas h_bound

  have h_wQ_meas : AEStronglyMeasurable (fun x => weightedQuantile v x) (gaussianMeasureEuc n) := by
    -- `weightedQuantile v` is continuous when `v` is `C¹` since it is built from `v` and `eGrad v`.
    have hv1 : ContDiff ℝ 1 v := hv_smooth
    have hv0 : ContDiff ℝ 0 v := hv1.of_le (by norm_num : (0 : WithTop ℕ∞) ≤ 1)
    have hv_cont : Continuous v := hv0.continuous
    have heGrad_cont : ∀ i : Fin n, Continuous fun x => eGrad v x i := fun i =>
      (eGrad_contDiff (n := n) (m := (0 : ℕ∞)) v (by simpa using hv1) i).continuous
    have h_grad_sq_cont : Continuous fun x => ∑ i : Fin n, (eGrad v x i)^2 := by
      classical
      simpa using
        (continuous_finsetSum Finset.univ (fun i _ => (heGrad_cont i).pow 2))
    let denom : GaussianSpaceEuc n → ℝ := fun x => Real.sqrt (1 + ∑ i : Fin n, (eGrad v x i)^2)
    have h_denom_cont : Continuous denom := by
      have h_inside : Continuous fun x => (1 : ℝ) + ∑ i : Fin n, (eGrad v x i)^2 :=
        continuous_const.add h_grad_sq_cont
      change Continuous ((fun r : ℝ => Real.sqrt r) ∘
        fun x => (1 : ℝ) + ∑ i : Fin n, (eGrad v x i)^2)
      exact continuous_sqrt.comp h_inside
    have h_denom_ne : ∀ x, denom x ≠ 0 := by
      intro x
      have hsum_nn : 0 ≤ ∑ i : Fin n, (eGrad v x i)^2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hpos : 0 < (1 : ℝ) + ∑ i : Fin n, (eGrad v x i)^2 := by linarith
      simpa [denom] using (Real.sqrt_ne_zero').2 hpos
    have h_cont' : Continuous fun x => v x / denom x := hv_cont.div h_denom_cont h_denom_ne
    have h_eq : (fun x => v x / denom x) = weightedQuantile v := by
      funext x
      simp [weightedQuantile, denom]
    simpa [h_eq] using h_cont'.aestronglyMeasurable
  have h_wQ_bdd : ∀ᵐ x ∂gaussianMeasureEuc n, ‖weightedQuantile v x‖ ≤ max B 1 :=
    ae_of_all _ h_wQ_bounded
  exact h_Lu_int.bdd_mul h_wQ_meas h_wQ_bdd

/-- Integrability of `carreduChampEuc u (ouGeneratorEuc u)`, for `u` of class `C⁴` whose
derivatives of order at most 3 have polynomial growth.

The carré du champ `Γ(u, Lu) = ⟨∇u, ∇Lu⟩` satisfies `|Γ(u, Lu)| ≤ ‖Du‖ · ‖D(Lu)‖`
(`abs_carreduChampEuc_le_fderiv_mul`), and both factors have polynomial growth by the
derivative bounds. -/
lemma integrable_carreduChampEuc_ouGenerator {n : ℕ}
    (u : GaussianSpaceEuc n → ℝ)
    (hu_smooth : ContDiff ℝ 4 u)
    (hu_deriv_growth : ∀ k : ℕ, k ≤ 3 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ C * (1 + ‖x‖^m)) :
    Integrable (fun x => carreduChampEuc u (ouGeneratorEuc u) x) (gaussianMeasureEuc n) := by
  -- Γ(u, Lu) has polynomial growth: |Γ(u, Lu)| ≤ ‖∇u‖ · ‖∇(Lu)‖ by Cauchy–Schwarz, and both
  -- factors have polynomial growth.
  have h_gamma_poly : ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧
      ∀ x, |carreduChampEuc u (ouGeneratorEuc u) x| ≤ C' * (1 + ‖x‖^m') := by
    classical
    obtain ⟨C1, m1, hC1, hm1, hDu_raw⟩ := hu_deriv_growth 1 (by norm_num)
    have hDu : ∀ x, ‖fderiv ℝ u x‖ ≤ C1 * (1 + ‖x‖^m1) := by
      intro x
      simpa [norm_iteratedFDeriv_one] using hDu_raw x

    obtain ⟨C2, m2, hC2, hm2, hD2⟩ := hu_deriv_growth 2 (by norm_num)
    obtain ⟨C3, m3, hC3, hm3, hD3⟩ := hu_deriv_growth 3 (by norm_num)

    have hx_growth : ∀ x : GaussianSpaceEuc n, ‖(‖x‖ : ℝ)‖ ≤ 1 * (1 + ‖x‖^(1 : ℝ)) := by
      intro x
      have : ‖x‖ ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
      simp [Real.rpow_one]
    have h_xD2_poly :
        ∃ Cx mx : ℝ, 0 < Cx ∧ 0 ≤ mx ∧
          ∀ x, ‖(‖x‖ : ℝ) * ‖iteratedFDeriv ℝ 2 u x‖‖ ≤ Cx * (1 + ‖x‖^mx) := by
      refine mul_polyGrowth (n := n)
        (f := fun x => (‖x‖ : ℝ)) (g := fun x => ‖iteratedFDeriv ℝ 2 u x‖)
        (C₁ := 1) (m₁ := 1) (C₂ := C2) (m₂ := m2)
        (by norm_num) (by norm_num) hC2 hm2 hx_growth (fun x => ?_)
      simpa using hD2 x
    obtain ⟨Cx, mx, hCx, hmx, hxD2⟩ := h_xD2_poly

    have hu3 : ContDiff ℝ 3 u := hu_smooth.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
    have hDLu_poly : ∃ CLu mLu : ℝ, 0 < CLu ∧ 0 ≤ mLu ∧
        ∀ x, ‖fderiv ℝ (ouGeneratorEuc u) x‖ ≤ CLu * (1 + ‖x‖^mLu) := by
      set mLu : ℝ := max m3 (max m1 mx)
      have hmLu : 0 ≤ mLu := by
        have : 0 ≤ max m1 mx := le_max_of_le_left hm1
        have : 0 ≤ max m3 (max m1 mx) := le_max_of_le_left hm3
        simpa [mLu] using this
      refine ⟨2 * ((n : ℝ)^2 * C3 + (n : ℝ) * C1 + (n : ℝ)^2 * Cx) + 1, mLu, by positivity, hmLu,
        fun x => ?_⟩
      have ht : 0 ≤ ‖x‖ := norm_nonneg x
      have hm3_le : m3 ≤ mLu := by simp [mLu]
      have hm1_le : m1 ≤ mLu := by
        have : m1 ≤ max m1 mx := le_max_left _ _
        exact le_trans this (by simp [mLu])
      have hmx_le : mx ≤ mLu := by
        have : mx ≤ max m1 mx := le_max_right _ _
        exact le_trans this (by simp [mLu])
      have hD3_lu : ‖iteratedFDeriv ℝ 3 u x‖ ≤ 2 * C3 * (1 + ‖x‖^mLu) :=
        polyGrowth_lift_exponent (hD3 x) ht (le_of_lt hC3) hm3 hmLu hm3_le
      have hDu_lu : ‖fderiv ℝ u x‖ ≤ 2 * C1 * (1 + ‖x‖^mLu) :=
        polyGrowth_lift_exponent (hDu x) ht (le_of_lt hC1) hm1 hmLu hm1_le
      have hxD2_lu : ‖(‖x‖ : ℝ) * ‖iteratedFDeriv ℝ 2 u x‖‖ ≤ 2 * Cx * (1 + ‖x‖^mLu) :=
        polyGrowth_lift_exponent (hxD2 x) ht (le_of_lt hCx) hmx hmLu hmx_le
      have hDLu_bd := fderiv_ouGeneratorEuc_bound (n := n) u hu3 x
      have hxD2_simp :
          ‖x‖ * ‖iteratedFDeriv ℝ 2 u x‖ ≤ 2 * Cx * (1 + ‖x‖^mLu) := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg _))]
          using hxD2_lu
      calc
        ‖fderiv ℝ (ouGeneratorEuc u) x‖
            ≤ (n : ℝ)^2 * ‖iteratedFDeriv ℝ 3 u x‖ + (n : ℝ) * ‖fderiv ℝ u x‖ +
                (n : ℝ)^2 * ‖x‖ * ‖iteratedFDeriv ℝ 2 u x‖ := hDLu_bd
        _ ≤ (n : ℝ)^2 * (2 * C3 * (1 + ‖x‖^mLu)) + (n : ℝ) * (2 * C1 * (1 + ‖x‖^mLu)) +
              (n : ℝ)^2 * (2 * Cx * (1 + ‖x‖^mLu)) := by
              have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
              have hn2 : 0 ≤ (n : ℝ)^2 := by positivity
              have h1 :
                  (n : ℝ)^2 * ‖iteratedFDeriv ℝ 3 u x‖ ≤ (n : ℝ)^2 * (2 * C3 * (1 + ‖x‖^mLu)) :=
                mul_le_mul_of_nonneg_left hD3_lu hn2
              have h2 :
                  (n : ℝ) * ‖fderiv ℝ u x‖ ≤ (n : ℝ) * (2 * C1 * (1 + ‖x‖^mLu)) :=
                mul_le_mul_of_nonneg_left hDu_lu hn
              have h3 :
                  (n : ℝ)^2 * ‖x‖ * ‖iteratedFDeriv ℝ 2 u x‖ ≤ (n : ℝ)^2 * (2 * Cx * (1 + ‖x‖^mLu)) := by
                have h3' := mul_le_mul_of_nonneg_left hxD2_simp hn2
                simpa [mul_assoc] using h3'
              nlinarith [h1, h2, h3]
        _ = 2 * ((n : ℝ)^2 * C3 + (n : ℝ) * C1 + (n : ℝ)^2 * Cx) * (1 + ‖x‖^mLu) := by ring
        _ ≤ (2 * ((n : ℝ)^2 * C3 + (n : ℝ) * C1 + (n : ℝ)^2 * Cx) + 1) * (1 + ‖x‖^mLu) := by
              have hpos : 0 ≤ (1 : ℝ) + ‖x‖^mLu := by positivity
              nlinarith

    obtain ⟨CLu, mLu, hCLu, hmLu, hDLu⟩ := hDLu_poly

    have h_prod_poly :
        ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
          ∀ x, ‖(‖fderiv ℝ u x‖ : ℝ) * ‖fderiv ℝ (ouGeneratorEuc u) x‖‖ ≤
            C * (1 + ‖x‖^m) := by
      refine mul_polyGrowth (n := n)
        (f := fun x => (‖fderiv ℝ u x‖ : ℝ))
        (g := fun x => ‖fderiv ℝ (ouGeneratorEuc u) x‖)
        (C₁ := C1) (m₁ := m1) (C₂ := CLu) (m₂ := mLu)
        hC1 hm1 hCLu hmLu (fun x => ?_) (fun x => ?_)
      · simpa using hDu x
      · simpa using hDLu x
    obtain ⟨Cprod, mprod, hCprod, hmprod, hprod_bd⟩ := h_prod_poly

    refine ⟨Cprod, mprod, hCprod, hmprod, fun x => ?_⟩
    have hu1 : ContDiff ℝ 1 u := hu_smooth.of_le (by norm_num)
    have hLu1 : ContDiff ℝ 1 (ouGeneratorEuc u) := by
      have hu3' : ContDiff ℝ (1 + 2) u := by
        change ContDiff ℝ 3 u
        exact hu_smooth.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
      simpa using (ouGeneratorEuc_contDiff (n := n) (k := (1 : ℕ∞)) u (by simpa using hu3'))
    have hu_diff : DifferentiableAt ℝ u x :=
      (hu1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
    have hLu_diff : DifferentiableAt ℝ (ouGeneratorEuc u) x :=
      (hLu1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
    have h_abs_le :
        |carreduChampEuc u (ouGeneratorEuc u) x| ≤
          ‖fderiv ℝ u x‖ * ‖fderiv ℝ (ouGeneratorEuc u) x‖ :=
      abs_carreduChampEuc_le_fderiv_mul (n := n) u (ouGeneratorEuc u) x hu_diff hLu_diff
    have h_prod_simp :
        ‖(‖fderiv ℝ u x‖ : ℝ) * ‖fderiv ℝ (ouGeneratorEuc u) x‖‖ =
          ‖fderiv ℝ u x‖ * ‖fderiv ℝ (ouGeneratorEuc u) x‖ := by
      simp
    have h_prod_le : ‖(‖fderiv ℝ u x‖ : ℝ) * ‖fderiv ℝ (ouGeneratorEuc u) x‖‖ ≤
        Cprod * (1 + ‖x‖^mprod) := hprod_bd x
    calc
      |carreduChampEuc u (ouGeneratorEuc u) x|
          ≤ ‖fderiv ℝ u x‖ * ‖fderiv ℝ (ouGeneratorEuc u) x‖ := h_abs_le
      _ = ‖(‖fderiv ℝ u x‖ : ℝ) * ‖fderiv ℝ (ouGeneratorEuc u) x‖‖ := by
            simp [h_prod_simp]
      _ ≤ Cprod * (1 + ‖x‖^mprod) := h_prod_le

  obtain ⟨C', m', hC', hm', h_bound⟩ := h_gamma_poly
  have h_meas : AEStronglyMeasurable (fun x => carreduChampEuc u (ouGeneratorEuc u) x)
      (gaussianMeasureEuc n) := by
    have hLu_smooth : ContDiff ℝ 2 (ouGeneratorEuc u) := by
      have : ContDiff ℝ (2 + 2) u := by
        change ContDiff ℝ 4 u
        exact hu_smooth
      exact ouGeneratorEuc_contDiff (k := (2 : ℕ∞)) u (by simpa using this)
    have h_gamma_cont : Continuous (fun x => carreduChampEuc u (ouGeneratorEuc u) x) := by
      have h1 : ContDiff ℝ (0 + 1) u := by simpa using hu_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)
      have h2 : ContDiff ℝ (0 + 1) (ouGeneratorEuc u) := by simpa using hLu_smooth.of_le (by norm_num)
      exact (carreduChampEuc_contDiff u (ouGeneratorEuc u) h1 h2).continuous
    exact h_gamma_cont.aestronglyMeasurable
  exact polynomial_growth_integrable_gaussianMeasureEuc _ hm' h_meas h_bound

/-- Integrability of `carreduChampEuc u (ouGeneratorEuc u) * weight`, for `u` as in
`integrable_carreduChampEuc_ouGenerator` and a measurable bounded `weight`: `Γ(u, Lu)` is
integrable by that lemma. -/
lemma integrable_carreduChampEuc_ouGenerator_mul_weight {n : ℕ}
    (u : GaussianSpaceEuc n → ℝ)
    (weight : GaussianSpaceEuc n → ℝ)
    (hu_smooth : ContDiff ℝ 4 u)
    (hweight_meas : AEStronglyMeasurable weight (gaussianMeasureEuc n))
    (hweight_bounded : ∃ B : ℝ, ∀ x, |weight x| ≤ B)
    (hu_deriv_growth : ∀ k : ℕ, k ≤ 3 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ C * (1 + ‖x‖^m)) :
    Integrable (fun x => carreduChampEuc u (ouGeneratorEuc u) x * weight x)
        (gaussianMeasureEuc n) := by
  have h_gamma_int : Integrable (fun x => carreduChampEuc u (ouGeneratorEuc u) x)
      (gaussianMeasureEuc n) :=
    integrable_carreduChampEuc_ouGenerator u hu_smooth (fun k hk =>
      hu_deriv_growth k (Nat.le_trans hk (by norm_num)))
  obtain ⟨B, hB⟩ := hweight_bounded
  have hweight_ae_bdd : ∀ᵐ x ∂gaussianMeasureEuc n, ‖weight x‖ ≤ max B 1 :=
    ae_of_all _ (fun x => by
      calc ‖weight x‖ = |weight x| := Real.norm_eq_abs _
        _ ≤ B := hB x
        _ ≤ max B 1 := le_max_left B 1)
  exact h_gamma_int.mul_bdd hweight_meas hweight_ae_bdd

/-- Integrability of `bakryLedouxGap u v weight`, for `u` of class `C⁴`, `v` of class `C³`, a
measurable bounded `weight`, and polynomial growth of the derivatives of `u` up to order 3 and
of `v` up to order 2. -/
lemma integrable_bakryLedouxGap {n : ℕ}
    (u v : GaussianSpaceEuc n → ℝ)
    (weight : GaussianSpaceEuc n → ℝ)
    (hu_smooth : ContDiff ℝ 4 u)
    (hv_smooth : ContDiff ℝ 3 v)
    (hweight_meas : AEStronglyMeasurable weight (gaussianMeasureEuc n))
    (hweight_bounded : ∃ B : ℝ, ∀ x, |weight x| ≤ B)
    (hu_deriv_growth : ∀ k : ℕ, k ≤ 3 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ C * (1 + ‖x‖^m))
    (hv_deriv_growth : ∀ k : ℕ, k ≤ 2 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤ C * (1 + ‖x‖^m)) :
    Integrable (fun x => bakryLedouxGap u v weight x) (gaussianMeasureEuc n) := by
  -- `bakryLedouxGap = Γ(u, Lu)(1 - W) - Γ(wQ, u)`: the first term is integrable times bounded,
  -- the second has polynomial growth.
  simp only [bakryLedouxGap]
  apply Integrable.sub
  · -- the term `Γ(u, Lu)(1 - W)`
    have h_gamma_int := integrable_carreduChampEuc_ouGenerator u hu_smooth hu_deriv_growth
    obtain ⟨B, hB⟩ := hweight_bounded
    have h1mW_bdd : ∀ x, ‖1 - weight x‖ ≤ 1 + B := fun x => by
      have h := hB x
      calc ‖1 - weight x‖ = |1 - weight x| := Real.norm_eq_abs _
        _ ≤ |1| + |weight x| := abs_sub (1 : ℝ) (weight x)
        _ = 1 + |weight x| := by simp
        _ ≤ 1 + B := by linarith [h]
    have h1mW_meas : AEStronglyMeasurable (fun x => 1 - weight x) (gaussianMeasureEuc n) := by
      simpa [Pi.sub_def] using (aestronglyMeasurable_const.sub hweight_meas)
    exact h_gamma_int.mul_bdd h1mW_meas (ae_of_all _ h1mW_bdd)
  · -- the term `Γ(wQ, u)`, which has polynomial growth
    have h_poly : ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧
        ∀ x, |carreduChamp_weightedQuantile_u u v x| ≤ C' * (1 + ‖x‖^m') := by
      classical
      -- Rewrite `carreduChamp_weightedQuantile_u` as a carré du champ.
      have h_wQ_eq : ∀ x,
          carreduChamp_weightedQuantile_u u v x = carreduChampEuc (weightedQuantile v) u x := by
        intro x
        simp [carreduChampEuc_weightedQuantile_eq u v hv_smooth x]

      obtain ⟨Cu1, mu1, hCu1, hmu1, hDu_raw⟩ := hu_deriv_growth 1 (by norm_num)
      have hDu : ∀ x, ‖fderiv ℝ u x‖ ≤ Cu1 * (1 + ‖x‖^mu1) := by
        intro x
        simpa [norm_iteratedFDeriv_one] using hDu_raw x

      obtain ⟨Cv0, mv0, hCv0, hmv0, hv0_raw⟩ := hv_deriv_growth 0 (by norm_num)
      obtain ⟨Cv1, mv1, hCv1, hmv1, hv1_raw⟩ := hv_deriv_growth 1 (by norm_num)
      obtain ⟨Cv2, mv2, hCv2, hmv2, hv2_raw⟩ := hv_deriv_growth 2 (by norm_num)
      have hv0 : ∀ x, ‖v x‖ ≤ Cv0 * (1 + ‖x‖^mv0) := by
        intro x
        simpa [norm_iteratedFDeriv_zero] using hv0_raw x
      have hDv : ∀ x, ‖fderiv ℝ v x‖ ≤ Cv1 * (1 + ‖x‖^mv1) := by
        intro x
        simpa [norm_iteratedFDeriv_one] using hv1_raw x
      have hD2v : ∀ x, ‖iteratedFDeriv ℝ 2 v x‖ ≤ Cv2 * (1 + ‖x‖^mv2) := hv2_raw

      have h_vD2_poly :
          ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
            ∀ x, ‖(‖v x‖ : ℝ) * ‖iteratedFDeriv ℝ 2 v x‖‖ ≤ C * (1 + ‖x‖^m) := by
        refine mul_polyGrowth (n := n)
          (f := fun x => (‖v x‖ : ℝ)) (g := fun x => ‖iteratedFDeriv ℝ 2 v x‖)
          (C₁ := Cv0) (m₁ := mv0) (C₂ := Cv2) (m₂ := mv2)
          hCv0 hmv0 hCv2 hmv2 (fun x => ?_) (fun x => ?_)
        · simpa using hv0 x
        · simpa using hD2v x
      obtain ⟨Cvd2, mvd2, hCvd2, hmvd2, hvd2_bd⟩ := h_vD2_poly

      -- Combine to get polynomial growth for ‖D(weightedQuantile v)‖.
      have hv2 : ContDiff ℝ 2 v := hv_smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
      have hDwQ_poly : ∃ Cw mw : ℝ, 0 < Cw ∧ 0 ≤ mw ∧
          ∀ x, ‖fderiv ℝ (weightedQuantile v) x‖ ≤ Cw * (1 + ‖x‖^mw) := by
        set mw : ℝ := max mv1 mvd2
        have hmw : 0 ≤ mw := le_max_of_le_left hmv1
        refine ⟨2 * (Cv1 + (n : ℝ) * Cvd2), mw, by positivity, hmw, fun x => ?_⟩
        have ht : 0 ≤ ‖x‖ := norm_nonneg x
        have hmv1_le : mv1 ≤ mw := by simp [mw]
        have hmvd2_le : mvd2 ≤ mw := by simp [mw]
        have hDv_m : ‖fderiv ℝ v x‖ ≤ 2 * Cv1 * (1 + ‖x‖^mw) :=
          polyGrowth_lift_exponent (hDv x) ht (le_of_lt hCv1) hmv1 hmw hmv1_le
        have hvd2_m : ‖(‖v x‖ : ℝ) * ‖iteratedFDeriv ℝ 2 v x‖‖ ≤ 2 * Cvd2 * (1 + ‖x‖^mw) :=
          polyGrowth_lift_exponent (hvd2_bd x) ht (le_of_lt hCvd2) hmvd2 hmw hmvd2_le
        have hvd2_simp :
            (n : ℝ) * ‖v x‖ * ‖iteratedFDeriv ℝ 2 v x‖ ≤ (n : ℝ) * (2 * Cvd2 * (1 + ‖x‖^mw)) := by
          have := hvd2_m
          have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
          have hprod :
              ‖v x‖ * ‖iteratedFDeriv ℝ 2 v x‖ ≤ 2 * Cvd2 * (1 + ‖x‖^mw) := by
            simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
              using this
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left hprod hn
        have h_wQ_bd := weightedQuantile_fderiv_bound (n := n) v hv_smooth x
        calc
          ‖fderiv ℝ (weightedQuantile v) x‖
              ≤ ‖fderiv ℝ v x‖ + (n : ℝ) * ‖v x‖ * ‖iteratedFDeriv ℝ 2 v x‖ := h_wQ_bd
          _ ≤ 2 * Cv1 * (1 + ‖x‖^mw) + (n : ℝ) * (2 * Cvd2 * (1 + ‖x‖^mw)) := by
                gcongr
          _ = 2 * (Cv1 + (n : ℝ) * Cvd2) * (1 + ‖x‖^mw) := by ring

      obtain ⟨Cw, mw, hCw, hmw, hDwQ⟩ := hDwQ_poly

      have h_prod_poly :
          ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
            ∀ x, ‖(‖fderiv ℝ (weightedQuantile v) x‖ : ℝ) * ‖fderiv ℝ u x‖‖ ≤
              C * (1 + ‖x‖^m) := by
        refine mul_polyGrowth (n := n)
          (f := fun x => (‖fderiv ℝ (weightedQuantile v) x‖ : ℝ))
          (g := fun x => ‖fderiv ℝ u x‖)
          (C₁ := Cw) (m₁ := mw) (C₂ := Cu1) (m₂ := mu1)
          hCw hmw hCu1 hmu1 (fun x => ?_) (fun x => ?_)
        · simpa using hDwQ x
        · simpa using hDu x
      obtain ⟨Cprod, mprod, hCprod, hmprod, hprod_bd⟩ := h_prod_poly

      refine ⟨Cprod, mprod, hCprod, hmprod, fun x => ?_⟩
      have hwQ1 : ContDiff ℝ 1 (weightedQuantile v) := weightedQuantile_contDiff (n := n) v (k := 1) hv_smooth
      have hu1 : ContDiff ℝ 1 u := hu_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)
      have hwQ_diff : DifferentiableAt ℝ (weightedQuantile v) x :=
        (hwQ1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
      have hu_diff : DifferentiableAt ℝ u x :=
        (hu1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
      have h_abs_le :
          |carreduChampEuc (weightedQuantile v) u x| ≤
            ‖fderiv ℝ (weightedQuantile v) x‖ * ‖fderiv ℝ u x‖ :=
        abs_carreduChampEuc_le_fderiv_mul (n := n) (weightedQuantile v) u x hwQ_diff hu_diff
      have hprod_simp :
          ‖(‖fderiv ℝ (weightedQuantile v) x‖ : ℝ) * ‖fderiv ℝ u x‖‖ =
            ‖fderiv ℝ (weightedQuantile v) x‖ * ‖fderiv ℝ u x‖ := by
        simp
      have h_prod_le :
          ‖(‖fderiv ℝ (weightedQuantile v) x‖ : ℝ) * ‖fderiv ℝ u x‖‖ ≤
            Cprod * (1 + ‖x‖^mprod) := hprod_bd x
      have h_eq' : carreduChamp_weightedQuantile_u u v x = carreduChampEuc (weightedQuantile v) u x := by
        simp [h_wQ_eq x]
      calc
        |carreduChamp_weightedQuantile_u u v x|
            = |carreduChampEuc (weightedQuantile v) u x| := by simp [h_wQ_eq x]
        _ ≤ ‖fderiv ℝ (weightedQuantile v) x‖ * ‖fderiv ℝ u x‖ := h_abs_le
        _ = ‖(‖fderiv ℝ (weightedQuantile v) x‖ : ℝ) * ‖fderiv ℝ u x‖‖ := by
              simp [hprod_simp]
        _ ≤ Cprod * (1 + ‖x‖^mprod) := h_prod_le
    obtain ⟨C', m', hC', hm', h_bound⟩ := h_poly
    have h_meas : AEStronglyMeasurable (fun x => carreduChamp_weightedQuantile_u u v x)
        (gaussianMeasureEuc n) := by
      have hwQ1 : ContDiff ℝ 1 (weightedQuantile v) := weightedQuantile_contDiff (n := n) v (k := 1) hv_smooth
      have hu1 : ContDiff ℝ 1 u := hu_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)
      have h_cont : Continuous (fun x => carreduChampEuc (weightedQuantile v) u x) := by
        have h1 : ContDiff ℝ (0 + 1) (weightedQuantile v) := by simpa using hwQ1
        have h2 : ContDiff ℝ (0 + 1) u := by simpa using hu1
        exact (carreduChampEuc_contDiff (n := n) (k := (0 : ℕ∞)) (weightedQuantile v) u h1 h2).continuous
      have h_eq : (fun x => carreduChamp_weightedQuantile_u u v x) =
          fun x => carreduChampEuc (weightedQuantile v) u x := by
        funext x
        simp [carreduChampEuc_weightedQuantile_eq u v hv_smooth x]
      simpa [h_eq] using h_cont.aestronglyMeasurable
    exact polynomial_growth_integrable_gaussianMeasureEuc _ hm' h_meas h_bound

/-- Integrability of `carreduChamp2Euc u` (the iterated carré du champ Γ₂).

Γ₂(u) = ½(L(Γ(u)) - 2Γ(u, Lu)) involves derivatives up to order 4. -/
lemma integrable_carreduChamp2Euc {n : ℕ}
    (u : GaussianSpaceEuc n → ℝ)
    (hu_smooth : ContDiff ℝ 4 u)
    (hu_deriv_growth : ∀ k : ℕ, k ≤ 4 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ C * (1 + ‖x‖^m)) :
    Integrable (fun x => carreduChamp2Euc u x) (gaussianMeasureEuc n) := by
  -- Γ₂(u) = ½(L(Γ(u)) - 2Γ(u, Lu)) has polynomial growth from derivatives up to order 4
  have h_poly : ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧
      ∀ x, |carreduChamp2Euc u x| ≤ C' * (1 + ‖x‖^m') := by
    classical
    -- Use the Bochner identity Γ₂(u) = ‖Hess u‖² + Γ(u).
    have hu3 : ContDiff ℝ 3 u := hu_smooth.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
    have h_eq : ∀ x, carreduChamp2Euc u x = eHessNormSq u x + carreduChampSelfEuc u x :=
      fun x => carreduChamp2Euc_eq_hessNormSq_add_gamma (n := n) u hu3 x

    obtain ⟨C2, m2, hC2, hm2, hD2⟩ := hu_deriv_growth 2 (by norm_num)
    have hu2 : ContDiff ℝ 2 u := hu_smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
    have h_hess_poly := eHessNormSq_polynomial_growth u hu2 C2 m2 hC2 hm2 hD2
    obtain ⟨Ch', mh', hCh', hmh', h_hess_bd⟩ := h_hess_poly

    obtain ⟨C1, m1, hC1, hm1, hD1⟩ := hu_deriv_growth 1 (by norm_num)
    have hu1 : ContDiff ℝ 1 u := hu_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)
    have hDu : ∀ x, ‖fderiv ℝ u x‖ ≤ C1 * (1 + ‖x‖^m1) := by
      intro x; simpa [norm_iteratedFDeriv_one] using hD1 x
    have h_gamma_poly := carreduChampSelfEuc_polynomial_growth u hu1 C1 m1 hC1 hm1 hDu
    obtain ⟨Cg', mg', hCg', hmg', h_gamma_bd⟩ := h_gamma_poly

    refine ⟨2 * (Ch' + Cg'), max mh' mg', by positivity, by
      have : 0 ≤ max mh' mg' := le_max_of_le_left hmh'
      simpa using this, fun x => ?_⟩
    have h1 : |eHessNormSq u x| ≤ 2 * Ch' * (1 + ‖x‖^(max mh' mg')) := by
      have ht : 0 ≤ ‖x‖ := norm_nonneg x
      have hm' : 0 ≤ max mh' mg' := le_max_of_le_left hmh'
      have hle : mh' ≤ max mh' mg' := le_max_left _ _
      exact polyGrowth_lift_exponent (h_hess_bd x) ht (le_of_lt hCh') hmh' hm' hle
    have h2 : |carreduChampSelfEuc u x| ≤ 2 * Cg' * (1 + ‖x‖^(max mh' mg')) := by
      have ht : 0 ≤ ‖x‖ := norm_nonneg x
      have hm' : 0 ≤ max mh' mg' := le_max_of_le_left hmh'
      have hle : mg' ≤ max mh' mg' := le_max_right _ _
      exact polyGrowth_lift_exponent (h_gamma_bd x) ht (le_of_lt hCg') hmg' hm' hle
    calc
      |carreduChamp2Euc u x|
          = |eHessNormSq u x + carreduChampSelfEuc u x| := by simp [h_eq x]
      _ ≤ |eHessNormSq u x| + |carreduChampSelfEuc u x| := by
            simpa [Real.norm_eq_abs] using
              (norm_add_le (eHessNormSq u x) (carreduChampSelfEuc u x))
      _ ≤ (2 * Ch' * (1 + ‖x‖^(max mh' mg'))) + (2 * Cg' * (1 + ‖x‖^(max mh' mg'))) := by gcongr
      _ = (2 * (Ch' + Cg')) * (1 + ‖x‖^(max mh' mg')) := by ring
  obtain ⟨C', m', hC', hm', h_bound⟩ := h_poly
  have h_meas : AEStronglyMeasurable (fun x => carreduChamp2Euc u x)
      (gaussianMeasureEuc n) := by
    have h_cont : Continuous (carreduChamp2Euc u) := by
      have hu3 : ContDiff ℝ 3 u := hu_smooth.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
      have h_eq : (carreduChamp2Euc u) = fun x => eHessNormSq u x + carreduChampSelfEuc u x := by
        funext x
        simpa using carreduChamp2Euc_eq_hessNormSq_add_gamma (n := n) u hu3 x
      have h_eHess : Continuous (fun x => eHessNormSq u x) :=
        continuous_eHessNormSq (n := n) u (hu_smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4))
      have h_gamma : Continuous (fun x => carreduChampSelfEuc u x) := by
        have hu1 : ContDiff ℝ (0 + 1) u := by
          simpa using hu_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)
        simpa using (carreduChampSelfEuc_contDiff (n := n) (k := (0 : ℕ∞)) u (by simpa using hu1)).continuous
      simpa [h_eq, Pi.add_def] using h_eHess.add h_gamma
    exact h_cont.aestronglyMeasurable
  exact polynomial_growth_integrable_gaussianMeasureEuc _ hm' h_meas h_bound

/-- Integrability of `gapCoeff2 v * eHessNormSq v`.

The coefficient `gapCoeff2 v = φ(v)/√(1+Γv)` is bounded by 1 (`gapCoeff2_bounded`), and the
squared Hessian norm has polynomial growth from the derivative bounds. -/
lemma integrable_gapCoeff2_mul_eHessNormSq {n : ℕ}
    (v : GaussianSpaceEuc n → ℝ)
    (hv_smooth : ContDiff ℝ 2 v)
    (hv_deriv_growth : ∀ k : ℕ, k ≤ 2 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤ C * (1 + ‖x‖^m)) :
    Integrable (fun x => gapCoeff2 v x * eHessNormSq v x) (gaussianMeasureEuc n) := by
  have hB := gapCoeff2_bounded v
  obtain ⟨C2, m2, hC2, hm2, hD2⟩ := hv_deriv_growth 2 (by norm_num)
  obtain ⟨C', m', hC', hm', h_bound⟩ := eHessNormSq_polynomial_growth v hv_smooth C2 m2 hC2 hm2 hD2
  have h_hess_meas : AEStronglyMeasurable (fun x => eHessNormSq v x) (gaussianMeasureEuc n) :=
    (continuous_eHessNormSq (n := n) v hv_smooth).aestronglyMeasurable
  have h_hess_int := polynomial_growth_integrable_gaussianMeasureEuc
      (fun x => eHessNormSq v x) hm' h_hess_meas h_bound
  have hv1 : ContDiff ℝ 1 v := hv_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hcoeff_meas : AEStronglyMeasurable (fun x => gapCoeff2 v x) (gaussianMeasureEuc n) :=
    (gapCoeff2_continuous v hv1).aestronglyMeasurable
  exact h_hess_int.bdd_mul hcoeff_meas (ae_of_all _ (fun x => by
    calc ‖gapCoeff2 v x‖ = |gapCoeff2 v x| := Real.norm_eq_abs _
      _ ≤ 1 := hB x
      _ ≤ max 1 1 := le_max_left 1 1))

/-- Integrability of `(1/4) * gapCoeff1 v * Γ(Γv)`.

The coefficient `gapCoeff1 v = φ(v)/(1+Γv)^(3/2)` is bounded by 1 (`gapCoeff1_bounded`), and
`Γ(Γv) = |∇(|∇v|²)|²` has polynomial growth from the derivative bounds. -/
lemma integrable_gapCoeff1_mul_gammaGamma {n : ℕ}
    (v : GaussianSpaceEuc n → ℝ)
    (hv_smooth : ContDiff ℝ 2 v)
    (hv_deriv_growth : ∀ k : ℕ, k ≤ 2 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤ C * (1 + ‖x‖^m)) :
    Integrable (fun x => (1/4 : ℝ) * gapCoeff1 v x *
        carreduChampSelfEuc (carreduChampSelfEuc v) x) (gaussianMeasureEuc n) := by
  have hB1 := gapCoeff1_bounded v
  have hB : ∀ x, |(1/4 : ℝ) * gapCoeff1 v x| ≤ 1/4 := fun x => by
    calc |(1/4 : ℝ) * gapCoeff1 v x|
        = (1/4) * |gapCoeff1 v x| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/4)]
      _ ≤ (1/4) * 1 := by gcongr; exact hB1 x
      _ = 1/4 := by norm_num
  -- Γ(Γv) has polynomial growth
  have h_gammaGamma_poly : ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧
      ∀ x, |carreduChampSelfEuc (carreduChampSelfEuc v) x| ≤ C' * (1 + ‖x‖^m') := by
    classical
    obtain ⟨C1, m1, hC1, hm1, hD1⟩ := hv_deriv_growth 1 (by norm_num)
    obtain ⟨C2, m2, hC2, hm2, hD2⟩ := hv_deriv_growth 2 (by norm_num)
    have hDv : ∀ x, ‖fderiv ℝ v x‖ ≤ C1 * (1 + ‖x‖^m1) := by
      intro x
      simpa [norm_iteratedFDeriv_one] using hD1 x
    have hD2v : ∀ x, ‖iteratedFDeriv ℝ 2 v x‖ ≤ C2 * (1 + ‖x‖^m2) := hD2

    have hDGamma_poly : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖fderiv ℝ (carreduChampSelfEuc v) x‖ ≤ C * (1 + ‖x‖^m) := by
      refine carreduChampSelfEuc_fderiv_growth (n := n) v hv_smooth ?_ ?_
      · refine ⟨C1, m1, hC1, hm1, fun x => hDv x⟩
      · refine ⟨C2, m2, hC2, hm2, fun x => hD2v x⟩
    obtain ⟨CΓ, mΓ, hCΓ, hmΓ, hDGamma⟩ := hDGamma_poly

    have hDGamma_sq_poly :
        ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
          ∀ x, ‖(‖fderiv ℝ (carreduChampSelfEuc v) x‖ : ℝ) *
              ‖fderiv ℝ (carreduChampSelfEuc v) x‖‖ ≤ C * (1 + ‖x‖^m) := by
      refine mul_polyGrowth (n := n)
        (f := fun x => (‖fderiv ℝ (carreduChampSelfEuc v) x‖ : ℝ))
        (g := fun x => ‖fderiv ℝ (carreduChampSelfEuc v) x‖)
        (C₁ := CΓ) (m₁ := mΓ) (C₂ := CΓ) (m₂ := mΓ)
        hCΓ hmΓ hCΓ hmΓ (fun x => ?_) (fun x => ?_)
      all_goals
        simpa using hDGamma x
    obtain ⟨Csq, msq, hCsq, hmsq, hDGamma_sq⟩ := hDGamma_sq_poly

    refine ⟨Csq, msq, hCsq, hmsq, fun x => ?_⟩
    -- Bound Γ(Γv) by ‖D(Γv)‖².
    have hGamma1 : ContDiff ℝ 1 (fun x => carreduChampSelfEuc v x) := by
      have hv2 : ContDiff ℝ (1 + 1) v := by
        change ContDiff ℝ 2 v
        exact hv_smooth
      simpa using (carreduChampSelfEuc_contDiff (n := n) (k := (1 : ℕ∞)) v (by simpa using hv2))
    have hGamma_diff : DifferentiableAt ℝ (fun x => carreduChampSelfEuc v x) x :=
      (hGamma1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
    have h_abs_le :
        |carreduChampSelfEuc (carreduChampSelfEuc v) x| ≤
          ‖fderiv ℝ (carreduChampSelfEuc v) x‖ * ‖fderiv ℝ (carreduChampSelfEuc v) x‖ := by
      exact abs_carreduChampEuc_le_fderiv_mul (n := n) (carreduChampSelfEuc v)
        (carreduChampSelfEuc v) x hGamma_diff hGamma_diff
    have h_sq_bd :
        ‖fderiv ℝ (carreduChampSelfEuc v) x‖ * ‖fderiv ℝ (carreduChampSelfEuc v) x‖ ≤
          Csq * (1 + ‖x‖^msq) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        using hDGamma_sq x
    exact le_trans h_abs_le h_sq_bd
  obtain ⟨C', m', hC', hm', h_bound⟩ := h_gammaGamma_poly
  have h_gammaGamma_meas : AEStronglyMeasurable
      (fun x => carreduChampSelfEuc (carreduChampSelfEuc v) x) (gaussianMeasureEuc n) := by
    have hGamma1 : ContDiff ℝ (1 : ℕ∞) (fun x => carreduChampSelfEuc v x) := by
      have hv2 : ContDiff ℝ (1 + 1) v := by
        change ContDiff ℝ 2 v
        exact hv_smooth
      simpa using (carreduChampSelfEuc_contDiff (n := n) (k := (1 : ℕ∞)) v (by simpa using hv2))
    have hGammaGamma0 : ContDiff ℝ (0 : ℕ∞)
        (fun x => carreduChampSelfEuc (fun y => carreduChampSelfEuc v y) x) := by
      simpa using (carreduChampSelfEuc_contDiff (n := n) (k := (0 : ℕ∞))
        (fun y => carreduChampSelfEuc v y) (by simpa using hGamma1))
    simpa using hGammaGamma0.continuous.aestronglyMeasurable
  have h_gammaGamma_int := polynomial_growth_integrable_gaussianMeasureEuc
      (fun x => carreduChampSelfEuc (carreduChampSelfEuc v) x) hm' h_gammaGamma_meas h_bound
  have hv1 : ContDiff ℝ 1 v := hv_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hcoeff_meas : AEStronglyMeasurable (fun x => (1/4 : ℝ) * gapCoeff1 v x) (gaussianMeasureEuc n) :=
    (continuous_const.mul (gapCoeff1_continuous v hv1)).aestronglyMeasurable
  exact h_gammaGamma_int.bdd_mul hcoeff_meas (ae_of_all _ (fun x => by
    calc ‖(1/4 : ℝ) * gapCoeff1 v x‖ = |(1/4 : ℝ) * gapCoeff1 v x| := Real.norm_eq_abs _
      _ ≤ 1/4 := hB x
      _ ≤ max (1/4) 1 := le_max_left (1/4) 1))

end Gaussian
