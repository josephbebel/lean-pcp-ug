import Gaussian.BakryLedoux.Gap.PointwiseAlgebra
import Gaussian.BakryLedoux.Gap.IntegrationByParts
import Gaussian.BakryLedoux.Gap.Endpoint
import Gaussian.BakryLedoux.Growth.Term
import Gaussian.Isoperimetry.Bobkov.Weights
open Finset

/-!
# The velocity integral as a deficit integral

Two ingredients of the integrated velocity inequality
(`velocity_weight_le_carreduChamp_ae`) in the semigroup proof of Bobkov's inequality:

* `velocity_weight_integral_eq_deficit`: given the pointwise splitting of `velocity · W`, the
  integration by parts identity, `∫ Γ(u, Lu) = -∫ Γ₂(u)`, the integrated Bakry–Ledoux gap identity
  and the needed integrability, `∫ velocity · W` equals the deficit integral
  `∫ [(1/4)·gapCoeff1(v)·Γ(Γ(v)) - gapCoeff2(v)·‖Hess v‖²]`;
* `bobkovWeight_fderiv_polynomial_growth`: the Bobkov weight
  `W = 1/√(I(u)² + ‖∇u‖²)` has a derivative of polynomial growth when `u` is `C⁴` with values in
  `[ε, 1 - ε]` and its first two derivatives have polynomial growth. The coordinatewise estimate
  behind it is `bobkovWeight_eGrad_bound_of_coordinate_growth`.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- The velocity integral equals the deficit integral:
`∫ velocity·W = ∫ [(1/4)·gapCoeff1(v)·Γ(Γv) - gapCoeff2(v)·‖Hess v‖²]`.

The hypotheses are the pointwise splitting `velocity·W = -(weightedQuantile v)·Lu + Γ(u,Lu)·W`,
the integration by parts identity `∫ (weightedQuantile v)·Lu = -∫ Γ(weightedQuantile v, u)`,
`∫ Γ(u,Lu) = -∫ Γ₂(u)`, the integrated gap identity
`∫ gap = ∫ [gapCoeff2·‖Hess v‖² - Γ₂(u) - (1/4)·gapCoeff1·Γ(Γv)]`, and integrability of every
term. The proof rearranges `bakryLedouxGap` pointwise to
`Γ(weightedQuantile v, u) = Γ(u,Lu) - Γ(u,Lu)·W - gap`, which gives
`∫ velocity·W = ∫ Γ(u,Lu) - ∫ gap`; the `∫ Γ₂(u)` terms then cancel. -/
lemma velocity_weight_integral_eq_deficit {n : ℕ}
    (u v : GaussianSpaceEuc n → ℝ)
    (weight : GaussianSpaceEuc n → ℝ)
    (velocity : GaussianSpaceEuc n → ℝ)
    (h_velocity_weight_split : ∀ x, velocity x * weight x =
        -weightedQuantile v x * ouGeneratorEuc u x +
        carreduChampEuc u (ouGeneratorEuc u) x * weight x)
    (h_ibp : ∫ x, weightedQuantile v x * ouGeneratorEuc u x ∂gaussianMeasureEuc n =
        -∫ x, carreduChamp_weightedQuantile_u u v x ∂gaussianMeasureEuc n)
    (h_gamma_Lu : ∫ x, carreduChampEuc u (ouGeneratorEuc u) x ∂gaussianMeasureEuc n =
        -∫ x, carreduChamp2Euc u x ∂gaussianMeasureEuc n)
    (h_gap_integral : ∫ x, bakryLedouxGap u v weight x ∂gaussianMeasureEuc n =
        ∫ x, gapCoeff2 v x * eHessNormSq v x - carreduChamp2Euc u x -
          (1/4 : ℝ) * gapCoeff1 v x * carreduChampSelfEuc (carreduChampSelfEuc v) x ∂gaussianMeasureEuc n)
    -- Integrability conditions
    (h_int_wQ_Lu : Integrable (fun x => weightedQuantile v x * ouGeneratorEuc u x) (gaussianMeasureEuc n))
    (h_int_gamma_W : Integrable (fun x => carreduChampEuc u (ouGeneratorEuc u) x * weight x) (gaussianMeasureEuc n))
    (h_int_gamma : Integrable (fun x => carreduChampEuc u (ouGeneratorEuc u) x) (gaussianMeasureEuc n))
    (h_int_gap : Integrable (fun x => bakryLedouxGap u v weight x) (gaussianMeasureEuc n))
    (h_int_gamma2 : Integrable (fun x => carreduChamp2Euc u x) (gaussianMeasureEuc n))
    (h_int_hess : Integrable (fun x => gapCoeff2 v x * eHessNormSq v x) (gaussianMeasureEuc n))
    (h_int_gammagamma : Integrable (fun x => (1/4 : ℝ) * gapCoeff1 v x *
        carreduChampSelfEuc (carreduChampSelfEuc v) x) (gaussianMeasureEuc n)) :
    ∫ x, velocity x * weight x ∂gaussianMeasureEuc n =
      ∫ x, (1/4 : ℝ) * gapCoeff1 v x * carreduChampSelfEuc (carreduChampSelfEuc v) x -
        gapCoeff2 v x * eHessNormSq v x ∂gaussianMeasureEuc n := by
  have h1 : ∫ x, velocity x * weight x ∂gaussianMeasureEuc n =
      ∫ x, -weightedQuantile v x * ouGeneratorEuc u x +
        carreduChampEuc u (ouGeneratorEuc u) x * weight x ∂gaussianMeasureEuc n := by
    congr 1; ext x; exact h_velocity_weight_split x

  -- Split the integral of the sum.
  have h_neg_eq : (fun x => -weightedQuantile v x * ouGeneratorEuc u x) =
      (fun x => -(weightedQuantile v x * ouGeneratorEuc u x)) := by ext x; ring
  have h_int_neg : Integrable (fun x => -weightedQuantile v x * ouGeneratorEuc u x) (gaussianMeasureEuc n) := by
    rw [h_neg_eq]; exact h_int_wQ_Lu.neg

  rw [h1]
  have h2 : ∫ x, -weightedQuantile v x * ouGeneratorEuc u x +
        carreduChampEuc u (ouGeneratorEuc u) x * weight x ∂gaussianMeasureEuc n =
      ∫ x, -weightedQuantile v x * ouGeneratorEuc u x ∂gaussianMeasureEuc n +
      ∫ x, carreduChampEuc u (ouGeneratorEuc u) x * weight x ∂gaussianMeasureEuc n :=
    MeasureTheory.integral_add h_int_neg h_int_gamma_W
  rw [h2]

  -- `∫ -(weightedQuantile v)·Lu = ∫ Γ(weightedQuantile v, u)` by `h_ibp`
  have h3 : ∫ x, -weightedQuantile v x * ouGeneratorEuc u x ∂gaussianMeasureEuc n =
      ∫ x, carreduChamp_weightedQuantile_u u v x ∂gaussianMeasureEuc n := by
    conv_lhs => arg 2; ext x; rw [show -weightedQuantile v x * ouGeneratorEuc u x =
        -(weightedQuantile v x * ouGeneratorEuc u x) by ring]
    rw [MeasureTheory.integral_neg, h_ibp, neg_neg]
  rw [h3]

  -- Pointwise: `Γ(weightedQuantile v, u) = Γ(u,Lu) - Γ(u,Lu)·W - gap`
  have h_gap_rearrange : ∀ x, carreduChamp_weightedQuantile_u u v x =
      carreduChampEuc u (ouGeneratorEuc u) x - carreduChampEuc u (ouGeneratorEuc u) x * weight x -
        bakryLedouxGap u v weight x := fun x => by
    simp only [bakryLedouxGap]; ring

  -- `∫ (Γ - Γ·W - gap) = ∫ Γ - ∫ Γ·W - ∫ gap`
  have h_int_carreduChamp_wQ : Integrable (fun x => carreduChamp_weightedQuantile_u u v x)
      (gaussianMeasureEuc n) := by
    have heq : (fun x => carreduChamp_weightedQuantile_u u v x) =
        (fun x => carreduChampEuc u (ouGeneratorEuc u) x - carreduChampEuc u (ouGeneratorEuc u) x * weight x -
          bakryLedouxGap u v weight x) := by ext x; exact h_gap_rearrange x
    rw [heq]
    exact (h_int_gamma.sub h_int_gamma_W).sub h_int_gap

  have h4 : ∫ x, carreduChamp_weightedQuantile_u u v x ∂gaussianMeasureEuc n =
      ∫ x, carreduChampEuc u (ouGeneratorEuc u) x ∂gaussianMeasureEuc n -
      ∫ x, carreduChampEuc u (ouGeneratorEuc u) x * weight x ∂gaussianMeasureEuc n -
      ∫ x, bakryLedouxGap u v weight x ∂gaussianMeasureEuc n := by
    conv_lhs => arg 2; ext x; rw [h_gap_rearrange x]
    have hfg : ∫ x, carreduChampEuc u (ouGeneratorEuc u) x -
        carreduChampEuc u (ouGeneratorEuc u) x * weight x ∂gaussianMeasureEuc n =
        ∫ x, carreduChampEuc u (ouGeneratorEuc u) x ∂gaussianMeasureEuc n -
        ∫ x, carreduChampEuc u (ouGeneratorEuc u) x * weight x ∂gaussianMeasureEuc n :=
      MeasureTheory.integral_sub h_int_gamma h_int_gamma_W
    have h_int_fg : Integrable (fun x => carreduChampEuc u (ouGeneratorEuc u) x -
        carreduChampEuc u (ouGeneratorEuc u) x * weight x) (gaussianMeasureEuc n) :=
      h_int_gamma.sub h_int_gamma_W
    calc ∫ x, carreduChampEuc u (ouGeneratorEuc u) x -
          carreduChampEuc u (ouGeneratorEuc u) x * weight x -
          bakryLedouxGap u v weight x ∂gaussianMeasureEuc n
        = ∫ x, carreduChampEuc u (ouGeneratorEuc u) x -
          carreduChampEuc u (ouGeneratorEuc u) x * weight x ∂gaussianMeasureEuc n -
          ∫ x, bakryLedouxGap u v weight x ∂gaussianMeasureEuc n :=
            MeasureTheory.integral_sub h_int_fg h_int_gap
      _ = ∫ x, carreduChampEuc u (ouGeneratorEuc u) x ∂gaussianMeasureEuc n -
          ∫ x, carreduChampEuc u (ouGeneratorEuc u) x * weight x ∂gaussianMeasureEuc n -
          ∫ x, bakryLedouxGap u v weight x ∂gaussianMeasureEuc n := by rw [hfg]
  rw [h4]

  -- (∫ Γ - ∫ Γ·W - ∫ gap) + ∫ Γ·W = ∫ Γ - ∫ gap
  have h5 : ∫ x, carreduChampEuc u (ouGeneratorEuc u) x ∂gaussianMeasureEuc n -
      ∫ x, carreduChampEuc u (ouGeneratorEuc u) x * weight x ∂gaussianMeasureEuc n -
      ∫ x, bakryLedouxGap u v weight x ∂gaussianMeasureEuc n +
      ∫ x, carreduChampEuc u (ouGeneratorEuc u) x * weight x ∂gaussianMeasureEuc n =
      ∫ x, carreduChampEuc u (ouGeneratorEuc u) x ∂gaussianMeasureEuc n -
      ∫ x, bakryLedouxGap u v weight x ∂gaussianMeasureEuc n := by ring
  rw [h5]

  rw [h_gamma_Lu, h_gap_integral]

  -- The `∫ Γ₂(u)` terms cancel:
  -- -∫ Γ₂u - ∫ [gapCoeff2·|Hess|² - Γ₂u - (1/4)·gapCoeff1·Γ(Γv)]
  -- = -∫ Γ₂u - ∫ gapCoeff2·|Hess|² + ∫ Γ₂u + ∫ (1/4)·gapCoeff1·Γ(Γv)
  -- = ∫ (1/4)·gapCoeff1·Γ(Γv) - ∫ gapCoeff2·|Hess|²

  -- Split the gap integral: ∫ (a - b - c) = ∫ a - ∫ b - ∫ c
  have h_int_hess_gamma2 : Integrable (fun x => gapCoeff2 v x * eHessNormSq v x -
      carreduChamp2Euc u x) (gaussianMeasureEuc n) := h_int_hess.sub h_int_gamma2

  have h_split1 : ∫ x, gapCoeff2 v x * eHessNormSq v x - carreduChamp2Euc u x -
      1 / 4 * gapCoeff1 v x * carreduChampSelfEuc (carreduChampSelfEuc v) x ∂gaussianMeasureEuc n =
      ∫ x, gapCoeff2 v x * eHessNormSq v x - carreduChamp2Euc u x ∂gaussianMeasureEuc n -
      ∫ x, 1 / 4 * gapCoeff1 v x * carreduChampSelfEuc (carreduChampSelfEuc v) x ∂gaussianMeasureEuc n :=
    MeasureTheory.integral_sub h_int_hess_gamma2 h_int_gammagamma

  have h_split2 : ∫ x, gapCoeff2 v x * eHessNormSq v x - carreduChamp2Euc u x ∂gaussianMeasureEuc n =
      ∫ x, gapCoeff2 v x * eHessNormSq v x ∂gaussianMeasureEuc n -
      ∫ x, carreduChamp2Euc u x ∂gaussianMeasureEuc n :=
    MeasureTheory.integral_sub h_int_hess h_int_gamma2

  rw [h_split1, h_split2]

  have h_deficit_split : ∫ x, 1 / 4 * gapCoeff1 v x * carreduChampSelfEuc (carreduChampSelfEuc v) x -
      gapCoeff2 v x * eHessNormSq v x ∂gaussianMeasureEuc n =
      ∫ x, 1 / 4 * gapCoeff1 v x * carreduChampSelfEuc (carreduChampSelfEuc v) x ∂gaussianMeasureEuc n -
      ∫ x, gapCoeff2 v x * eHessNormSq v x ∂gaussianMeasureEuc n :=
    MeasureTheory.integral_sub h_int_gammagamma h_int_hess

  rw [h_deficit_split]
  ring

/-- Coordinatewise derivative bound for the Bobkov weight written in `v`-coordinates. If
`W = 1 / (φ(v) · √(1 + Γ(v)))` with `v` of class `C²`, `W ≤ 1/φ_min`, `|v| ≤ v_bound`,
`|∂ₖv(y)| ≤ Cv (1 + ‖y‖^mv)` and `|∂ᵢ∂ₖv(y)| ≤ Ch (1 + ‖y‖^mh)`, then
`|∂ₖW(x)| ≤ 4 (1/φ_min) (v_bound + 1) (Cv + Ch + 1) (n + 1) (1 + ‖x‖^(max mv mh))`. -/
lemma bobkovWeight_eGrad_bound_of_coordinate_growth
    {n : ℕ} (weight v : GaussianSpaceEuc n → ℝ)
    (v_bound φ_min Cv Ch mv mh : ℝ)
    (h_weight_eq : weight = fun y =>
      1 / (stdNormalPDF (v y) * Real.sqrt (1 + carreduChampSelfEuc v y)))
    (h_weight_bounded : ∀ y, weight y ≤ 1 / φ_min)
    (hφ_min_pos : 0 < φ_min) (hv_bounded : ∀ y, |v y| ≤ v_bound)
    (hv_bound_nonneg : 0 ≤ v_bound)
    (hCv : 0 < Cv) (hCh : 0 < Ch) (hmv : 0 ≤ mv)
    (hv_c2 : ContDiff ℝ 2 v)
    (h_eGrad_v_bound : ∀ y k, |eGrad v y k| ≤ Cv * (1 + ‖y‖ ^ mv))
    (h_eHess_v_bound : ∀ y i k, |eHess v y i k| ≤ Ch * (1 + ‖y‖ ^ mh))
    (h_mv_le : ∀ x : GaussianSpaceEuc n,
      (1 + ‖x‖ ^ mv) ≤ 2 * (1 + ‖x‖ ^ max mv mh))
    (h_mh_le : ∀ x : GaussianSpaceEuc n,
      (1 + ‖x‖ ^ mh) ≤ 2 * (1 + ‖x‖ ^ max mv mh)) :
    ∀ x k, |eGrad weight x k| ≤
      4 * (1 / φ_min) * (v_bound + 1) * (Cv + Ch + 1) * ((n : ℝ) + 1) *
        (1 + ‖x‖ ^ max mv mh) := by
  let Γv : GaussianSpaceEuc n → ℝ := fun y => carreduChampSelfEuc v y
  let denom : GaussianSpaceEuc n → ℝ := fun y => Real.sqrt (1 + Γv y)
  let φ : GaussianSpaceEuc n → ℝ := fun y => stdNormalPDF (v y)
  let Wfun : GaussianSpaceEuc n → ℝ := fun y => 1 / (φ y * denom y)
  have hWfun_grad : ∀ x k,
      eGrad Wfun x k =
        Wfun x *
          (v x * eGrad v x k -
            (∑ i : Fin n, eGrad v x i * eHess v x i k) / (1 + Γv x)) := by
    intro x k
    simpa [Γv, denom, φ, Wfun] using eGrad_Wfun_simplified (v := v) hv_c2 x k
  have hWfun_bound : ∀ x, Wfun x ≤ 1 / φ_min := by
    intro x
    simpa [h_weight_eq, Wfun, Γv, denom, φ] using h_weight_bounded x
  have hWfun_nonneg : ∀ x, 0 ≤ Wfun x := by
    intro x
    have hφ_pos : 0 < φ x := stdNormalPDF_pos (v x)
    have hΓv_nn : 0 ≤ Γv x := by
      simp [Γv, carreduChampSelfEuc_nonneg]
    have hden_pos : 0 < denom x := by
      simpa [denom] using Real.sqrt_pos.mpr (show 0 < 1 + Γv x by linarith)
    exact le_of_lt (one_div_pos.mpr (mul_pos hφ_pos hden_pos))
  let m : ℝ := max mv mh
  have hm : 0 ≤ m := le_max_of_le_left hmv
  intro x k
  have hS_cs :
      |∑ i : Fin n, eGrad v x i * eHess v x i k| ≤
        Real.sqrt (∑ i : Fin n, (eGrad v x i)^2) *
          Real.sqrt (∑ i : Fin n, (eHess v x i k)^2) := by
    set S : ℝ := ∑ i : Fin n, eGrad v x i * eHess v x i k
    have h_pos :
        S ≤ Real.sqrt (∑ i : Fin n, (eGrad v x i)^2) *
          Real.sqrt (∑ i : Fin n, (eHess v x i k)^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i : Fin n => eGrad v x i)
        (fun i : Fin n => eHess v x i k)
    have h_neg :
        -S ≤ Real.sqrt (∑ i : Fin n, (eGrad v x i)^2) *
          Real.sqrt (∑ i : Fin n, (eHess v x i k)^2) := by
      have h_neg_sum : -S = ∑ i : Fin n, (-eGrad v x i) * eHess v x i k := by
        simp [S, Finset.sum_neg_distrib, neg_mul]
      rw [h_neg_sum]
      calc
        ∑ i : Fin n, (-eGrad v x i) * eHess v x i k ≤
            Real.sqrt (∑ i : Fin n, (-eGrad v x i)^2) *
              Real.sqrt (∑ i : Fin n, (eHess v x i k)^2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
        _ = Real.sqrt (∑ i : Fin n, (eGrad v x i)^2) *
              Real.sqrt (∑ i : Fin n, (eHess v x i k)^2) := by
          congr 1
          apply congrArg Real.sqrt
          apply Finset.sum_congr rfl
          intro i _
          simp
    exact abs_le.mpr ⟨by linarith, h_pos⟩
  have hΓv_nn : 0 ≤ Γv x := by
    simp [Γv, carreduChampSelfEuc_nonneg]
  have h_ratio : Real.sqrt (Γv x) / (1 + Γv x) ≤ (1 / 2 : ℝ) :=
    sqrt_div_one_add_le_half hΓv_nn
  have hHess_col :
      Real.sqrt (∑ i : Fin n, (eHess v x i k)^2) ≤
        Real.sqrt n * (Ch * (1 + ‖x‖^mh)) := by
    have hsum :
        ∑ i : Fin n, (eHess v x i k)^2 ≤ n * (Ch * (1 + ‖x‖^mh))^2 := by
      calc
        ∑ i : Fin n, (eHess v x i k)^2 ≤
            ∑ _i : Fin n, (Ch * (1 + ‖x‖^mh))^2 := by
          apply Finset.sum_le_sum
          intro i _
          have hi := h_eHess_v_bound x i k
          calc
            (eHess v x i k)^2 = |eHess v x i k|^2 := by rw [sq_abs]
            _ ≤ (Ch * (1 + ‖x‖^mh))^2 :=
              sq_le_sq' (by linarith [abs_nonneg (eHess v x i k)]) hi
        _ = n * (Ch * (1 + ‖x‖^mh))^2 := by simp [Finset.sum_const]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    calc
      Real.sqrt (∑ i : Fin n, (eHess v x i k)^2) ≤
          Real.sqrt (n * (Ch * (1 + ‖x‖^mh))^2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt n * (Ch * (1 + ‖x‖^mh)) := by
        rw [Real.sqrt_mul hn, Real.sqrt_sq (by positivity)]
  have hS_term :
      |∑ i : Fin n, eGrad v x i * eHess v x i k| / (1 + Γv x) ≤
        Real.sqrt n * Ch * (1 + ‖x‖^m) := by
    have hsum_eq : ∑ i : Fin n, (eGrad v x i)^2 = Γv x := by
      simp only [Γv, carreduChampSelfEuc, carreduChampEuc, sq]
    have hone : 0 < 1 + Γv x := by linarith
    have hHess_col' :
        Real.sqrt (∑ i : Fin n, (eHess v x i k)^2) ≤
          Real.sqrt n * (Ch * (2 * (1 + ‖x‖^m))) := by
      have hCh_lift : Ch * (1 + ‖x‖^mh) ≤ Ch * (2 * (1 + ‖x‖^m)) := by
        have h := h_mh_le x
        nlinarith [hCh]
      exact (hHess_col.trans (mul_le_mul_of_nonneg_left hCh_lift (Real.sqrt_nonneg n)))
    calc
      |∑ i : Fin n, eGrad v x i * eHess v x i k| / (1 + Γv x) ≤
          (Real.sqrt (∑ i : Fin n, (eGrad v x i)^2) *
            Real.sqrt (∑ i : Fin n, (eHess v x i k)^2)) / (1 + Γv x) := by
        gcongr
      _ = (Real.sqrt (Γv x) / (1 + Γv x)) *
          Real.sqrt (∑ i : Fin n, (eHess v x i k)^2) := by
        rw [hsum_eq]
        ring
      _ ≤ (1 / 2 : ℝ) * Real.sqrt (∑ i : Fin n, (eHess v x i k)^2) := by
        gcongr
      _ ≤ (1 / 2 : ℝ) * (Real.sqrt n * (Ch * (2 * (1 + ‖x‖^m)))) := by
        gcongr
      _ = Real.sqrt n * Ch * (1 + ‖x‖^m) := by ring
  have h_eGrad_v' : |eGrad v x k| ≤ 2 * Cv * (1 + ‖x‖^m) := by
    have h := h_eGrad_v_bound x k
    have h' := h_mv_le x
    nlinarith
  have h_v_bd : |v x| ≤ v_bound := hv_bounded x
  have hWfun_grad_x := hWfun_grad x k
  calc
    |eGrad weight x k| = |eGrad Wfun x k| := by
      have hfun : (fun y =>
          1 / (stdNormalPDF (v y) * Real.sqrt (1 + carreduChampSelfEuc v y))) = Wfun := by
        funext y
        simp [Wfun, Γv, denom, φ, one_div]
      rw [h_weight_eq, hfun]
    _ = |Wfun x *
          (v x * eGrad v x k -
            (∑ i : Fin n, eGrad v x i * eHess v x i k) / (1 + Γv x))| := by
      simp [hWfun_grad_x]
    _ ≤ Wfun x *
          (|v x| * |eGrad v x k| +
            |∑ i : Fin n, eGrad v x i * eHess v x i k| / (1 + Γv x)) := by
      have hone_pos : 0 < 1 + Γv x := by linarith
      have htri :
          |v x * eGrad v x k -
              (∑ i : Fin n, eGrad v x i * eHess v x i k) / (1 + Γv x)| ≤
            |v x| * |eGrad v x k| +
              |∑ i : Fin n, eGrad v x i * eHess v x i k| / (1 + Γv x) := by
        calc
          |v x * eGrad v x k -
              (∑ i : Fin n, eGrad v x i * eHess v x i k) / (1 + Γv x)| ≤
              |v x * eGrad v x k| +
                |(∑ i : Fin n, eGrad v x i * eHess v x i k) / (1 + Γv x)| :=
            abs_sub_le_abs_add_abs _ _
          _ = |v x| * |eGrad v x k| +
              |∑ i : Fin n, eGrad v x i * eHess v x i k| / (1 + Γv x) := by
            rw [abs_mul, abs_div, abs_of_pos hone_pos]
      rw [abs_mul, abs_of_nonneg (hWfun_nonneg x)]
      exact mul_le_mul_of_nonneg_left htri (hWfun_nonneg x)
    _ ≤ (1 / φ_min) * (2 * v_bound * Cv + Real.sqrt n * Ch) *
          (1 + ‖x‖^m) := by
      have hpos : 0 ≤ 1 + ‖x‖^m := by
        exact BakryLedouxHelpers.one_add_rpow_nonneg ‖x‖ m (norm_nonneg x)
      have hv_term : |v x| * |eGrad v x k| ≤ v_bound * (2 * Cv * (1 + ‖x‖^m)) := by
        have hcoef_nn : 0 ≤ 2 * Cv * (1 + ‖x‖^m) :=
          mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hCv)) hpos
        calc
          |v x| * |eGrad v x k| ≤ |v x| * (2 * Cv * (1 + ‖x‖^m)) :=
            mul_le_mul_of_nonneg_left h_eGrad_v' (abs_nonneg _)
          _ ≤ v_bound * (2 * Cv * (1 + ‖x‖^m)) :=
            mul_le_mul_of_nonneg_right h_v_bd hcoef_nn
      have hv_nn : 0 ≤ |v x| * |eGrad v x k| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have hS_nn : 0 ≤ |∑ i : Fin n, eGrad v x i * eHess v x i k| / (1 + Γv x) :=
        div_nonneg (abs_nonneg _) (by linarith)
      have hcoef_nn : 0 ≤ (2 * v_bound * Cv + Real.sqrt n * Ch) * (1 + ‖x‖^m) := by
        nlinarith [hCv, hCh, hv_bound_nonneg]
      exact weight_bound_combine (hWfun_bound x) (hWfun_nonneg x) hv_term hS_term hv_nn hS_nn
        hcoef_nn
    _ ≤ 4 * (1 / φ_min) * (v_bound + 1) * (Cv + Ch + 1) * ((n : ℝ) + 1) *
          (1 + ‖x‖^m) := by
      have hφ : 0 < 1 / φ_min := one_div_pos.mpr hφ_min_pos
      have hvb_pos : 0 < v_bound + 1 := by linarith [hv_bound_nonneg]
      have hCvCh_pos : 0 < Cv + Ch + 1 := by linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hsqrt : Real.sqrt n ≤ (n : ℝ) + 1 := sqrt_le_add_one n
      have hsn_nn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
      have hcoef : (1 / φ_min) * (2 * v_bound * Cv + Real.sqrt n * Ch) ≤
          4 * (1 / φ_min) * (v_bound + 1) * (Cv + Ch + 1) * ((n : ℝ) + 1) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          coef_absorb hφ hvb_pos hCvCh_pos hn_pos (by linarith : v_bound ≤ v_bound + 1)
            (by linarith : Cv ≤ Cv + Ch + 1) (by linarith : Ch ≤ Cv + Ch + 1)
            hsqrt hn1 (le_of_lt hCv) (le_of_lt hCh) hv_bound_nonneg hsn_nn
      exact mul_le_mul_of_nonneg_right hcoef
        (BakryLedouxHelpers.one_add_rpow_nonneg ‖x‖ m (norm_nonneg x))

set_option maxHeartbeats 400000 in
/-- The Bobkov weight `W(x) = 1/√(I(u(x))² + ‖∇u(x)‖²)` has a Fréchet derivative of polynomial
growth, when `u` is `C⁴` with `ε ≤ u ≤ 1 - ε` for some `0 < ε ≤ 1/2` and `fderiv u`,
`iteratedFDeriv ℝ 2 u` have polynomial growth.

With `v = Φ⁻¹(u)`, `W = 1 / (φ(v) · √(1 + Γ(v)))`. Since `v` is bounded, `φ(v)` is bounded
below and `W` is bounded; `∇v` and `∇²v` have polynomial growth, so each `∂ₖW` does
(`bobkovWeight_eGrad_bound_of_coordinate_growth`), and so does `fderiv ℝ W`.
This is the derivative-growth hypothesis on the weight in `integral_bakryLedouxGap_eq`. -/
lemma bobkovWeight_fderiv_polynomial_growth {n : ℕ} (u : GaussianSpaceEuc n → ℝ)
    (hu_smooth : ContDiff ℝ 4 u)
    (hu_interior : ∀ x, 0 < u x ∧ u x < 1)
    (hu_uniform_interior : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ∀ x, ε ≤ u x ∧ u x ≤ 1 - ε)
    (hu_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖fderiv ℝ u x‖ ≤ C * (1 + ‖x‖^m))
    (hu_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (1 + ‖x‖^m)) :
    let weight := fun x =>
      let I := gaussianIsoProfile (u x)
      let gradNorm := eGradNorm u x
      if I^2 + gradNorm^2 > 0 then 1 / Real.sqrt (I^2 + gradNorm^2) else 0
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖fderiv ℝ weight x‖ ≤ C * (1 + ‖x‖^m) := by
  intro weight
  obtain ⟨ε, hε_pos, hε_half, hε_uni⟩ := hu_uniform_interior
  obtain ⟨Cu, mu, hCu, hmu, h_u_grad⟩ := hu_grad_growth
  obtain ⟨Cuh, muh, hCuh, hmuh, h_u_hess⟩ := hu_hess_growth
  -- Outline: with `v = Φ⁻¹(u)`, `W = 1/(φ(v) · √(1 + Γ(v)))`. Bound `v` and `W`, get polynomial
  -- growth of `∇v` and `∇²v`, bound each `∂ₖW` through `eGrad_Wfun_simplified`, and conclude
  -- with `fderiv_polynomial_growth_of_components`.
  -- `v = Φ⁻¹(u)`
  let v := fun y => stdNormalQuantile (u y)

  -- `|v| ≤ v_bound`, from the uniform interior bound on `u`
  obtain ⟨v_bound, hv_bound_pos, hv_bounded'⟩ :=
    stdNormalQuantile_bounded_of_uniform_interior u ε hε_pos hε_half hε_uni
  have hv_bound_nonneg : 0 ≤ v_bound := le_of_lt hv_bound_pos
  have hv_bounded : ∀ y, |v y| ≤ v_bound := by
    intro y
    simpa [v] using hv_bounded' y

  -- `φ(v) ≥ φ(v_bound) = φ_min`
  let φ_min := stdNormalPDF v_bound
  have hφ_min_pos : 0 < φ_min := stdNormalPDF_pos v_bound
  have hφ_lower : ∀ y, φ_min ≤ stdNormalPDF (v y) := fun y => by
    -- stdNormalPDF is maximized at 0 and decreases with |z|
    have hvy_bd := hv_bounded y
    have h_abs_bound : (v y)^2 ≤ v_bound^2 := by
      have h1 : -v_bound ≤ v y := by
        have := (abs_le.mp hvy_bd).1
        linarith
      have h2 : v y ≤ v_bound := by
        have := (abs_le.mp hvy_bd).2
        linarith
      have hvb_nn : 0 ≤ v_bound := hv_bound_nonneg
      nlinarith [sq_nonneg (v y), sq_nonneg v_bound, sq_nonneg (v y - v_bound), sq_nonneg (v y + v_bound)]
    -- φ(z) = (1/√(2π)) exp(-z²/2), so larger |z| → smaller φ
    simp only [stdNormalPDF, φ_min]
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹)
    apply Real.exp_le_exp.mpr
    linarith

  -- `W ≤ 1/φ_min`
  have h_weight_bounded : ∀ y, weight y ≤ 1/φ_min := fun y => by
    simp only [weight]
    have hI := hu_interior y
    have hu_mem : u y ∈ Set.Ioo 0 1 := ⟨hI.1, hI.2⟩
    have hI_pos : gaussianIsoProfile (u y) > 0 :=
      gaussianIsoProfile_pos hu_mem
    have h_denom_pos : gaussianIsoProfile (u y)^2 + eGradNorm u y^2 > 0 := by
      have : 0 < gaussianIsoProfile (u y)^2 := sq_pos_of_pos hI_pos
      have : 0 ≤ eGradNorm u y^2 := sq_nonneg _
      linarith
    rw [ite_eq_left h_denom_pos]
    -- weight = 1/√(I² + |∇u|²) ≤ 1/I = 1/φ(v) ≤ 1/φ_min
    have hI_eq : gaussianIsoProfile (u y) = stdNormalPDF (v y) := by
      have hu_mem : u y ∈ Set.Ioo 0 1 := ⟨hI.1, hI.2⟩
      exact gaussianIsoProfile_of_mem_Ioo hu_mem
    have h_sqrt_ge : Real.sqrt (gaussianIsoProfile (u y)^2 + eGradNorm u y^2) ≥
        gaussianIsoProfile (u y) := by
      have hI_nn : 0 ≤ gaussianIsoProfile (u y) := le_of_lt hI_pos
      have h_le : gaussianIsoProfile (u y)^2 ≤ gaussianIsoProfile (u y)^2 + eGradNorm u y^2 := by
        have : 0 ≤ eGradNorm u y^2 := sq_nonneg _
        linarith
      calc gaussianIsoProfile (u y) = Real.sqrt (gaussianIsoProfile (u y)^2) := by
              rw [Real.sqrt_sq hI_nn]
        _ ≤ Real.sqrt (gaussianIsoProfile (u y)^2 + eGradNorm u y^2) :=
              Real.sqrt_le_sqrt h_le
    calc 1 / Real.sqrt (gaussianIsoProfile (u y)^2 + eGradNorm u y^2)
        ≤ 1 / gaussianIsoProfile (u y) := by
          apply one_div_le_one_div_of_le hI_pos h_sqrt_ge
      _ = 1 / stdNormalPDF (v y) := by rw [hI_eq]
      _ ≤ 1 / φ_min := by
          apply one_div_le_one_div_of_le hφ_min_pos (hφ_lower y)

  -- Polynomial growth of `∇v` and `∇²v`
  have hv_grad_growth' : ∃ Cv mv : ℝ, 0 < Cv ∧ 0 ≤ mv ∧
      ∀ y, ‖fderiv ℝ v y‖ ≤ Cv * (1 + ‖y‖^mv) :=
    stdNormalQuantile_comp_fderiv_polynomial_growth u hu_smooth ε hε_pos hε_half hε_uni
      ⟨Cu, mu, hCu, hmu, h_u_grad⟩

  have hv_hess_growth' : ∃ Ch mh : ℝ, 0 < Ch ∧ 0 ≤ mh ∧
      ∀ y, ‖iteratedFDeriv ℝ 2 v y‖ ≤ Ch * (1 + ‖y‖^mh) :=
    stdNormalQuantile_comp_hess_polynomial_growth u hu_smooth ε hε_pos hε_half hε_uni
      ⟨Cu, mu, hCu, hmu, h_u_grad⟩ ⟨Cuh, muh, hCuh, hmuh, h_u_hess⟩

  obtain ⟨Cv, mv, hCv, hmv, hv_grad_bd⟩ := hv_grad_growth'
  obtain ⟨Ch, mh, hCh, hmh, hv_hess_bd⟩ := hv_hess_growth'

  -- The derivative bound, through `W = 1 / (φ(v) · √(1 + Γ(v)))`

  have hv_c2 : ContDiff ℝ 2 v := by
    rw [contDiff_iff_contDiffAt]
    intro y
    have huy := hε_uni y
    have huy_mem : u y ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [huy.1], by linarith [huy.2]⟩
    have hq_at : ContDiffAt ℝ 2 stdNormalQuantile (u y) := stdNormalQuantile_contDiffAt huy_mem 2
    have hu_at : ContDiffAt ℝ 2 u y :=
      hu_smooth.contDiffAt.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
    exact hq_at.comp y hu_at

  have hv_diff : ∀ y, DifferentiableAt ℝ v y := fun y =>
    hv_c2.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0) y

  have h_eGrad_v_bound : ∀ y k, |eGrad v y k| ≤ Cv * (1 + ‖y‖^mv) := fun y k => by
    calc |eGrad v y k| ≤ ‖fderiv ℝ v y‖ := eGrad_le_fderiv_norm v y k (hv_diff y)
      _ ≤ Cv * (1 + ‖y‖^mv) := hv_grad_bd y

  have h_eHess_v_bound : ∀ y i k, |eHess v y i k| ≤ Ch * (1 + ‖y‖^mh) := fun y i k => by
    calc |eHess v y i k| ≤ ‖iteratedFDeriv ℝ 2 v y‖ := eHess_le_iteratedFDeriv_norm v hv_c2 y i k
      _ ≤ Ch * (1 + ‖y‖^mh) := hv_hess_bd y

  let m : ℝ := max mv mh
  have hm : 0 ≤ m := le_max_of_le_left hmv

  have h_mv_le : ∀ x : GaussianSpaceEuc n, (1 + ‖x‖^mv) ≤ 2 * (1 + ‖x‖^m) := fun x => by
    have h1 : ‖x‖^mv ≤ max 1 (‖x‖^m) := by
      by_cases hx1 : ‖x‖ ≤ 1
      · have := Real.rpow_le_one (norm_nonneg x) hx1 hmv
        exact le_max_of_le_left this
      · push Not at hx1
        have := Real.rpow_le_rpow_of_exponent_le hx1.le (le_max_left mv mh)
        exact le_max_of_le_right this
    have hrpow_m : 0 ≤ ‖x‖^m := Real.rpow_nonneg (norm_nonneg x) m
    have hmax : max 1 (‖x‖^m) ≤ 1 + ‖x‖^m := max_le (by linarith) (by linarith)
    have hrpow_mv : 0 ≤ ‖x‖^mv := Real.rpow_nonneg (norm_nonneg x) mv
    linarith [h1, hmax]

  have h_mh_le : ∀ x : GaussianSpaceEuc n, (1 + ‖x‖^mh) ≤ 2 * (1 + ‖x‖^m) := fun x => by
    have h1 : ‖x‖^mh ≤ max 1 (‖x‖^m) := by
      by_cases hx1 : ‖x‖ ≤ 1
      · have := Real.rpow_le_one (norm_nonneg x) hx1 hmh
        exact le_max_of_le_left this
      · push Not at hx1
        have := Real.rpow_le_rpow_of_exponent_le hx1.le (le_max_right mv mh)
        exact le_max_of_le_right this
    have hrpow_m : 0 ≤ ‖x‖^m := Real.rpow_nonneg (norm_nonneg x) m
    have hmax : max 1 (‖x‖^m) ≤ 1 + ‖x‖^m := max_le (by linarith) (by linarith)
    have hrpow_mh : 0 ≤ ‖x‖^mh := Real.rpow_nonneg (norm_nonneg x) mh
    linarith [h1, hmax]

  -- Identify `u` as a `stdNormalCDF` composition, so we can use the chain rule.
  have hu_eq : u = stdNormalCDF ∘ v := by
    funext y
    have huy := hu_interior y
    -- `stdNormalCDF (stdNormalQuantile (u y)) = u y`
    simpa [v, Function.comp_apply] using
      (stdNormalQuantile_spec (u y) huy.1 huy.2).symm

  have h_eGrad_u : ∀ y i, eGrad u y i = stdNormalPDF (v y) * eGrad v y i := fun y i => by
    have hv1 : ContDiff ℝ 1 v := hv_c2.of_le (by norm_num)
    have h := eGrad_comp_scalar stdNormalCDF v (contDiff_stdNormalCDF 1) hv1 y i
    have hderiv : deriv stdNormalCDF (v y) = stdNormalPDF (v y) := by
      rw [(stdNormalCDF_hasDerivAt (v y)).deriv, gaussianPDF01_eq_stdNormalPDF]
    simpa [hu_eq, hderiv] using h

  -- Rewrite `weight` as the smooth `Wfun(v)` so we can use the explicit gradient formula.
  let Γv : GaussianSpaceEuc n → ℝ := fun y => carreduChampSelfEuc v y
  let denom : GaussianSpaceEuc n → ℝ := fun y => Real.sqrt (1 + Γv y)
  let φ : GaussianSpaceEuc n → ℝ := fun y => stdNormalPDF (v y)
  let Wfun : GaussianSpaceEuc n → ℝ := fun y => 1 / (φ y * denom y)

  have h_weight_pos : ∀ y, (gaussianIsoProfile (u y))^2 + (eGradNorm u y)^2 > 0 := fun y => by
    have huy := hu_interior y
    have hu_mem : u y ∈ Set.Ioo 0 1 := ⟨huy.1, huy.2⟩
    have hI_pos : 0 < gaussianIsoProfile (u y) := gaussianIsoProfile_pos hu_mem
    have hI_sq_pos : 0 < (gaussianIsoProfile (u y))^2 := sq_pos_of_pos hI_pos
    have h_grad_sq_nonneg : 0 ≤ (eGradNorm u y)^2 := sq_nonneg _
    linarith

  have h_weight_eq_Wfun : weight = Wfun := by
    funext y
    -- The `if` in `weight` takes its first branch, since the denominator is positive.
    have hwy : weight y = 1 / Real.sqrt ((gaussianIsoProfile (u y))^2 + (eGradNorm u y)^2) := by
      simp only [weight]
      rw [ite_eq_left (h_weight_pos y)]
    -- Rewrite everything in terms of `v`.
    have huy := hu_interior y
    have hu_mem : u y ∈ Set.Ioo 0 1 := ⟨huy.1, huy.2⟩
    have hI : gaussianIsoProfile (u y) = stdNormalPDF (v y) :=
      by simpa [v] using gaussianIsoProfile_of_mem_Ioo hu_mem
    have h_grad_sq :
        (eGradNorm u y)^2 = (stdNormalPDF (v y))^2 * Γv y := by
      have hsum_nonneg : 0 ≤ ∑ i : Fin n, (eGrad u y i)^2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have h_sum_mul_eq : ∀ (f : Fin n → ℝ), ∑ i, f i * f i = ∑ i, f i ^ 2 := fun f =>
        Finset.sum_congr rfl (fun i _ => (sq (f i)).symm)
      have hsum_mul_nonneg : 0 ≤ ∑ i : Fin n, eGrad u y i * eGrad u y i :=
        Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
      calc (eGradNorm u y)^2
          = ∑ i : Fin n, (eGrad u y i)^2 := by
              simp only [eGradNorm, pow_two]
              rw [Real.mul_self_sqrt hsum_mul_nonneg, h_sum_mul_eq]
        _ = ∑ i : Fin n, (stdNormalPDF (v y) * eGrad v y i)^2 := by
              apply Finset.sum_congr rfl
              intro i _
              simp [h_eGrad_u y i]
        _ = (stdNormalPDF (v y))^2 * ∑ i : Fin n, (eGrad v y i)^2 := by
              simp only [mul_pow, Finset.mul_sum]
        _ = (stdNormalPDF (v y))^2 * Γv y := by
              simp only [Γv, carreduChampSelfEuc, carreduChampEuc, sq]
    have hΓv_nn : 0 ≤ Γv y := by
      simp only [Γv]
      exact carreduChampSelfEuc_nonneg v y
    have hφ_pos : 0 < stdNormalPDF (v y) := stdNormalPDF_pos (v y)
    have hφ_nn : 0 ≤ stdNormalPDF (v y) := le_of_lt hφ_pos
    have hsqrt :
        Real.sqrt ((gaussianIsoProfile (u y))^2 + (eGradNorm u y)^2) =
          stdNormalPDF (v y) * Real.sqrt (1 + Γv y) := by
      have :
          (gaussianIsoProfile (u y))^2 + (eGradNorm u y)^2 =
            (stdNormalPDF (v y))^2 * (1 + Γv y) := by
        nlinarith [hI, h_grad_sq]
      rw [this]
      -- sqrt(φ^2 * (1+Γ)) = sqrt(φ^2) * sqrt(1+Γ) = φ * sqrt(1+Γ)
      have h1 : 0 ≤ (stdNormalPDF (v y))^2 := sq_nonneg _
      have h2 : 0 ≤ 1 + Γv y := by linarith
      rw [Real.sqrt_mul h1 (1 + Γv y)]
      rw [Real.sqrt_sq hφ_nn]
    simp only [hwy, hsqrt, Wfun, φ, denom, Γv, one_div]

  have hWfun_smooth : ContDiff ℝ 1 Wfun := by
    have hv1 : ContDiff ℝ 1 v := hv_c2.of_le (by norm_num)
    have hφ0 : ContDiff ℝ 1 stdNormalPDF :=
      contDiff_stdNormalPDF.of_le (by
        -- `WithTop ℕ∞` has `Top` but no `OrderTop`, so `le_top` is not available here.
        have hlt : ((↑(1 : ℕ∞) : WithTop ℕ∞) < (⊤ : WithTop ℕ∞)) :=
          WithTop.coe_lt_top (a := (1 : ℕ∞))
        exact le_of_lt (by simp))
    have hφ : ContDiff ℝ 1 (fun y => stdNormalPDF (v y)) :=
      hφ0.comp hv1
    have hΓv : ContDiff ℝ 1 (fun y => carreduChampSelfEuc v y) := by
      have hv2 : ContDiff ℝ (1 + 1) v := by
        change ContDiff ℝ 2 v
        exact hv_c2
      simpa using
        (carreduChampSelfEuc_contDiff (n := n) (k := (1 : ℕ∞)) v (by simpa using hv2))
    have hinside : ContDiff ℝ 1 (fun y => 1 + carreduChampSelfEuc v y) :=
      contDiff_const.add hΓv
    have hinside_ne : ∀ y, 1 + carreduChampSelfEuc v y ≠ 0 := by
      intro y
      have hΓv_nn : 0 ≤ carreduChampSelfEuc v y := carreduChampSelfEuc_nonneg v y
      linarith
    have hdenom : ContDiff ℝ 1 (fun y => Real.sqrt (1 + carreduChampSelfEuc v y)) :=
      ContDiff.sqrt hinside hinside_ne
    have hD : ContDiff ℝ 1 (fun y => stdNormalPDF (v y) * Real.sqrt (1 + carreduChampSelfEuc v y)) :=
      hφ.mul hdenom
    have hD_ne : ∀ y, stdNormalPDF (v y) * Real.sqrt (1 + carreduChampSelfEuc v y) ≠ 0 := by
      intro y
      have hφ_pos : 0 < stdNormalPDF (v y) := stdNormalPDF_pos (v y)
      have hΓv_nn : 0 ≤ carreduChampSelfEuc v y := carreduChampSelfEuc_nonneg v y
      have hden_pos : 0 < Real.sqrt (1 + carreduChampSelfEuc v y) :=
        Real.sqrt_pos.mpr (by linarith)
      exact mul_ne_zero (ne_of_gt hφ_pos) (ne_of_gt hden_pos)
    -- `Wfun = (D)⁻¹`.
    have : Wfun = fun y => (stdNormalPDF (v y) * Real.sqrt (1 + carreduChampSelfEuc v y))⁻¹ := by
      funext y
      simp [Wfun, φ, denom, Γv, one_div]
    simpa [this, Pi.inv_def] using hD.inv hD_ne

  have hweight_diff : ∀ y, DifferentiableAt ℝ weight y := fun y => by
    have hWfun_diff : DifferentiableAt ℝ Wfun y :=
      hWfun_smooth.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0) y
    simpa [h_weight_eq_Wfun] using hWfun_diff

  -- Componentwise bound on `eGrad weight` (`bobkovWeight_eGrad_bound_of_coordinate_growth`)
  let C0 : ℝ :=
    4 * (1 / φ_min) * (v_bound + 1) * (Cv + Ch + 1) * ((n : ℝ) + 1)
  have hC0 : 0 < C0 := by
    have hφ : 0 < 1 / φ_min := one_div_pos.mpr hφ_min_pos
    have hvb : 0 < v_bound + 1 := by linarith [hv_bound_nonneg]
    have hCvCh : 0 < Cv + Ch + 1 := by linarith
    have hn : 0 < (n : ℝ) + 1 := by positivity
    positivity
  have h_weight_eq_explicit : weight = fun y =>
      1 / (stdNormalPDF (v y) * Real.sqrt (1 + carreduChampSelfEuc v y)) := by
    simpa [Wfun, φ, denom, Γv] using h_weight_eq_Wfun
  have h_eGrad_weight_bound : ∀ x k, |eGrad weight x k| ≤ C0 * (1 + ‖x‖^m) := by
    simpa [C0, m] using
      (bobkovWeight_eGrad_bound_of_coordinate_growth weight v v_bound φ_min Cv Ch mv mh
        h_weight_eq_explicit h_weight_bounded hφ_min_pos hv_bounded hv_bound_nonneg hCv hCh hmv
        hv_c2 h_eGrad_v_bound h_eHess_v_bound h_mv_le h_mh_le)

  exact fderiv_polynomial_growth_of_components (n := n) (f := weight) hweight_diff C0 m hC0 hm
    h_eGrad_weight_bound

end Gaussian
