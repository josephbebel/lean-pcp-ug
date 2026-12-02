import Gaussian.BakryLedoux.Growth.Tools
import Gaussian.BakryLedoux.Arithmetic
import Gaussian.BakryLedoux.DifferentialIneq
import Gaussian.BakryLedoux.Gap.NonnegArith
import Gaussian.BakryLedoux.Growth.Quantile
import Gaussian.BakryLedoux.WeightedQuantile
import Gaussian.BakryLedoux.Gap.Basic

/-!
# Polynomial growth and integrability of `Γ₂`

Polynomial growth bounds for the two terms of `Γ₂(f) = ½(L(Γf) - 2Γ(f, Lf))` and for `Γ₂(f)`
itself (`carreduChamp2Euc_polyGrowth`), Gaussian integrability of functions of polynomial growth
(`polyGrowth_integrable_gaussianEuc`), and closure of polynomial growth under products.
-/

open Finset
namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical


/-! ### Bounds on the two terms of `Γ₂(f) = ½(L(Γf) - 2Γ(f, Lf))`

The constants `C'` and `m'` are the same in both bounds, so that `carreduChamp2Euc_polyGrowth`
can add them. -/

set_option maxHeartbeats 400000 in
/-- Polynomial growth of the first term of `Γ₂`, for `C³` `f`
whose derivatives of orders 1, 2, 3 are bounded by `Cᵢ(1 + ‖y‖^mᵢ)`: with
`m = max m₁ (max m₂ m₃)`, `m' = 12m + 4` and `C' = 512 n⁴ (C₁+1)²(C₂+1)²(C₃+1)² + 1`,
`½‖L(Γf)(x)‖ ≤ (C'/2)(1 + ‖x‖^m')`. -/
lemma ouGeneratorEuc_carreduChampSelfEuc_polyBound {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 3 f) (x : GaussianSpaceEuc n)
    (C₁ C₂ C₃ m₁ m₂ m₃ : ℝ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hm₃ : 0 ≤ m₃)
    (h_grad : ∀ y, ‖iteratedFDeriv ℝ 1 f y‖ ≤ C₁ * (1 + ‖y‖^m₁))
    (h_hess : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ C₂ * (1 + ‖y‖^m₂))
    (h_third : ∀ y, ‖iteratedFDeriv ℝ 3 f y‖ ≤ C₃ * (1 + ‖y‖^m₃)) :
    let m := max m₁ (max m₂ m₃)
    let m' := 12 * m + 4
    let C' := 512 * (n : ℝ)^4 * (C₁ + 1)^2 * (C₂ + 1)^2 * (C₃ + 1)^2 + 1
    (1/2 : ℝ) * ‖ouGeneratorEuc (fun y => carreduChampSelfEuc f y) x‖ ≤ (C'/2) * (1 + ‖x‖^m') := by
  intro m m' C'
  have hm_nn : 0 ≤ m := le_max_of_le_left hm₁
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hΓ_diff : DifferentiableAt ℝ (carreduChampSelfEuc f) x :=
    (contDiff_carreduChampSelfEuc f 1 hf2).differentiable (by norm_num) |>.differentiableAt
  -- Bound `‖L(Γf)‖` by the first and second derivatives of `Γf`
  have h_ou_bound : ‖ouGeneratorEuc (fun y => carreduChampSelfEuc f y) x‖ ≤
      n * ‖fderiv ℝ (fderiv ℝ (carreduChampSelfEuc f)) x‖ +
      n * ‖x‖ * ‖fderiv ℝ (carreduChampSelfEuc f) x‖ :=
    ouGeneratorEuc_norm_le (carreduChampSelfEuc f) x hΓ_diff
  -- and those in turn by the derivatives of `f`
  have h_grad_Γ : ‖fderiv ℝ (carreduChampSelfEuc f) x‖ ≤
      2 * n^2 * ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 2 f x‖ :=
    fderiv_carreduChampSelfEuc_bound f hf2 x
  have h_hess_Γ : ‖fderiv ℝ (fderiv ℝ (carreduChampSelfEuc f)) x‖ ≤
      4 * n^3 * (‖iteratedFDeriv ℝ 2 f x‖^2 + ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖) :=
    fderiv_fderiv_carreduChampSelfEuc_bound f hf x
  have h1 : ‖fderiv ℝ f x‖ ≤ C₁ * (1 + ‖x‖^m₁) := by
    rw [norm_fderiv_eq_norm_iteratedFDeriv_one]; exact h_grad x
  have h2 : ‖iteratedFDeriv ℝ 2 f x‖ ≤ C₂ * (1 + ‖x‖^m₂) := h_hess x
  have h3 : ‖iteratedFDeriv ℝ 3 f x‖ ≤ C₃ * (1 + ‖x‖^m₃) := h_third x
  have h_x_nn : 0 ≤ ‖x‖ := norm_nonneg x
  have h_one_plus_nn : 0 ≤ 1 + ‖x‖^m := add_nonneg zero_le_one (rpow_nonneg h_x_nn m)
  calc (1/2 : ℝ) * ‖ouGeneratorEuc (fun y => carreduChampSelfEuc f y) x‖
      ≤ (1/2) * (n * ‖fderiv ℝ (fderiv ℝ (carreduChampSelfEuc f)) x‖ +
          n * ‖x‖ * ‖fderiv ℝ (carreduChampSelfEuc f) x‖) := by
        apply mul_le_mul_of_nonneg_left h_ou_bound (by norm_num)
    _ ≤ (1/2) * (n * (4 * n^3 * (‖iteratedFDeriv ℝ 2 f x‖^2 +
            ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖)) +
          n * ‖x‖ * (2 * n^2 * ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 2 f x‖)) := by gcongr
    _ ≤ (C'/2) * (1 + ‖x‖^m') := by
        have hm1_le : m₁ ≤ m := le_max_left m₁ _
        have hm2_le : m₂ ≤ m := le_trans (le_max_left m₂ m₃) (le_max_right m₁ _)
        have hm3_le : m₃ ≤ m := le_trans (le_max_right m₂ m₃) (le_max_right m₁ _)
        have h1' : ‖fderiv ℝ f x‖ ≤ 2 * C₁ * (1 + ‖x‖^m) :=
          polyGrowth_lift_exponent h1 h_x_nn hC₁.le hm₁ hm_nn hm1_le
        have h2' : ‖iteratedFDeriv ℝ 2 f x‖ ≤ 2 * C₂ * (1 + ‖x‖^m) :=
          polyGrowth_lift_exponent h2 h_x_nn hC₂.le hm₂ hm_nn hm2_le
        have h3' : ‖iteratedFDeriv ℝ 3 f x‖ ≤ 2 * C₃ * (1 + ‖x‖^m) :=
          polyGrowth_lift_exponent h3 h_x_nn hC₃.le hm₃ hm_nn hm3_le
        have h_D2_sq : ‖iteratedFDeriv ℝ 2 f x‖^2 ≤ (2 * C₂)^2 * (1 + ‖x‖^m)^2 :=
          polyGrowth_sq (norm_nonneg _) h2' h_x_nn (ArithHelpers.two_mul_pos_nonneg hC₂)
        have h_D1_D3 : ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖ ≤
            (2 * C₁) * (2 * C₃) * (1 + ‖x‖^m)^2 :=
          polyGrowth_mul h1' (norm_nonneg _) h3' h_x_nn (ArithHelpers.two_mul_pos_nonneg hC₁)
        have h_D1_D2 : ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 2 f x‖ ≤
            (2 * C₁) * (2 * C₂) * (1 + ‖x‖^m)^2 :=
          polyGrowth_mul h1' (norm_nonneg _) h2' h_x_nn (ArithHelpers.two_mul_pos_nonneg hC₁)
        let m₁ := 6 * m + 2
        have hm₁_nn : 0 ≤ m₁ := ArithHelpers.m₁_nonneg hm_nn
        have hm₁_ge_1 : (1 : ℝ) ≤ m₁ := ArithHelpers.m₁_ge_one hm_nn
        have h_2m_le_m₁ : 2 * m ≤ m₁ := ArithHelpers.two_m_le_m₁ hm_nn
        have h_2m_nn : 0 ≤ 2 * m := ArithHelpers.two_m_nonneg hm_nn
        have hm'_eq : m' = 2 * m₁ := ArithHelpers.m'_eq_two_m₁
        have hm'_nn : 0 ≤ m' := ArithHelpers.m'_nonneg hm_nn
        have hm₁_le_m' : m₁ ≤ m' := ArithHelpers.m₁_le_m' hm_nn
        have h_sq_bound : (1 + ‖x‖^m)^2 ≤ 2 * (1 + ‖x‖^(2*m)) := one_add_rpow_sq_le h_x_nn hm_nn
        have h_2m_to_m₁ : 1 + ‖x‖^(2*m) ≤ 2 * (1 + ‖x‖^m₁) :=
          one_add_rpow_le_two_mul h_x_nn h_2m_nn h_2m_le_m₁
        have h_sq_to_m₁ : (1 + ‖x‖^m)^2 ≤ 4 * (1 + ‖x‖^m₁) :=
          ArithHelpers.sq_to_four_lifted h_sq_bound h_2m_to_m₁
        have h_m₁_to_m' : 1 + ‖x‖^m₁ ≤ 2 * (1 + ‖x‖^m') :=
          one_add_rpow_le_two_mul h_x_nn hm₁_nn hm₁_le_m'
        have h_m₁_sq_to_m' : (1 + ‖x‖^m₁)^2 ≤ 2 * (1 + ‖x‖^m') := by
          calc (1 + ‖x‖^m₁)^2 ≤ 2 * (1 + ‖x‖^(2*m₁)) := one_add_rpow_sq_le h_x_nn hm₁_nn
            _ = 2 * (1 + ‖x‖^m') := by rw [hm'_eq]
        have h_x_poly : ‖x‖ ≤ 1 + ‖x‖^m₁ := rpow_le_one_add_rpow_of_exponent_ge_one h_x_nn hm₁_ge_1
        have h_sum_D2_D13 : ‖iteratedFDeriv ℝ 2 f x‖^2 + ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖ ≤
            (4 * C₂^2 + 4 * C₁ * C₃) * (1 + ‖x‖^m)^2 :=
          ArithHelpers.D2sq_D1D3_sum_bound h_D2_sq h_D1_D3
        have h_D1_D2' : ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 2 f x‖ ≤ (4 * C₁ * C₂) * (1 + ‖x‖^m)^2 :=
          ArithHelpers.D1D2_coef_bound h_D1_D2
        have h_term1_bound : n * (4 * n^3 * (‖iteratedFDeriv ℝ 2 f x‖^2 +
            ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖)) ≤
            4 * n^4 * ((4 * C₂^2 + 4 * C₁ * C₃) * (1 + ‖x‖^m)^2) := by
          calc n * (4 * n^3 * (‖iteratedFDeriv ℝ 2 f x‖^2 +
                ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖))
              = 4 * n^4 * (‖iteratedFDeriv ℝ 2 f x‖^2 +
                ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖) := by ring
            _ ≤ 4 * n^4 * ((4 * C₂^2 + 4 * C₁ * C₃) * (1 + ‖x‖^m)^2) := by gcongr
        have h_term2_bound : n * ‖x‖ * (2 * n^2 * ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 2 f x‖) ≤
            2 * n^3 * (1 + ‖x‖^m₁) * ((4 * C₁ * C₂) * (1 + ‖x‖^m)^2) := by
          calc n * ‖x‖ * (2 * n^2 * ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 2 f x‖)
              = 2 * n^3 * ‖x‖ * (‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 2 f x‖) := by ring
            _ ≤ 2 * n^3 * (1 + ‖x‖^m₁) * (‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 2 f x‖) := by gcongr
            _ ≤ 2 * n^3 * (1 + ‖x‖^m₁) * ((4 * C₁ * C₂) * (1 + ‖x‖^m)^2) := by gcongr
        calc (1/2 : ℝ) * (n * (4 * n^3 * (‖iteratedFDeriv ℝ 2 f x‖^2 +
                ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖)) +
              n * ‖x‖ * (2 * n^2 * ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 2 f x‖))
            ≤ (1/2) * (4 * n^4 * ((4 * C₂^2 + 4 * C₁ * C₃) * (1 + ‖x‖^m)^2) +
                2 * n^3 * (1 + ‖x‖^m₁) * ((4 * C₁ * C₂) * (1 + ‖x‖^m)^2)) := by gcongr
          _ = (1/2) * (16 * n^4 * (C₂^2 + C₁ * C₃) * (1 + ‖x‖^m)^2 +
                8 * n^3 * C₁ * C₂ * (1 + ‖x‖^m₁) * (1 + ‖x‖^m)^2) := by ring
          _ ≤ (1/2) * (16 * n^4 * (C₂^2 + C₁ * C₃) * (4 * (1 + ‖x‖^m₁)) +
                8 * n^3 * C₁ * C₂ * (1 + ‖x‖^m₁) * (4 * (1 + ‖x‖^m₁))) := by gcongr
          _ = (1/2) * (64 * n^4 * (C₂^2 + C₁ * C₃) * (1 + ‖x‖^m₁) +
                32 * n^3 * C₁ * C₂ * (1 + ‖x‖^m₁)^2) := by ring
          _ ≤ (1/2) * (64 * n^4 * (C₂^2 + C₁ * C₃) * (2 * (1 + ‖x‖^m')) +
                32 * n^3 * C₁ * C₂ * (2 * (1 + ‖x‖^m'))) := by gcongr
          _ = (1/2) * (128 * n^4 * (C₂^2 + C₁ * C₃) + 64 * n^3 * C₁ * C₂) * (1 + ‖x‖^m') := by ring
          _ ≤ (C'/2) * (1 + ‖x‖^m') := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              have hC'_def : C' = 512 * (n : ℝ)^4 * (C₁ + 1)^2 * (C₂ + 1)^2 * (C₃ + 1)^2 + 1 := rfl
              by_cases hn : n = 0
              · subst hn; simp; positivity
              · have h_n_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
                have h_n_ge_1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
                have h_n3_le_n4 : (n : ℝ)^3 ≤ (n : ℝ)^4 := Arithmetic.pow_three_le_pow_four_of_one_le h_n_ge_1
                let Pbound := (C₁ + 1)^2 * (C₂ + 1)^2 * (C₃ + 1)^2
                have hC2sq_le : C₂^2 ≤ Pbound := Arithmetic.c₂_sq_le_Pbound hC₁ hC₂ hC₃
                have hC1C3_le : C₁ * C₃ ≤ Pbound := Arithmetic.c₁_mul_c₃_le_Pbound hC₁ hC₂ hC₃
                have hC1C2_le : C₁ * C₂ ≤ Pbound := Arithmetic.c₁_mul_c₂_le_Pbound hC₁ hC₂ hC₃
                have h_lhs : 128 * n^4 * (C₂^2 + C₁ * C₃) ≤ 256 * n^4 * Pbound :=
                  ArithHelpers.lhs_to_Pbound_bound hC2sq_le hC1C3_le
                have h_n3 : 64 * n^3 * C₁ * C₂ ≤ 64 * n^4 * Pbound :=
                  ArithHelpers.n3_term_bound hC₁ hC₂ hC1C2_le h_n3_le_n4
                have hn4P_nn : 0 ≤ (n : ℝ)^4 * Pbound := by positivity
                calc 1/2 * (128 * n^4 * (C₂^2 + C₁ * C₃) + 64 * n^3 * C₁ * C₂)
                    ≤ 1/2 * (256 * n^4 * Pbound + 64 * n^4 * Pbound) :=
                      ArithHelpers.half_sum_bound h_lhs h_n3
                  _ = 160 * n^4 * Pbound := by ring
                  _ ≤ 256 * n^4 * Pbound := ArithHelpers.scale_160_to_256 hn4P_nn
                  _ ≤ 256 * n^4 * Pbound + 1/2 := ArithHelpers.le_add_one_half
                  _ = C' / 2 := by simp only [C', Pbound]; ring

set_option maxHeartbeats 400000 in
/-- Polynomial growth of the second term of `Γ₂`, for `C³` `f`
whose derivatives of orders 1, 2, 3 are bounded by `Cᵢ(1 + ‖y‖^mᵢ)`: with
`m = max m₁ (max m₂ m₃)`, `m' = 12m + 4` and `C' = 512 n⁴ (C₁+1)²(C₂+1)²(C₃+1)² + 1`,
`‖Γ(f, Lf)(x)‖ ≤ (C'/2)(1 + ‖x‖^m')`. -/
lemma carreduChampEuc_ouGeneratorEuc_polyBound {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 3 f) (x : GaussianSpaceEuc n)
    (C₁ C₂ C₃ m₁ m₂ m₃ : ℝ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hm₃ : 0 ≤ m₃)
    (h_grad : ∀ y, ‖iteratedFDeriv ℝ 1 f y‖ ≤ C₁ * (1 + ‖y‖^m₁))
    (h_hess : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ C₂ * (1 + ‖y‖^m₂))
    (h_third : ∀ y, ‖iteratedFDeriv ℝ 3 f y‖ ≤ C₃ * (1 + ‖y‖^m₃)) :
    let m := max m₁ (max m₂ m₃)
    let m' := 12 * m + 4
    let C' := 512 * (n : ℝ)^4 * (C₁ + 1)^2 * (C₂ + 1)^2 * (C₃ + 1)^2 + 1
    ‖carreduChampEuc f (fun y => ouGeneratorEuc f y) x‖ ≤ (C'/2) * (1 + ‖x‖^m') := by
  intro m m' C'
  have hm_nn : 0 ≤ m := le_max_of_le_left hm₁
  have h_norm_nn : 0 ≤ ‖carreduChampEuc f (fun y => ouGeneratorEuc f y) x‖ := norm_nonneg _
  have h_C'_pos : 0 < C' := by positivity
  -- Cauchy–Schwarz: |Γ(f,g)| ≤ √Γ(f) * √Γ(g) ≤ ‖∇f‖ * ‖∇g‖
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hLf_diff : DifferentiableAt ℝ (ouGeneratorEuc f) x := by
    have hLf_c1 : ContDiff ℝ 1 (ouGeneratorEuc f) := ouGeneratorEuc_contDiff f (hf.of_le (by norm_num))
    exact hLf_c1.differentiable (by norm_num) |>.differentiableAt
  have hf_diff : DifferentiableAt ℝ f x := hf1.differentiable (by norm_num) |>.differentiableAt
  have h_CS : |carreduChampEuc f (ouGeneratorEuc f) x| ≤
      Real.sqrt (∑ i, (eGrad f x i)^2) * Real.sqrt (∑ i, (eGrad (ouGeneratorEuc f) x i)^2) := by
    simp only [carreduChampEuc]
    have h_CS_inner : |∑ i : Fin n, eGrad f x i * eGrad (ouGeneratorEuc f) x i| ≤
        Real.sqrt (∑ i, (eGrad f x i)^2) * Real.sqrt (∑ i, (eGrad (ouGeneratorEuc f) x i)^2) := by
      have h_pos : ∑ i, eGrad f x i * eGrad (ouGeneratorEuc f) x i ≤
          Real.sqrt (∑ i, (eGrad f x i)^2) * Real.sqrt (∑ i, (eGrad (ouGeneratorEuc f) x i)^2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => eGrad f x i) (fun i => eGrad (ouGeneratorEuc f) x i)
      have h_neg : -(∑ i, eGrad f x i * eGrad (ouGeneratorEuc f) x i) ≤
          Real.sqrt (∑ i, (eGrad f x i)^2) * Real.sqrt (∑ i, (eGrad (ouGeneratorEuc f) x i)^2) := by
        have h_neg_sum : -(∑ i, eGrad f x i * eGrad (ouGeneratorEuc f) x i) =
            ∑ i, (-eGrad f x i) * eGrad (ouGeneratorEuc f) x i := by
          simp only [neg_mul, Finset.sum_neg_distrib]
        rw [h_neg_sum]
        calc ∑ i, (-eGrad f x i) * eGrad (ouGeneratorEuc f) x i
            ≤ Real.sqrt (∑ i, (-eGrad f x i)^2) * Real.sqrt (∑ i, (eGrad (ouGeneratorEuc f) x i)^2) :=
              Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
          _ = Real.sqrt (∑ i, (eGrad f x i)^2) * Real.sqrt (∑ i, (eGrad (ouGeneratorEuc f) x i)^2) := by
              congr 1
              have h_sums_eq : ∑ i, (-eGrad f x i)^2 = ∑ i, (eGrad f x i)^2 := by
                apply Finset.sum_congr rfl; intro i _; exact neg_sq _
              rw [h_sums_eq]
      exact ArithHelpers.abs_le_of_bounds (by linarith) h_pos
    exact h_CS_inner
  have h_grad_f : Real.sqrt (∑ i, (eGrad f x i)^2) ≤ ‖fderiv ℝ f x‖ :=
    sqrt_sum_eGrad_sq_le_fderiv_norm f x hf_diff
  have h_grad_Lf : Real.sqrt (∑ i, (eGrad (ouGeneratorEuc f) x i)^2) ≤ ‖fderiv ℝ (ouGeneratorEuc f) x‖ :=
    sqrt_sum_eGrad_sq_le_fderiv_norm (ouGeneratorEuc f) x hLf_diff
  have h1 : ‖fderiv ℝ f x‖ ≤ C₁ * (1 + ‖x‖^m₁) := by
    rw [norm_fderiv_eq_norm_iteratedFDeriv_one]; exact h_grad x
  have h2 : ‖iteratedFDeriv ℝ 2 f x‖ ≤ C₂ * (1 + ‖x‖^m₂) := h_hess x
  have h3 : ‖iteratedFDeriv ℝ 3 f x‖ ≤ C₃ * (1 + ‖x‖^m₃) := h_third x
  have h_fderiv_Lf_bound : ‖fderiv ℝ (ouGeneratorEuc f) x‖ ≤
      n^2 * ‖iteratedFDeriv ℝ 3 f x‖ + n * ‖fderiv ℝ f x‖ + n^2 * ‖x‖ * ‖iteratedFDeriv ℝ 2 f x‖ :=
    fderiv_ouGeneratorEuc_bound f hf x
  have h_x_nn : 0 ≤ ‖x‖ := norm_nonneg x
  have hm1_le : m₁ ≤ m := le_max_left m₁ _
  have hm2_le : m₂ ≤ m := le_trans (le_max_left m₂ m₃) (le_max_right m₁ _)
  have hm3_le : m₃ ≤ m := le_trans (le_max_right m₂ m₃) (le_max_right m₁ _)
  have h1' : ‖fderiv ℝ f x‖ ≤ 2 * C₁ * (1 + ‖x‖^m) := polyGrowth_lift_exponent h1 h_x_nn hC₁.le hm₁ hm_nn hm1_le
  have h2' : ‖iteratedFDeriv ℝ 2 f x‖ ≤ 2 * C₂ * (1 + ‖x‖^m) := polyGrowth_lift_exponent h2 h_x_nn hC₂.le hm₂ hm_nn hm2_le
  have h3' : ‖iteratedFDeriv ℝ 3 f x‖ ≤ 2 * C₃ * (1 + ‖x‖^m) := polyGrowth_lift_exponent h3 h_x_nn hC₃.le hm₃ hm_nn hm3_le
  let m₁' := 6 * m + 2
  have hm₁'_nn : 0 ≤ m₁' := ArithHelpers.m₁_nonneg hm_nn
  have hm₁'_ge_1 : (1 : ℝ) ≤ m₁' := ArithHelpers.m₁_ge_one hm_nn
  have h_2m_le_m₁' : 2 * m ≤ m₁' := ArithHelpers.two_m_le_m₁ hm_nn
  have h_2m_nn : 0 ≤ 2 * m := ArithHelpers.two_m_nonneg hm_nn
  have hm'_eq : m' = 2 * m₁' := ArithHelpers.m'_eq_two_m₁
  have hm'_nn : 0 ≤ m' := ArithHelpers.m'_nonneg hm_nn
  have hm₁'_le_m' : m₁' ≤ m' := ArithHelpers.m₁_le_m' hm_nn
  have h_sq_to_m₁' : (1 + ‖x‖^m)^2 ≤ 4 * (1 + ‖x‖^m₁') := by
    have h_sq_bound : (1 + ‖x‖^m)^2 ≤ 2 * (1 + ‖x‖^(2*m)) := one_add_rpow_sq_le h_x_nn hm_nn
    have h_2m_to_m₁' : 1 + ‖x‖^(2*m) ≤ 2 * (1 + ‖x‖^m₁') := one_add_rpow_le_two_mul h_x_nn h_2m_nn h_2m_le_m₁'
    exact ArithHelpers.sq_to_four_lifted h_sq_bound h_2m_to_m₁'
  have h_m₁'_to_m' : 1 + ‖x‖^m₁' ≤ 2 * (1 + ‖x‖^m') := one_add_rpow_le_two_mul h_x_nn hm₁'_nn hm₁'_le_m'
  have h_m₁'_sq_to_m' : (1 + ‖x‖^m₁')^2 ≤ 2 * (1 + ‖x‖^m') := by
    calc (1 + ‖x‖^m₁')^2 ≤ 2 * (1 + ‖x‖^(2*m₁')) := one_add_rpow_sq_le h_x_nn hm₁'_nn
      _ = 2 * (1 + ‖x‖^m') := by rw [hm'_eq]
  have h_x_poly : ‖x‖ ≤ 1 + ‖x‖^m₁' := rpow_le_one_add_rpow_of_exponent_ge_one h_x_nn hm₁'_ge_1
  have h_Gamma_bound : |carreduChampEuc f (ouGeneratorEuc f) x| ≤ ‖fderiv ℝ f x‖ * ‖fderiv ℝ (ouGeneratorEuc f) x‖ := by
    calc |carreduChampEuc f (ouGeneratorEuc f) x|
        ≤ Real.sqrt (∑ i, (eGrad f x i)^2) * Real.sqrt (∑ i, (eGrad (ouGeneratorEuc f) x i)^2) := h_CS
      _ ≤ ‖fderiv ℝ f x‖ * ‖fderiv ℝ (ouGeneratorEuc f) x‖ := by
          apply mul_le_mul h_grad_f h_grad_Lf (Real.sqrt_nonneg _) (norm_nonneg _)
  have h_Lf_expanded : ‖fderiv ℝ (ouGeneratorEuc f) x‖ ≤
      n^2 * (2 * C₃ * (1 + ‖x‖^m)) + n * (2 * C₁ * (1 + ‖x‖^m)) + n^2 * ‖x‖ * (2 * C₂ * (1 + ‖x‖^m)) := by
    calc ‖fderiv ℝ (ouGeneratorEuc f) x‖
        ≤ n^2 * ‖iteratedFDeriv ℝ 3 f x‖ + n * ‖fderiv ℝ f x‖ + n^2 * ‖x‖ * ‖iteratedFDeriv ℝ 2 f x‖ := h_fderiv_Lf_bound
      _ ≤ n^2 * (2 * C₃ * (1 + ‖x‖^m)) + n * (2 * C₁ * (1 + ‖x‖^m)) + n^2 * ‖x‖ * (2 * C₂ * (1 + ‖x‖^m)) := by gcongr
  -- |Γ(f,Lf)| ≤ 2C₁(1+t^m) * [2n²C₃(1+t^m) + ...]
  have h_combined : |carreduChampEuc f (ouGeneratorEuc f) x| ≤ (2 * C₁ * (1 + ‖x‖^m)) *
      (n^2 * (2 * C₃ * (1 + ‖x‖^m)) + n * (2 * C₁ * (1 + ‖x‖^m)) + n^2 * ‖x‖ * (2 * C₂ * (1 + ‖x‖^m))) := by
    calc |carreduChampEuc f (ouGeneratorEuc f) x|
        ≤ ‖fderiv ℝ f x‖ * ‖fderiv ℝ (ouGeneratorEuc f) x‖ := h_Gamma_bound
      _ ≤ (2 * C₁ * (1 + ‖x‖^m)) * ‖fderiv ℝ (ouGeneratorEuc f) x‖ := by
          apply mul_le_mul_of_nonneg_right h1' (norm_nonneg _)
      _ ≤ (2 * C₁ * (1 + ‖x‖^m)) * (n^2 * (2 * C₃ * (1 + ‖x‖^m)) + n * (2 * C₁ * (1 + ‖x‖^m)) +
            n^2 * ‖x‖ * (2 * C₂ * (1 + ‖x‖^m))) := by apply mul_le_mul_of_nonneg_left h_Lf_expanded; positivity
  -- Expanded: 4n²C₁C₃(1+t^m)² + 4nC₁²(1+t^m)² + 4n²C₁C₂‖x‖(1+t^m)²
  have h_simplified : |carreduChampEuc f (ouGeneratorEuc f) x| ≤
      4 * n^2 * C₁ * C₃ * (1 + ‖x‖^m)^2 + 4 * n * C₁^2 * (1 + ‖x‖^m)^2 + 4 * n^2 * C₁ * C₂ * ‖x‖ * (1 + ‖x‖^m)^2 := by
    have hexp : (2 * C₁ * (1 + ‖x‖^m)) * (n^2 * (2 * C₃ * (1 + ‖x‖^m)) + n * (2 * C₁ * (1 + ‖x‖^m)) +
         n^2 * ‖x‖ * (2 * C₂ * (1 + ‖x‖^m))) =
        4 * n^2 * C₁ * C₃ * (1 + ‖x‖^m)^2 + 4 * n * C₁^2 * (1 + ‖x‖^m)^2 + 4 * n^2 * C₁ * C₂ * ‖x‖ * (1 + ‖x‖^m)^2 := by ring
    calc |carreduChampEuc f (ouGeneratorEuc f) x|
        ≤ _ := h_combined
      _ = _ := hexp
  have h_term1 : 4 * n^2 * C₁ * C₃ * (1 + ‖x‖^m)^2 ≤ 16 * n^2 * C₁ * C₃ * (1 + ‖x‖^m₁') := by
    calc 4 * n^2 * C₁ * C₃ * (1 + ‖x‖^m)^2 ≤ 4 * n^2 * C₁ * C₃ * (4 * (1 + ‖x‖^m₁')) := by
          apply mul_le_mul_of_nonneg_left h_sq_to_m₁'; positivity
      _ = 16 * n^2 * C₁ * C₃ * (1 + ‖x‖^m₁') := by ring
  have h_term2 : 4 * n * C₁^2 * (1 + ‖x‖^m)^2 ≤ 16 * n * C₁^2 * (1 + ‖x‖^m₁') := by
    calc 4 * n * C₁^2 * (1 + ‖x‖^m)^2 ≤ 4 * n * C₁^2 * (4 * (1 + ‖x‖^m₁')) := by
          apply mul_le_mul_of_nonneg_left h_sq_to_m₁'; positivity
      _ = 16 * n * C₁^2 * (1 + ‖x‖^m₁') := by ring
  have h_term3 : 4 * n^2 * C₁ * C₂ * ‖x‖ * (1 + ‖x‖^m)^2 ≤ 64 * n^2 * C₁ * C₂ * (1 + ‖x‖^m₁')^2 := by
    calc 4 * n^2 * C₁ * C₂ * ‖x‖ * (1 + ‖x‖^m)^2
        ≤ 4 * n^2 * C₁ * C₂ * (1 + ‖x‖^m₁') * (1 + ‖x‖^m)^2 := by
          apply mul_le_mul_of_nonneg_right; apply mul_le_mul_of_nonneg_left h_x_poly; positivity; positivity
      _ ≤ 4 * n^2 * C₁ * C₂ * (1 + ‖x‖^m₁') * (4 * (1 + ‖x‖^m₁')) := by
          apply mul_le_mul_of_nonneg_left h_sq_to_m₁'; positivity
      _ = 16 * n^2 * C₁ * C₂ * (1 + ‖x‖^m₁')^2 := by ring
      _ ≤ 64 * n^2 * C₁ * C₂ * (1 + ‖x‖^m₁')^2 := by
          calc 16 * n^2 * C₁ * C₂ * (1 + ‖x‖^m₁')^2 = 16 * (n^2 * C₁ * C₂ * (1 + ‖x‖^m₁')^2) := by ring
            _ ≤ 64 * (n^2 * C₁ * C₂ * (1 + ‖x‖^m₁')^2) := by
              apply mul_le_mul_of_nonneg_right (by norm_num : (16 : ℝ) ≤ 64); positivity
            _ = 64 * n^2 * C₁ * C₂ * (1 + ‖x‖^m₁')^2 := by ring
  have h_sum_m₁' : |carreduChampEuc f (ouGeneratorEuc f) x| ≤
      16 * n^2 * C₁ * C₃ * (1 + ‖x‖^m₁') + 16 * n * C₁^2 * (1 + ‖x‖^m₁') + 64 * n^2 * C₁ * C₂ * (1 + ‖x‖^m₁')^2 :=
    ArithHelpers.combine_term_bounds h_simplified h_term1 h_term2 h_term3
  have h_final_m' : |carreduChampEuc f (ouGeneratorEuc f) x| ≤
      (32 * n^2 * C₁ * C₃ + 32 * n * C₁^2 + 128 * n^2 * C₁ * C₂) * (1 + ‖x‖^m') := by
    calc |carreduChampEuc f (ouGeneratorEuc f) x|
        ≤ 16 * n^2 * C₁ * C₃ * (1 + ‖x‖^m₁') + 16 * n * C₁^2 * (1 + ‖x‖^m₁') +
          64 * n^2 * C₁ * C₂ * (1 + ‖x‖^m₁')^2 := h_sum_m₁'
      _ ≤ 16 * n^2 * C₁ * C₃ * (2 * (1 + ‖x‖^m')) + 16 * n * C₁^2 * (2 * (1 + ‖x‖^m')) +
          64 * n^2 * C₁ * C₂ * (2 * (1 + ‖x‖^m')) := by gcongr
      _ = (32 * n^2 * C₁ * C₃ + 32 * n * C₁^2 + 128 * n^2 * C₁ * C₂) * (1 + ‖x‖^m') := by ring
  have h_coef_le : (32 * n^2 * C₁ * C₃ + 32 * n * C₁^2 + 128 * n^2 * C₁ * C₂) ≤ C' / 2 := by
    by_cases hn : n = 0
    · subst hn; simp; positivity
    · have h_n_ge_1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
      have h_n2_le_n4 : (n : ℝ)^2 ≤ (n : ℝ)^4 := ArithHelpers.n2_le_n4_of_ge_one h_n_ge_1
      have h_n_le_n4 : (n : ℝ) ≤ (n : ℝ)^4 := ArithHelpers.n_le_n4_of_ge_one h_n_ge_1
      let Pbound := (C₁ + 1)^2 * (C₂ + 1)^2 * (C₃ + 1)^2
      have h_C1sq_le : C₁^2 ≤ Pbound := Arithmetic.c₁_sq_le_Pbound hC₁ hC₂ hC₃
      have h_C1C2_le : C₁ * C₂ ≤ Pbound := Arithmetic.c₁_mul_c₂_le_Pbound hC₁ hC₂ hC₃
      have h_C1C3_le : C₁ * C₃ ≤ Pbound := Arithmetic.c₁_mul_c₃_le_Pbound hC₁ hC₂ hC₃
      have hC'_eq : C' = 512 * (n : ℝ)^4 * Pbound + 1 := by simp only [C', Pbound]; ring
      have hC1C3_nn : 0 ≤ C₁ * C₃ := by positivity
      have hC1sq_nn : 0 ≤ C₁^2 := sq_nonneg _
      have hC1C2_nn : 0 ≤ C₁ * C₂ := by positivity
      have hn4P_nn : 0 ≤ (n : ℝ)^4 * Pbound := by positivity
      have t1 : 32 * n^2 * C₁ * C₃ ≤ 32 * n^4 * Pbound :=
        ArithHelpers.coef_term1_bound h_n2_le_n4 h_C1C3_le hC1C3_nn
      have t2 : 32 * n * C₁^2 ≤ 32 * n^4 * Pbound :=
        ArithHelpers.coef_term2_bound h_n_le_n4 h_C1sq_le hC1sq_nn
      have t3 : 128 * n^2 * C₁ * C₂ ≤ 128 * n^4 * Pbound :=
        ArithHelpers.coef_term3_bound h_n2_le_n4 h_C1C2_le hC1C2_nn
      calc 32 * n^2 * C₁ * C₃ + 32 * n * C₁^2 + 128 * n^2 * C₁ * C₂
          ≤ 192 * n^4 * Pbound := ArithHelpers.coef_three_terms_192 _ _ _ t1 t2 t3
        _ ≤ 256 * n^4 * Pbound := ArithHelpers.coef_192_le_256_scaled hn4P_nn
        _ ≤ 256 * n^4 * Pbound + 1/2 := ArithHelpers.le_add_one_half
        _ = C' / 2 := by rw [hC'_eq]; ring
  calc ‖carreduChampEuc f (fun y => ouGeneratorEuc f y) x‖
      = |carreduChampEuc f (ouGeneratorEuc f) x| := Real.norm_eq_abs _
    _ ≤ (32 * n^2 * C₁ * C₃ + 32 * n * C₁^2 + 128 * n^2 * C₁ * C₂) * (1 + ‖x‖^m') := h_final_m'
    _ ≤ (C'/2) * (1 + ‖x‖^m') := by apply mul_le_mul_of_nonneg_right h_coef_le; positivity

set_option maxHeartbeats 400000 in
/-- Polynomial growth of `carreduChamp2Euc`: if `f` is `C³` and its derivatives of orders 1, 2, 3
have polynomial growth, then so does `Γ₂(f) = ½(L(Γf) - 2Γ(f, Lf))`. -/
lemma carreduChamp2Euc_polyGrowth {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 3 f)
    (hf_grad : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖iteratedFDeriv ℝ 1 f x‖ ≤ C * (1 + ‖x‖^m))
    (hf_hess : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C * (1 + ‖x‖^m))
    (hf_third : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ C * (1 + ‖x‖^m)) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖carreduChamp2Euc f x‖ ≤ C * (1 + ‖x‖^m) := by
  -- Γ₂(f) = ½(L(Γf) - 2Γ(f, Lf))
  obtain ⟨C₁, m₁, hC₁, hm₁, h_grad⟩ := hf_grad
  obtain ⟨C₂, m₂, hC₂, hm₂, h_hess⟩ := hf_hess
  obtain ⟨C₃, m₃, hC₃, hm₃, h_third⟩ := hf_third
  let m := max m₁ (max m₂ m₃)
  have hm_nn : 0 ≤ m := le_max_of_le_left hm₁
  -- The constant and exponent of the two term bounds
  let C' := 512 * (n : ℝ)^4 * (C₁ + 1)^2 * (C₂ + 1)^2 * (C₃ + 1)^2 + 1
  let m' := 12 * m + 4  -- Generous exponent to cover all products and their squares
  use C', m'
  refine ⟨by positivity, ArithHelpers.m'_nonneg hm_nn, ?_⟩
  intro x
  have h_poly_bound : ‖carreduChamp2Euc f x‖ ≤ C' * (1 + ‖x‖^m') := by
    unfold carreduChamp2Euc
    -- |1/2 * (a - 2*b)| ≤ 1/2 * (|a| + 2|b|)
    have h_tri : ‖(1/2 : ℝ) * (ouGeneratorEuc (fun y => carreduChampSelfEuc f y) x -
        2 * carreduChampEuc f (fun y => ouGeneratorEuc f y) x)‖ ≤
        (1/2) * ‖ouGeneratorEuc (fun y => carreduChampSelfEuc f y) x‖ +
        ‖carreduChampEuc f (fun y => ouGeneratorEuc f y) x‖ := by
      calc ‖(1/2 : ℝ) * (ouGeneratorEuc (fun y => carreduChampSelfEuc f y) x -
              2 * carreduChampEuc f (fun y => ouGeneratorEuc f y) x)‖
          = (1/2) * ‖ouGeneratorEuc (fun y => carreduChampSelfEuc f y) x -
              2 * carreduChampEuc f (fun y => ouGeneratorEuc f y) x‖ := by
            rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
        _ ≤ (1/2) * (‖ouGeneratorEuc (fun y => carreduChampSelfEuc f y) x‖ +
              ‖2 * carreduChampEuc f (fun y => ouGeneratorEuc f y) x‖) := by
            apply mul_le_mul_of_nonneg_left (norm_sub_le _ _)
            norm_num
        _ = (1/2) * ‖ouGeneratorEuc (fun y => carreduChampSelfEuc f y) x‖ +
              (1/2) * ‖2 * carreduChampEuc f (fun y => ouGeneratorEuc f y) x‖ := by ring
        _ = (1/2) * ‖ouGeneratorEuc (fun y => carreduChampSelfEuc f y) x‖ +
              ‖carreduChampEuc f (fun y => ouGeneratorEuc f y) x‖ := by
            congr 1
            rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            ring
    -- Bound the generator and carré-du-champ terms by a common polynomial majorant.
    calc ‖(1 / 2 : ℝ) * (ouGeneratorEuc (fun y => carreduChampSelfEuc f y) x -
            2 * carreduChampEuc f (fun y => ouGeneratorEuc f y) x)‖
        ≤ (1/2) * ‖ouGeneratorEuc (fun y => carreduChampSelfEuc f y) x‖ +
            ‖carreduChampEuc f (fun y => ouGeneratorEuc f y) x‖ := h_tri
      _ ≤ C' * (1 + ‖x‖^m') := by
          -- Each extracted estimate contributes half of the common majorant, with
          -- m' = 12*m + 4 and C' = 512*n^4*(C₁+1)^2*(C₂+1)^2*(C₃+1)^2 + 1.
          have h_bound1 : (1/2 : ℝ) * ‖ouGeneratorEuc (fun y => carreduChampSelfEuc f y) x‖ ≤
              (C'/2) * (1 + ‖x‖^m') :=
            ouGeneratorEuc_carreduChampSelfEuc_polyBound f hf x C₁ C₂ C₃ m₁ m₂ m₃ hC₁ hC₂ hC₃ hm₁ hm₂ hm₃
              h_grad h_hess h_third
          have h_bound2 : ‖carreduChampEuc f (fun y => ouGeneratorEuc f y) x‖ ≤
              (C'/2) * (1 + ‖x‖^m') :=
            carreduChampEuc_ouGeneratorEuc_polyBound f hf x C₁ C₂ C₃ m₁ m₂ m₃ hC₁ hC₂ hC₃ hm₁ hm₂ hm₃
              h_grad h_hess h_third
          exact ArithHelpers.combine_half_bounds h_bound1 h_bound2
  exact h_poly_bound

/-- Functions with polynomial growth are integrable against the Gaussian measure: if `f` is
a.e. strongly measurable and `‖f(x)‖ ≤ C * (1 + ‖x‖^m)` with `C > 0`, `m ≥ 0`, then `f` is
integrable against `gaussianMeasureEuc n`.

The proof transfers to the coordinate model via `MeasurableEquiv.toLp` and dominates `f` by a
multiple of `1 + ‖z‖^m`, which is integrable by `polynomial_times_gaussian_integrable`. -/
lemma polyGrowth_integrable_gaussianEuc {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_meas : AEStronglyMeasurable f (gaussianMeasureEuc n))
    (C m : ℝ) (hC_pos : 0 < C) (hm_nn : 0 ≤ m)
    (hf_bound : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖^m)) :
    MeasureTheory.Integrable f (gaussianMeasureEuc n) := by
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let e := MeasurableEquiv.toLp (p := 2) (Fin n → ℝ)
  have h_meas_eq : gaussianMeasureEuc n = γn.map e := rfl
  rw [h_meas_eq]
  rw [MeasureTheory.integrable_map_equiv e]
  -- Norm comparison: ‖e z‖_L² ≤ √n * ‖z‖_L∞, so ‖e z‖^m ≤ n^(m/2) * ‖z‖^m
  -- Dominating function C * max(1, n^(m/2)) * (1 + ‖z‖^m)
  let C' := C * max 1 ((Real.sqrt n)^m)  
  have hC'_pos : 0 < C' := by
    apply mul_pos hC_pos
    apply lt_max_of_lt_left zero_lt_one
  have h_dom : Integrable (fun z => C' * (1 + ‖z‖^m)) γn :=
    polynomial_times_gaussian_integrable C' m hm_nn
  have h_aesm : AEStronglyMeasurable (f ∘ e) γn := aestronglyMeasurable_comp_toLp f hf_meas
  -- Bound: ‖(f ∘ e) z‖ ≤ C * (1 + ‖e z‖^m) ≤ C' * (1 + ‖z‖^m)
  have h_bound : ∀ᵐ z ∂γn, ‖(f ∘ e) z‖ ≤ C' * (1 + ‖z‖^m) := by
    apply ae_of_all
    intro z
    have h_norm_bound : ‖e z‖ ≤ Real.sqrt n * ‖z‖ := norm_toLp_le_sqrt_n z
    have h_rpow_bound : ‖e z‖^m ≤ (Real.sqrt n)^m * ‖z‖^m := by
      calc ‖e z‖^m ≤ (Real.sqrt n * ‖z‖)^m := by
            apply Real.rpow_le_rpow (norm_nonneg _) h_norm_bound hm_nn
        _ = (Real.sqrt n)^m * ‖z‖^m := by
            rw [Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)]
    have h_sqrtn_le_max : (Real.sqrt n)^m ≤ max 1 ((Real.sqrt n)^m) := le_max_right _ _
    have h1 : 0 ≤ (Real.sqrt n)^m := Real.rpow_nonneg (Real.sqrt_nonneg _) _
    have h2 : 0 ≤ ‖z‖^m := Real.rpow_nonneg (norm_nonneg _) _
    have h3 : 0 ≤ max 1 ((Real.sqrt n)^m) := le_max_of_le_left zero_le_one
    calc ‖(f ∘ e) z‖ = ‖f (e z)‖ := rfl
      _ ≤ C * (1 + ‖e z‖^m) := hf_bound (e z)
      _ ≤ C * (1 + (Real.sqrt n)^m * ‖z‖^m) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC_pos)
          have h_rpow_le : ‖e z‖^m ≤ (Real.sqrt n)^m * ‖z‖^m := h_rpow_bound
          linarith
      _ ≤ C * (max 1 ((Real.sqrt n)^m)) * (1 + ‖z‖^m) := by
          -- 1 + a*b ≤ max(1,a) * (1 + b) when a,b ≥ 0
          have key : 1 + (Real.sqrt n)^m * ‖z‖^m ≤ max 1 ((Real.sqrt n)^m) * (1 + ‖z‖^m) :=
            ArithHelpers.one_add_mul_le_max_mul h2
          calc C * (1 + (Real.sqrt n)^m * ‖z‖^m)
              ≤ C * (max 1 ((Real.sqrt n)^m) * (1 + ‖z‖^m)) :=
                mul_le_mul_of_nonneg_left key (le_of_lt hC_pos)
            _ = C * max 1 ((Real.sqrt n)^m) * (1 + ‖z‖^m) := by ring
      _ = C' * (1 + ‖z‖^m) := by ring
  exact Integrable.mono' h_dom h_aesm h_bound

/-- The product of two functions of polynomial growth (exponents `m₁`, `m₂`) has polynomial growth
with exponent `m₁ + m₂ + 1`. -/
lemma mul_polyGrowth {n : ℕ} {f g : GaussianSpaceEuc n → ℝ}
    {C₁ m₁ C₂ m₂ : ℝ} (hC₁ : 0 < C₁) (hm₁ : 0 ≤ m₁) (hC₂ : 0 < C₂) (hm₂ : 0 ≤ m₂)
    (hf : ∀ x, ‖f x‖ ≤ C₁ * (1 + ‖x‖^m₁))
    (hg : ∀ x, ‖g x‖ ≤ C₂ * (1 + ‖x‖^m₂)) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖f x * g x‖ ≤ C * (1 + ‖x‖^m) := by
  -- Product bound: ‖fg‖ ≤ ‖f‖·‖g‖ ≤ C₁C₂(1+‖x‖^m₁)(1+‖x‖^m₂) ≤ 4C₁C₂(1+‖x‖^(m₁+m₂+1))
  use 4 * C₁ * C₂, m₁ + m₂ + 1
  refine ⟨by positivity, ArithHelpers.sum_exponents_nonneg hm₁ hm₂, fun x => ?_⟩
  calc ‖f x * g x‖ = ‖f x‖ * ‖g x‖ := norm_mul _ _
    _ ≤ (C₁ * (1 + ‖x‖^m₁)) * (C₂ * (1 + ‖x‖^m₂)) := by
        apply mul_le_mul (hf x) (hg x) (norm_nonneg _)
        apply mul_nonneg (le_of_lt hC₁)
        apply add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg _) _)
    _ = C₁ * C₂ * ((1 + ‖x‖^m₁) * (1 + ‖x‖^m₂)) := by ring
    _ ≤ 4 * C₁ * C₂ * (1 + ‖x‖^(m₁ + m₂ + 1)) := by
        have h := poly_product_bound hm₁ hm₂ ‖x‖ (norm_nonneg _)
        exact ArithHelpers.poly_product_final_bound hC₁ hC₂ h

end Gaussian
