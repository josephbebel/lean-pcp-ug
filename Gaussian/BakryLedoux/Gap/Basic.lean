import Gaussian.Isoperimetry.Euclidean.Space
import Gaussian.BakryLedoux.Growth.Quantile
import Gaussian.BakryLedoux.Leibniz
import Gaussian.BakryLedoux.DifferentialIneq
import Gaussian.BakryLedoux.CoefficientPointwise
import Gaussian.BakryLedoux.CoefficientIntegrated
import Gaussian.BakryLedoux.CoefficientRegularity
import ForMathlib.Analysis.CauchySchwarzTriangle
open Finset

namespace Gaussian
open ForMathlib

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-!
# The Bakry–Ledoux gap

The gap function of the Bakry–Ledoux semigroup proof of Bobkov's inequality, its coefficients
`gapCoeff1` and `gapCoeff2`, coordinate formulas for the terms entering it, and the
polynomial-growth, smoothness and integrability lemmas used to integrate it.

The gap is

  gap(x) = Γ(u,Lu)(x)·(1-W(x)) - carreduChamp_weightedQuantile_u u v x

where, in the application,
- u = P_t f (the Ornstein–Uhlenbeck semigroup applied to f),
- v = Φ⁻¹(u) where Φ = stdNormalCDF,
- W = 1/√(I² + |∇u|²) is the weight,
- I = gaussianIsoProfile(u) = φ(v) = stdNormalPDF(v).

## Pointwise and integrated form

Expanding `Γ(u,Lu)` by the identity

  Γ(u,Lu) = (1/2)·L(Γ(u)) - Γ₂(u)

and multiplying by `1 - W` produces the term `(1/2)·(1 - W)·L(Γ(u))`, which does not vanish
pointwise. It is removed after integration, by Gaussian integration by parts
(`integral_oneMinusWeight_mul_L_Gamma`):

  ∫ (1-W)·L(Γ(u)) dγ = -∫ Γ(1-W, Γ(u)) dγ,

after which the integrand simplifies pointwise, the cross terms cancelling
(`bakryLedoux_after_ibp_pointwise_cancellation`). The resulting closed form,
`integral_bakryLedouxGap_eq` in `Gaussian.BakryLedoux.Gap.Endpoint`, is

  ∫ gap dγ = ∫ (gapCoeff2 v · |Hess v|² - Γ₂(u) - (1/4)·gapCoeff1 v · Γ(Γv)) dγ.
-/

/-- The Bakry–Ledoux gap `Γ(u, Lu)·(1 - W) - Γ(wQ, u)`, where `wQ = v/√(1 + |∇v|²)` is the
weighted quantile (the second term is `carreduChamp_weightedQuantile_u`).

Its integral is computed in closed form by `integral_bakryLedouxGap_eq`. -/
noncomputable def bakryLedouxGap {n : ℕ}
    (u v : GaussianSpaceEuc n → ℝ)
    (weight : GaussianSpaceEuc n → ℝ)
    (x : GaussianSpaceEuc n) : ℝ :=
  carreduChampEuc u (ouGeneratorEuc u) x * (1 - weight x) -
    carreduChamp_weightedQuantile_u u v x

/-- The first coefficient in the gap identity: φ(v)/√(1+Γ(v))³.

It is positive; in `integral_bakryLedouxGap_eq` it multiplies `-(1/4)·Γ(Γv)`. -/
noncomputable def gapCoeff1 {n : ℕ} (v : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) : ℝ :=
  let gamma_v := carreduChampSelfEuc v x
  let denom := Real.sqrt (1 + gamma_v)
  stdNormalPDF (v x) / (denom^3)

/-- The second coefficient in the gap identity: φ(v)/√(1+Γ(v)).

It is positive; in `integral_bakryLedouxGap_eq` it multiplies `|Hess v|²`. -/
noncomputable def gapCoeff2 {n : ℕ} (v : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) : ℝ :=
  let gamma_v := carreduChampSelfEuc v x
  let denom := Real.sqrt (1 + gamma_v)
  stdNormalPDF (v x) / denom

/-- `gapCoeff1 v x > 0`, since `φ > 0`. -/
lemma gapCoeff1_pos {n : ℕ} (v : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) :
    0 < gapCoeff1 v x := by
  simp only [gapCoeff1]
  have h_phi_pos : 0 < stdNormalPDF (v x) := stdNormalPDF_pos (v x)
  have h_gamma_nonneg : 0 ≤ carreduChampSelfEuc v x := carreduChampSelfEuc_nonneg v x
  have h_pow_pos : 0 < (Real.sqrt (1 + carreduChampSelfEuc v x))^3 := by positivity
  exact div_pos h_phi_pos h_pow_pos

/-- `gapCoeff2 v x > 0`, since `φ > 0`. -/
lemma gapCoeff2_pos {n : ℕ} (v : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) :
    0 < gapCoeff2 v x := by
  simp only [gapCoeff2]
  have h_phi_pos : 0 < stdNormalPDF (v x) := stdNormalPDF_pos (v x)
  have h_gamma_nonneg : 0 ≤ carreduChampSelfEuc v x := carreduChampSelfEuc_nonneg v x
  have h_sqrt_pos : 0 < Real.sqrt (1 + carreduChampSelfEuc v x) := by positivity
  exact div_pos h_phi_pos h_sqrt_pos

/-- **OU generator for u = Φ(v) in terms of v.**

When u = stdNormalCDF ∘ v (i.e., u = Φ(v)), we have:
  Lu = φ(v) · (Lv - v · Γ(v))

This follows from the chain rule: L(Φ(v)) = Φ'(v)·Lv + Φ''(v)·|∇v|²
where Φ' = φ and Φ'' = -x·φ at x. -/
lemma ouGeneratorEuc_of_CDF_comp_v {n : ℕ}
    (u v : GaussianSpaceEuc n → ℝ)
    (hv_smooth : ContDiff ℝ 2 v)
    (hu_comp : ∀ x, u x = stdNormalCDF (v x))
    (x : GaussianSpaceEuc n) :
    ouGeneratorEuc u x = stdNormalPDF (v x) * (ouGeneratorEuc v x - v x * carreduChampSelfEuc v x) := by
  have h_cdf_smooth : ContDiff ℝ 2 stdNormalCDF := contDiff_stdNormalCDF 2
  have h_comp : u = stdNormalCDF ∘ v := funext hu_comp
  rw [h_comp]
  rw [ouGeneratorEuc_comp stdNormalCDF v h_cdf_smooth hv_smooth x]
  have h_deriv : deriv stdNormalCDF (v x) = stdNormalPDF (v x) := stdNormalCDF_deriv' (v x)
  have h_iter_deriv : iteratedDeriv 2 stdNormalCDF (v x) = -(v x) * stdNormalPDF (v x) := by
    -- Φ'' = (φ)' = -x·φ
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h_cdf_deriv_eq : deriv stdNormalCDF = stdNormalPDF := by
      ext y; exact stdNormalCDF_deriv' y
    rw [h_cdf_deriv_eq]
    have h_phi_deriv : HasDerivAt stdNormalPDF (-(v x) * stdNormalPDF (v x)) (v x) :=
      stdNormalPDF_hasDerivAt (v x)
    exact h_phi_deriv.deriv
  rw [h_deriv, h_iter_deriv]
  ring

/-- **The weighted quantile inner product in explicit form.**

∑ᵢ weightedQuantile_eGrad(v,x,i) · ∂ᵢv = Γv/denom - v·(∑ᵢⱼ ∂ᵢv·∂ⱼv·∂ⱼᵢv)/(denom · (1+Γv))

where denom = √(1 + Γv) and the cross term is the sum over i,j of products. -/
lemma weightedQuantile_eGrad_inner_product {n : ℕ}
    (v : GaussianSpaceEuc n → ℝ)
    (x : GaussianSpaceEuc n)
    (hdenom : Real.sqrt (1 + ∑ j : Fin n, (eGrad v x j)^2) > 0) :
    ∑ i : Fin n, weightedQuantile_eGrad v x i * eGrad v x i =
      carreduChampSelfEuc v x / Real.sqrt (1 + carreduChampSelfEuc v x) -
      v x * (∑ i : Fin n, ∑ j : Fin n, eGrad v x i * eGrad v x j * eHess v x j i) /
        ((1 + carreduChampSelfEuc v x) * Real.sqrt (1 + carreduChampSelfEuc v x)) := by
  simp only [weightedQuantile_eGrad, carreduChampSelfEuc, carreduChampEuc]
  set gradV_sq := ∑ j : Fin n, (eGrad v x j)^2 with h_gradV_sq
  set denom := Real.sqrt (1 + gradV_sq) with h_denom
  set denom_cubed := (1 + gradV_sq) * denom with h_denom_cubed
  have h_denom_pos : denom > 0 := hdenom
  simp only [h_denom_pos, ↓reduceIte]
  -- Cancel the factors 2 in the denominators
  have h_simplify_sum : ∀ i : Fin n,
      (eGrad v x i / denom - v x * (2 * ∑ j : Fin n, eGrad v x j * eHess v x j i) / (2 * denom_cubed)) * eGrad v x i =
      (eGrad v x i / denom - v x * (∑ j : Fin n, eGrad v x j * eHess v x j i) / denom_cubed) * eGrad v x i := by
    intro i
    have h_ne_zero : (2 : ℝ) ≠ 0 := by norm_num
    have h_denom_cubed_ne : denom_cubed ≠ 0 := by
      simp only [h_denom_cubed]
      have h_sum_pos : 0 < 1 + gradV_sq := by positivity
      exact mul_ne_zero (ne_of_gt h_sum_pos) (ne_of_gt h_denom_pos)
    have h_simp : v x * (2 * ∑ j : Fin n, eGrad v x j * eHess v x j i) / (2 * denom_cubed) =
        v x * (∑ j : Fin n, eGrad v x j * eHess v x j i) / denom_cubed := by
      field_simp
    rw [h_simp]
  simp_rw [h_simplify_sum]
  -- Expand ∑ᵢ (∂ᵢv/denom - v·(∑ⱼ ∂ⱼv·∂ⱼᵢv)/denom_cubed) · ∂ᵢv
  simp_rw [sub_mul, div_mul_eq_mul_div]
  rw [Finset.sum_sub_distrib]
  -- First term: ∑ᵢ (∂ᵢv · ∂ᵢv)/denom = Γv/denom
  have h_first_term : ∑ i : Fin n, eGrad v x i * eGrad v x i / denom =
      (∑ i : Fin n, eGrad v x i * eGrad v x i) / denom := by
    rw [Finset.sum_div]
  -- Second term: ∑ᵢ v·(∑ⱼ ∂ⱼv·∂ⱼᵢv)·∂ᵢv/denom_cubed
  have h_second_term : ∑ i : Fin n, v x * (∑ j : Fin n, eGrad v x j * eHess v x j i) * eGrad v x i / denom_cubed =
      v x * (∑ i : Fin n, ∑ j : Fin n, eGrad v x i * eGrad v x j * eHess v x j i) / denom_cubed := by
    have h_eq : ∑ i : Fin n, v x * (∑ j : Fin n, eGrad v x j * eHess v x j i) * eGrad v x i =
        v x * ∑ i : Fin n, ∑ j : Fin n, eGrad v x i * eGrad v x j * eHess v x j i := by
      have h_inner : ∀ i : Fin n, v x * (∑ j : Fin n, eGrad v x j * eHess v x j i) * eGrad v x i =
          v x * ∑ j : Fin n, eGrad v x i * eGrad v x j * eHess v x j i := by
        intro i
        have h1 : (∑ j : Fin n, eGrad v x j * eHess v x j i) * eGrad v x i =
            ∑ j : Fin n, eGrad v x i * eGrad v x j * eHess v x j i := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
        calc v x * (∑ j : Fin n, eGrad v x j * eHess v x j i) * eGrad v x i
            = v x * ((∑ j : Fin n, eGrad v x j * eHess v x j i) * eGrad v x i) := by ring
          _ = v x * ∑ j : Fin n, eGrad v x i * eGrad v x j * eHess v x j i := by rw [h1]
      simp_rw [h_inner]
      rw [Finset.mul_sum]
    rw [← Finset.sum_div, h_eq]
  rw [h_first_term, h_second_term]
  have h_sq_to_mul : ∑ i : Fin n, (eGrad v x i)^2 = ∑ i : Fin n, eGrad v x i * eGrad v x i := by
    congr 1; funext i; ring
  have h_gradV_sq_mul : gradV_sq = ∑ i : Fin n, eGrad v x i * eGrad v x i := by
    rw [h_gradV_sq, h_sq_to_mul]
  have h_denom_eq : denom = Real.sqrt (1 + ∑ i : Fin n, eGrad v x i * eGrad v x i) := by
    rw [h_denom, h_gradV_sq_mul]
  have h_denom_cubed_eq : denom_cubed = (1 + ∑ i : Fin n, eGrad v x i * eGrad v x i) *
      Real.sqrt (1 + ∑ i : Fin n, eGrad v x i * eGrad v x i) := by
    rw [h_denom_cubed, h_gradV_sq_mul, h_denom_eq]
  rw [h_denom_eq, h_denom_cubed_eq]

/-- `carreduChamp_weightedQuantile_u` in `v`-coordinates: if `∇u = φ(v)·∇v`, then
  carreduChamp_weightedQuantile_u u v x = φ(v) · ∑ᵢ weightedQuantile_eGrad(v,x,i) · ∂ᵢv. -/
lemma carreduChamp_weightedQuantile_u_eq_phi_times_sum {n : ℕ}
    (u v : GaussianSpaceEuc n → ℝ)
    (h_grad_rel : ∀ x i, eGrad u x i = stdNormalPDF (v x) * eGrad v x i)
    (x : GaussianSpaceEuc n) :
    carreduChamp_weightedQuantile_u u v x =
      stdNormalPDF (v x) * ∑ i : Fin n, weightedQuantile_eGrad v x i * eGrad v x i := by
  simp only [carreduChamp_weightedQuantile_u]
  have h_factor : ∑ i : Fin n, weightedQuantile_eGrad v x i * eGrad u x i =
      ∑ i : Fin n, weightedQuantile_eGrad v x i * (stdNormalPDF (v x) * eGrad v x i) := by
    congr 1; ext i; rw [h_grad_rel x i]
  rw [h_factor]
  have h_comm : ∑ i : Fin n, weightedQuantile_eGrad v x i * (stdNormalPDF (v x) * eGrad v x i) =
      stdNormalPDF (v x) * ∑ i : Fin n, weightedQuantile_eGrad v x i * eGrad v x i := by
    rw [Finset.mul_sum]
    congr 1; ext i; ring
  exact h_comm

/-- **Weighted quantile inner product expansion.**

The inner product ⟨∇(v/√(1+|∇v|²)), ∇v⟩ expands as:
  ∑ᵢ weightedQuantile_eGrad v x i · ∂ᵢv = Γv/denom - v·cross/denom³

where:
- Γv = |∇v|² = ∑ᵢ (∂ᵢv)²
- denom = √(1 + Γv)
- cross = ∑ᵢⱼ ∂ᵢv·∂ⱼv·Hess(v,i,j)

This is the formula of `weightedQuantile_eGrad_inner_product` with `denom³` in place of
`(1 + Γv)·denom`, and without the hypothesis `denom > 0`. -/
lemma sum_weightedQuantile_eGrad_mul_eGrad {n : ℕ}
    (v : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) :
    ∑ i : Fin n, weightedQuantile_eGrad v x i * eGrad v x i =
      carreduChampSelfEuc v x / Real.sqrt (1 + carreduChampSelfEuc v x) -
      v x * (∑ i : Fin n, ∑ j : Fin n, eGrad v x i * eGrad v x j * eHess v x j i) /
        (Real.sqrt (1 + carreduChampSelfEuc v x))^3 := by
  set Γv := carreduChampSelfEuc v x with hΓv_def
  set denom := Real.sqrt (1 + Γv) with hdenom_def
  have hΓv_eq : Γv = ∑ i : Fin n, (eGrad v x i)^2 := by
    simp only [hΓv_def, carreduChampSelfEuc, carreduChampEuc, sq]
  have hΓv_nonneg : 0 ≤ Γv := by rw [hΓv_def]; exact carreduChampSelfEuc_nonneg v x
  have h_one_plus_pos : 0 < 1 + Γv := by linarith
  have hdenom_pos : 0 < denom := Real.sqrt_pos.mpr h_one_plus_pos
  have hdenom_ne : denom ≠ 0 := ne_of_gt hdenom_pos
  have hdenom3_ne : denom^3 ≠ 0 := pow_ne_zero 3 hdenom_ne
  -- (1 + Γv) * denom = denom³
  have h_denom_cubed : (1 + Γv) * denom = denom^3 := by
    have hsq : denom^2 = 1 + Γv := by
      simp only [hdenom_def]
      rw [Real.sq_sqrt (le_of_lt h_one_plus_pos)]
    calc (1 + Γv) * denom = denom^2 * denom := by rw [hsq]
      _ = denom^3 := by ring
  have h_sqrt_eq : Real.sqrt (1 + ∑ j : Fin n, (eGrad v x j)^2) = denom := by
    simp only [hdenom_def, hΓv_eq]
  have h_one_plus_sum : 1 + ∑ j : Fin n, (eGrad v x j)^2 = 1 + Γv := by rw [← hΓv_eq]
  have h_cubed' : (1 + ∑ j : Fin n, (eGrad v x j)^2) *
      Real.sqrt (1 + ∑ j : Fin n, (eGrad v x j)^2) = denom^3 := by
    rw [h_one_plus_sum]
    simp only [hdenom_def]
    exact h_denom_cubed
  have h_expand : ∀ i : Fin n, weightedQuantile_eGrad v x i =
      eGrad v x i / denom - v x * (∑ j : Fin n, eGrad v x j * eHess v x j i) / denom^3 := by
    intro i
    simp only [weightedQuantile_eGrad]
    have h_denom_pos' : Real.sqrt (1 + ∑ j : Fin n, (eGrad v x j)^2) > 0 := by
      rw [h_sqrt_eq]; exact hdenom_pos
    simp only [h_denom_pos', ↓reduceIte]
    simp only [h_sqrt_eq]
    have h_denom_sq : denom^2 = 1 + Γv := by
      simp only [hdenom_def]
      rw [Real.sq_sqrt (le_of_lt h_one_plus_pos)]
    have h_denom_sq' : denom^2 = 1 + ∑ j : Fin n, (eGrad v x j)^2 := by
      rw [h_denom_sq, ← h_one_plus_sum]
    have h_denom_cubed' : denom^3 = denom * (1 + ∑ j : Fin n, (eGrad v x j)^2) := by
      rw [← h_denom_sq']; ring
    rw [h_denom_cubed']
    field_simp
  have h_sum_eq : ∑ i : Fin n, weightedQuantile_eGrad v x i * eGrad v x i =
      ∑ i : Fin n, (eGrad v x i / denom * eGrad v x i -
        v x * (∑ j : Fin n, eGrad v x j * eHess v x j i) / denom^3 * eGrad v x i) := by
    congr 1; ext i
    rw [h_expand i]
    ring
  rw [h_sum_eq]
  have h_split : ∑ i : Fin n, (eGrad v x i / denom * eGrad v x i -
      v x * (∑ j : Fin n, eGrad v x j * eHess v x j i) / denom^3 * eGrad v x i) =
      (∑ i : Fin n, eGrad v x i / denom * eGrad v x i) -
      (∑ i : Fin n, v x * (∑ j : Fin n, eGrad v x j * eHess v x j i) / denom^3 * eGrad v x i) := by
    rw [← Finset.sum_sub_distrib]
  rw [h_split]
  -- First sum: ∑ᵢ (∂ᵢv/denom * ∂ᵢv) = Γv/denom
  have h_first : ∑ i : Fin n, eGrad v x i / denom * eGrad v x i = Γv / denom := by
    have h_factor : ∀ i, eGrad v x i / denom * eGrad v x i = eGrad v x i * eGrad v x i / denom := by
      intro i; field_simp
    simp_rw [h_factor]
    rw [← Finset.sum_div]
    simp only [hΓv_def, carreduChampSelfEuc, carreduChampEuc]
  -- Second sum: factor out v/denom³
  have h_second : ∑ i : Fin n, v x * (∑ j : Fin n, eGrad v x j * eHess v x j i) / denom^3 * eGrad v x i =
      v x * (∑ i : Fin n, ∑ j : Fin n, eGrad v x i * eGrad v x j * eHess v x j i) / denom^3 := by
    have h_factor : ∀ i, v x * (∑ j : Fin n, eGrad v x j * eHess v x j i) / denom^3 * eGrad v x i =
        v x * (eGrad v x i * ∑ j : Fin n, eGrad v x j * eHess v x j i) / denom^3 := by
      intro i
      have h_denom3_pos : 0 < denom^3 := by positivity
      field_simp
    simp_rw [h_factor]
    rw [← Finset.sum_div, ← Finset.mul_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _; ring
  rw [h_first, h_second]

/-- **Cross term identity: Γ(φ²∘v, Γv) = -4v·φ²·cross.**

Using the chain rules:
- eGrad (φ²∘v) x k = -2·v(x)·φ(v x)²·∂ₖv (from `deriv_stdNormalPDF_sq`)
- eGrad (Γv) x k = 2·Σᵢ ∂ᵢv·Hess(v,i,k) (from `eGrad_carreduChampSelf`)

we compute:
  Γ(φ²∘v, Γv) = Σₖ eGrad (φ²∘v) x k · eGrad (Γv) x k
              = Σₖ (-2·v·φ²·∂ₖv) · (2·Σᵢ ∂ᵢv·Hess(v,i,k))
              = -4·v·φ² · Σₖ Σᵢ ∂ₖv·∂ᵢv·Hess(v,i,k)
              = -4·v·φ² · cross

where cross = Σᵢⱼ ∂ᵢv·∂ⱼv·Hess(v,i,j). -/
lemma carreduChampEuc_phi_sq_carreduChampSelf {n : ℕ}
    (v : GaussianSpaceEuc n → ℝ) (hv : ContDiff ℝ 2 v)
    (x : GaussianSpaceEuc n) :
    carreduChampEuc (fun y => (stdNormalPDF (v y))^2) (carreduChampSelfEuc v) x =
      -4 * v x * (stdNormalPDF (v x))^2 *
        (∑ i : Fin n, ∑ k : Fin n, eGrad v x i * eGrad v x k * eHess v x i k) := by
  simp only [carreduChampEuc]
  have h_grad_phi_sq : ∀ k : Fin n, eGrad (fun y => (stdNormalPDF (v y))^2) x k =
      -2 * v x * (stdNormalPDF (v x))^2 * eGrad v x k := by
    intro k
    have h_eq : (fun y => (stdNormalPDF (v y))^2) = stdNormalPDF_sq ∘ v := rfl
    rw [h_eq]
    -- Chain rule: eGrad (Ψ ∘ v) = Ψ'(v) · eGrad v
    rw [eGrad_comp_scalar stdNormalPDF_sq v
      (contDiff_stdNormalPDF_sq.of_le (withTopNatInf_le_top (1 : WithTop ℕ∞))) (hv.of_le (by norm_num)) x k]
    rw [deriv_stdNormalPDF_sq (v x)]
  have h_grad_Gamma : ∀ k : Fin n, eGrad (carreduChampSelfEuc v) x k =
      2 * ∑ i : Fin n, eGrad v x i * eHess v x i k :=
    fun k => eGrad_carreduChampSelf v hv x k
  calc ∑ k : Fin n, eGrad (fun y => (stdNormalPDF (v y))^2) x k *
        eGrad (carreduChampSelfEuc v) x k
      = ∑ k : Fin n, (-2 * v x * (stdNormalPDF (v x))^2 * eGrad v x k) *
          (2 * ∑ i : Fin n, eGrad v x i * eHess v x i k) := by
        congr 1; ext k; rw [h_grad_phi_sq k, h_grad_Gamma k]
    _ = ∑ k : Fin n, -4 * v x * (stdNormalPDF (v x))^2 *
          (eGrad v x k * ∑ i : Fin n, eGrad v x i * eHess v x i k) := by
        congr 1; ext k; ring
    _ = -4 * v x * (stdNormalPDF (v x))^2 *
          ∑ k : Fin n, eGrad v x k * ∑ i : Fin n, eGrad v x i * eHess v x i k := by
        rw [← Finset.mul_sum]
    _ = -4 * v x * (stdNormalPDF (v x))^2 *
          ∑ k : Fin n, ∑ i : Fin n, eGrad v x k * eGrad v x i * eHess v x i k := by
        congr 2; ext k; rw [Finset.mul_sum]; congr 1; ext i; ring
    _ = -4 * v x * (stdNormalPDF (v x))^2 *
          ∑ i : Fin n, ∑ k : Fin n, eGrad v x i * eGrad v x k * eHess v x i k := by
        have h_swap : ∑ k : Fin n, ∑ i : Fin n, eGrad v x k * eGrad v x i * eHess v x i k =
            ∑ i : Fin n, ∑ k : Fin n, eGrad v x i * eGrad v x k * eHess v x i k := by
          rw [Finset.sum_comm]
          congr 1; ext i; congr 1; ext k
          ring
        rw [h_swap]

/-! ## Growth bounds for the derivatives of `carreduChampSelfEuc` -/

/-- Product of polynomial growth bounds: (1+t^m₁)(1+t^m₂) ≤ 4(1+t^(m₁+m₂)).

When t ≥ 0 and m₁, m₂ ≥ 0, we have:
(1+t^m₁)(1+t^m₂) = 1 + t^m₁ + t^m₂ + t^(m₁+m₂) ≤ 4(1 + t^(m₁+m₂)) -/
lemma one_add_rpow_mul_one_add_rpow_le {t m₁ m₂ : ℝ} (ht : 0 ≤ t) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) :
    (1 + t^m₁) * (1 + t^m₂) ≤ 4 * (1 + t^(m₁ + m₂)) := by
  have h1 : 0 ≤ t^m₁ := Real.rpow_nonneg ht m₁
  have h2 : 0 ≤ t^m₂ := Real.rpow_nonneg ht m₂
  have h12 : 0 ≤ t^(m₁ + m₂) := Real.rpow_nonneg ht (m₁ + m₂)
  have h_expand : (1 + t^m₁) * (1 + t^m₂) = 1 + t^m₁ + t^m₂ + t^m₁ * t^m₂ := by ring
  rw [h_expand]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · -- Case t = 0
    by_cases hm₁0 : m₁ = 0
    · by_cases hm₂0 : m₂ = 0
      · simp only [hm₁0, hm₂0, Real.rpow_zero, add_zero]; norm_num
      · have h02 : (0 : ℝ) ^ m₂ = 0 := Real.zero_rpow hm₂0
        subst hm₁0
        simp only [Real.rpow_zero, h02, zero_add, mul_one, add_zero]; norm_num
    · by_cases hm₂0 : m₂ = 0
      · have h01 : (0 : ℝ) ^ m₁ = 0 := Real.zero_rpow hm₁0
        simp only [hm₂0, add_zero, Real.rpow_zero, h01, zero_mul]; norm_num
      · have h01 : (0 : ℝ) ^ m₁ = 0 := Real.zero_rpow hm₁0
        have h02 : (0 : ℝ) ^ m₂ = 0 := Real.zero_rpow hm₂0
        have h012 : (0 : ℝ) ^ (m₁ + m₂) = 0 :=
          Real.zero_rpow (ne_of_gt (add_pos (lt_of_le_of_ne hm₁ (Ne.symm hm₁0))
            (lt_of_le_of_ne hm₂ (Ne.symm hm₂0))))
        simp only [h01, h02, h012, zero_mul]; norm_num
  · -- Case t > 0
    rw [← Real.rpow_add ht_pos m₁ m₂]
    have h_m1 : t^m₁ ≤ 1 + t^(m₁ + m₂) := by
      rcases le_or_gt t 1 with ht1 | ht1
      · have : t^m₁ ≤ 1 := Real.rpow_le_one ht ht1 hm₁
        linarith
      · have : t^m₁ ≤ t^(m₁ + m₂) := Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) (by linarith)
        linarith
    have h_m2 : t^m₂ ≤ 1 + t^(m₁ + m₂) := by
      rcases le_or_gt t 1 with ht1 | ht1
      · have : t^m₂ ≤ 1 := Real.rpow_le_one ht ht1 hm₂
        linarith
      · have : t^m₂ ≤ t^(m₁ + m₂) := Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) (by linarith)
        linarith
    linarith

/-- **Gradient growth bound for Γ(u) = carreduChampSelfEuc u.**  If `‖Du‖` and `‖D²u‖` have
polynomial growth with exponents `m₁` and `m₂`, then `‖D(Γu)‖` has polynomial growth with
exponent `m₁ + m₂`.

Since `∂ⱼΓu = 2·Σᵢ (∂ᵢu)(∂ᵢⱼu)`, each coordinate of `∇Γu` is at most `2n‖Du‖‖D²u‖`;
Cauchy–Schwarz turns this into a bound on the operator norm. -/
lemma carreduChampSelfEuc_fderiv_growth {n : ℕ} (u : GaussianSpaceEuc n → ℝ)
    (hu : ContDiff ℝ 2 u)
    (hu_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖fderiv ℝ u x‖ ≤ C * (1 + ‖x‖^m))
    (hu_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (1 + ‖x‖^m)) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖fderiv ℝ (carreduChampSelfEuc u) x‖ ≤ C * (1 + ‖x‖^m) := by
  obtain ⟨C1, m1, hC1, hm1, hDu_bd⟩ := hu_grad_growth
  obtain ⟨C2, m2, hC2, hm2, hD2u_bd⟩ := hu_hess_growth
  refine ⟨8 * Real.sqrt n * n * C1 * C2 + 1, m1 + m2, by positivity, by linarith [hm1, hm2],
    fun x => ?_⟩

  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hu_diff : DifferentiableAt ℝ u x :=
    (hu.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)).differentiableAt
  have hu2 : ContDiff ℝ 2 u := hu

  -- First bound the gradient' coordinates of Γ(u) using `eGrad_carreduChampSelf` and
  -- the crude componentwise bounds `|∂ᵢu| ≤ ‖Du‖` and `|∂ᵢⱼu| ≤ ‖D²u‖`.
  have h_eGrad_Gamma_bd :
      ∀ k : Fin n,
        |eGrad (carreduChampSelfEuc u) x k|
          ≤ 2 * n * ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖ := by
    intro k
    -- eGrad Γ(u) x k = 2 * ∑ i, (∂ᵢu)(∂ᵢₖu)
    have hu2' : ContDiff ℝ 2 u := hu2
    have h_grad_id := eGrad_carreduChampSelf u hu2' x k
    rw [h_grad_id]
    have hsum :
        |2 * ∑ i : Fin n, eGrad u x i * eHess u x i k|
          ≤ 2 * ∑ i : Fin n, |eGrad u x i * eHess u x i k| := by
      have hsum' :
          |∑ i : Fin n, eGrad u x i * eHess u x i k|
            ≤ ∑ i : Fin n, |eGrad u x i * eHess u x i k| := by
        simpa using
          (Finset.abs_sum_le_sum_abs (s := Finset.univ) (f := fun i : Fin n =>
            eGrad u x i * eHess u x i k))
      have h2 : (0 : ℝ) ≤ 2 := by norm_num
      calc
        |2 * ∑ i : Fin n, eGrad u x i * eHess u x i k|
            = 2 * |∑ i : Fin n, eGrad u x i * eHess u x i k| := by
              simp only [abs_mul, Nat.abs_ofNat]
        _ ≤ 2 * ∑ i : Fin n, |eGrad u x i * eHess u x i k| :=
              mul_le_mul_of_nonneg_left hsum' h2
    have hterm :
        ∀ i : Fin n, |eGrad u x i * eHess u x i k| ≤ ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖ := by
      intro i
      -- |∂ᵢu| ≤ ‖Du‖ via L2 ≤ opNorm.
      have h_i_sq :
          (eGrad u x i)^2 ≤ ∑ j : Fin n, (eGrad u x j)^2 := by
        simpa using
          (Finset.single_le_sum (s := Finset.univ) (a := i)
            (f := fun j : Fin n => (eGrad u x j)^2)
            (by intro j _; exact sq_nonneg (eGrad u x j))
            (by simp only [Finset.mem_univ]))
      have h_abs_eGrad :
          |eGrad u x i| ≤ Real.sqrt (∑ j : Fin n, (eGrad u x j)^2) := by
        have := Real.sqrt_le_sqrt h_i_sq
        simpa [Real.sqrt_sq_eq_abs] using this
      have h_sqrt_le : Real.sqrt (∑ j : Fin n, (eGrad u x j)^2) ≤ ‖fderiv ℝ u x‖ :=
        sqrt_sum_eGrad_sq_le_fderiv_norm u x hu_diff
      have h_abs_eGrad_le : |eGrad u x i| ≤ ‖fderiv ℝ u x‖ :=
        le_trans h_abs_eGrad h_sqrt_le
      -- |∂ᵢₖu| ≤ ‖D²u‖ using `eHess_le_iteratedFDeriv_norm`.
      have h_abs_eHess : |eHess u x i k| ≤ ‖iteratedFDeriv ℝ 2 u x‖ :=
        eHess_le_iteratedFDeriv_norm u hu2 x i k
      simpa [abs_mul] using
        mul_le_mul h_abs_eGrad_le h_abs_eHess (abs_nonneg _) (norm_nonneg _)
    calc |2 * ∑ i : Fin n, eGrad u x i * eHess u x i k|
        ≤ 2 * ∑ i : Fin n, |eGrad u x i * eHess u x i k| := hsum
      _ ≤ 2 * ∑ _i : Fin n, (‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖) := by
          apply mul_le_mul_of_nonneg_left
          · exact Finset.sum_le_sum (fun i _ => hterm i)
          · norm_num
      _ = 2 * (n * (‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 2 * n * ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖ := by ring

  -- Cauchy–Schwarz turns the coordinate bound into a bound on `‖fderiv Γ(u)‖`
  have hΓu_contDiff : ContDiff ℝ 1 (carreduChampSelfEuc u) :=
    contDiff_carreduChampSelfEuc u 1 (by simpa [one_add_one_eq_two] using hu)
  have hΓu_diff : Differentiable ℝ (carreduChampSelfEuc u) :=
    hΓu_contDiff.differentiable one_ne_zero
  have h_fderiv_le_sqrt :
      ‖fderiv ℝ (carreduChampSelfEuc u) x‖ ≤ Real.sqrt (∑ k : Fin n, (eGrad (carreduChampSelfEuc u) x k)^2) := by
    rw [ContinuousLinearMap.opNorm_le_iff (Real.sqrt_nonneg _)]
    intro w
    have h_fderiv_sum :
        fderiv ℝ (carreduChampSelfEuc u) x w =
          ∑ k : Fin n, eGrad (carreduChampSelfEuc u) x k * w.ofLp k :=
      fderiv_eq_sum_eGrad (carreduChampSelfEuc u) x (hΓu_diff.differentiableAt) w
    rw [h_fderiv_sum]
    have hCS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun k => eGrad (carreduChampSelfEuc u) x k) (fun k => w.ofLp k)
    calc |∑ k : Fin n, eGrad (carreduChampSelfEuc u) x k * w.ofLp k|
        ≤ Real.sqrt (∑ k : Fin n, (eGrad (carreduChampSelfEuc u) x k)^2) *
          Real.sqrt (∑ k : Fin n, (w.ofLp k)^2) := by
            have hCS' :
                ∑ k : Fin n, eGrad (carreduChampSelfEuc u) x k * w.ofLp k ≤
                  Real.sqrt (∑ k : Fin n, (eGrad (carreduChampSelfEuc u) x k)^2) *
                    Real.sqrt (∑ k : Fin n, (w.ofLp k)^2) := hCS
            have hCS_neg :
                ∑ k : Fin n, (-eGrad (carreduChampSelfEuc u) x k) * w.ofLp k ≤
                  Real.sqrt (∑ k : Fin n, (-eGrad (carreduChampSelfEuc u) x k)^2) *
                    Real.sqrt (∑ k : Fin n, (w.ofLp k)^2) :=
              Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
            simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at hCS_neg
            exact abs_le.mpr ⟨by linarith, hCS'⟩
      _ ≤ Real.sqrt (∑ k : Fin n, (eGrad (carreduChampSelfEuc u) x k)^2) * ‖w‖ := by
          gcongr
          rw [EuclideanSpace.norm_eq]
          apply Real.sqrt_le_sqrt
          apply Finset.sum_le_sum
          intro k _
          rw [Real.norm_eq_abs, sq_abs]

  -- Bound the sqrt-sum of squares using the coordinate estimate.
  have h_sum_sq :
      ∑ k : Fin n, (eGrad (carreduChampSelfEuc u) x k)^2
        ≤ n * (2 * n * ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖)^2 := by
    have h_each : ∀ k : Fin n,
        (eGrad (carreduChampSelfEuc u) x k)^2 ≤ (2 * n * ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖)^2 := by
      intro k
      have hk := h_eGrad_Gamma_bd k
      have hA : 0 ≤ 2 * n * ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖ := by positivity
      have h_abs : |eGrad (carreduChampSelfEuc u) x k| ≤
          2 * n * ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖ := hk
      have hsq : |eGrad (carreduChampSelfEuc u) x k| * |eGrad (carreduChampSelfEuc u) x k| ≤
          (2 * n * ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖) *
            (2 * n * ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖) :=
        mul_le_mul h_abs h_abs (abs_nonneg _) hA
      simpa [pow_two, sq_abs] using hsq
    calc ∑ k : Fin n, (eGrad (carreduChampSelfEuc u) x k)^2
        ≤ ∑ _k : Fin n, (2 * n * ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖)^2 :=
          Finset.sum_le_sum (fun k _ => h_each k)
      _ = n * (2 * n * ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖)^2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

  have h_sqrt_sum :
      Real.sqrt (∑ k : Fin n, (eGrad (carreduChampSelfEuc u) x k)^2)
        ≤ Real.sqrt (n * (2 * n * ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖)^2) :=
    Real.sqrt_le_sqrt h_sum_sq

  -- Insert the polynomial growth bounds
  have hDu : ‖fderiv ℝ u x‖ ≤ C1 * (1 + ‖x‖^m1) := hDu_bd x
  have hD2u : ‖iteratedFDeriv ℝ 2 u x‖ ≤ C2 * (1 + ‖x‖^m2) := hD2u_bd x
  have h_prod :
      (1 + ‖x‖^m1) * (1 + ‖x‖^m2) ≤ 4 * (1 + ‖x‖^(m1 + m2)) :=
    one_add_rpow_mul_one_add_rpow_le (norm_nonneg x) hm1 hm2

  calc ‖fderiv ℝ (carreduChampSelfEuc u) x‖
      ≤ Real.sqrt (∑ k : Fin n, (eGrad (carreduChampSelfEuc u) x k)^2) := h_fderiv_le_sqrt
    _ ≤ Real.sqrt (n * (2 * n * ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖)^2) := h_sqrt_sum
    _ ≤ Real.sqrt n * (2 * n * ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖) := by
        -- √(n * A^2) = √n * √(A^2) = √n * |A| ≤ √n * A (A ≥ 0)
        have hA : 0 ≤ 2 * n * ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖ := by positivity
        have : Real.sqrt (n * (2 * n * ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖)^2) =
            Real.sqrt n * (2 * n * ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖) := by
          have hn : (0 : ℝ) ≤ n := by positivity
          have hA2 : 0 ≤ (2 * n * ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖)^2 := by
            exact sq_nonneg _
          calc
            Real.sqrt (n * (2 * n * ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖)^2)
                = Real.sqrt n * Real.sqrt ((2 * n * ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖)^2) := by
                  simp only [mul_assoc, Nat.cast_nonneg', sqrt_mul]
            _ = Real.sqrt n * |2 * n * ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖| := by
                  simp only [sqrt_sq_eq_abs, abs_mul, Nat.abs_ofNat, Nat.abs_cast, abs_norm]
            _ = Real.sqrt n * (2 * n * ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖) := by
                  simp only [abs_of_nonneg hA]
        simp only [this, le_refl]
    _ ≤ (8 * Real.sqrt n * n * C1 * C2) * (1 + ‖x‖^(m1 + m2)) := by
        have hA1 : 2 * n * ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖
            ≤ 2 * n * (C1 * (1 + ‖x‖^m1)) * (C2 * (1 + ‖x‖^m2)) := by
          gcongr
        calc Real.sqrt n * (2 * n * ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 u x‖)
            ≤ Real.sqrt n * (2 * n * (C1 * (1 + ‖x‖^m1)) * (C2 * (1 + ‖x‖^m2))) := by
              exact mul_le_mul_of_nonneg_left hA1 (Real.sqrt_nonneg _)
          _ = (2 * Real.sqrt n * n * C1 * C2) * ((1 + ‖x‖^m1) * (1 + ‖x‖^m2)) := by ring
          _ ≤ (2 * Real.sqrt n * n * C1 * C2) * (4 * (1 + ‖x‖^(m1 + m2))) := by
              gcongr
          _ = (8 * Real.sqrt n * n * C1 * C2) * (1 + ‖x‖^(m1 + m2)) := by ring
    _ ≤ (8 * Real.sqrt n * n * C1 * C2 + 1) * (1 + ‖x‖^(m1 + m2)) := by
        nlinarith [Real.rpow_nonneg (norm_nonneg x) (m1 + m2)]

/-- **Hessian growth bound for Γ(u) = carreduChampSelfEuc u.**  If `‖Du‖`, `‖D²u‖` and `‖D³u‖`
have polynomial growth with exponents `m₁`, `m₂`, `m₃`, then `‖D²(Γu)‖` has polynomial growth with
exponent `max (2m₂) (m₁ + m₃)`.

The entries are `∂ₖ∂ⱼΓu = 2·Σᵢ ((∂ᵢₖu)(∂ᵢⱼu) + (∂ᵢu)(∂ᵢⱼₖu))`. -/
lemma carreduChampSelfEuc_iteratedFDeriv2_growth {n : ℕ} (u : GaussianSpaceEuc n → ℝ)
    (hu : ContDiff ℝ 3 u)
    (hu_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖fderiv ℝ u x‖ ≤ C * (1 + ‖x‖^m))
    (hu_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (1 + ‖x‖^m))
    (hu_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ 3 u x‖ ≤ C * (1 + ‖x‖^m)) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ 2 (carreduChampSelfEuc u) x‖ ≤ C * (1 + ‖x‖^m) := by
  -- The second derivative of Γu involves:
  -- - Products of Hessians: (∂ᵢₖu)(∂ᵢⱼu) bounded by C₂²(1+‖x‖^m₂)²
  -- - Products of gradient' and third derivative: (∂ᵢu)(∂ᵢⱼₖu) bounded by C₁C₃(1+‖x‖^m₁)(1+‖x‖^m₃)
  obtain ⟨C1, m1, hC1, hm1, hDu_bd⟩ := hu_grad_growth
  obtain ⟨C2, m2, hC2, hm2, hD2u_bd⟩ := hu_hess_growth
  obtain ⟨C3, m3, hC3, hm3, hD3u_bd⟩ := hu_third_growth

  -- Bound `‖D²(Γu)‖` by a combination of `‖D²u‖²` and `‖Du‖ · ‖D³u‖`.
  let m : ℝ := max (2 * m2) (m1 + m3)
  have hm : 0 ≤ m := by
    have : 0 ≤ 2 * m2 := by nlinarith [hm2]
    have : 0 ≤ m1 + m3 := by linarith [hm1, hm3]
    exact le_max_iff.mpr (Or.inl (by nlinarith [hm2]))
  refine ⟨32 * (n:ℝ)^2 * (C2^2 + C1 * C3) + 1, m, by positivity, hm, fun x => ?_⟩

  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hΓu_c2 : ContDiff ℝ 2 (carreduChampSelfEuc u) :=
    contDiff_carreduChampSelfEuc u 2 (by
      change ContDiff ℝ 3 u
      exact hu)

  -- Pointwise operator-norm bound for D²(Γu) via bounding Hessian entries.
  have h_D2Γu_pointwise :
      ‖iteratedFDeriv ℝ 2 (carreduChampSelfEuc u) x‖
        ≤ 2 * (n:ℝ)^2 * (‖iteratedFDeriv ℝ 2 u x‖^2 + ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 3 u x‖) := by
    -- Use `iteratedFDeriv_2_le_n_mul_max_eHess` with the uniform (in indices) bound
    -- given by `eHess_carreduChampSelf_bound`.
    have h_bound_entry :
        ∀ i j : Fin n,
          |eHess (carreduChampSelfEuc u) x i j| ≤
            2 * n * (‖iteratedFDeriv ℝ 2 u x‖^2 + ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 3 u x‖) := by
      intro i j
      simpa using (eHess_carreduChampSelf_bound u hu x i j)
    have hC_nonneg :
        0 ≤ 2 * n * (‖iteratedFDeriv ℝ 2 u x‖^2 + ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 3 u x‖) := by
      positivity
    have h_op :=
      iteratedFDeriv_2_le_n_mul_max_eHess (f := carreduChampSelfEuc u) hΓu_c2 x
        (2 * n * (‖iteratedFDeriv ℝ 2 u x‖^2 + ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 3 u x‖))
        hC_nonneg h_bound_entry
    simpa [mul_assoc, mul_left_comm, mul_comm, pow_two] using h_op

  have hDu : ‖fderiv ℝ u x‖ ≤ C1 * (1 + ‖x‖^m1) := hDu_bd x
  have hD2u : ‖iteratedFDeriv ℝ 2 u x‖ ≤ C2 * (1 + ‖x‖^m2) := hD2u_bd x
  have hD3u : ‖iteratedFDeriv ℝ 3 u x‖ ≤ C3 * (1 + ‖x‖^m3) := hD3u_bd x

  -- Bound squares and products of growth factors by a single exponent `m`.
  have h_sq_factor :
      (1 + ‖x‖^m2)^2 ≤ 4 * (1 + ‖x‖^(2 * m2)) :=
    one_add_rpow_sq_le_four_mul (norm_nonneg x) hm2
  have h_prod_factor :
      (1 + ‖x‖^m1) * (1 + ‖x‖^m3) ≤ 4 * (1 + ‖x‖^(m1 + m3)) :=
    one_add_rpow_mul_one_add_rpow_le (norm_nonneg x) hm1 hm3

  have h_2m2_le_m : 2 * m2 ≤ m := le_trans (le_max_left _ _) le_rfl
  have h_m1m3_le_m : m1 + m3 ≤ m := le_trans (le_max_right _ _) le_rfl
  have h_one_add_2m2 :
      1 + ‖x‖^(2 * m2) ≤ 2 * (1 + ‖x‖^m) :=
    one_add_rpow_le_two_mul (norm_nonneg x) (by nlinarith [hm2]) h_2m2_le_m
  have h_one_add_m1m3 :
      1 + ‖x‖^(m1 + m3) ≤ 2 * (1 + ‖x‖^m) :=
    one_add_rpow_le_two_mul (norm_nonneg x) (by linarith [hm1, hm3]) h_m1m3_le_m

  calc ‖iteratedFDeriv ℝ 2 (carreduChampSelfEuc u) x‖
      ≤ 2 * (n:ℝ)^2 * (‖iteratedFDeriv ℝ 2 u x‖^2 + ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 3 u x‖) :=
        h_D2Γu_pointwise
    _ ≤ 2 * (n:ℝ)^2 * ((C2 * (1 + ‖x‖^m2))^2 + (C1 * (1 + ‖x‖^m1)) * (C3 * (1 + ‖x‖^m3))) := by
        have h_sq : ‖iteratedFDeriv ℝ 2 u x‖ ^ 2 ≤ (C2 * (1 + ‖x‖ ^ m2)) ^ 2 := by
          have hnonneg : 0 ≤ C2 * (1 + ‖x‖ ^ m2) := by positivity
          have hmul :
              ‖iteratedFDeriv ℝ 2 u x‖ * ‖iteratedFDeriv ℝ 2 u x‖ ≤
                (C2 * (1 + ‖x‖ ^ m2)) * (C2 * (1 + ‖x‖ ^ m2)) :=
            mul_le_mul hD2u hD2u (by positivity) hnonneg
          simpa [pow_two] using hmul
        have h_mul :
            ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 3 u x‖ ≤
              (C1 * (1 + ‖x‖ ^ m1)) * (C3 * (1 + ‖x‖ ^ m3)) :=
          mul_le_mul hDu hD3u (by positivity) (by positivity)
        have h_add := add_le_add h_sq h_mul
        gcongr
    _ = 2 * (n:ℝ)^2 * (C2^2 * (1 + ‖x‖^m2)^2 + (C1*C3) * ((1 + ‖x‖^m1) * (1 + ‖x‖^m3))) := by
        ring
    _ ≤ 2 * (n:ℝ)^2 * (C2^2 * (4 * (1 + ‖x‖^(2*m2))) + (C1*C3) * (4 * (1 + ‖x‖^(m1+m3)))) := by
        have h1 : (1 + ‖x‖ ^ m2) ^ 2 ≤ 4 * (1 + ‖x‖ ^ (2 * m2)) := h_sq_factor
        have h2 : (1 + ‖x‖ ^ m1) * (1 + ‖x‖ ^ m3) ≤ 4 * (1 + ‖x‖ ^ (m1 + m3)) := h_prod_factor
        gcongr
    _ = 8 * (n:ℝ)^2 * (C2^2 * (1 + ‖x‖^(2*m2)) + (C1*C3) * (1 + ‖x‖^(m1+m3))) := by ring
    _ ≤ 8 * (n:ℝ)^2 * (C2^2 * (2 * (1 + ‖x‖^m)) + (C1*C3) * (2 * (1 + ‖x‖^m))) := by
        gcongr
    _ = 16 * (n:ℝ)^2 * (C2^2 + C1*C3) * (1 + ‖x‖^m) := by ring
    _ ≤ (32 * (n:ℝ)^2 * (C2^2 + C1*C3) + 1) * (1 + ‖x‖^m) := by
        have hB : 0 ≤ (1 + ‖x‖ ^ m) := by positivity
        have hA : 0 ≤ (n:ℝ)^2 * (C2^2 + C1 * C3) := by positivity
        have hcoeff :
            16 * (n:ℝ)^2 * (C2^2 + C1*C3) ≤ 32 * (n:ℝ)^2 * (C2^2 + C1*C3) + 1 := by
          nlinarith
        exact mul_le_mul_of_nonneg_right hcoeff hB

/-! ## Integrated identities -/

/-- **The integrated Γ(u, Lu) identity.**

For smooth u with polynomial growth, integrating Γ(u, Lu) gives -∫ Γ₂(u) dγ.
This follows from the Bakry–Émery relation and ∫ L(Γu) dγ = 0; it is
`integral_carreduChampEuc_ouGenerator`. -/
lemma integral_GammaULU_eq_neg_Gamma2 {n : ℕ} (u : GaussianSpaceEuc n → ℝ)
    (hu : ContDiff ℝ 4 u)
    (hu_deriv_growth : ∀ k : ℕ, k ≤ 4 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ C * (1 + ‖x‖^m)) :
    ∫ x, carreduChampEuc u (ouGeneratorEuc u) x ∂gaussianMeasureEuc n =
      -∫ x, carreduChamp2Euc u x ∂gaussianMeasureEuc n :=
  integral_carreduChampEuc_ouGenerator u hu hu_deriv_growth

/-- Gaussian integration by parts for `(1 - W)·L(Γu)`: for `C⁴` `u` with polynomially growing
derivatives up to order 4 and `C¹` `W` with `W` and `DW` of polynomial growth,
`∫ (1-W) · L(Γu) dγ = -∫ Γ(1-W, Γu) dγ`.

This replaces the generator term `L(Γu)`, which does not vanish pointwise, by a carré du champ
term that can be computed in coordinates. -/
lemma integral_oneMinusWeight_mul_L_Gamma {n : ℕ}
    (u : GaussianSpaceEuc n → ℝ) (weight : GaussianSpaceEuc n → ℝ)
    (hu : ContDiff ℝ 4 u) (hweight : ContDiff ℝ 1 weight)
    (hu_deriv_growth : ∀ k : ℕ, k ≤ 4 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ C * (1 + ‖x‖^m))
    (hweight_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖weight x‖ ≤ C * (1 + ‖x‖^m))
    (hweight_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖fderiv ℝ weight x‖ ≤ C * (1 + ‖x‖^m)) :
    ∫ x, (1 - weight x) * ouGeneratorEuc (carreduChampSelfEuc u) x ∂gaussianMeasureEuc n =
      -∫ x, carreduChampEuc (fun y => 1 - weight y) (carreduChampSelfEuc u) x ∂gaussianMeasureEuc n := by
  -- Integration by parts (`integral_mul_ouGeneratorEuc`) with f = 1 - W, g = Γu
  have h1mW_smooth : ContDiff ℝ 1 (fun y => 1 - weight y) :=
    contDiff_const.sub hweight
  have hΓu_smooth : ContDiff ℝ 2 (carreduChampSelfEuc u) :=
    contDiff_carreduChampSelfEuc u 2 (hu.of_le (by norm_num))
  have h1mW_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖1 - weight x‖ ≤ C * (1 + ‖x‖^m) := by
    obtain ⟨C, m, hC, hm, hbound⟩ := hweight_growth
    refine ⟨1 + C, m, by linarith, hm, fun x => ?_⟩
    calc ‖1 - weight x‖ ≤ ‖(1 : ℝ)‖ + ‖weight x‖ := norm_sub_le _ _
      _ ≤ 1 + C * (1 + ‖x‖^m) := by simp only [norm_one]; linarith [hbound x]
      _ ≤ (1 + C) * (1 + ‖x‖^m) := by nlinarith [hbound x, Real.rpow_nonneg (norm_nonneg x) m]
  have h1mW_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖fderiv ℝ (fun y => 1 - weight y) x‖ ≤ C * (1 + ‖x‖^m) := by
    obtain ⟨C, m, hC, hm, hbound⟩ := hweight_grad_growth
    refine ⟨C, m, hC, hm, fun x => ?_⟩
    have h_eq : fderiv ℝ (fun y => 1 - weight y) x = -fderiv ℝ weight x :=
      fderiv_const_sub (1 : ℝ)
    rw [h_eq, norm_neg]
    exact hbound x
  have hΓu_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖carreduChampSelfEuc u x‖ ≤ C * (1 + ‖x‖^m) := by
    obtain ⟨C1, m1, hC1, hm1, h1_bound⟩ := hu_deriv_growth 1 (by norm_num)
    exact carreduChampSelfEuc_growth u (hu.of_le (by norm_num)) ⟨C1, m1, hC1, hm1, h1_bound⟩
  have hΓu_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖fderiv ℝ (carreduChampSelfEuc u) x‖ ≤ C * (1 + ‖x‖^m) := by
    have hu_fderiv_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖fderiv ℝ u x‖ ≤ C * (1 + ‖x‖^m) := by
      obtain ⟨C1, m1, hC1, hm1, h1_bound⟩ := hu_deriv_growth 1 (by norm_num)
      refine ⟨C1, m1, hC1, hm1, fun x => ?_⟩
      rw [norm_fderiv_eq_norm_iteratedFDeriv_one]
      exact h1_bound x
    have hu_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (1 + ‖x‖^m) :=
      hu_deriv_growth 2 (by norm_num)
    exact carreduChampSelfEuc_fderiv_growth u (hu.of_le (by norm_num)) hu_fderiv_growth hu_hess_growth
  have hΓu_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ 2 (carreduChampSelfEuc u) x‖ ≤ C * (1 + ‖x‖^m) := by
    have hu_fderiv_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖fderiv ℝ u x‖ ≤ C * (1 + ‖x‖^m) := by
      obtain ⟨C1, m1, hC1, hm1, h1_bound⟩ := hu_deriv_growth 1 (by norm_num)
      refine ⟨C1, m1, hC1, hm1, fun x => ?_⟩
      rw [norm_fderiv_eq_norm_iteratedFDeriv_one]
      exact h1_bound x
    have hu_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (1 + ‖x‖^m) :=
      hu_deriv_growth 2 (by norm_num)
    have hu_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖iteratedFDeriv ℝ 3 u x‖ ≤ C * (1 + ‖x‖^m) :=
      hu_deriv_growth 3 (by norm_num)
    exact carreduChampSelfEuc_iteratedFDeriv2_growth u (hu.of_le (by norm_num))
      hu_fderiv_growth hu_hess_growth hu_third_growth
  exact integral_mul_ouGeneratorEuc (fun y => 1 - weight y) (carreduChampSelfEuc u)
    h1mW_smooth hΓu_smooth h1mW_growth hΓu_growth h1mW_grad_growth hΓu_grad_growth hΓu_hess_growth

/-! ## Norm comparisons and polynomial growth -/

/-- The L² norm of toLp(z) is bounded by √n times the L∞ norm of z.
    For z : Fin n → ℝ, the L∞ norm is sup_i |z_i|, while the L² norm is √(∑_i z_i²).
    Since each |z_i| ≤ ‖z‖_∞, we have ∑_i z_i² ≤ n * ‖z‖_∞², hence ‖z‖_L² ≤ √n * ‖z‖_∞. -/
lemma norm_toLp_le_sqrt_n {n : ℕ} (z : Fin n → ℝ) :
    ‖(MeasurableEquiv.toLp (p := 2) (Fin n → ℝ)) z‖ ≤ Real.sqrt n * ‖z‖ := by
  -- The L² norm is √(∑_i z_i²) ≤ √(n * ‖z‖_∞²) = √n * ‖z‖_∞
  simp only [MeasurableEquiv.toLp_apply]
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ i : Fin n, ‖WithLp.toLp 2 z i‖ ^ 2)
      = Real.sqrt (∑ i : Fin n, ‖z i‖ ^ 2) := by rfl
    _ ≤ Real.sqrt (∑ _ : Fin n, ‖z‖ ^ 2) := by
        apply Real.sqrt_le_sqrt
        apply Finset.sum_le_sum
        intro i _
        apply sq_le_sq'
        · linarith [norm_nonneg (z i), norm_le_pi_norm z i]
        · exact norm_le_pi_norm z i
    _ = Real.sqrt (n * ‖z‖ ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = Real.sqrt n * ‖z‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n)]
        rw [Real.sqrt_sq (norm_nonneg z)]

/-- The L∞ norm is bounded by the L² norm: ‖toLp.symm x‖_L∞ ≤ ‖x‖_L².
    For x : WithLp 2 (Fin n → ℝ), we have max_i |x_i| ≤ √(∑_i x_i²). -/
lemma norm_toLp_symm_le {n : ℕ} (x : GaussianSpaceEuc n) :
    ‖(MeasurableEquiv.toLp (p := 2) (Fin n → ℝ)).symm x‖ ≤ ‖x‖ := by
  simp only [MeasurableEquiv.coe_toLp_symm]
  rw [EuclideanSpace.norm_eq]
  have h_sqrt_nn : 0 ≤ Real.sqrt (∑ j : Fin n, ‖x.ofLp j‖ ^ 2) := Real.sqrt_nonneg _
  refine (pi_norm_le_iff_of_nonneg h_sqrt_nn).mpr ?_
  intro i
  have h1 : ‖x.ofLp i‖ ^ (2 : ℕ) ≤ ∑ j : Fin n, ‖x.ofLp j‖ ^ (2 : ℕ) :=
    Finset.single_le_sum (fun j _ => sq_nonneg (‖x.ofLp j‖)) (Finset.mem_univ i)
  calc ‖x.ofLp i‖
      = Real.sqrt (‖x.ofLp i‖ ^ 2) := by rw [Real.sqrt_sq (norm_nonneg _)]
    _ ≤ Real.sqrt (∑ j : Fin n, ‖x.ofLp j‖ ^ 2) := Real.sqrt_le_sqrt h1

/-- If f has polynomial growth, then (1 - f) also has polynomial growth.
    Uses |1 - f(x)| ≤ 1 + |f(x)| ≤ 1 + C(1+‖x‖^m) ≤ (1+C)(1+‖x‖^m). -/
lemma one_sub_poly_growth {n : ℕ} {f : GaussianSpaceEuc n → ℝ} {C m : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖^m)) :
    ∀ x, ‖1 - f x‖ ≤ (1 + C) * (1 + ‖x‖^m) := fun x => by
  have hpow : 0 ≤ ‖x‖^m := Real.rpow_nonneg (norm_nonneg x) m
  calc ‖1 - f x‖
      ≤ ‖(1 : ℝ)‖ + ‖f x‖ := norm_sub_le 1 (f x)
    _ = 1 + ‖f x‖ := by rw [norm_one]
    _ ≤ 1 + C * (1 + ‖x‖^m) := by linarith [hf x]
    _ ≤ (1 + C) * (1 + ‖x‖^m) := by nlinarith

/-- AEStronglyMeasurable transfers through MeasurableEquiv.toLp.
    If f is AEStronglyMeasurable on gaussianMeasureEuc n = γn.map e,
    then f ∘ e is AEStronglyMeasurable on γn. -/
lemma aestronglyMeasurable_comp_toLp {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : AEStronglyMeasurable f (gaussianMeasureEuc n)) :
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let e := MeasurableEquiv.toLp (p := 2) (Fin n → ℝ)
    AEStronglyMeasurable (f ∘ e) γn := by
  intro γn e
  have h_meas_eq : gaussianMeasureEuc n = γn.map e := rfl
  rw [h_meas_eq] at hf
  exact e.measurableEmbedding.aestronglyMeasurable_map_iff.mp hf

/-- Polynomial growth product bound for rpow: (1+t^m₁)(1+t^m₂) ≤ 4(1+t^(m₁+m₂+1)).
    When t ≤ 1, both t^mᵢ ≤ 1 so LHS ≤ 4.
    When t > 1, use 1 + t^m ≤ 2t^m to get LHS ≤ 4t^(m₁+m₂) ≤ 4t^(m₁+m₂+1). -/
lemma poly_product_bound {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (t : ℝ) (ht : 0 ≤ t) :
    (1 + t^m₁) * (1 + t^m₂) ≤ 4 * (1 + t^(m₁ + m₂ + 1)) := by
  by_cases ht1 : t ≤ 1
  · -- When t ≤ 1: t^m₁ ≤ 1 and t^m₂ ≤ 1, so (1+t^m₁)(1+t^m₂) ≤ 4
    have h1 : t^m₁ ≤ 1 := Real.rpow_le_one ht ht1 hm₁
    have h2 : t^m₂ ≤ 1 := Real.rpow_le_one ht ht1 hm₂
    have h3 : 0 ≤ t^(m₁ + m₂ + 1) := Real.rpow_nonneg ht _
    calc (1 + t^m₁) * (1 + t^m₂)
        ≤ (1 + 1) * (1 + 1) := by nlinarith [Real.rpow_nonneg ht m₁, Real.rpow_nonneg ht m₂]
      _ = 4 := by ring
      _ ≤ 4 * (1 + t^(m₁ + m₂ + 1)) := by linarith
  · -- When t > 1: use 1 + t^m ≤ 2t^m since t^m ≥ 1
    push Not at ht1
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_of_lt ht1)
    have h1 : 1 ≤ t^m₁ := Real.one_le_rpow (le_of_lt ht1) hm₁
    have h2 : 1 ≤ t^m₂ := Real.one_le_rpow (le_of_lt ht1) hm₂
    have h3 : 1 + t^m₁ ≤ 2 * t^m₁ := by linarith
    have h4 : 1 + t^m₂ ≤ 2 * t^m₂ := by linarith
    have h5 : t^m₁ * t^m₂ = t^(m₁ + m₂) := (Real.rpow_add ht_pos m₁ m₂).symm
    have h6 : t^(m₁ + m₂) ≤ t^(m₁ + m₂ + 1) := by
      apply Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1)
      linarith
    have h7 : 0 ≤ t^m₁ := Real.rpow_nonneg ht _
    have h8 : 0 ≤ t^m₂ := Real.rpow_nonneg ht _
    calc (1 + t^m₁) * (1 + t^m₂)
        ≤ (2 * t^m₁) * (2 * t^m₂) := by nlinarith
      _ = 4 * (t^m₁ * t^m₂) := by ring
      _ = 4 * t^(m₁ + m₂) := by rw [h5]
      _ ≤ 4 * t^(m₁ + m₂ + 1) := by nlinarith
      _ ≤ 4 * (1 + t^(m₁ + m₂ + 1)) := by linarith [Real.rpow_nonneg ht (m₁ + m₂ + 1)]

/-! ## Cauchy–Schwarz and smoothness of the carré du champ -/

/-- Cauchy–Schwarz for finite sums: |∑ᵢ aᵢbᵢ| ≤ √(∑ᵢ aᵢ²) * √(∑ᵢ bᵢ²).
An alias of `ForMathlib.CauchySchwarzHelpers.abs_sum_mul_le_sqrt_sum_sq`. -/
lemma inner_sum_abs_le {n : ℕ} (a b : Fin n → ℝ) :
    |∑ i, a i * b i| ≤ Real.sqrt (∑ i, (a i)^2) * Real.sqrt (∑ i, (b i)^2) :=
  CauchySchwarzHelpers.abs_sum_mul_le_sqrt_sum_sq a b

/-- Cauchy–Schwarz for the carré du champ: `|Γ(f,g)| ≤ |∇f|·|∇g|`, with `Γ(f,g) = ∑ᵢ (∂ᵢf)(∂ᵢg)`. -/
lemma carreduChampEuc_abs_le {n : ℕ} (f g : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) :
    |carreduChampEuc f g x| ≤
      Real.sqrt (∑ i, (eGrad f x i)^2) * Real.sqrt (∑ i, (eGrad g x i)^2) := by
  unfold carreduChampEuc
  exact inner_sum_abs_le (eGrad f x) (eGrad g x)

/-- If `f` is `C^{k+1}`, the partial derivative `x ↦ ∂ᵢf(x) = eGrad f x i` is `C^k`. -/
lemma eGrad_coord_contDiff {n : ℕ} {k : ℕ∞} (f : GaussianSpaceEuc n → ℝ)
    (i : Fin n) (hf : ContDiff ℝ (k + 1) f) :
    ContDiff ℝ k (fun x => eGrad f x i) := by
  let ofLpEquiv : GaussianSpaceEuc n ≃L[ℝ] (Fin n → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let toLpEquiv : (Fin n → ℝ) ≃L[ℝ] GaussianSpaceEuc n := ofLpEquiv.symm
  have hf' : ContDiff ℝ (k + 1) (f ∘ toLpEquiv) :=
    hf.comp (toLpEquiv.contDiff.of_le (withTopNatInf_le_top (↑k + 1)))
  have h_fderiv : ContDiff ℝ k (fderiv ℝ (f ∘ toLpEquiv)) := hf'.fderiv_right le_rfl
  -- `x ↦ D(f ∘ toLp)(ofLp x) eᵢ` is `C^k`, and it equals `eGrad f · i`
  let eᵢ : Fin n → ℝ := Pi.single i 1
  have h_eval : ContDiff ℝ k (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L eᵢ) := by
    have h1 : ContDiff ℝ k (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L) := contDiff_id
    have h2 : ContDiff ℝ k (fun _ : (Fin n → ℝ) →L[ℝ] ℝ => eᵢ) := contDiff_const
    exact h1.clm_apply h2
  have h_const : ContDiff ℝ k (fun _ : GaussianSpaceEuc n => eᵢ) := contDiff_const
  have h_comp1 : ContDiff ℝ k (fun x : GaussianSpaceEuc n =>
      (fderiv ℝ (f ∘ toLpEquiv) (ofLpEquiv x)) (Pi.single i 1)) :=
    (h_fderiv.comp (ofLpEquiv.contDiff.of_le (withTopNatInf_le_top (↑k)))).clm_apply h_const
  convert h_comp1 using 1
  ext x
  unfold eGrad gradient'
  -- Chain rule through Function.update
  have h_diff_update : DifferentiableAt ℝ (Function.update x.ofLp i) (x.ofLp i) :=
    (hasFDerivAt_update x.ofLp (x.ofLp i)).differentiableAt
  have h_update_val : Function.update x.ofLp i (x.ofLp i) = x.ofLp := Function.update_eq_self i x.ofLp
  have h_diff_comp : DifferentiableAt ℝ (f ∘ toLpEquiv) (x.ofLp) :=
    (hf'.differentiable (withTopNatInf_coe_add_one_ne_zero k)).differentiableAt
  have h_func_eq : (fun y => f (WithLp.toLp 2 y)) ∘ (fun t => Function.update x.ofLp i t)
      = (f ∘ toLpEquiv) ∘ (Function.update x.ofLp i) := rfl
  rw [h_func_eq]
  have h_diff_at_update : DifferentiableAt ℝ (f ∘ toLpEquiv) (Function.update x.ofLp i (x.ofLp i)) := by
    rw [h_update_val]; exact h_diff_comp
  rw [fderiv_comp (x.ofLp i) h_diff_at_update h_diff_update]
  rw [h_update_val]
  rw [fderiv_update]
  simp only [ContinuousLinearMap.comp_apply]
  have h_pi_apply : (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ ℝ))) (1 : ℝ)
      = (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
    ext j
    simp only [ContinuousLinearMap.pi_apply]
    by_cases hji : j = i
    · subst hji; simp only [Pi.single_eq_same, ContinuousLinearMap.id_apply]
    · simp only [Pi.single_eq_of_ne hji, zero_apply]
  rw [h_pi_apply]
  rfl

/-- The carré du champ is smooth when both functions are smooth.

If f is C^{k+1} and g is C^{k+1}, then Γ(f,g) = ∑ᵢ (∂ᵢf)(∂ᵢg) is C^k. -/
lemma carreduChampEuc_contDiff {n : ℕ} {k : ℕ∞} (f g : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ (k + 1) f) (hg : ContDiff ℝ (k + 1) g) :
    ContDiff ℝ k (fun x => carreduChampEuc f g x) := by
  unfold carreduChampEuc
  apply ContDiff.sum
  intro i _
  have h_eGrad_f : ContDiff ℝ k (fun x => eGrad f x i) := eGrad_coord_contDiff f i hf
  have h_eGrad_g : ContDiff ℝ k (fun x => eGrad g x i) := eGrad_coord_contDiff g i hg
  exact h_eGrad_f.mul h_eGrad_g

/-- The carré du champ of f with itself is smooth when f is smooth.

If f is C^{k+1}, then Γ(f) = |∇f|² = ∑ᵢ (∂ᵢf)² is C^k. -/
lemma carreduChampSelfEuc_contDiff {n : ℕ} {k : ℕ∞} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ (k + 1) f) :
    ContDiff ℝ k (fun x => carreduChampSelfEuc f x) := by
  unfold carreduChampSelfEuc
  exact carreduChampEuc_contDiff f f hf hf


end Gaussian
