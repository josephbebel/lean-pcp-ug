import Gaussian.BakryLedoux.Gap.IntegrationByParts

/-!
# The Bakry–Ledoux gap identity

The pointwise cancellation of the post-integration-by-parts integrand in `v`-coordinates
(`bakryLedoux_after_ibp_pointwise_cancellation`), and the resulting closed form of the gap
integral (`integral_bakryLedouxGap_eq`):

  `∫ bakryLedouxGap u v W dγ = ∫ (gapCoeff2 v · |Hess v|² - Γ₂u - ¼ gapCoeff1 v · Γ(Γv)) dγ`

for `u = Φ(v)` with values in `(0, 1)` and the weight `W = 1/√(I(u)² + |∇u|²)`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-- Pointwise identity in `v`-coordinates: if `u = Φ(v)`, `∇u = φ(v)·∇v` and
`W = 1/(φ(v)·√(1 + Γv))`, then the integrand left after integration by parts,
`-(1/2)·Γ(1-W, Γu) - (1-W)·Γ₂u - Γ(wQ, u)`, equals
`gapCoeff2 v · |Hess v|² - Γ₂u - ¼ gapCoeff1 v · Γ(Γv)`.
The integration by parts itself is `integral_gap_after_ibp`. -/
lemma bakryLedoux_after_ibp_pointwise_cancellation
    {n : ℕ}
    (u v W : GaussianSpaceEuc n → ℝ)
    (x : GaussianSpaceEuc n)
    (hu_smooth : ContDiff ℝ 4 u)
    (hv_smooth : ContDiff ℝ 3 v)
    (hW_smooth : ContDiff ℝ 1 W)
    (hW_formula : ∀ y, W y =
      1 / (stdNormalPDF (v y) * Real.sqrt (1 + carreduChampSelfEuc v y)))
    (hu_comp : ∀ y, u y = stdNormalCDF (v y))
    (h_grad_rel : ∀ y i, eGrad u y i = stdNormalPDF (v y) * eGrad v y i) :
    (-(1 / 2 : ℝ)) * carreduChampEuc (fun y => 1 - W y)
          (carreduChampSelfEuc u) x
        - (1 - W x) * carreduChamp2Euc u x
        - carreduChamp_weightedQuantile_u u v x
      = gapCoeff2 v x * eHessNormSq v x
        - carreduChamp2Euc u x
        - (1 / 4 : ℝ) * gapCoeff1 v x *
            carreduChampSelfEuc (carreduChampSelfEuc v) x := by
  classical
  let Γu : GaussianSpaceEuc n → ℝ := carreduChampSelfEuc u
  let Γv : GaussianSpaceEuc n → ℝ := carreduChampSelfEuc v
  let φ : GaussianSpaceEuc n → ℝ := fun y => stdNormalPDF (v y)
  let denom : GaussianSpaceEuc n → ℝ := fun y => Real.sqrt (1 + Γv y)
  have hΓu_eq_φ2Γv : ∀ y, carreduChampSelfEuc u y =
      (stdNormalPDF (v y))^2 * carreduChampSelfEuc v y := by
    intro y
    simp only [carreduChampSelfEuc, carreduChampEuc]
    have h_factor : ∀ i, eGrad u y i * eGrad u y i =
        (stdNormalPDF (v y))^2 * (eGrad v y i * eGrad v y i) := by
      intro i
      rw [h_grad_rel y i]
      ring
    simp only [h_factor, ← Finset.mul_sum]
  have hΓu : Γu x = (stdNormalPDF (v x))^2 * Γv x := by
    simpa [Γu, Γv] using hΓu_eq_φ2Γv x
  have hΓ2u :
      carreduChamp2Euc u x =
        (stdNormalPDF (v x))^2 * eHessNormSq v x +
        (stdNormalPDF (v x))^2 * Γv x +
        (v x)^2 * (stdNormalPDF (v x))^2 * (Γv x)^2 +
        2 * (-(v x)) * (stdNormalPDF (v x))^2 *
            (∑ i : Fin n, ∑ j : Fin n,
              eGrad v x i * eGrad v x j * eHess v x i j) := by
    simpa [Γv] using
      carreduChamp2Euc_CDF_comp (u := u) (v := v) hu_smooth hv_smooth hu_comp x
  have hΓwQ :
      carreduChamp_weightedQuantile_u u v x =
        stdNormalPDF (v x) *
          (Γv x / Real.sqrt (1 + Γv x) -
            v x *
              (∑ i : Fin n, ∑ j : Fin n,
                eGrad v x i * eGrad v x j * eHess v x j i) /
                (Real.sqrt (1 + Γv x))^3) := by
    simpa [Γv] using carreduChamp_weightedQuantile_u_explicit u v h_grad_rel x
  have hΓ1mW :
      carreduChampEuc (fun y => 1 - W y) Γu x =
        -carreduChampEuc W Γu x := by
    exact carreduChampEuc_one_sub_left W Γu hW_smooth x
  have hΓWΓu_explicit :
      carreduChampEuc W Γu x =
        2 * stdNormalPDF (v x) *
          (-(v x)^2 * (Γv x)^2 / Real.sqrt (1 + Γv x) +
              v x * (1 + 2 * Γv x) *
                (∑ i : Fin n, ∑ j : Fin n,
                  eGrad v x i * eGrad v x j * eHess v x i j) /
                  (Real.sqrt (1 + Γv x))^3 -
            (1 / 4 : ℝ) * carreduChampSelfEuc Γv x /
              (Real.sqrt (1 + Γv x))^3) := by
    have hΓu_fun : (Γu : GaussianSpaceEuc n → ℝ) =
        fun y => (stdNormalPDF (v y))^2 * Γv y := by
      funext y
      simpa [Γu, Γv] using hΓu_eq_φ2Γv y
    have hW_fun : (W : GaussianSpaceEuc n → ℝ) =
        fun y => 1 / (stdNormalPDF (v y) * Real.sqrt (1 + Γv y)) := by
      funext y
      simpa [Γv] using hW_formula y
    simpa [hW_fun, φ, denom, hΓu_fun, Γv] using
      (carreduChampEuc_Wfun_ΓuFun_explicit (v := v) hv_smooth x)
  have hv2 : ContDiff ℝ 2 v := hv_smooth.of_le (by norm_num)
  have hcross_swap :
      (∑ i : Fin n, ∑ j : Fin n,
        eGrad v x i * eGrad v x j * eHess v x j i) =
      (∑ i : Fin n, ∑ j : Fin n,
        eGrad v x i * eGrad v x j * eHess v x i j) :=
    cross_swap (v := v) hv2 x
  have hΓterm :
      (-(1 / 2 : ℝ)) * carreduChampEuc (fun y => 1 - W y) Γu x =
        (1 / 2 : ℝ) * carreduChampEuc W Γu x := by
    simp only [hΓ1mW, mul_neg, neg_mul, neg_neg]
  have h_expand_1mWΓ2 :
      -(1 - W x) * carreduChamp2Euc u x =
        -carreduChamp2Euc u x + W x * carreduChamp2Euc u x := by
    ring
  have hW_def : W x =
      1 / (stdNormalPDF (v x) * Real.sqrt (1 + Γv x)) := by
    simpa [Γv] using hW_formula x
  have hΓΓv : carreduChampSelfEuc Γv x =
      carreduChampSelfEuc (carreduChampSelfEuc v) x := by
    rfl
  have hΓwQ' :
      carreduChamp_weightedQuantile_u u v x =
        stdNormalPDF (v x) *
          (Γv x / Real.sqrt (1 + Γv x) -
            v x *
              (∑ i : Fin n, ∑ j : Fin n,
                eGrad v x i * eGrad v x j * eHess v x i j) /
                (Real.sqrt (1 + Γv x))^3) := by
    simpa [hcross_swap] using hΓwQ
  have hΓv_nonneg : 0 ≤ Γv x := by
    simp only [Γv]
    exact carreduChampSelfEuc_nonneg v x
  have hdenom_ne : Real.sqrt (1 + Γv x) ≠ 0 := by
    have hpos : 0 < 1 + Γv x := by linarith
    exact (ne_of_gt (Real.sqrt_pos.mpr hpos))
  have hφ_ne : stdNormalPDF (v x) ≠ 0 := (stdNormalPDF_pos (v x)).ne'
  have hgap1 : gapCoeff1 v x =
      stdNormalPDF (v x) / (Real.sqrt (1 + Γv x)) ^ 3 := by
    simp only [gapCoeff1, Γv]
  have hgap2 : gapCoeff2 v x =
      stdNormalPDF (v x) / Real.sqrt (1 + Γv x) := by
    simp only [gapCoeff2, Γv]
  have hsqrt2 : Real.sqrt (1 + Γv x) ^ 2 = 1 + Γv x := by
    have h : 0 ≤ (1 + Γv x) := by linarith [hΓv_nonneg]
    simpa using (Real.sq_sqrt h)
  have h_alg := bakryLedoux_rational_cancellation
    (stdNormalPDF (v x)) (Real.sqrt (1 + Γv x)) (Γv x) (v x)
    (eHessNormSq v x)
    (∑ i : Fin n, ∑ j : Fin n,
      eGrad v x i * eGrad v x j * eHess v x i j)
    (carreduChampSelfEuc Γv x) hφ_ne hdenom_ne hsqrt2
  rw [hΓterm]
  have h_reassoc :
      (1 / 2 : ℝ) * carreduChampEuc W Γu x -
          (1 - W x) * carreduChamp2Euc u x -
          carreduChamp_weightedQuantile_u u v x =
        (1 / 2 : ℝ) * carreduChampEuc W Γu x +
          (-(1 - W x) * carreduChamp2Euc u x) -
          carreduChamp_weightedQuantile_u u v x := by
    ring
  rw [h_reassoc, h_expand_1mWΓ2, hΓ2u, hΓwQ', hΓWΓu_explicit, hW_def,
    hΓΓv, hgap1, hgap2]
  field_simp [hφ_ne, hdenom_ne] at h_alg ⊢
  linear_combination h_alg

/-- **The Bakry–Ledoux gap identity.**  For `u = Φ(v)` with values in `(0, 1)`, weight
`W = 1/√(I(u)² + |∇u|²)` and polynomial growth of the derivatives involved,
`∫ bakryLedouxGap u v W dγ = ∫ (gapCoeff2 v · |Hess v|² - Γ₂u - ¼ gapCoeff1 v · Γ(Γv)) dγ`. -/
lemma integral_bakryLedouxGap_eq
    {n : ℕ}
    (u v : GaussianSpaceEuc n → ℝ)
    (weight : GaussianSpaceEuc n → ℝ)
    (hu_smooth : ContDiff ℝ 4 u)
    (hv_smooth : ContDiff ℝ 3 v)
    (hweight_smooth : ContDiff ℝ 1 weight)
    (hu_interior : ∀ x, 0 < u x ∧ u x < 1)
    (hv_eq : ∀ x, v x = stdNormalQuantile (u x))
    (h_grad_rel : ∀ x i, eGrad u x i = stdNormalPDF (v x) * eGrad v x i)
    (hweight :
      ∀ x, weight x = 1 / Real.sqrt ((gaussianIsoProfile (u x))^2 + (eGradNorm u x)^2))
    (hI_eq : ∀ x, gaussianIsoProfile (u x) = stdNormalPDF (v x))
    (hweight_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖weight x‖ ≤ C * (1 + ‖x‖^m))
    (hweight_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖fderiv ℝ weight x‖ ≤ C * (1 + ‖x‖^m))
    -- growth hypotheses for `integral_mul_ouGeneratorEuc` and
    -- `integral_carreduChampEuc_ouGenerator`
    (hu_deriv_growth :
      ∀ k : ℕ, k ≤ 4 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ C * (1 + ‖x‖^m))
    (hv_deriv_growth :
      ∀ k : ℕ, k ≤ 2 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤ C * (1 + ‖x‖^m)) :
    (∫ x, bakryLedouxGap u v weight x ∂gaussianMeasureEuc n)
      =
    ∫ x,
      gapCoeff2 v x * eHessNormSq v x
        - carreduChamp2Euc u x
        - (1 / 4 : ℝ) * gapCoeff1 v x * carreduChampSelfEuc (carreduChampSelfEuc v) x
      ∂gaussianMeasureEuc n := by
  classical
  -- Rewrite the generator term by Gaussian integration by parts, then combine
  -- the resulting carré-du-champ term with the other terms using pointwise cancellation.

  -- Coordinate relations
  -- u = Φ(v) where Φ = stdNormalCDF
  have hu_comp : ∀ x, u x = stdNormalCDF (v x) := fun x => by
    have hv := hv_eq x
    have hu := hu_interior x
    rw [hv]
    exact (stdNormalQuantile_spec (u x) hu.1 hu.2).symm

  -- φ(v) = stdNormalPDF (v x) > 0
  have hφ_pos : ∀ x, 0 < stdNormalPDF (v x) := fun x => stdNormalPDF_pos (v x)

  -- Γu = φ² · Γv (from gradient' relation)
  have hΓu_eq_φ2Γv : ∀ x, carreduChampSelfEuc u x = (stdNormalPDF (v x))^2 * carreduChampSelfEuc v x := by
    intro x
    simp only [carreduChampSelfEuc, carreduChampEuc]
    have h_factor : ∀ i, eGrad u x i * eGrad u x i =
        (stdNormalPDF (v x))^2 * (eGrad v x i * eGrad v x i) := by
      intro i
      rw [h_grad_rel x i]
      ring
    simp only [h_factor, ← Finset.mul_sum]

  -- Weight in v-coordinates: W = 1/(φ·√(1+Γv))
  have hweight_v : ∀ x, weight x = 1 / (stdNormalPDF (v x) * Real.sqrt (1 + carreduChampSelfEuc v x)) := by
    intro x
    rw [hweight x, hI_eq x]
    -- √(φ² + |∇u|²) = φ · √(1 + Γv)
    have hφ := hφ_pos x
    have hΓv_nn : 0 ≤ carreduChampSelfEuc v x := carreduChampSelfEuc_nonneg v x
    have h_gradnorm_sq : (eGradNorm u x)^2 = (stdNormalPDF (v x))^2 * carreduChampSelfEuc v x := by
      simp only [eGradNorm, carreduChampSelfEuc, carreduChampEuc]
      rw [Real.sq_sqrt]
      · rw [Finset.mul_sum]
        congr 1; ext i
        rw [h_grad_rel x i]; ring
      · apply Finset.sum_nonneg; intro i _; exact sq_nonneg _
    have h_denom_eq : Real.sqrt (stdNormalPDF (v x) ^ 2 + eGradNorm u x ^ 2) =
        stdNormalPDF (v x) * Real.sqrt (1 + carreduChampSelfEuc v x) := by
      rw [h_gradnorm_sq]
      have h_factor : stdNormalPDF (v x) ^ 2 + stdNormalPDF (v x) ^ 2 * carreduChampSelfEuc v x =
          stdNormalPDF (v x) ^ 2 * (1 + carreduChampSelfEuc v x) := by ring
      rw [h_factor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hφ)]
    rw [h_denom_eq]

  -- bakryLedouxGap = Γ(u,Lu)·(1-W) - Γ(wQ,u)
  have h_gap_expand : ∀ x, bakryLedouxGap u v weight x =
      carreduChampEuc u (ouGeneratorEuc u) x * (1 - weight x) -
      carreduChamp_weightedQuantile_u u v x := fun x => rfl

  -- Γ(u,Lu) = (1/2)L(Γu) - Γ₂u

  have h_bakry_emery : ∀ x, carreduChampEuc u (ouGeneratorEuc u) x =
      (1/2) * ouGeneratorEuc (carreduChampSelfEuc u) x - carreduChamp2Euc u x :=
    fun x => carreduChampEuc_ouGenerator_eq u x

  -- gap = ((1/2)L(Γu) - Γ₂u)·(1-W) - Γ(wQ,u)
  --     = (1/2)(1-W)·L(Γu) - (1-W)·Γ₂u - Γ(wQ,u)
  have h_gap_substituted : ∀ x, bakryLedouxGap u v weight x =
      (1/2) * (1 - weight x) * ouGeneratorEuc (carreduChampSelfEuc u) x
      - (1 - weight x) * carreduChamp2Euc u x
      - carreduChamp_weightedQuantile_u u v x := by
    intro x
    rw [h_gap_expand, h_bakry_emery]
    ring

  -- Integration by parts (`integral_gap_after_ibp`), using ∫ (1-W)·L(Γu) dγ = -∫ Γ(1-W, Γu) dγ:
  -- ∫ gap = -(1/2)∫ Γ(1-W, Γu) - ∫ (1-W)·Γ₂u - ∫ Γ(wQ, u)
  have h_gap_rewrite : ∫ x, bakryLedouxGap u v weight x ∂gaussianMeasureEuc n =
      -(1/2) *
        ∫ x, carreduChampEuc (fun y => 1 - weight y) (carreduChampSelfEuc u) x
          ∂gaussianMeasureEuc n
      - ∫ x, (1 - weight x) * carreduChamp2Euc u x ∂gaussianMeasureEuc n
      - ∫ x, carreduChamp_weightedQuantile_u u v x ∂gaussianMeasureEuc n := by
    simpa using
      integral_gap_after_ibp (u := u) (v := v) (weight := weight) hu_smooth hv_smooth
        hweight_smooth hu_deriv_growth hweight_growth hweight_grad_growth hv_deriv_growth

  rw [h_gap_rewrite]
  -- Rewrite the integrand in v-coordinates and apply the pointwise identity
  -- `bakryLedoux_after_ibp_pointwise_cancellation`.
  classical
  let μ := gaussianMeasureEuc n
  let Γu : GaussianSpaceEuc n → ℝ := carreduChampSelfEuc u
  let Γv : GaussianSpaceEuc n → ℝ := carreduChampSelfEuc v
  let φ : GaussianSpaceEuc n → ℝ := fun x => stdNormalPDF (v x)
  let denom : GaussianSpaceEuc n → ℝ := fun x => Real.sqrt (1 + Γv x)
  let W : GaussianSpaceEuc n → ℝ := fun x => 1 / (φ x * denom x)

  have hW : (weight : GaussianSpaceEuc n → ℝ) = W := by
    funext x
    simpa [W, φ, denom] using hweight_v x

  -- Replace `weight` by its v-coordinate expression `W`
  rw [hW]

  -- Combine the three integrals into one (`integral_bakryLedoux_after_ibp_as_single`)
  have hW_smooth : ContDiff ℝ 1 W := by
    simpa [hW] using hweight_smooth
  have hW_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖W x‖ ≤ C * (1 + ‖x‖^m) := by
    simpa [hW] using hweight_growth
  have hW_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖fderiv ℝ W x‖ ≤ C * (1 + ‖x‖^m) := by
    simpa [hW] using hweight_grad_growth
  have h_lhs_as_integral :=
    integral_bakryLedoux_after_ibp_as_single (u := u) (v := v) (W := W)
      hu_smooth hv_smooth hW_smooth hW_growth hW_grad_growth
      hu_deriv_growth hv_deriv_growth

  rw [h_lhs_as_integral]

  -- The pointwise identity of the integrands
  have h_pointwise :
      ∀ x,
        (-(1 / 2) : ℝ) * carreduChampEuc (fun y => 1 - W y) Γu x
            - (1 - W x) * carreduChamp2Euc u x
            - carreduChamp_weightedQuantile_u u v x
          =
        gapCoeff2 v x * eHessNormSq v x
          - carreduChamp2Euc u x
          - (1 / 4 : ℝ) * gapCoeff1 v x * carreduChampSelfEuc (carreduChampSelfEuc v) x := by
    intro x
    simpa [Γu, Γv] using
      (bakryLedoux_after_ibp_pointwise_cancellation (u := u) (v := v) (W := W) x
        hu_smooth hv_smooth hW_smooth
        (by
          intro y
          simp [W, φ, denom, Γv])
        hu_comp h_grad_rel)
  refine MeasureTheory.integral_congr_ae ?_
  -- The identity holds everywhere, hence almost everywhere
  filter_upwards [Filter.Eventually.of_forall h_pointwise] with x hx
  simpa using hx


end Gaussian
