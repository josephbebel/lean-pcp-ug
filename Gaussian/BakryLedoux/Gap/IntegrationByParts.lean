import Gaussian.BakryLedoux.Gap.PointwiseAlgebra

/-!
# The Bakry–Ledoux gap after Gaussian integration by parts

The Bakry–Ledoux gap integral `∫ bakryLedouxGap u v W dγ` after the Bakry–Émery relation
`Γ(u,Lu) = ½ L(Γu) - Γ₂u` and Gaussian integration by parts (`integral_gap_after_ibp`), and the
combination of the three resulting integrals into one (`integral_bakryLedoux_after_ibp_as_single`).
The pointwise cancellation of the combined integrand is in `Gaussian.BakryLedoux.Gap.Endpoint`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical


/-- **The gap integral after Gaussian integration by parts.**  For `C⁴` `u`, `C³` `v` and `C¹`
`W`, with polynomial growth of the derivatives of `u` (order `≤ 4`) and `v` (order `≤ 2`) and of
`W` and `DW`,
  ∫ gap dγ = -(1/2)∫ Γ(1-W, Γu) dγ - ∫ (1-W)·Γ₂u dγ - ∫ Γ(wQ, u) dγ.
The proof substitutes `Γ(u,Lu) = ½ L(Γu) - Γ₂u` and integrates `(1-W)·L(Γu)` by parts
(`integral_oneMinusWeight_mul_L_Gamma`). -/
lemma integral_gap_after_ibp {n : ℕ}
    (u v : GaussianSpaceEuc n → ℝ) (weight : GaussianSpaceEuc n → ℝ)
    (hu_smooth : ContDiff ℝ 4 u) (hv_smooth : ContDiff ℝ 3 v)
    (hweight_smooth : ContDiff ℝ 1 weight)
    (hu_deriv_growth : ∀ k : ℕ, k ≤ 4 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ C * (1 + ‖x‖^m))
    (hweight_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖weight x‖ ≤ C * (1 + ‖x‖^m))
    (hweight_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖fderiv ℝ weight x‖ ≤ C * (1 + ‖x‖^m))
    (hv_deriv_growth : ∀ k : ℕ, k ≤ 2 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤ C * (1 + ‖x‖^m)) :
    ∫ x, bakryLedouxGap u v weight x ∂gaussianMeasureEuc n =
      -(1/2) * ∫ x, carreduChampEuc (fun y => 1 - weight y) (carreduChampSelfEuc u) x ∂gaussianMeasureEuc n
      - ∫ x, (1 - weight x) * carreduChamp2Euc u x ∂gaussianMeasureEuc n
      - ∫ x, carreduChamp_weightedQuantile_u u v x ∂gaussianMeasureEuc n := by
  -- gap = Γ(u,Lu)·(1-W) - Γ(wQ,u)
  have h_gap_expand : ∀ x, bakryLedouxGap u v weight x =
      carreduChampEuc u (ouGeneratorEuc u) x * (1 - weight x) -
      carreduChamp_weightedQuantile_u u v x := fun x => rfl
  -- Γ(u,Lu) = (1/2)L(Γu) - Γ₂u
  have h_bakry_emery : ∀ x, carreduChampEuc u (ouGeneratorEuc u) x =
      (1/2) * ouGeneratorEuc (carreduChampSelfEuc u) x - carreduChamp2Euc u x :=
    fun x => carreduChampEuc_ouGenerator_eq u x
  -- Substitution gives gap = (1/2)(1-W)·L(Γu) - (1-W)·Γ₂u - Γ(wQ,u)
  have h_gap_sub : ∀ x, bakryLedouxGap u v weight x =
      (1/2) * (1 - weight x) * ouGeneratorEuc (carreduChampSelfEuc u) x
      - (1 - weight x) * carreduChamp2Euc u x
      - carreduChamp_weightedQuantile_u u v x := by
    intro x; rw [h_gap_expand, h_bakry_emery]; ring
  have h_lhs : ∫ x, bakryLedouxGap u v weight x ∂gaussianMeasureEuc n =
      ∫ x, ((1/2) * (1 - weight x) * ouGeneratorEuc (carreduChampSelfEuc u) x
           - (1 - weight x) * carreduChamp2Euc u x
           - carreduChamp_weightedQuantile_u u v x) ∂gaussianMeasureEuc n := by
    congr 1; ext x; exact h_gap_sub x
  rw [h_lhs]
  -- Integration by parts: ∫ (1-W)·L(Γu) = -∫ Γ(1-W, Γu)
  have h_ibp := integral_oneMinusWeight_mul_L_Gamma u weight hu_smooth hweight_smooth
    hu_deriv_growth hweight_growth hweight_grad_growth

  have h_factor : ∀ x, (1/2) * (1 - weight x) * ouGeneratorEuc (carreduChampSelfEuc u) x =
      (1/2) * ((1 - weight x) * ouGeneratorEuc (carreduChampSelfEuc u) x) := fun x => by ring

  -- ∫ (1/2)·f = (1/2)·∫ f
  have h_int_factor : ∫ x, (1/2) * (1 - weight x) * ouGeneratorEuc (carreduChampSelfEuc u) x ∂gaussianMeasureEuc n =
      (1/2) * ∫ x, (1 - weight x) * ouGeneratorEuc (carreduChampSelfEuc u) x ∂gaussianMeasureEuc n := by
    have h_eq : ∫ x, (1/2 : ℝ) * (1 - weight x) * ouGeneratorEuc (carreduChampSelfEuc u) x ∂gaussianMeasureEuc n =
        ∫ x, (1/2) * ((1 - weight x) * ouGeneratorEuc (carreduChampSelfEuc u) x) ∂gaussianMeasureEuc n := by
      congr 1; ext x; ring
    rw [h_eq]
    have h_smul : ∀ y, (1/2 : ℝ) * ((1 - weight y) * ouGeneratorEuc (carreduChampSelfEuc u) y) =
        (1/2 : ℝ) • ((1 - weight y) * ouGeneratorEuc (carreduChampSelfEuc u) y) := fun y => (smul_eq_mul _ _).symm
    simp_rw [h_smul]
    rw [MeasureTheory.integral_smul]
    simp only [smul_eq_mul]

  -- (1/2)·∫ (1-W)·L(Γu) = -(1/2)·∫ Γ(1-W, Γu)
  have h_after_ibp : (1/2) * ∫ x, (1 - weight x) * ouGeneratorEuc (carreduChampSelfEuc u) x ∂gaussianMeasureEuc n =
      -(1/2) * ∫ x, carreduChampEuc (fun y => 1 - weight y) (carreduChampSelfEuc u) x ∂gaussianMeasureEuc n := by
    rw [h_ibp]
    ring

  -- ∫ (A - B - C) = ∫ A - ∫ B - ∫ C, which needs integrability of each term
  let termA := fun x => (1/2 : ℝ) * (1 - weight x) * ouGeneratorEuc (carreduChampSelfEuc u) x
  let termB := fun x => (1 - weight x) * carreduChamp2Euc u x
  let termC := fun x => carreduChamp_weightedQuantile_u u v x

  -- Integrability of the three terms
  have h_integrable_A : MeasureTheory.Integrable termA (gaussianMeasureEuc n) := by
    have h_base := integrable_one_sub_mul_ouGenerator_carreduChampSelfEuc u weight
      hu_smooth hweight_smooth hweight_growth
      (fun k hk => hu_deriv_growth k (Nat.le_trans hk (by norm_num)))
    simpa [termA, mul_assoc] using h_base.const_mul (1 / 2 : ℝ)

  have h_integrable_B : MeasureTheory.Integrable termB (gaussianMeasureEuc n) := by
    simpa [termB] using
      (integrable_one_sub_mul_carreduChamp2Euc u weight hu_smooth hweight_smooth
        hweight_growth (fun k hk => hu_deriv_growth k (Nat.le_trans hk (by norm_num))))

  have h_integrable_C : MeasureTheory.Integrable termC (gaussianMeasureEuc n) := by
    simpa [termC] using
      (integrable_carreduChamp_weightedQuantile_u u v hu_smooth hv_smooth
        (fun k hk => hu_deriv_growth k (Nat.le_trans hk (by norm_num))) hv_deriv_growth)

  calc ∫ x, ((1/2) * (1 - weight x) * ouGeneratorEuc (carreduChampSelfEuc u) x
             - (1 - weight x) * carreduChamp2Euc u x
             - carreduChamp_weightedQuantile_u u v x) ∂gaussianMeasureEuc n
      = ∫ x, (termA - termB - termC) x ∂gaussianMeasureEuc n := by rfl
      _ = ∫ x, termA x ∂gaussianMeasureEuc n - ∫ x, termB x ∂gaussianMeasureEuc n
          - ∫ x, termC x ∂gaussianMeasureEuc n := by
            exact (integral_sub_sub_three (gaussianMeasureEuc n) termA termB termC
              h_integrable_A h_integrable_B h_integrable_C).symm
      _ = ∫ x, (1/2) * (1 - weight x) * ouGeneratorEuc (carreduChampSelfEuc u) x ∂gaussianMeasureEuc n
          - ∫ x, (1 - weight x) * carreduChamp2Euc u x ∂gaussianMeasureEuc n
          - ∫ x, carreduChamp_weightedQuantile_u u v x ∂gaussianMeasureEuc n := by rfl
      _ = -(1/2) * ∫ x, carreduChampEuc (fun y => 1 - weight y) (carreduChampSelfEuc u) x ∂gaussianMeasureEuc n
          - ∫ x, (1 - weight x) * carreduChamp2Euc u x ∂gaussianMeasureEuc n
          - ∫ x, carreduChamp_weightedQuantile_u u v x ∂gaussianMeasureEuc n := by
            rw [h_int_factor, h_after_ibp]


/-!
### Combining the integrals

After integration by parts the gap integral is a sum of three integrals, of the terms of

  -(1/2)·Γ(1-W, Γu) - (1-W)·Γ₂u - Γ(wQ, u).

`integral_bakryLedoux_after_ibp_as_single` combines them into one integral. In `v`-coordinates
(`W = 1/(φ·√(1+Γv))`, `wQ = v/√(1+Γv)`, `Γu = φ²·Γv`, `∇u = φ·∇v`, with `φ = stdNormalPDF(v)`),
this integrand equals

  gapCoeff2·|Hess v|² - Γ₂u - (1/4)·gapCoeff1·Γ(Γv)

pointwise (`bakryLedoux_after_ibp_pointwise_cancellation`, in
`Gaussian.BakryLedoux.Gap.Endpoint`). The computation expands `Γ(1-W, Γu)` and `Γ(wQ, u)` by the
chain and quotient rules, and `Γ₂u` by `Γ₂u = |Hess u|² + Γu` with
`Hess u = φ·Hess v - v·φ·(∇v ⊗ ∇v)`; the cross terms cancel because `φ' = -v·φ`.
-/

/-- The three integrals left after integration by parts combine into one:
`-(1/2)∫ Γ(1-W, Γu) - ∫ (1-W)·Γ₂u - ∫ Γ(wQ, u) = ∫ (-(1/2)·Γ(1-W, Γu) - (1-W)·Γ₂u - Γ(wQ, u))`,
for `C⁴` `u`, `C³` `v`, `C¹` `W` with the stated polynomial growth, which makes each term
integrable. -/
lemma integral_bakryLedoux_after_ibp_as_single
    {n : ℕ}
    (u v W : GaussianSpaceEuc n → ℝ)
    (hu_smooth : ContDiff ℝ 4 u)
    (hv_smooth : ContDiff ℝ 3 v)
    (hW_smooth : ContDiff ℝ 1 W)
    (hW_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖W x‖ ≤ C * (1 + ‖x‖^m))
    (hW_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖fderiv ℝ W x‖ ≤ C * (1 + ‖x‖^m))
    (hu_deriv_growth :
      ∀ k : ℕ, k ≤ 4 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ C * (1 + ‖x‖^m))
    (hv_deriv_growth :
      ∀ k : ℕ, k ≤ 2 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤ C * (1 + ‖x‖^m)) :
    (-(1 / 2 : ℝ)) *
          (∫ x, carreduChampEuc (fun y => 1 - W y)
              (carreduChampSelfEuc u) x ∂gaussianMeasureEuc n) -
        (∫ x, (1 - W x) * carreduChamp2Euc u x ∂gaussianMeasureEuc n) -
        (∫ x, carreduChamp_weightedQuantile_u u v x ∂gaussianMeasureEuc n) =
      ∫ x, (-(1 / 2 : ℝ)) * carreduChampEuc (fun y => 1 - W y)
              (carreduChampSelfEuc u) x -
            (1 - W x) * carreduChamp2Euc u x -
            carreduChamp_weightedQuantile_u u v x ∂gaussianMeasureEuc n := by
  let μ := gaussianMeasureEuc n
  let A : GaussianSpaceEuc n → ℝ :=
    fun x => carreduChampEuc (fun y => 1 - W y) (carreduChampSelfEuc u) x
  let B : GaussianSpaceEuc n → ℝ :=
    fun x => (1 - W x) * carreduChamp2Euc u x
  let C : GaussianSpaceEuc n → ℝ :=
    fun x => carreduChamp_weightedQuantile_u u v x
  have hA_int : Integrable A μ := by
    simpa [A, μ] using
      (integrable_carreduChamp_one_sub_weight_carreduChampSelfEuc u W hu_smooth
        hW_smooth hW_grad_growth
        (fun k hk => hu_deriv_growth k (Nat.le_trans hk (by norm_num))))
  have hB_int : Integrable B μ := by
    simpa [B, μ] using
      (integrable_one_sub_mul_carreduChamp2Euc u W hu_smooth hW_smooth hW_growth
        (fun k hk => hu_deriv_growth k (Nat.le_trans hk (by norm_num))))
  have hC_int : Integrable C μ := by
    simpa [C, μ] using
      (integrable_carreduChamp_weightedQuantile_u u v hu_smooth hv_smooth
        (fun k hk => hu_deriv_growth k (Nat.le_trans hk (by norm_num))) hv_deriv_growth)
  simpa [A, B, C, μ] using integral_linear_combo_three μ A B C hA_int hB_int hC_int


end Gaussian
