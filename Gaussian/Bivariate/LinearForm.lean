import Gaussian.Bivariate.Defs
import Gaussian.Linear.Form

/-!
# Linear forms of correlated Gaussian vectors

Under the `n`-fold product of `bivariateGaussian ρ`, the pair `(L(X)/σ, L(Y)/σ)` with
`L(x) = ∑ᵢ aᵢxᵢ` and `σ = √(∑ᵢ aᵢ²)` is again bivariate Gaussian with correlation `ρ`.
-/

namespace Gaussian
open _root_.MeasureTheory

/-- **Linear forms of correlated Gaussians.** For `a : Fin n → ℝ` with `∑ᵢ aᵢ² > 0` and
`σ = √(∑ᵢ aᵢ²)`, under the `n`-fold product of `bivariateGaussian ρ` the pair
`(L(X)/σ, L(Y)/σ)` with `L(x) = ∑ᵢ aᵢxᵢ` has law `bivariateGaussian ρ`.

This reduces noise stability of general halfspaces to that of coordinate halfspaces.

Proof: write each `(Xᵢ, Yᵢ)` as `gaussianCoupling ρ (Zᵢ, Wᵢ)` with `Zᵢ, Wᵢ` independent standard
Gaussians. Then `(L(X)/σ, L(Y)/σ) = gaussianCoupling ρ (L(Z)/σ, L(W)/σ)`, and `L(Z)/σ`, `L(W)/σ`
are independent standard Gaussians (`gaussianReal_map_linearForm`). -/
lemma bivariateGaussian_linearForm_map (n : ℕ) (a : Fin n → ℝ) (ρ : ℝ)
    (hσ_pos : 0 < ∑ i, (a i)^2) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let σ := Real.sqrt (∑ i, (a i)^2)
    let Lσ : (Fin n → ℝ × ℝ) → ℝ × ℝ := fun xy =>
      (∑ i, a i * (xy i).1 / σ, ∑ i, a i * (xy i).2 / σ)
    μn.map Lσ = bivariateGaussian ρ := by
  intro μn σ Lσ

  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let γγ : Measure (ℝ × ℝ) := γ.prod γ
  let γn : Measure (Fin n → ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => γ)

  -- Step 1: μn is the coordinatewise image of the product of γ × γ under the coupling
  have h_coupling_meas : Measurable (gaussianCoupling ρ) := (gaussianCoupling ρ).measurable

  have h_μn_decomp : μn = (MeasureTheory.Measure.pi (fun _ : Fin n => γγ)).map
      (fun zz i => gaussianCoupling ρ (zz i)) := by
    unfold μn
    conv_lhs => rw [show (fun _ : Fin n => bivariateGaussian ρ) =
                         (fun _ : Fin n => γγ.map (gaussianCoupling ρ)) by rfl]
    rw [MeasureTheory.Measure.pi_map_pi]
    intro i
    exact h_coupling_meas.aemeasurable

  -- Step 2: Lσ ∘ (coordinatewise coupling) = gaussianCoupling ρ ∘ (L₁/σ, L₂/σ)

  let L₁ : (Fin n → ℝ × ℝ) → ℝ := fun zz => ∑ i, a i * (zz i).1
  let L₂ : (Fin n → ℝ × ℝ) → ℝ := fun zz => ∑ i, a i * (zz i).2

  have h_factor : ∀ zz : Fin n → ℝ × ℝ,
      Lσ (fun i => gaussianCoupling ρ (zz i)) =
      gaussianCoupling ρ (L₁ zz / σ, L₂ zz / σ) := by
    intro zz
    simp only [Lσ, L₁, L₂, gaussianCoupling_apply]
    apply Prod.ext
    · -- First component
      rw [← Finset.sum_div]
    · -- Second component
      simp_rw [mul_add, add_div]
      rw [Finset.sum_add_distrib]
      congr 1
      · -- ρ term
        rw [← Finset.sum_div]
        simp_rw [mul_comm (a _) (ρ * _), mul_assoc ρ, ← Finset.mul_sum, mul_comm _ (a _)]
        ring
      · -- √(1-ρ²) term
        rw [← Finset.sum_div]
        simp_rw [mul_comm (a _) (Real.sqrt _ * _), mul_assoc, ← Finset.mul_sum, mul_comm _ (a _)]
        ring

  -- Step 3: compute the pushforward using the factorization
  rw [h_μn_decomp]
  rw [MeasureTheory.Measure.map_map]
  · have h_comp_eq : (Lσ ∘ fun zz i => gaussianCoupling ρ (zz i)) =
        (fun zz => gaussianCoupling ρ (L₁ zz / σ, L₂ zz / σ)) := by
      funext zz
      simp only [Function.comp_apply]
      exact h_factor zz
    rw [h_comp_eq]

    have h_to_comp : (fun zz => gaussianCoupling ρ (L₁ zz / σ, L₂ zz / σ)) =
        gaussianCoupling ρ ∘ (fun zz => (L₁ zz / σ, L₂ zz / σ)) := rfl
    rw [h_to_comp]
    rw [← MeasureTheory.Measure.map_map]
    · -- Step 4: (L₁/σ, L₂/σ) pushes the product measure forward to γ × γ

      suffices h_prod : (MeasureTheory.Measure.pi (fun _ : Fin n => γγ)).map
          (fun zz => (L₁ zz / σ, L₂ zz / σ)) = γγ by
        rw [h_prod]
        rfl



      let proj₁ : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun zz i => (zz i).1
      let proj₂ : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun zz i => (zz i).2

      let L : (Fin n → ℝ) → ℝ := fun x => ∑ i, a i * x i

      have hL₁_eq : L₁ = L ∘ proj₁ := rfl
      have hL₂_eq : L₂ = L ∘ proj₂ := rfl

      let μπ := MeasureTheory.Measure.pi (fun _ : Fin n => γγ)


      have hσ_sq_nonneg : 0 ≤ ∑ i, (a i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg (a i))
      have hσ_ne_zero : σ ≠ 0 := ne_of_gt (Real.sqrt_pos_of_pos hσ_pos)

      have h_proj₁_dist : μπ.map proj₁ = γn := by
        rw [MeasureTheory.Measure.pi_map_pi]
        · congr 1
          ext i
          rw [MeasureTheory.Measure.map_fst_prod]
          simp only [MeasureTheory.measure_univ, one_smul]
        · intro i
          exact measurable_fst.aemeasurable

      have h_proj₂_dist : μπ.map proj₂ = γn := by
        rw [MeasureTheory.Measure.pi_map_pi]
        · congr 1
          ext i
          rw [MeasureTheory.Measure.map_snd_prod]
          simp only [MeasureTheory.measure_univ, one_smul]
        · intro i
          exact measurable_snd.aemeasurable

      have hL_meas : Measurable L := Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
      have hproj₁_meas : Measurable proj₁ := Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))
      have hproj₂_meas : Measurable proj₂ := Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i))
      have hmul_inv_meas : Measurable (fun t : ℝ => σ⁻¹ * t) := measurable_const.mul measurable_id

      -- Law of L₁/σ
      have hL₁σ_dist : μπ.map (fun zz => L₁ zz / σ) = γ := by
        have hdiv_eq_mul : (fun t : ℝ => t / σ) = (fun t => σ⁻¹ * t) := by ext t; ring
        have h1 : (fun zz => L₁ zz / σ) = (fun t => t / σ) ∘ L ∘ proj₁ := rfl
        rw [h1, hdiv_eq_mul, ← MeasureTheory.Measure.map_map hmul_inv_meas (hL_meas.comp hproj₁_meas),
            ← MeasureTheory.Measure.map_map hL_meas hproj₁_meas, h_proj₁_dist]
        -- γn.map L = N(0, σ²) by `gaussianReal_map_linearForm`
        have hσ_sq :
            NNReal.mk (∑ i, (a i)^2) (Finset.sum_nonneg (fun i _ => sq_nonneg (a i))) =
              NNReal.mk (σ^2) (sq_nonneg σ) := by
          apply NNReal.eq
          simpa [σ] using (Real.sq_sqrt hσ_sq_nonneg).symm
        rw [gaussianReal_map_linearForm, hσ_sq]
        -- N(0, σ²).map (σ⁻¹ * ·) = N(0, 1)
        rw [ProbabilityTheory.gaussianReal_map_const_mul σ⁻¹]
        simp only [γ, mul_zero]
        congr 1
        apply NNReal.eq
        change ((σ⁻¹) ^ 2 * σ ^ 2 : ℝ) = 1
        rw [inv_pow]
        field_simp [hσ_ne_zero]

      have hL₂σ_dist : μπ.map (fun zz => L₂ zz / σ) = γ := by
        have hdiv_eq_mul : (fun t : ℝ => t / σ) = (fun t => σ⁻¹ * t) := by ext t; ring
        have h1 : (fun zz => L₂ zz / σ) = (fun t => t / σ) ∘ L ∘ proj₂ := rfl
        rw [h1, hdiv_eq_mul, ← MeasureTheory.Measure.map_map hmul_inv_meas (hL_meas.comp hproj₂_meas),
            ← MeasureTheory.Measure.map_map hL_meas hproj₂_meas, h_proj₂_dist]
        have hσ_sq :
            NNReal.mk (∑ i, (a i)^2) (Finset.sum_nonneg (fun i _ => sq_nonneg (a i))) =
              NNReal.mk (σ^2) (sq_nonneg σ) := by
          apply NNReal.eq
          simpa [σ] using (Real.sq_sqrt hσ_sq_nonneg).symm
        rw [gaussianReal_map_linearForm, hσ_sq]
        rw [ProbabilityTheory.gaussianReal_map_const_mul σ⁻¹]
        simp only [γ, mul_zero]
        congr 1
        apply NNReal.eq
        change ((σ⁻¹) ^ 2 * σ ^ 2 : ℝ) = 1
        rw [inv_pow]
        field_simp [hσ_ne_zero]

      -- Joint law: transport μπ to γn × γn by `arrowProdEquivProdArrow`, then split
      have h_joint : μπ.map (fun zz => (L₁ zz / σ, L₂ zz / σ)) = γ.prod γ := by
        -- The equivalence φ : (Fin n → ℝ × ℝ) ≃ (Fin n → ℝ) × (Fin n → ℝ)
        let φ := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
        -- μπ ≃ γn.prod γn under φ
        have hMP : MeasureTheory.MeasurePreserving φ μπ (γn.prod γn) :=
          measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => γ) (fun _ => γ)
        have hLσ_meas : Measurable (fun x : Fin n → ℝ => L x / σ) := hL_meas.div_const σ
        -- (fun zz => (L₁ zz / σ, L₂ zz / σ)) = Prod.map (L/σ) (L/σ) ∘ φ
        calc μπ.map (fun zz => (L₁ zz / σ, L₂ zz / σ))
            = (γn.prod γn).map (Prod.map (fun x => L x / σ) (fun y => L y / σ)) := by
              rw [← hMP.map_eq, MeasureTheory.Measure.map_map]
              · rfl
              · exact hLσ_meas.prodMap hLσ_meas
              · exact φ.measurable
          _ = (γn.map (fun x => L x / σ)).prod (γn.map (fun y => L y / σ)) := by
              rw [MeasureTheory.Measure.map_prod_map _ _ hLσ_meas hLσ_meas]
          _ = γ.prod γ := by
              -- Both marginals equal γ
              have h_dist : γn.map (fun x => L x / σ) = γ := by
                have hdiv_eq_mul : (fun x => L x / σ) = (fun t => σ⁻¹ * t) ∘ L := by
                  ext t; simp only [Function.comp_apply]; ring
                rw [hdiv_eq_mul, ← MeasureTheory.Measure.map_map hmul_inv_meas hL_meas,
                    gaussianReal_map_linearForm]
                have hσ_sq :
                    NNReal.mk (∑ i, (a i)^2)
                        (Finset.sum_nonneg (fun i _ => sq_nonneg (a i))) =
                      NNReal.mk (σ^2) (sq_nonneg σ) := by
                  apply NNReal.eq
                  simpa [σ] using (Real.sq_sqrt hσ_sq_nonneg).symm
                rw [hσ_sq, ProbabilityTheory.gaussianReal_map_const_mul σ⁻¹]
                simp only [γ, mul_zero]
                congr 1
                apply NNReal.eq
                change ((σ⁻¹) ^ 2 * σ ^ 2 : ℝ) = 1
                rw [inv_pow]
                field_simp [hσ_ne_zero]
              rw [h_dist]

      exact h_joint

    · -- Measurability of gaussianCoupling ρ
      exact h_coupling_meas
    · -- Measurability of (L₁/σ, L₂/σ)
      apply Measurable.prodMk
      · apply Measurable.div_const
        apply Finset.measurable_sum
        intro i _
        exact measurable_const.mul (measurable_pi_apply i).fst
      · apply Measurable.div_const
        apply Finset.measurable_sum
        intro i _
        exact measurable_const.mul (measurable_pi_apply i).snd

  · -- Measurability of Lσ
    apply Measurable.prodMk
    · apply Finset.measurable_sum
      intro i _
      apply Measurable.div_const
      exact measurable_const.mul (measurable_pi_apply i).fst
    · apply Finset.measurable_sum
      intro i _
      apply Measurable.div_const
      exact measurable_const.mul (measurable_pi_apply i).snd
  · -- Measurability of the coordinatewise coupling
    apply Measurable.of_eval
    intro i
    exact (gaussianCoupling ρ).measurable.comp (measurable_pi_apply i)
end Gaussian
