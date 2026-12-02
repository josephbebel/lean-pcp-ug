import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.UniformSpace.Uniformizable
import Gaussian.Hermite.Multi
import Gaussian.Hermite.Multi.PolynomialBound
import Gaussian.Hermite.Multi.ComposedBound
import Gaussian.Measure.Basic
import Gaussian.NoiseStability.Expectation
import Gaussian.Integrability.Basic

/-!
# Integrability of iterated norms of composed Hermite polynomials

For all real `ρ, σ`, the function `x ↦ ∫_z ‖H_α(x) H_β(ρx + σz)‖ dγ(z)` is integrable against the
standard Gaussian measure on `ℝⁿ`. This is the integrability hypothesis needed to apply Fubini's
theorem to `H_α(x) H_β(ρx + σz)` on `γⁿ ⊗ γⁿ`.
-/

namespace Gaussian
open Polynomial ProbabilityTheory MeasureTheory
open scoped InnerProductSpace

/-- For all real `ρ, σ`, the iterated integral `x ↦ ∫_z ‖H_α(x) · H_β(ρx + σz)‖ dγ(z)` is
integrable against `γⁿ`.

The proof shows that `(x, z) ↦ ‖H_α(x) H_β(ρx + σz)‖` is integrable on `γⁿ ⊗ γⁿ` and applies
`Integrable.integral_prod_left`. Integrability on the product follows from the polynomial bounds
`hermiteMulti_polynomial_bound` and `hermiteMulti_composed_bound`, the estimate
`1 + (a + b)^k ≤ 4^k (1 + a^k)(1 + b^k)` for `a, b ≥ 0`, and integrability of
`∏ᵢ (1 + |xᵢ|)^{kᵢ}` against the Gaussian. -/
lemma integrable_norm_integral_hermiteMulti_composed
    (α β : Fin n → ℕ) (ρ σ : ℝ) :
    Integrable (fun x => ∫ z, ‖hermiteMulti α x *
        hermiteMulti β (fun i => ρ * x i + σ * z i)‖ ∂_root_.gaussianPi n) (_root_.gaussianPi n) := by

  let F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun xz =>
    ‖hermiteMulti α xz.1 * hermiteMulti β (fun i => ρ * xz.1 i + σ * xz.2 i)‖

  have hα_meas : Measurable (hermiteMulti α) := by
    unfold hermiteMulti
    exact Finset.measurable_prod _ (fun i _ =>
      (Polynomial.continuous_aeval _).measurable.comp (measurable_pi_apply i))
  have hβ_meas : Measurable (hermiteMulti β) := by
    unfold hermiteMulti
    exact Finset.measurable_prod _ (fun i _ =>
      (Polynomial.continuous_aeval _).measurable.comp (measurable_pi_apply i))

  have hF_meas : Measurable F := by
    apply Measurable.norm
    apply Measurable.mul
    · exact hα_meas.comp measurable_fst
    · exact hβ_meas.comp (Measurable.of_eval (fun i =>
        (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
          (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))))

  -- Integrability on the product space.
  have hF_int : Integrable F ((_root_.gaussianPi n).prod (_root_.gaussianPi n)) := by
    obtain ⟨C₁, hC₁_pos, hC₁⟩ := hermiteMulti_polynomial_bound α
    obtain ⟨C₂, hC₂_pos, hC₂⟩ := hermiteMulti_composed_bound β ρ σ

    -- Combined bound: F(x,z) ≤ C₁ * C₂ * (∏ᵢ (1+|xᵢ|^{αᵢ})) * (∏ᵢ (1+(|xᵢ|+|zᵢ|)^{βᵢ}))
    have hF_bound : ∀ xz : (Fin n → ℝ) × (Fin n → ℝ),
        F xz ≤ C₁ * C₂ * (∏ i, (1 + |xz.1 i|^(α i))) * ∏ i, (1 + (|xz.1 i| + |xz.2 i|)^(β i)) := by
      intro ⟨x, z⟩
      simp only [F]
      calc ‖hermiteMulti α x * hermiteMulti β (fun i => ρ * x i + σ * z i)‖
          ≤ ‖hermiteMulti α x‖ * ‖hermiteMulti β (fun i => ρ * x i + σ * z i)‖ := norm_mul_le _ _
        _ ≤ (C₁ * ∏ i, (1 + |x i|^(α i))) * (C₂ * ∏ i, (1 + (|x i| + |z i|)^(β i))) := by
            gcongr
            · exact hC₁ x
            · exact hC₂ x z
        _ = C₁ * C₂ * (∏ i, (1 + |x i|^(α i))) * ∏ i, (1 + (|x i| + |z i|)^(β i)) := by ring

    -- Separate the variables: `1 + (a + b)^k ≤ 4^k (1 + a^k)(1 + b^k)`.
    have h_sep : ∀ i (a b : ℝ), 0 ≤ a → 0 ≤ b →
        (1 + (a + b)^(β i)) ≤ 4^(β i) * (1 + a^(β i)) * (1 + b^(β i)) := by
      intro i a b ha hb
      have h1 : (a + b)^(β i) ≤ (2 * max a b)^(β i) := by
        gcongr; calc a + b ≤ max a b + max a b := add_le_add (le_max_left a b) (le_max_right a b)
          _ = 2 * max a b := by ring
      have h3 : (max a b)^(β i) ≤ a^(β i) + b^(β i) := by
        rcases le_or_gt a b with hab | hab
        · simp only [max_eq_right hab]; linarith [pow_nonneg ha (β i)]
        · simp only [max_eq_left (le_of_lt hab)]; linarith [pow_nonneg hb (β i)]
      calc 1 + (a + b)^(β i)
          ≤ 1 + (2 * max a b)^(β i) := by linarith
        _ = 1 + 2^(β i) * (max a b)^(β i) := by rw [mul_pow]
        _ ≤ 1 + 2^(β i) * (a^(β i) + b^(β i)) := by gcongr
        _ ≤ 2^(β i) + 2^(β i) * (a^(β i) + b^(β i)) := by
            have : (1 : ℝ) ≤ 2^(β i) := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2); linarith
        _ = 2^(β i) * (1 + a^(β i) + b^(β i)) := by ring
        _ ≤ 2^(β i) * ((1 + a^(β i)) * (1 + b^(β i))) := by
            gcongr
            have heq : (1 + a^(β i)) * (1 + b^(β i)) = 1 + a^(β i) + b^(β i) + a^(β i) * b^(β i) := by ring
            linarith [mul_nonneg (pow_nonneg ha (β i)) (pow_nonneg hb (β i))]
        _ ≤ 4^(β i) * (1 + a^(β i)) * (1 + b^(β i)) := by
            have h4 : (2 : ℝ)^(β i) ≤ 4^(β i) := pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 4) (β i)
            have hprod_pos : 0 < (1 + a^(β i)) * (1 + b^(β i)) := by positivity
            nlinarith

    -- x-product bound: ∏(1+|x|^α) * ∏(1+|x|^β) ≤ 4^n * ∏(1+|x|)^{α+β}
    -- Using one_add_abs_pow_le: 1 + |y|^k ≤ 2 * (1 + |y|)^k
    have h_x_prod : ∀ x : Fin n → ℝ,
        (∏ i, (1 + |x i|^(α i))) * (∏ i, (1 + |x i|^(β i))) ≤
        (4 : ℝ)^n * ∏ i, (1 + |x i|)^(α i + β i) := by
      intro x
      rw [← Finset.prod_mul_distrib]
      calc ∏ i, ((1 + |x i|^(α i)) * (1 + |x i|^(β i)))
          ≤ ∏ i, ((2 * (1 + |x i|)^(α i)) * (2 * (1 + |x i|)^(β i))) := by
            apply Finset.prod_le_prod₀
            · intro i _
              positivity
            · intro i _
              have h1 := one_add_abs_pow_le (x i) (α i)
              have h2 := one_add_abs_pow_le (x i) (β i)
              have hpos1 : 0 ≤ (1 + |x i|)^(α i) := pow_nonneg (by linarith [abs_nonneg (x i)]) (α i)
              have hpos2 : 0 ≤ (1 + |x i|)^(β i) := pow_nonneg (by linarith [abs_nonneg (x i)]) (β i)
              have hpos3 : 0 ≤ 1 + |x i|^(α i) := by positivity
              have hpos4 : 0 ≤ 1 + |x i|^(β i) := by positivity
              calc (1 + |x i|^(α i)) * (1 + |x i|^(β i))
                  ≤ (2 * (1 + |x i|)^(α i)) * (1 + |x i|^(β i)) := by
                    apply mul_le_mul_of_nonneg_right h1 hpos4
                _ ≤ (2 * (1 + |x i|)^(α i)) * (2 * (1 + |x i|)^(β i)) := by
                    apply mul_le_mul_of_nonneg_left h2
                    linarith
        _ = ∏ i, (4 * ((1 + |x i|)^(α i) * (1 + |x i|)^(β i))) := by
            congr 1; ext i; ring
        _ = ∏ i, (4 * (1 + |x i|)^(α i + β i)) := by
            congr 1; ext i
            rw [mul_comm ((1 + |x i|)^(α i)) ((1 + |x i|)^(β i)), pow_add]
            ring
        _ = (∏ _ : Fin n, (4 : ℝ)) * ∏ i, (1 + |x i|)^(α i + β i) := Finset.prod_mul_distrib
        _ = (4 : ℝ)^n * ∏ i, (1 + |x i|)^(α i + β i) := by
            rw [Finset.prod_const, Finset.card_fin]

    -- Final dominating function: C * (∏ᵢ (1+|xᵢ|)^{αᵢ+βᵢ}) * (∏ᵢ (1+|zᵢ|^{βᵢ}))
    set C₃ := ∏ i : Fin n, (4 : ℝ)^(β i) with hC₃_def
    set C := C₁ * C₂ * C₃ * (4 : ℝ)^n with hC_def
    have hC₃_pos : 0 < C₃ := Finset.prod_pos (fun i _ => by positivity)
    have hC_pos : 0 < C := by rw [hC_def]; positivity

    have h_full_bound : ∀ xz : (Fin n → ℝ) × (Fin n → ℝ),
        F xz ≤ C * (∏ i, (1 + |xz.1 i|)^(α i + β i)) * ∏ i, (1 + |xz.2 i|^(β i)) := by
      intro ⟨x, z⟩
      have h_expand : ∏ i, (4^(β i) * (1 + |x i|^(β i)) * (1 + |z i|^(β i))) =
          C₃ * (∏ i, (1 + |x i|^(β i))) * ∏ i, (1 + |z i|^(β i)) := by
        rw [hC₃_def]
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      calc F (x, z)
          ≤ C₁ * C₂ * (∏ i, (1 + |x i|^(α i))) * ∏ i, (1 + (|x i| + |z i|)^(β i)) := hF_bound (x, z)
        _ ≤ C₁ * C₂ * (∏ i, (1 + |x i|^(α i))) *
              (∏ i, (4^(β i) * (1 + |x i|^(β i)) * (1 + |z i|^(β i)))) := by
            gcongr with i _
            exact h_sep i (|x i|) (|z i|) (abs_nonneg _) (abs_nonneg _)
        _ = C₁ * C₂ * (∏ i, (1 + |x i|^(α i))) * (C₃ * (∏ i, (1 + |x i|^(β i))) * ∏ i, (1 + |z i|^(β i))) := by
            rw [h_expand]
        _ = C₁ * C₂ * C₃ * ((∏ i, (1 + |x i|^(α i))) * (∏ i, (1 + |x i|^(β i)))) * ∏ i, (1 + |z i|^(β i)) := by ring
        _ ≤ C₁ * C₂ * C₃ * ((4 : ℝ)^n * ∏ i, (1 + |x i|)^(α i + β i)) * ∏ i, (1 + |z i|^(β i)) := by
            have hprod_z_pos : 0 ≤ ∏ i, (1 + |z i|^(β i)) := Finset.prod_nonneg (fun i _ => by positivity)
            have h123_pos : 0 ≤ C₁ * C₂ * C₃ := by positivity
            apply mul_le_mul_of_nonneg_right _ hprod_z_pos
            apply mul_le_mul_of_nonneg_left (h_x_prod x) h123_pos
        _ = C * (∏ i, (1 + |x i|)^(α i + β i)) * ∏ i, (1 + |z i|^(β i)) := by rw [hC_def]; ring

    have h1 : Integrable (fun x => ∏ i, (1 + |x i|)^(α i + β i)) (_root_.gaussianPi n) := by
      rw [_root_.gaussianPi]
      exact MeasureTheory.Integrable.fintype_prod
        (f := fun i x => (1 + |x|) ^ (α i + β i))
        (fun i => gaussianReal_integrable_pow_one_add_abs (α i + β i))
    have h2 : Integrable (fun z => ∏ i, (1 + |z i|^(β i))) (_root_.gaussianPi n) := by
      simpa only [one_mul] using integrable_prod_one_add_pow β 1

    have h_dom : Integrable (fun xz : (Fin n → ℝ) × (Fin n → ℝ) =>
        C * (∏ i, (1 + |xz.1 i|)^(α i + β i)) * ∏ i, (1 + |xz.2 i|^(β i)))
        ((_root_.gaussianPi n).prod (_root_.gaussianPi n)) := by
      rw [show (fun xz : (Fin n → ℝ) × (Fin n → ℝ) =>
          C * (∏ i, (1 + |xz.1 i|)^(α i + β i)) * ∏ i, (1 + |xz.2 i|^(β i))) =
          (fun xz => C * ((fun x => ∏ i, (1 + |x i|)^(α i + β i)) xz.1 *
                          (fun z => ∏ i, (1 + |z i|^(β i))) xz.2)) by ext ⟨x, z⟩; ring]
      exact (Integrable.mul_prod h1 h2).const_mul C

    apply h_dom.mono'
    · exact hF_meas.aestronglyMeasurable
    · filter_upwards with xz
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact h_full_bound xz

  -- Fubini: integrability on the product gives integrability of the iterated integral.
  exact hF_int.integral_prod_left
end Gaussian
