import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Degenerate
import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Nondegenerate

/-!
# The time-reversal witness from an affine approximant

`explicitTimeReversalWitness_of_model` (and its `_of_mean` form) produces the time-reversal witness
for a set `A` from a smooth regularization `f_reg` of `1_A` and the approximant
`g(x) = Φ(⟪E[∇v], x⟫ + E[v])` of `P_{t₀} 1_A`, where `v = Φ⁻¹ ∘ P_{t₀} f_reg`. It splits on
whether the slope `E[∇v]` vanishes: the zero-slope case is
`explicitTimeReversalWitness_of_zeroSlope` and the other case is
`explicitTimeReversalWitness_of_nonzeroSlope`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-- `ExplicitTimeReversalWitnessOfMean A μ ρ α t₀ η δ` for a measurable set `A` with
`γ(A) = μ ∈ (0,1)` and noise stability at least `J(μ, μ; ρ) - δ`, given a smooth `f_reg` with
values in `[ε, 1 - ε]` and polynomially growing gradient, and the bound
`‖P_{t₀} 1_A - Φ(⟪E[∇v], x⟫ + E[v])‖₂ ≤ section6PaperEcloseExpr ηreg ρ t₀ r δ'` with
`v = v_t t₀ f_reg`. -/
theorem explicitTimeReversalWitness_of_model_of_mean
    (μ α : ℝ) (hμIoo : μ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hμ : gaussianMeasure' n A = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (η ηreg ε : ℝ)
    (hε : 0 < ε ∧ ε < 1 / 2)
    (f f_reg : (Fin n → ℝ) → ℝ)
    (hf_def : f = gaussianIndicator (n := n) A)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_reg_meas : Measurable f_reg)
    (hf_reg_range : ∀ x, 0 ≤ f_reg x ∧ f_reg x ≤ 1)
    (hf_reg_interior : ∀ x, ε ≤ f_reg x ∧ f_reg x ≤ 1 - ε)
    (hf_reg_smooth : ContDiff ℝ 3 f_reg)
    (hf_reg_grad :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f_reg y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (t₀ r δ' : ℝ)
    (ht₀ : section6_paperBaseTime ρ < t₀ ∧ t₀ < section6_paperTopTime α ρ)
    (ht0pos : 0 < t₀)
    (hPt_interior : ∀ x, ornsteinUhlenbeck' n t₀ f_reg x ∈ Set.Ioo (0 : ℝ) 1)
    (gAff : (Fin n → ℝ) → ℝ)
    (hgAff01 : ∀ x, 0 ≤ gAff x ∧ gAff x ≤ 1)
    (hgAff_meas : Measurable gAff)
    (hgAff_def :
      gAff = fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ f_reg) x))
    (hL2_aff :
      gaussianL2Distance' n (ornsteinUhlenbeck' n t₀ f) gAff ≤
        section6PaperEcloseExpr ηreg ρ t₀ r δ')
    (h_near_opt :
      gaussianNoiseStabilitySet (n := n) A ρ ≥ borellJ μ μ ρ - δ) :
    ExplicitTimeReversalWitnessOfMean (n := n) A μ ρ α t₀ η δ := by
  let g : Fin n → ℝ := expectedGradient (n := n) (v_t t₀ f_reg)
  let m : ℝ := expectedValue (n := n) (v_t t₀ f_reg)
  by_cases hg0 : g = 0
  · have hgAff_const : gAff = fun _ : Fin n → ℝ => stdNormalCDF m := by
      funext x
      simp [hgAff_def, affineOfExpectedGradient, g, m, hg0]
    exact explicitTimeReversalWitness_of_zeroSlope_of_mean
      (n := n) (μ := μ) (α := α) hμIoo hα A hA hμ ρ hρ δ η ηreg
      f hf_def hf_meas hf_range t₀ r δ' m
      ht₀ ht0pos gAff hgAff01 hgAff_meas
      hgAff_const hL2_aff
  · exact explicitTimeReversalWitness_of_nonzeroSlope_of_mean
      (n := n) (μ := μ) (α := α) hμIoo hα A hA hμ ρ hρ δ hδ η ηreg ε hε
      f f_reg hf_def hf_meas hf_range hf_reg_meas hf_reg_range hf_reg_interior hf_reg_smooth hf_reg_grad
      t₀ r δ' ht₀ ht0pos hPt_interior gAff hgAff01 hgAff_meas
      hgAff_def hL2_aff h_near_opt
      (by simpa [g] using hg0)

/-- `ExplicitTimeReversalWitness A ρ α t₀ η δ` for a measurable set `A` with `γ(A) = 1/2` and
noise stability at least `J(1/2, 1/2; ρ) - δ`, under the hypotheses of
`explicitTimeReversalWitness_of_model_of_mean` together with `ηreg = min η (1/4)`,
`r = section6_paperR ρ` and the bound on `δ'` by `section6_paperMomentDeltaPrimeKmin`. -/
theorem explicitTimeReversalWitness_of_model
    (α : ℝ) (hα : 0 < α)
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hμ : gaussianMeasure' n A = 1 / 2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (η ηreg ε : ℝ) (hηreg_def : ηreg = min η (1 / 4 : ℝ))
    (hε : 0 < ε ∧ ε < 1 / 2)
    (f f_reg : (Fin n → ℝ) → ℝ)
    (hf_def : f = gaussianIndicator (n := n) A)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_reg_meas : Measurable f_reg)
    (hf_reg_range : ∀ x, 0 ≤ f_reg x ∧ f_reg x ≤ 1)
    (hf_reg_interior : ∀ x, ε ≤ f_reg x ∧ f_reg x ≤ 1 - ε)
    (hf_reg_smooth : ContDiff ℝ 3 f_reg)
    (hf_reg_grad :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f_reg y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (t₀ r δ' Δ : ℝ)
    (hr : section6_paperR ρ = r)
    (hΔ : section6_paperDelta α ρ δ η = Δ)
    (ht₀ : section6_paperBaseTime ρ < t₀ ∧ t₀ < section6_paperTopTime α ρ)
    (ht0pos : 0 < t₀)
    (hPt_interior : ∀ x, ornsteinUhlenbeck' n t₀ f_reg x ∈ Set.Ioo (0 : ℝ) 1)
    (gAff : (Fin n → ℝ) → ℝ)
    (hgAff01 : ∀ x, 0 ≤ gAff x ∧ gAff x ≤ 1)
    (hgAff_meas : Measurable gAff)
    (hgAff_def :
      gAff = fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ f_reg) x))
    (hL2_aff :
      gaussianL2Distance' n (ornsteinUhlenbeck' n t₀ f) gAff ≤
        section6PaperEcloseExpr ηreg ρ t₀ r δ')
    (hδ'_explicit :
      δ' ≤ section6_paperMomentDeltaPrimeKmin ρ r (section6_paperBaseTime ρ) ηreg Δ)
    (h_near_opt :
      gaussianNoiseStabilitySet (n := n) A ρ ≥ borellJ (1 / 2) (1 / 2) ρ - δ) :
    ExplicitTimeReversalWitness (n := n) A ρ α t₀ η δ := by
  let g : Fin n → ℝ := expectedGradient (n := n) (v_t t₀ f_reg)
  let m : ℝ := expectedValue (n := n) (v_t t₀ f_reg)
  by_cases hg0 : g = 0
  · have hgAff_const : gAff = fun _ : Fin n → ℝ => stdNormalCDF m := by
      funext x
      simp [hgAff_def, affineOfExpectedGradient, g, m, hg0]
    exact explicitTimeReversalWitness_of_zeroSlope
      (n := n) (α := α) hα A hA hμ ρ hρ δ
      η ηreg hηreg_def
      f hf_def hf_meas hf_range t₀ r δ' Δ m hr hΔ
      ht₀ ht0pos gAff hgAff01 hgAff_meas
      hgAff_const hL2_aff hδ'_explicit
  · exact explicitTimeReversalWitness_of_nonzeroSlope
      (n := n) (α := α) hα A hA hμ ρ hρ δ hδ η ηreg ε hηreg_def hε
      f f_reg hf_def hf_meas hf_range hf_reg_meas hf_reg_range hf_reg_interior hf_reg_smooth hf_reg_grad
      t₀ r δ' ht₀ ht0pos hPt_interior gAff hgAff01 hgAff_meas
      hgAff_def hL2_aff hr
      (by simpa [hΔ] using hδ'_explicit)
      h_near_opt
      (by simpa [g] using hg0)

end

end Gaussian.RobustBorell
