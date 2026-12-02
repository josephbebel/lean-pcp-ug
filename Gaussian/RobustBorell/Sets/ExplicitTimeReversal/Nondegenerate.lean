import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Payload
import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.SetupNondegenerate
import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.TransportNondegenerate
import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.FinishNondegenerate

/-!
# The time-reversal witness when the approximant has nonzero slope

When the slope `E[∇v_{t₀}]` of the approximant `Φ(⟪E[∇v], x⟫ + E[v])` of `P_{t₀} 1_A` is nonzero,
the approximant equals `P_{t₀+s} 1_{B_raw}` for a halfspace `B_raw` and some `s ≥ 0`
(`explicitTimeReversalNondegenerate_setup`). The `L²` bound is then transported back to the base
time and to the parallel halfspace with the measure of `A`
(`explicitTimeReversalNondegenerate_closeTR`), and
`explicitTimeReversalWitness_finish_of_nonzeroSlope` produces the witness.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-- `ExplicitTimeReversalWitnessOfMean A μ ρ α t₀ η δ` under the hypotheses of
`explicitTimeReversalWitness_of_model_of_mean`, when the slope `E[∇(v_t t₀ f_reg)]` is nonzero. -/
theorem explicitTimeReversalWitness_of_nonzeroSlope_of_mean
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
      gaussianNoiseStabilitySet (n := n) A ρ ≥ borellJ μ μ ρ - δ)
    (hgrad_ne : expectedGradient (n := n) (v_t t₀ f_reg) ≠ 0) :
    ExplicitTimeReversalWitnessOfMean (n := n) A μ ρ α t₀ η δ := by
  classical
  let setup :=
    explicitTimeReversalNondegenerate_setup_of_mean
      (n := n) (μ := μ) ⟨hμIoo.1, hμIoo.2⟩
      A ρ α t₀ r δ' η ηreg ε hε ht0pos
      f_reg gAff hf_reg_meas hf_reg_range hf_reg_interior hf_reg_smooth hf_reg_grad
      hPt_interior (by simpa [hf_def] using hL2_aff)
      hgrad_ne hgAff_def
  let a := setup.a
  let bMatch := setup.bMatch
  let s := setup.s
  let B : Set (Fin n → ℝ) := section6TargetHalfspace (n := n) a bMatch
  have hμB : gaussianMeasure' n B = μ := setup.hμB
  have hs_nonneg : 0 ≤ s := setup.hs_nonneg
  let Eclose : ℝ := section6PaperEcloseExpr ηreg ρ t₀ r δ'
  let cOU : ℝ :=
    (8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
      (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s))))
  let cMM : ℝ :=
    max
      ((1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s)))) *
        Real.exp
          ((max
              |stdNormalQuantile (1 - μ - Eclose)|
              |stdNormalQuantile (1 - μ + Eclose)|) ^ 2 / 2))
      (2 / min μ (1 - μ))
  let εcloseTR : ℝ := ((1 + max cOU cMM) * Eclose) ^ (1 / (1 + α))
  have hcloseTR :
      l2Dist (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (section6_paperBaseTime ρ + s) (gaussianIndicator (n := n) B)) ≤ εcloseTR := by
    simpa [B, Eclose, cOU, cMM, εcloseTR]
      using explicitTimeReversalNondegenerate_closeTR_of_mean
        (n := n) (μ := μ) hμIoo
        (A := A) hA hμ
        ρ α t₀ r δ' η ηreg
        hρ hα ht₀ ht0pos
        (f := f) (f_reg := f_reg) hf_def hf_meas hf_range
        (gAff := gAff) hgAff01 hgAff_meas
        hL2_aff setup
  exact explicitTimeReversalWitness_finish_of_nonzeroSlope_of_mean
    (n := n) (μ := μ) hμIoo α A hA hμ ρ hρ δ hδ t₀ η ht₀
    a bMatch s εcloseTR hμB hs_nonneg hcloseTR h_near_opt

/-- `ExplicitTimeReversalWitness A ρ α t₀ η δ` for `γ(A) = 1/2` under the hypotheses of
`explicitTimeReversalWitness_of_model`, when the slope `E[∇(v_t t₀ f_reg)]` is nonzero. -/
theorem explicitTimeReversalWitness_of_nonzeroSlope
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
    (hr : section6_paperR ρ = r)
    (hδ'_explicit :
      δ' ≤ section6_paperMomentDeltaPrimeKmin ρ r (section6_paperBaseTime ρ) ηreg
        (section6_paperDelta α ρ δ η))
    (h_near_opt :
      gaussianNoiseStabilitySet (n := n) A ρ ≥ borellJ (1 / 2) (1 / 2) ρ - δ)
    (hgrad_ne : expectedGradient (n := n) (v_t t₀ f_reg) ≠ 0) :
    ExplicitTimeReversalWitness (n := n) A ρ α t₀ η δ := by
  let setup :=
    explicitTimeReversalNondegenerate_setup
      (n := n) (A := A) ρ α t₀ r δ' η ηreg ε hε ht0pos
      f_reg gAff hf_reg_meas hf_reg_range hf_reg_interior hf_reg_smooth hf_reg_grad
      hPt_interior (by simpa [hf_def] using hL2_aff)
      hgrad_ne hgAff_def
  let a := setup.a
  let bMatch := setup.bMatch
  let s := setup.s
  let B : Set (Fin n → ℝ) := section6TargetHalfspace (n := n) a bMatch
  have hμB : gaussianMeasure' n B = (1 / 2 : ℝ) := setup.hμB
  have hs_nonneg : 0 ≤ s := setup.hs_nonneg
  let εcloseTR : ℝ :=
    section6SameTimePrefactor t₀ s α *
      section6_paperSameTimeWitnessKminMixed_paper η ρ t₀ α δ
  have hcloseTR :
      l2Dist (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (section6_paperBaseTime ρ + s) (gaussianIndicator (n := n) B)) ≤ εcloseTR := by
    simpa [B, εcloseTR]
      using explicitTimeReversalNondegenerate_closeTR
        (n := n) (A := A) hA hμ
        ρ α t₀ r δ' η ηreg δ
        hρ hα ht₀ ht0pos
        (f := f) (f_reg := f_reg) hf_def hf_meas hf_range
        (gAff := gAff) hgAff01 hgAff_meas
        hL2_aff hηreg_def hr hδ'_explicit setup
  exact explicitTimeReversalWitness_finish_of_nonzeroSlope
    (n := n) α A hA hμ ρ hρ δ hδ t₀ η ht₀
    a bMatch s εcloseTR hμB hs_nonneg rfl hcloseTR h_near_opt

end

end Gaussian.RobustBorell
