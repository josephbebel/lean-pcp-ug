import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Payload
import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.DegeneratePositive

/-!
# The time-reversal witness when the approximant is constant

In the time-reversal argument for sets (Mossel–Neeman, *Robust optimality of Gaussian noise
stability*), `P_{t₀} 1_A` is approximated in `L²` by `Φ(⟪a, x⟫ - b)`. This file handles the case
`a = 0`, where the approximant is a constant `Φ(m)`. In dimension `0` every set has measure `0` or
`1`, contradicting `0 < γ(A) < 1`; positive dimension is
`explicitTimeReversalWitness_of_zeroSlope_succ` (and its `_of_mean` form).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-- `ExplicitTimeReversalWitnessOfMean A μ ρ α t₀ η δ` for a measurable set `A` with
`γ(A) = μ ∈ (0,1)`, a time `t₀ > 0` in `(section6_paperBaseTime ρ, section6_paperTopTime α ρ)`,
when `P_{t₀} 1_A` is within `section6PaperEcloseExpr ηreg ρ t₀ r δ'` in `L²` of a constant
`Φ(m)`. -/
theorem explicitTimeReversalWitness_of_zeroSlope_of_mean
    (μ α : ℝ) (hμIoo : μ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hμ : gaussianMeasure' n A = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ)
    (η ηreg : ℝ)
    (f : (Fin n → ℝ) → ℝ)
    (hf_def : f = gaussianIndicator (n := n) A)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (t₀ r δ' m : ℝ)
    (ht₀ : section6_paperBaseTime ρ < t₀ ∧ t₀ < section6_paperTopTime α ρ)
    (ht0pos : 0 < t₀)
    (gAff : (Fin n → ℝ) → ℝ)
    (hgAff01 : ∀ x, 0 ≤ gAff x ∧ gAff x ≤ 1)
    (hgAff_meas : Measurable gAff)
    (hgAff_const : gAff = fun _ : Fin n → ℝ => stdNormalCDF m)
    (hL2_aff :
      gaussianL2Distance' n (ornsteinUhlenbeck' n t₀ f) gAff ≤
        section6PaperEcloseExpr ηreg ρ t₀ r δ') :
    ExplicitTimeReversalWitnessOfMean (n := n) A μ ρ α t₀ η δ := by
  classical
  rcases n with _ | n'
  · exfalso
    have : gaussianMeasure' 0 (A := A) = 0 ∨ gaussianMeasure' 0 (A := A) = 1 := by
      classical
      have : A = (∅ : Set (Fin 0 → ℝ)) ∨ A = Set.univ := by
        classical
        let x0 : Fin 0 → ℝ := fun i => (0 : ℝ)
        have hxuniq : ∀ x : Fin 0 → ℝ, x = x0 := by
          intro x
          funext i
          exact (Fin.elim0 i)
        by_cases hx0 : x0 ∈ A
        · right
          ext x
          have : x = x0 := hxuniq x
          simp [this, hx0]
        · left
          ext x
          have : x = x0 := hxuniq x
          simp [this, hx0]
      rcases this with rfl | rfl
      · left
        simp [gaussianMeasure', MeasureTheory.measure_empty, ENNReal.toReal_zero]
      · right
        simp [gaussianMeasure', MeasureTheory.measure_univ]
    rcases this with h0 | h1
    · have hμ0 : (0 : ℝ) = μ := by simpa [h0] using hμ
      have hμ_ne_zero : μ ≠ 0 := by linarith [hμIoo.1]
      exact hμ_ne_zero hμ0.symm
    · have hμ1 : (1 : ℝ) = μ := by simpa [h1] using hμ
      have hμ_ne_one : μ ≠ 1 := by linarith [hμIoo.2]
      exact hμ_ne_one hμ1.symm
  · exact explicitTimeReversalWitness_of_zeroSlope_succ_of_mean
      (μ := μ) (α := α) ⟨hμIoo.1, hμIoo.2⟩ hα A hA hμ ρ hρ δ η ηreg
      f hf_def t₀ r δ' m ht₀ ht0pos
      gAff hgAff01 hgAff_meas hgAff_const hL2_aff

/-- `ExplicitTimeReversalWitness A ρ α t₀ η δ` for a measurable set `A` with `γ(A) = 1/2`, when
`P_{t₀} 1_A` is within `section6PaperEcloseExpr ηreg ρ t₀ r δ'` in `L²` of a constant `Φ(m)`,
with `ηreg = min η (1/4)`, `r = section6_paperR ρ`, and `δ'` bounded by
`section6_paperMomentDeltaPrimeKmin`. -/
theorem explicitTimeReversalWitness_of_zeroSlope
    (α : ℝ) (hα : 0 < α)
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hμ : gaussianMeasure' n A = 1 / 2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ)
    (η ηreg : ℝ) (hηreg_def : ηreg = min η (1 / 4 : ℝ))
    (f : (Fin n → ℝ) → ℝ)
    (hf_def : f = gaussianIndicator (n := n) A)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (t₀ r δ' Δ m : ℝ)
    (hr : section6_paperR ρ = r)
    (hΔ : section6_paperDelta α ρ δ η = Δ)
    (ht₀ : section6_paperBaseTime ρ < t₀ ∧ t₀ < section6_paperTopTime α ρ)
    (ht0pos : 0 < t₀)
    (gAff : (Fin n → ℝ) → ℝ)
    (hgAff01 : ∀ x, 0 ≤ gAff x ∧ gAff x ≤ 1)
    (hgAff_meas : Measurable gAff)
    (hgAff_const : gAff = fun _ : Fin n → ℝ => stdNormalCDF m)
    (hL2_aff :
      gaussianL2Distance' n (ornsteinUhlenbeck' n t₀ f) gAff ≤
        section6PaperEcloseExpr ηreg ρ t₀ r δ')
    (hδ'_explicit :
      δ' ≤ section6_paperMomentDeltaPrimeKmin ρ r (section6_paperBaseTime ρ) ηreg Δ) :
    ExplicitTimeReversalWitness (n := n) A ρ α t₀ η δ := by
  classical
  rcases n with _ | n'
  · exfalso
    have : gaussianMeasure' 0 (A := A) = 0 ∨ gaussianMeasure' 0 (A := A) = 1 := by
      classical
      have : A = (∅ : Set (Fin 0 → ℝ)) ∨ A = Set.univ := by
        classical
        let x0 : Fin 0 → ℝ := fun i => (0 : ℝ)
        have hxuniq : ∀ x : Fin 0 → ℝ, x = x0 := by
          intro x
          funext i
          exact Fin.elim0 i
        by_cases hx0 : x0 ∈ A
        · right
          ext x
          have : x = x0 := hxuniq x
          simp [this, hx0]
        · left
          ext x
          have : x = x0 := hxuniq x
          simp [this, hx0]
      rcases this with rfl | rfl
      · left
        simp [gaussianMeasure', MeasureTheory.measure_empty, ENNReal.toReal_zero]
      · right
        simp [gaussianMeasure', MeasureTheory.measure_univ]
    rcases this with h0 | h1
    · have hμ' := hμ
      simp [h0] at hμ'
    · have hμ' := hμ
      simp [h1] at hμ'
  · exact explicitTimeReversalWitness_of_zeroSlope_succ
      (α := α) hα A hA hμ ρ hρ δ η ηreg hηreg_def
      f hf_def t₀ r δ' Δ m hr hΔ ht₀ ht0pos
      gAff hgAff01 hgAff_meas hgAff_const hL2_aff hδ'_explicit

end

end Gaussian.RobustBorell
