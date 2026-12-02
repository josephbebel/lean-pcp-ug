import Boolean.Noise.Stability
import Gaussian.Borell.J.Basic
import Mathlib.Tactic

/-!
# Influence witnesses from the Majority-Is-Stablest upper bound

The contrapositive of the Majority-Is-Stablest (MIST) upper bound on the Boolean cube: a
`[0,1]`-valued function whose noise stability is at least `Γ_ρ(μ) + δ` has a coordinate of
influence at least `(δ/2)² / (1 - ρ)`. The MIST bound itself, with the explicit influence
threshold `δ² / (1 - ρ)`, is taken as a hypothesis.
-/

namespace Boolean
open Gaussian

open scoped BigOperators

open Real

noncomputable section

/-- The influence threshold `τ(δ, ρ) = (δ/2)² / (1 - ρ)`: applying the MIST hypothesis with
error `δ/2`, a function with `Stab_ρ(f) ≥ Γ_ρ(μ) + δ` has some influence at least `τ(δ, ρ)`. -/
noncomputable def mistInfluenceWitnessThreshold (δ ρ : ℝ) : ℝ :=
  (δ / 2) ^ (2 : ℕ) / (1 - ρ)

/-- The threshold `δ² / (1 - ρ)`: the MIST hypothesis asserts `Stab_ρ(f) ≤ Γ_ρ(μ) + δ` when all
influences of `f` are at most some `τ ≤ δ² / (1 - ρ)`. -/
noncomputable def mistThreshold (δ ρ : ℝ) : ℝ :=
  δ ^ (2 : ℕ) / (1 - ρ)

/-- **Contrapositive influence witness** (Boolean cube MIST).

Assume the MIST upper bound `mistUpperBound`: every `[0,1]`-valued `f` all of whose influences
are at most `τ ≤ δ² / (1 - ρ)` (with `τ, δ > 0`, `0 < ρ < 1`) has
`Stab_ρ(f) ≤ Γ_ρ(E f) + δ`. This explicit threshold is part of the assumption, a strong universal
statement that is not proved here. Then a `[0,1]`-valued `f` with
`Stab_ρ(f) ≥ Γ_ρ(μ) + δ`, `μ = E f`, has a coordinate of influence at least `(δ/2)² / (1 - ρ)`.

The hypothesis is applied with error `δ/2`, which turns `≥` into a strict inequality. -/
theorem exists_booleanInfluence_ge_of_booleanNoiseStability_ge_borelGamma_add_of_mistUpperBound
    (mistUpperBound :
      ∀ (n : ℕ) (f : BooleanCube n → ℝ)
        (_h_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
        (τ δ ρ : ℝ), 0 < τ → 0 < δ → (0 < ρ ∧ ρ < 1) →
        (∀ i : Fin n, booleanInfluence f i ≤ τ) →
        τ ≤ mistThreshold δ ρ →
        booleanNoiseStability ρ f ≤ borelGamma ρ (booleanMean f) + δ)
    (n : ℕ) (f : BooleanCube n → ℝ)
    (h_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (μ δ ρ : ℝ)
    (hμ : μ = booleanMean f)
    (hδ : 0 < δ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (h_stab : booleanNoiseStability ρ f ≥ borelGamma ρ μ + δ) :
    ∃ i : Fin n, booleanInfluence f i ≥ mistInfluenceWitnessThreshold δ ρ := by
  classical
  have hδ2 : 0 < δ / 2 := by linarith
  have hμ' : booleanMean f = μ := hμ.symm
  set τ : ℝ := mistInfluenceWitnessThreshold δ ρ with hτ_def
  have hτ_pos : 0 < τ := by
    -- `τ = (δ/2)^2 / (1-ρ)` and `0 < ρ < 1`.
    rw [hτ_def, mistInfluenceWitnessThreshold]
    exact div_pos (pow_pos hδ2 2) (sub_pos.mpr hρ.2)
  have h_stab_gt : borelGamma ρ μ + δ / 2 < booleanNoiseStability ρ f := by
    have : borelGamma ρ μ + δ / 2 < borelGamma ρ μ + δ := by linarith
    exact lt_of_lt_of_le this h_stab
  by_contra h
  have h_low_inf : ∀ i : Fin n, booleanInfluence f i ≤ τ := by
    intro i
    have hi : ¬ τ ≤ booleanInfluence f i := by
      intro hi
      exact h ⟨i, hi⟩
    exact le_of_lt (lt_of_not_ge hi)
  have h_threshold : τ ≤ mistThreshold (δ / 2) ρ := by
    simp [hτ_def, mistInfluenceWitnessThreshold, mistThreshold]
  have h_upper : booleanNoiseStability ρ f ≤ borelGamma ρ (booleanMean f) + δ / 2 :=
    mistUpperBound n f h_range τ (δ / 2) ρ hτ_pos hδ2 hρ h_low_inf h_threshold
  have h_upper' : booleanNoiseStability ρ f ≤ borelGamma ρ μ + δ / 2 := by
    simpa [hμ'] using h_upper
  exact (not_lt_of_ge h_upper') h_stab_gt

end

end Boolean
