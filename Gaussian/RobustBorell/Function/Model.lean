import Gaussian.RobustBorell.CdfAffine.Defs
import Gaussian.Measure.L1Distance

/-!
# The closed Borell model family

This module defines `IsBorellTexModel`, the Gaussian `L¹`-closure of the finite-slope models
`x ↦ Φ(⟪a, x⟫)` (`cdfAffine a 0`), the target family of the one-function robust Borell theorem.
The quantitative results are in `Gaussian.RobustBorell.Function.ClosedModel`.
-/

namespace Gaussian.RobustBorell

namespace OneFunc

open scoped BigOperators

noncomputable section

/-- `g` lies in the Gaussian `L¹`-closure of the models `x ↦ Φ(⟪a, x⟫)`: for every `τ > 0`
there is `a` with `‖g - cdfAffine a 0‖_{L¹(γ)} ≤ τ`. This is the target family of the
one-function robust Borell theorem; it contains the indicators of half-spaces through the origin
(`isBorellTexModel_gaussianHalfspaceIndicator_zero`). -/
def IsBorellTexModel (n : ℕ) (g : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃τ : ℝ⦄, 0 < τ →
    ∃ a : Fin n → ℝ,
      gaussianL1Distance' n g (cdfAffine (n := n) a 0) ≤ τ

lemma isBorellTexModel_cdfAffine
    {n : ℕ} (a : Fin n → ℝ) :
    IsBorellTexModel n (cdfAffine (n := n) a 0) := by
  intro τ hτ
  refine ⟨a, ?_⟩
  simp [gaussianL1Distance']
  linarith

end

end OneFunc

end Gaussian.RobustBorell
