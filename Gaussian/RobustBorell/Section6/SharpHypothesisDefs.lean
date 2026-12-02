import Gaussian.RobustBorell.Section6.SymmDiffSharpCore

/-!
# The sharp Section 6 symmetric-difference hypothesis

The proposition `Section6SharpSymmDiffHypothesis f ρ δ r`: for every `t ∈ (0,1)`,
`Section6SharpSymmDiffConclusion f ρ δ r t` holds. Section 6 refers to Section 6 ("Optimal
dependence on `ρ`") of Mossel–Neeman, *Robust optimality of Gaussian noise stability*.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

/-- For every `t ∈ (0,1)` and every halfspace `B = {x | ⟪a, x⟫ ≥ b}`,
`∫_{(0,1]} γ({f > u} △ B) du ≤ section6Eta ρ δ r t f ^ 2`. By the layer-cake formula the left
side is the Gaussian `L¹` distance from a `[0,1]`-valued `f` to `1_B`. Since the bound is required
for every halfspace, including `B = ∅` and `B = ℝⁿ`, it can hold only when
`section6Eta ρ δ r t f ^ 2 ≥ 1/2`. -/
abbrev Section6SharpSymmDiffHypothesis
    (f : (Fin n → ℝ) → ℝ) (ρ δ r : ℝ) : Prop :=
  ∀ t ∈ Set.Ioo (0 : ℝ) 1,
    Section6SharpSymmDiffConclusion (n := n) f ρ δ r t

end Gaussian.RobustBorell
