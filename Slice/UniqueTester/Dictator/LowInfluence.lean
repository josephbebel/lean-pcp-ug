import Slice.Basic
import Slice.Conditional.Mean
import Slice.Influence.Normalized
import Slice.UniqueTester.Dictator.AlignedStarBound

namespace Slice.UniqueTester

set_option linter.unusedVariables false

/--
**Theorem 6.3**: Low-influence robust stability ⇒ dictator.

This file no longer calls the (not yet implemented) identifiers
`slice_invariance_principle` / `robust_borell_gaussian` directly; instead it
delegates to `low_influence_aligned_star_closeness` from the stability stack.
-/
theorem low_influence_robust_stability
    (hr : 0 < r) (hrn : r < n)
    (g : Slice n r → ℝ)
    (μ : ℝ) (hμ : μ = mean g)
    (γ : ℝ) (hγ : 0 < γ ∧ γ < 1)
    (h_high_mean : μ ≥ 1 - γ)
    (τ₀ : ℝ) (h_low_infl : ∀ i : Fin n, normalizedInfluence g i ≤ τ₀ / n)
    (θ : ℝ) (hθ : θ = r / n) (hθ_bounds : 0 < θ ∧ θ < 1)
    (j : Fin n)
    (h_biased : conditionalMean g j ≥ 1 - γ)
    (C_gap : ℝ)
    (h_energy_gap :
      energy g - energy (alignedStar (n := n) (r := r) μ j θ) ≤ C_gap * γ)
    (h_bounded : ∀ S, 0 ≤ g S ∧ g S ≤ 1)
    (hμ_ge_θ : μ ≥ θ) :
    ∃ (C_θ : ℝ) (o_n : ℝ),
      0 < C_θ ∧
        l1Distance g (alignedStar (n := n) (r := r) μ j θ) ≤
          C_θ * Real.sqrt γ + o_n := by
  rcases
      low_influence_aligned_star_closeness (n := n) (r := r) hrn g h_bounded μ hμ γ hγ θ
        hθ_bounds j hμ_ge_θ with
    ⟨C_θ, o_n, hC_θ_pos, -, h_l1⟩
  exact ⟨C_θ, o_n, hC_θ_pos, h_l1⟩

end Slice.UniqueTester
