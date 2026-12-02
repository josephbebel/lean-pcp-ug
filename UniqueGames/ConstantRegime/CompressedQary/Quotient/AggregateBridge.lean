import UniqueGames.ConstantRegime.CompressedQary.Quotient.CompatibleEdgeMass

/-!
# Generic aggregate Fubini bridge for sampled (base × local-randomness) edges

A sampled edge type `E ≃ (Base × Local₁) × Local₂` carries a weight that factors as
`w_E(b, ω) = w_B(b) · k(b, ω)` with the local-randomness kernel summing to one, `∑_ω k(b, ω) = 1`.
When a per-edge real value `val(b, ω)` depends only on the base `b` (i.e. `val(b, ω) = L(b)` — the
case for a folded local cross-acceptance, whose tables are functions of the base patch only), the
weighted edge average collapses to the base-weighted average of `L`:

  `∑_b ∑_ω w_B(b) · k(b, ω) · val(b, ω) = ∑_b w_B(b) · L(b)`.

This is the **aggregate** replacement for the (generally false) *pointwise* bound
`𝟙[Sat(e)] ≤ localValue(e)`: a single sampled edge accepting does not bound an average, but the
weighted average of the sampled satisfied indicator **equals** the base-weighted local cross-value.

This file states only the game-agnostic finite-sum identity; the per-component instantiations supply
the `equivProd` reindexing and the definitional `val(b, ω) = L(b)` / `L(b) = crossAcceptance(b)`
facts.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/--
**Aggregate Fubini bridge (fixed-on-base local value).**  If the per-edge value `val b ω` depends
only on the base `b` (`hval`) and the local kernel sums to one (`hk`), the base×local weighted sum
collapses to the base-weighted sum of the per-base value `L`.
-/
theorem aggregate_fixedBase_eq_baseWeighted
    {Base Local : Type*} [Fintype Base] [Fintype Local]
    (wB : Base → ℝ) (k : Base → Local → ℝ)
    (hk : ∀ b, (∑ ω : Local, k b ω) = 1)
    (L : Base → ℝ) (val : Base → Local → ℝ)
    (hval : ∀ b ω, val b ω = L b) :
    (∑ b : Base, ∑ ω : Local, wB b * k b ω * val b ω) = ∑ b : Base, wB b * L b := by
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have : ∀ ω : Local, wB b * k b ω * val b ω = (wB b * L b) * k b ω := by
    intro ω; rw [hval]; ring
  rw [Finset.sum_congr rfl (fun ω _ => this ω), ← Finset.mul_sum, hk, mul_one]

end

end UniqueGames.ConstantRegime
