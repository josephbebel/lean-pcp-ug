import Gaussian.Entropy.ChainRule

/-!
# Entropy tensorization from the chain rule

Entropy tensorization on a product measure follows from the chain rule together with the bound
of the marginal entropy by the averaged section entropies
(`productEntropyTensorizationGeneric_of_chainRuleRight`).
-/

namespace Gaussian

open _root_.MeasureTheory

noncomputable section

/-- The marginal entropy bound for `μ.prod ν`: for every positive measurable `F`, the entropy
of the right marginal `x ↦ ∫ F(x, y) dν(y)` is at most the average `∫ Ent_μ(F(·, y)) dν(y)` of
the left-section entropies (a Jensen-type inequality). This is a universal claim over all
positive measurable `F`, used as a hypothesis. -/
def ProductMarginalEntropyBoundLeftGeneric
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) : Prop :=
  ∀ (F : α × β → ℝ),
    (∀ p, 0 < F p) →
    Measurable F →
    productMarginalEntropyRightGeneric μ ν F ≤
      ∫ y, productEntropyLeftSectionGeneric μ F y ∂ν

/-- The chain rule and the marginal entropy bound together give entropy tensorization for
`μ.prod ν`. -/
theorem productEntropyTensorizationGeneric_of_chainRuleRight
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    (hchain : ProductEntropyChainRuleRightGeneric μ ν)
    (hmarg : ProductMarginalEntropyBoundLeftGeneric μ ν) :
    ProductEntropyTensorizationGeneric μ ν := by
  intro F hFpos hFmeas
  rw [hchain F hFpos hFmeas]
  have hm := hmarg F hFpos hFmeas
  linarith

end

end Gaussian
