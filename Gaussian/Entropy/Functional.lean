import Gaussian.Entropy.Tensorization

/-!
# Entropy tensorization in terms of the entropy functional

The entropy functional `Ent_μ(f) = ∫ f log f - (∫ f) log (∫ f)`, and the reduction of the
propositions in `Gaussian.Entropy.ChainRule` and `Gaussian.Entropy.Tensorization` to two
analytic inputs, both taken as hypotheses:

1. integrability of the chain-rule integrands, which with Fubini gives the chain rule
   (`productEntropyChainRuleRightGeneric_of_integrable`);
2. convexity of the entropy functional under averaging, which gives the marginal entropy bound
   (`productMarginalEntropyBoundLeftGeneric_of_convexAverage`).

Neither input is proved here for arbitrary measurable functions.
-/

namespace Gaussian

open _root_.MeasureTheory

noncomputable section

/-- The entropy `∫ f log f - (∫ f) log (∫ f)` of `f` with respect to `μ`. -/
def entropyFunctionalGeneric
    {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) : ℝ :=
  ∫ x, f x * Real.log (f x) ∂μ -
    (∫ x, f x ∂μ) * Real.log (∫ x, f x ∂μ)

lemma productMarginalEntropyRight_eq_entropyFunctional
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (F : α × β → ℝ) :
    productMarginalEntropyRightGeneric μ ν F =
      entropyFunctionalGeneric μ (productMarginalRightGeneric ν F) := by
  rfl

lemma productEntropyLeftSection_eq_entropyFunctional
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (F : α × β → ℝ) (y : β) :
    productEntropyLeftSectionGeneric μ F y =
      entropyFunctionalGeneric μ (fun x => F (x, y)) := by
  rfl

/-- Convexity of the entropy functional under averaging: for every positive measurable `F` on
`α × β`, the entropy of the right marginal `x ↦ ∫ F(x, y) dν(y)` is at most
`∫ Ent_μ(F(·, y)) dν(y)`. This is a universal claim over all positive measurable `F`, used as a
hypothesis. -/
def EntropyFunctionalConvexAverageGeneric
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) : Prop :=
  ∀ (F : α × β → ℝ),
    (∀ p, 0 < F p) →
    Measurable F →
    entropyFunctionalGeneric μ (productMarginalRightGeneric ν F) ≤
      ∫ y, entropyFunctionalGeneric μ (fun x => F (x, y)) ∂ν

/-- The integrability proposition `ProductEntropyChainRuleRightIntegrabilityGeneric` and the
chain rule under integrability hypotheses give the unconditional chain rule. -/
theorem productEntropyChainRuleRightGeneric_of_integrable
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    (hint : ProductEntropyChainRuleRightIntegrabilityGeneric μ ν)
    (hchain : ProductEntropyChainRuleRightIntegrableGeneric μ ν) :
    ProductEntropyChainRuleRightGeneric μ ν := by
  intro F hFpos hFmeas
  rcases hint F hFpos hFmeas with ⟨hF_int, hFlog_int, hmarglog_int⟩
  exact hchain F hFpos hFmeas hF_int hFlog_int hmarglog_int

/-- Convexity of the entropy functional under averaging is the marginal entropy bound
`ProductMarginalEntropyBoundLeftGeneric`, rewritten in terms of `entropyFunctionalGeneric`. -/
theorem productMarginalEntropyBoundLeftGeneric_of_convexAverage
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    (hconv : EntropyFunctionalConvexAverageGeneric μ ν) :
    ProductMarginalEntropyBoundLeftGeneric μ ν := by
  intro F hFpos hFmeas
  simpa [productMarginalEntropyRight_eq_entropyFunctional,
    productEntropyLeftSection_eq_entropyFunctional] using hconv F hFpos hFmeas

end

end Gaussian
