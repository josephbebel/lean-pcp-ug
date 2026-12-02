import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Entropy chain rule on product measures

The entropy `Ent_μ(F) = ∫ F log F - (∫ F) log (∫ F)` of a function on a product space
`α × β`, its section and marginal entropies, the propositions expressing tensorization and the
chain rule, and a proof of the chain rule
`Ent_{μ⊗ν}(F) = ∫ Ent_ν(F(x, ·)) dμ(x) + Ent_μ(x ↦ ∫ F(x, y) dν(y))` for positive
`F` under the integrability hypotheses that make Fubini applicable
(`productEntropyChainRuleRightIntegrableGeneric_theorem`).
-/

namespace Gaussian

open _root_.MeasureTheory

noncomputable section

/-- The entropy `∫ F log F - (∫ F) log (∫ F)` of `F` with respect to the product measure
`μ.prod ν`. -/
def productEntropyGeneric
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (F : α × β → ℝ) : ℝ :=
  ∫ p, F p * Real.log (F p) ∂(μ.prod ν) -
    (∫ p, F p ∂(μ.prod ν)) * Real.log (∫ p, F p ∂(μ.prod ν))

/-- The entropy of the section `x ↦ F (x, y)` with respect to `μ`, for fixed `y`. -/
def productEntropyLeftSectionGeneric
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (F : α × β → ℝ) (y : β) : ℝ :=
  ∫ x, F (x, y) * Real.log (F (x, y)) ∂μ -
    (∫ x, F (x, y) ∂μ) * Real.log (∫ x, F (x, y) ∂μ)

/-- The entropy of the section `y ↦ F (x, y)` with respect to `ν`, for fixed `x`. -/
def productEntropyRightSectionGeneric
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) (F : α × β → ℝ) (x : α) : ℝ :=
  ∫ y, F (x, y) * Real.log (F (x, y)) ∂ν -
    (∫ y, F (x, y) ∂ν) * Real.log (∫ y, F (x, y) ∂ν)

/-- The right marginal `x ↦ ∫ F (x, y) dν(y)` of a function on `α × β`. -/
def productMarginalRightGeneric
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) (F : α × β → ℝ) (x : α) : ℝ :=
  ∫ y, F (x, y) ∂ν

/-- The entropy, with respect to `μ`, of the right marginal `x ↦ ∫ F (x, y) dν(y)`. -/
def productMarginalEntropyRightGeneric
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (F : α × β → ℝ) : ℝ :=
  ∫ x, productMarginalRightGeneric ν F x * Real.log (productMarginalRightGeneric ν F x) ∂μ -
    (∫ x, productMarginalRightGeneric ν F x ∂μ) *
      Real.log (∫ x, productMarginalRightGeneric ν F x ∂μ)

/-- Entropy tensorization for `μ.prod ν`: for every positive measurable `F`,
`Ent_{μ⊗ν}(F)` is at most the sum of the averaged section entropies
`∫ Ent_μ(F(·, y)) dν(y) + ∫ Ent_ν(F(x, ·)) dμ(x)`. This is a universal claim over all positive
measurable `F`, with no integrability assumption; it is used as a hypothesis. -/
def ProductEntropyTensorizationGeneric
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) : Prop :=
  ∀ (F : α × β → ℝ),
    (∀ p, 0 < F p) →
    Measurable F →
    productEntropyGeneric μ ν F ≤
      ∫ y, productEntropyLeftSectionGeneric μ F y ∂ν +
      ∫ x, productEntropyRightSectionGeneric ν F x ∂μ

/-- The entropy chain rule for `μ.prod ν`: for every positive measurable `F`,
`Ent_{μ⊗ν}(F) = ∫ Ent_ν(F(x, ·)) dμ(x) + Ent_μ(x ↦ ∫ F(x, y) dν(y))`. This is a universal claim
over all positive measurable `F`, with no integrability assumption; it is used as a
hypothesis. -/
def ProductEntropyChainRuleRightGeneric
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) : Prop :=
  ∀ (F : α × β → ℝ),
    (∀ p, 0 < F p) →
    Measurable F →
    productEntropyGeneric μ ν F =
      ∫ x, productEntropyRightSectionGeneric ν F x ∂μ +
      productMarginalEntropyRightGeneric μ ν F

/-- The proposition that every positive measurable `F` on `α × β` satisfies the integrability
conditions of the chain rule: `F` and `F log F` are integrable for `μ.prod ν`, and `m log m` is
integrable for `μ`, where `m` is the right marginal. This is a strong universal claim, used as a
hypothesis; it fails for standard Gaussian `μ, ν` (take `F` positive and not integrable). -/
def ProductEntropyChainRuleRightIntegrabilityGeneric
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) : Prop :=
  ∀ (F : α × β → ℝ),
    (∀ p, 0 < F p) →
    Measurable F →
    Integrable F (μ.prod ν) ∧
    Integrable (fun p => F p * Real.log (F p)) (μ.prod ν) ∧
    Integrable (fun x => productMarginalRightGeneric ν F x * Real.log (productMarginalRightGeneric ν F x)) μ

/-- The entropy chain rule for `μ.prod ν`, restricted to positive measurable `F` with `F` and
`F log F` integrable for `μ.prod ν` and `m log m` integrable for `μ`, where `m` is the right
marginal. Proved for s-finite measures in
`productEntropyChainRuleRightIntegrableGeneric_theorem`. -/
def ProductEntropyChainRuleRightIntegrableGeneric
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) : Prop :=
  ∀ (F : α × β → ℝ),
    (∀ p, 0 < F p) →
    Measurable F →
    Integrable F (μ.prod ν) →
    Integrable (fun p => F p * Real.log (F p)) (μ.prod ν) →
    Integrable (fun x => productMarginalRightGeneric ν F x * Real.log (productMarginalRightGeneric ν F x)) μ →
    productEntropyGeneric μ ν F =
      ∫ x, productEntropyRightSectionGeneric ν F x ∂μ +
      productMarginalEntropyRightGeneric μ ν F

/-- The entropy chain rule holds, under its integrability hypotheses, for all s-finite `μ`
and `ν`: `Ent_{μ⊗ν}(F) = ∫ Ent_ν(F(x, ·)) dμ(x) + Ent_μ(x ↦ ∫ F(x, y) dν(y))`. -/
theorem productEntropyChainRuleRightIntegrableGeneric_theorem
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] :
    ProductEntropyChainRuleRightIntegrableGeneric μ ν := by
  intro F hFpos hFmeas hF_int hFlog_int hmarglog_int
  simp only [productEntropyGeneric, productMarginalEntropyRightGeneric, productEntropyRightSectionGeneric]
  have hA :
      Integrable (fun x => ∫ y, F (x, y) * Real.log (F (x, y)) ∂ν) μ :=
    hFlog_int.integral_prod_left
  have hB :
      Integrable (fun x => (∫ y, F (x, y) ∂ν) * Real.log (∫ y, F (x, y) ∂ν)) μ :=
    hmarglog_int
  have hprodF :
      ∫ x, ∫ y, F (x, y) ∂ν ∂μ = ∫ p, F p ∂(μ.prod ν) := by
    simpa [MeasureTheory.integral_prod] using
      (MeasureTheory.integral_prod (μ := μ) (ν := ν) (f := F) hF_int).symm
  have hprodFlog :
      ∫ x, ∫ y, F (x, y) * Real.log (F (x, y)) ∂ν ∂μ =
        ∫ p, F p * Real.log (F p) ∂(μ.prod ν) := by
    simpa [MeasureTheory.integral_prod] using
      (MeasureTheory.integral_prod (μ := μ) (ν := ν)
        (f := fun p : α × β => F p * Real.log (F p)) hFlog_int).symm
  rw [MeasureTheory.integral_sub hA hB]
  simp [productMarginalRightGeneric]
  ring_nf
  rw [hprodFlog, hprodF]

end

end Gaussian
