import Gaussian.Entropy.LogSum

/-!
# Joint convexity of relative entropy under weaker hypotheses

A version of `relativeEntropyJointConvexAverageIntegrableGeneric_of_logSum` whose integrability
proposition assumes only that the functions `y ↦ F(y, x)` and `y ↦ G(y, x)` are
`ν`-integrable for each `x`, and not that `x ↦ F(y, x)` and `x ↦ G(y, x)` are `μ`-integrable.
-/

namespace Gaussian

open _root_.MeasureTheory

noncomputable section

/-- The proposition that for all positive measurable `F, G` whose sections `y ↦ F(y, x)` and
`y ↦ G(y, x)` are integrable, the relative-entropy integrands are integrable: in `y` for each
`x`, the averaged integrand on `μ`, and the product integrand on `μ.prod ν`. This is a strong
universal claim, used as a hypothesis; it fails in general, since `F log (F/G)` need not be
integrable for bounded `F` and integrable `G`. -/
def RelativeEntropyJointConvexAverageLogSumMinimalGeneric
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : Prop :=
  ∀ (F G : β → α → ℝ),
    (∀ y x, 0 < F y x) →
    (∀ y x, 0 < G y x) →
    Measurable (Function.uncurry F) →
    Measurable (Function.uncurry G) →
    (∀ x, Integrable (fun y => F y x) ν) →
    (∀ x, Integrable (fun y => G y x) ν) →
    (∀ x, Integrable (fun y => relativeEntropyProdIntegrandGeneric F G (x, y)) ν) ∧
    Integrable (relativeEntropyAveragedIntegrandGeneric ν F G) μ ∧
    Integrable (relativeEntropyProdIntegrandGeneric F G) (μ.prod ν)

/-- Joint convexity of relative entropy under averaging follows from the integrated log-sum
inequality and `RelativeEntropyJointConvexAverageLogSumMinimalGeneric`. -/
theorem relativeEntropyJointConvexAverageIntegrableGeneric_of_logSumMinimal
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hpt : relativeEntropyPointwiseAverageGeneric ν)
    (hdata : RelativeEntropyJointConvexAverageLogSumMinimalGeneric μ ν) :
    RelativeEntropyJointConvexAverageIntegrableGeneric μ ν := by
  intro F G hFpos hGpos hFmeas hGmeas _hFint _hGint hFavg hGavg havgF havgG
  rcases hdata F G hFpos hGpos hFmeas hGmeas hFavg hGavg with
    ⟨hprod_sec, havgInt, hprodInt⟩
  have hF_sec_meas : ∀ x, Measurable (fun y => F y x) := by
    intro x
    change Measurable (Function.uncurry F ∘ fun y => (y, x))
    exact hFmeas.comp (measurable_prodMk_right (y := x))
  have hG_sec_meas : ∀ x, Measurable (fun y => G y x) := by
    intro x
    change Measurable (Function.uncurry G ∘ fun y => (y, x))
    exact hGmeas.comp (measurable_prodMk_right (y := x))
  have hpoint : ∀ x,
      relativeEntropyAveragedIntegrandGeneric ν F G x ≤
        ∫ y, relativeEntropyProdIntegrandGeneric F G (x, y) ∂ν := by
    intro x
    exact
      hpt (fun y => F y x) (fun y => G y x) (hFpos · x) (hGpos · x)
        (hF_sec_meas x) (hG_sec_meas x)
        (hFavg x) (hGavg x) (hprod_sec x)
  have hmono :
      ∫ x, relativeEntropyAveragedIntegrandGeneric ν F G x ∂μ ≤
        ∫ x, ∫ y, relativeEntropyProdIntegrandGeneric F G (x, y) ∂ν ∂μ := by
    exact
      integral_mono_ae havgInt (hprodInt.integral_prod_left)
        (Filter.Eventually.of_forall hpoint)
  calc
    relativeEntropyGeneric μ (fun x => ∫ y, F y x ∂ν) (fun x => ∫ y, G y x ∂ν)
        = ∫ x, relativeEntropyAveragedIntegrandGeneric ν F G x ∂μ := by
            rfl
    _ ≤ ∫ x, ∫ y, relativeEntropyProdIntegrandGeneric F G (x, y) ∂ν ∂μ := hmono
    _ = ∫ y, relativeEntropyGeneric μ (F y) (G y) ∂ν := by
          calc
            ∫ x, ∫ y, relativeEntropyProdIntegrandGeneric F G (x, y) ∂ν ∂μ
                = ∫ p, relativeEntropyProdIntegrandGeneric F G p ∂(μ.prod ν) := by
                    symm
                    simpa [MeasureTheory.integral_prod] using
                      (MeasureTheory.integral_prod (μ := μ) (ν := ν)
                        (f := relativeEntropyProdIntegrandGeneric F G) hprodInt)
            _ = ∫ y, ∫ x, relativeEntropyProdIntegrandGeneric F G (x, y) ∂μ ∂ν := by
                    simpa [MeasureTheory.integral_prod] using
                      (MeasureTheory.integral_prod_symm (μ := μ) (ν := ν)
                        (f := relativeEntropyProdIntegrandGeneric F G) hprodInt)
            _ = ∫ y, relativeEntropyGeneric μ (F y) (G y) ∂ν := by
                    rfl

end

end Gaussian
