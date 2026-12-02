import Gaussian.Entropy.KL
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Joint convexity of relative entropy from the log-sum inequality

Reduces joint convexity of relative entropy under averaging
(`RelativeEntropyJointConvexAverageIntegrableGeneric`) to the integrated log-sum inequality
`(∫ f) log (∫ f / ∫ g) ≤ ∫ f log (f/g)` on the averaging space, together with integrability of
the relative-entropy integrands, which makes Fubini applicable.
-/

namespace Gaussian

open _root_.MeasureTheory

noncomputable section

/-- The integrated log-sum inequality on a probability space `ν`: for positive measurable `f, g`
with `f`, `g` and `f log (f/g)` integrable, `(∫ f) log (∫ f / ∫ g) ≤ ∫ f log (f/g)`. -/
def relativeEntropyPointwiseAverageGeneric
    {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν] : Prop :=
  ∀ (f g : β → ℝ),
    (∀ y, 0 < f y) →
    (∀ y, 0 < g y) →
    Measurable f →
    Measurable g →
    Integrable f ν →
    Integrable g ν →
    Integrable (fun y => f y * Real.log (f y / g y)) ν →
    (∫ y, f y ∂ν) * Real.log ((∫ y, f y ∂ν) / (∫ y, g y ∂ν)) ≤
      ∫ y, f y * Real.log (f y / g y) ∂ν

/-- The relative-entropy integrand `F(y, x) log (F(y, x)/G(y, x))` at `p = (x, y)`. -/
def relativeEntropyProdIntegrandGeneric
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (F G : β → α → ℝ) (p : α × β) : ℝ :=
  F p.2 p.1 * Real.log (F p.2 p.1 / G p.2 p.1)

/-- The relative-entropy integrand of the averages:
`(∫ F(y, x) dν(y)) log ((∫ F(y, x) dν(y)) / (∫ G(y, x) dν(y)))`. -/
def relativeEntropyAveragedIntegrandGeneric
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) (F G : β → α → ℝ) (x : α) : ℝ :=
  (∫ y, F y x ∂ν) * Real.log ((∫ y, F y x ∂ν) / (∫ y, G y x ∂ν))

/-- The proposition that for all positive measurable `F, G` with integrable sections, the
relative-entropy integrands are integrable: in `y` for each `x`, the averaged integrand on `μ`,
and the product integrand on `μ.prod ν`. This is a strong universal claim, used as a
hypothesis; it fails in general, since `F log (F/G)` need not be integrable for bounded `F` and
integrable `G`. -/
def RelativeEntropyJointConvexAverageLogSumGeneric
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : Prop :=
  ∀ (F G : β → α → ℝ),
    (∀ y x, 0 < F y x) →
    (∀ y x, 0 < G y x) →
    Measurable (Function.uncurry F) →
    Measurable (Function.uncurry G) →
    (∀ y, Integrable (F y) μ) →
    (∀ y, Integrable (G y) μ) →
    (∀ x, Integrable (fun y => F y x) ν) →
    (∀ x, Integrable (fun y => G y x) ν) →
    (∀ x, Integrable (fun y => relativeEntropyProdIntegrandGeneric F G (x, y)) ν) ∧
    Integrable (relativeEntropyAveragedIntegrandGeneric ν F G) μ ∧
    Integrable (relativeEntropyProdIntegrandGeneric F G) (μ.prod ν)

/-- The integrated log-sum inequality and the integrability proposition
`RelativeEntropyJointConvexAverageLogSumGeneric` imply joint convexity of relative entropy
under averaging. -/
theorem relativeEntropyJointConvexAverageIntegrableGeneric_of_logSum
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hpt : relativeEntropyPointwiseAverageGeneric ν)
    (hdata : RelativeEntropyJointConvexAverageLogSumGeneric μ ν) :
    RelativeEntropyJointConvexAverageIntegrableGeneric μ ν := by
  intro F G hFpos hGpos hFmeas hGmeas hFint hGint hFavg hGavg havgF havgG
  have hF_sec_meas : ∀ x, Measurable (fun y => F y x) := by
    intro x
    change Measurable (Function.uncurry F ∘ fun y => (y, x))
    exact hFmeas.comp (measurable_prodMk_right (y := x))
  have hG_sec_meas : ∀ x, Measurable (fun y => G y x) := by
    intro x
    change Measurable (Function.uncurry G ∘ fun y => (y, x))
    exact hGmeas.comp (measurable_prodMk_right (y := x))
  rcases hdata F G hFpos hGpos hFmeas hGmeas hFint hGint hFavg hGavg with
    ⟨hprod_sec, havgInt, hprodInt⟩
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
