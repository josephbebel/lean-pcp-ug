import Probability.FDist.Pi.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Finite distributions as Mathlib measures

This file connects the finite distributions `FDist` used in the parallel-repetition proofs to
Mathlib's probability measures. `toPMF` and `toMeasure` send `μ` to the probability mass function
and measure with the same point masses; the lemmas identify singletons, finite events, products
(`FDist.pi` becomes `Measure.pi`) and integrals (`∫ f ∂μ = ∑ ω, μ(ω) f(ω)`) on both sides.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

open MeasureTheory

/-- The probability mass function associated with a finite distribution. -/
def toPMF {Ω : Type*} [Fintype Ω] (μ : FDist Ω) : PMF Ω :=
  PMF.ofFintype (fun ω => ENNReal.ofNNReal (μ.p ω)) (by
    rw [← ENNReal.coe_one]
    simpa only [ENNReal.ofNNReal_finsetSum] using
      congrArg (fun x : NNReal => (x : ENNReal)) μ.mass_one)

/-- The Mathlib measure associated with a finite distribution. -/
def toMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] (μ : FDist Ω) : Measure Ω :=
  (toPMF μ).toMeasure

/-- The measure of a finite distribution is a probability measure. -/
instance toMeasure_isProbability {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    (μ : FDist Ω) : IsProbabilityMeasure (toMeasure μ) := by
  dsimp [toMeasure]
  infer_instance

theorem toMeasure_singleton {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : FDist Ω) (ω : Ω) :
    toMeasure μ {ω} = ENNReal.ofNNReal (μ.p ω) := by
  exact PMF.toMeasure_apply_singleton (toPMF μ) ω (measurableSet_singleton _)

theorem toMeasure_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)]
    (κ : ∀ i, FDist (α i)) :
    toMeasure (FDist.pi κ) = Measure.pi (fun i => toMeasure (κ i)) := by
  apply Measure.ext_of_singleton
  intro f
  rw [toMeasure_singleton, Measure.pi_singleton]
  simp [FDist.pi_apply, toMeasure_singleton, ENNReal.ofNNReal_finsetProd]

theorem toMeasure_event {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω]
    (μ : FDist Ω) (E : Ω → Prop) [DecidablePred E] :
    (μ.probNNReal E : ENNReal) = (toMeasure μ) {ω | E ω} := by
  classical
  change (μ.probNNReal E : ENNReal) = (toPMF μ).toMeasure {ω | E ω}
  rw [PMF.toMeasure_apply_fintype]
  unfold FDist.probNNReal
  rw [ENNReal.ofNNReal_finsetSum]
  simp only [toPMF, Set.indicator]
  refine Finset.sum_congr rfl ?_
  intro x _hx
  by_cases h : E x <;> simp [h]

theorem prob_eq_toMeasure_real {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω]
    (μ : FDist Ω) (E : Ω → Prop) [DecidablePred E] :
    μ.prob E = (toMeasure μ).real {ω | E ω} := by
  rw [FDist.prob, measureReal_def, ← toMeasure_event μ E]
  simp

theorem integral_toMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω]
    (μ : FDist Ω) (f : Ω → ℝ) :
    ∫ ω, f ω ∂toMeasure μ = ∑ ω, (μ.p ω : ℝ) * f ω := by
  simpa [toMeasure, toPMF] using PMF.integral_eq_sum (toPMF μ) f

end FDist

end

end Probability
