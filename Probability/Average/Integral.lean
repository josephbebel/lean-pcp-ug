import Probability.Average.Lemmas
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Uniform integrals and finite averages

This file identifies integration against the uniform measure on a finite type
with `Probability.avg`, so that finite-average arguments can use measure-theoretic bounds.
-/

noncomputable section

namespace Probability

open scoped ENNReal
open MeasureTheory

/-- The integral against the uniform measure on a finite type is the average `Probability.avg`. -/
theorem uniformOn_univ_integral_eq_avg {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (f : α → ℝ) :
    ∫ x, f x ∂(ProbabilityTheory.uniformOn (Set.univ : Set α)) = Probability.avg f := by
  classical
  have hμ : ProbabilityTheory.uniformOn (Set.univ : Set α) =
      ((Fintype.card α : ENNReal)⁻¹) • Measure.count := by
    ext s hs
    rw [ProbabilityTheory.uniformOn_univ]
    simp [ENNReal.div_eq_inv_mul]
  rw [hμ, MeasureTheory.integral_smul_measure, MeasureTheory.integral_count]
  unfold Probability.avg
  rw [ENNReal.toReal_inv]
  simp [div_eq_inv_mul, mul_comm]

end Probability

