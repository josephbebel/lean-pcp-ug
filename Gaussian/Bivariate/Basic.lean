import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Continuity of Gaussian-type expressions

Continuity of `C * exp(-P v / c)` for continuous `P`, the shape of the Gaussian densities
used in this component.
-/

namespace Gaussian
/-- `v ↦ C * exp(-P(v) / c)` is continuous when `P` is. This is the shape of the Gaussian-type
densities: a constant times the exponential of a negative polynomial. -/
lemma continuous_const_mul_exp_neg_div_const {α : Type*} [TopologicalSpace α]
    (C c : ℝ) (P : α → ℝ) (hP : Continuous P) :
    Continuous (fun v => C * Real.exp (-(P v) / c)) := by
  apply Continuous.mul
  · exact continuous_const
  · exact Real.continuous_exp.comp (hP.neg.div_const c)
end Gaussian
