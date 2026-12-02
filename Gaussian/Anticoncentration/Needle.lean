import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convex.Segment
import Gaussian.Measure.Basic

/-!
# Affine Gaussian needles

An affine parametrization of a line segment and measurability of its map.
-/


open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

namespace Gaussian

namespace NeedleLocalization

/-!
## Needles

We model a "needle" as an affine map `ℝ → ℝⁿ` together with an interval `[a,b]` on the source.

In the final localization lemma, a multivariate inequality will be reduced to checking it for
pushforward measures supported on such needles, equipped with an additional log-concave weight.
-/

structure Needle (n : ℕ) where
  /-- Base point of the affine line. -/
  x0 : (Fin n → ℝ)
  /-- Direction of the affine line. -/
  v : (Fin n → ℝ)
  /-- Left endpoint parameter. -/
  a : ℝ
  /-- Right endpoint parameter. -/
  b : ℝ
  hab : a < b

namespace Needle

variable {n : ℕ} (N : Needle n)

@[simp] def map (t : ℝ) : (Fin n → ℝ) := fun i => N.x0 i + t * N.v i

lemma measurable_map : Measurable N.map := by
  classical
  -- Coordinatewise measurability.
  -- `Measurable` into a Pi type is coordinatewise measurability.
  rw [measurable_pi_iff]
  intro i
  -- `t ↦ x0 i + t * v i` is an affine function of `t`.
  exact measurable_const.add (measurable_id.mul measurable_const)

end Needle

end NeedleLocalization

end Gaussian

end
