import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# The Bernoulli variance `p(1-p)`

The abbreviation `paperPVariance p = p(1-p)` used in the explicit constants of the invariance
theorem, with its positivity and its symmetry under `p ↦ 1 - p`.
-/

namespace Invariance.FKMW

noncomputable section

section

section

/-- The variance `p(1-p)` of a `p`-biased bit. -/
noncomputable def paperPVariance (p : ℝ) : ℝ :=
  p * (1 - p)

lemma paperPVariance_pos {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    0 < paperPVariance p := by
  exact mul_pos hp_pos (sub_pos.2 hp_lt_one)

lemma paperPVariance_nonneg {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    0 ≤ paperPVariance p :=
  le_of_lt (paperPVariance_pos hp_pos hp_lt_one)

lemma paperPVariance_one_sub (p : ℝ) :
    paperPVariance (1 - p) = paperPVariance p := by
  dsimp [paperPVariance]
  ring

end

end

end

end Invariance.FKMW
