import Gaussian.NoiseStability.BorellDefs
import Gaussian.RobustBorell.Base.L1Triangle

/-!
# Basic facts about `gaussianHalfspaceIndicator'`

The halfspace indicator `gaussianHalfspaceIndicator' n a b` is measurable and takes values in
`[0,1]`, so the triangle inequality for the Gaussian `L¹` distance applies to it.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

lemma measurable_gaussianHalfspaceIndicator'
    (a : Fin n → ℝ) (b : ℝ) :
    Measurable (gaussianHalfspaceIndicator' n a b) := by
  unfold gaussianHalfspaceIndicator'
  apply Measurable.ite
  · have hlin : Measurable fun x : Fin n → ℝ => ∑ i : Fin n, a i * x i := by
      classical
      refine Finset.measurable_sum _ fun i _ => ?_
      exact measurable_const.mul (measurable_pi_apply i)
    simpa [ge_iff_le] using measurableSet_le measurable_const hlin
  · exact measurable_const
  · exact measurable_const

lemma range01_gaussianHalfspaceIndicator'
    (a : Fin n → ℝ) (b : ℝ) :
    ∀ x, 0 ≤ gaussianHalfspaceIndicator' n a b x ∧
      gaussianHalfspaceIndicator' n a b x ≤ 1 := by
  intro x
  unfold gaussianHalfspaceIndicator'
  split_ifs <;> norm_num

/-- Triangle inequality for the Gaussian `L¹` distance from `[0,1]`-valued `f` to a halfspace
indicator, through a `[0,1]`-valued `g`. -/
lemma gaussianL1Distance'_triangle_of_range01_halfspaceIndicator
    (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (a : Fin n → ℝ) (b : ℝ) :
    gaussianL1Distance' n f (gaussianHalfspaceIndicator' n a b) ≤
      gaussianL1Distance' n f g + gaussianL1Distance' n g (gaussianHalfspaceIndicator' n a b) := by
  exact gaussianL1Distance'_triangle_of_range01 (n := n)
    (f := f) (g := g) (h := gaussianHalfspaceIndicator' n a b)
    hf_meas hg_meas (measurable_gaussianHalfspaceIndicator' (n := n) a b)
    hf01 hg01 (range01_gaussianHalfspaceIndicator' (n := n) a b)

end
