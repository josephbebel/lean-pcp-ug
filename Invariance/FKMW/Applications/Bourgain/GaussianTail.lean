import Gaussian.Hermite.LowDegree.FromDeficit
import Gaussian.Hermite.Multi.Coeff
import Gaussian.Hermite.LowDegree.Projection

/-!
# Hermite tail mass of a Boolean function

For Boolean `g : ℝⁿ → {±1}`, the quantity `1 - ∑_{|α| ≤ k} ĝ(α)²` appearing in
`gaussian_bourgain` equals `highDegreeCoeffMass k g`, the Hermite mass above degree `k`.
-/

namespace Invariance.FKMW

section

namespace Applications
open Gaussian

open MeasureTheory

noncomputable section

variable {n : ℕ}

lemma boolean_memLp_two (g : (Fin n → ℝ) → ℝ) (hg : Measurable g)
    (hb : ∀ x, g x = 1 ∨ g x = -1) : MemLp g 2 (Gaussian.gaussianPi n) := by
  refine MemLp.of_bound hg.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
  rcases hb x with h | h <;> simp [h]

lemma boolean_integral_sq (g : (Fin n → ℝ) → ℝ) (hb : ∀ x, g x = 1 ∨ g x = -1) :
    ∫ x, (g x) ^ 2 ∂(Gaussian.gaussianPi n) = 1 := by
  have : ∀ x, (g x) ^ 2 = 1 := fun x => by rcases hb x with h | h <;> simp [h]
  simp [this]

lemma lowDegreeCoeffMass_eq_finset_sum (k : ℕ) (g : (Fin n → ℝ) → ℝ) :
    Hermite.lowDegreeCoeffMass (n := n) k g =
      ∑ α ∈ Hermite.lowDegreeMultiIndexFinset n k, hermiteCoeff g α ^ 2 := by
  unfold Hermite.lowDegreeCoeffMass
  rw [tsum_eq_sum (s := Hermite.lowDegreeMultiIndexFinset n k)]
  · refine Finset.sum_congr rfl fun α hα => ?_
    simp [Hermite.multiDegree_le_of_mem_lowDegreeMultiIndexFinset hα]
  · intro α hα
    have : ¬ multiDegree (n := n) α ≤ k := fun h =>
      hα (Hermite.mem_lowDegreeMultiIndexFinset_of_multiDegree_le h)
    simp [this]

/-- For measurable Boolean `g`, `1 - ∑_{|α| ≤ k} ĝ(α)²` is the Hermite mass of `g` above degree
`k` (the tail in `gaussian_bourgain`). -/
theorem one_sub_low_sum_eq_highDegreeCoeffMass (k : ℕ) (g : (Fin n → ℝ) → ℝ) (hg : Measurable g)
    (hb : ∀ x, g x = 1 ∨ g x = -1) :
    1 - ∑ α ∈ Hermite.lowDegreeMultiIndexFinset n k, hermiteCoeff g α ^ 2 =
      Hermite.highDegreeCoeffMass (n := n) k g := by
  rw [← lowDegreeCoeffMass_eq_finset_sum,
    Hermite.lowDegreeCoeffMass_eq_integral_sub_high k g (boolean_memLp_two g hg hb),
    boolean_integral_sq g hb]
  ring

end

end Applications

end

end Invariance.FKMW
