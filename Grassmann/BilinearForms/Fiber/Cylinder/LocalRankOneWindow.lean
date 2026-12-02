import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Fourier.RankOneMoment

/-! Section 9.1, equation (9.2): the complete unshifted matrix window. -/

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean
open scoped BigOperators

/-- The constant-88 consumer on the actual complete matrix window, with the
zero coefficient retained. This does not assume global energy capture. -/
theorem completeRankOneProjection_fourth_moment_le {p q : ℕ}
    (f : MatrixSpace p q → ℝ) (hf : ∀ x, 0 ≤ f x) (hfOne : ∀ x, f x ≤ 1)
    (Delta : ℝ) (hDeltaOne : Delta ≤ 1) (hmean : Probability.avg f ≤ Delta)
    (hrow : ∀ (a : NonzeroVector p) z, conditionalRowAverage a.1 f z ≤ Delta)
    (hcol : ∀ (b : NonzeroVector q) z,
      conditionalRowAverage b.1 (fun T : MatrixSpace q p => f T.transpose) z ≤ Delta) :
    Probability.avg (fun x => projection (insert 0 (rankOneFrequencies p q)) f x ^ 4) ≤
      88 * Delta * projectionEnergy (insert 0 (rankOneFrequencies p q)) f := by
  classical
  let m := Probability.avg f
  let E := projectionEnergy (rankOneFrequencies p q) f
  have hm : 0 ≤ m := Probability.avg_nonneg hf
  have hD : 0 ≤ Delta := hm.trans hmean
  have hE : 0 ≤ E := Finset.sum_nonneg (fun A _ => sq_nonneg _)
  have hEm : E ≤ m := by
    calc
      E ≤ ∑ A : MatrixSpace p q, matrixFourierCoeff f A ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg (fun A => sq_nonneg _)
      _ = Probability.avg (fun x => f x ^ 2) := (matrixFourier_parseval f).symm
      _ ≤ m := by
        apply Probability.avg_le_avg
        intro x
        nlinarith [hf x, hfOne x]
  have hED : E ≤ Delta := hEm.trans hmean
  have hEsq : E ^ 2 ≤ Delta * E := by
    nlinarith [mul_nonneg hE (sub_nonneg.mpr hED)]
  have hDsq : Delta ^ 2 ≤ Delta := by nlinarith
  have hmoment := rankOneProjection_fourth_moment_le f hf Delta hmean hrow hcol
  have hfourth : Probability.avg (fun x => projection (rankOneFrequencies p q) f x ^ 4) ≤
      11 * Delta * E := by
    change Probability.avg (fun x => projection (rankOneFrequencies p q) f x ^ 4) ≤
      7 * E ^ 2 + 4 * Delta ^ 2 * E at hmoment
    nlinarith only [hmoment, hEsq, mul_le_mul_of_nonneg_right hDsq hE]
  have hmOne : m ≤ 1 := hmean.trans hDeltaOne
  have hmsqD : m ^ 2 ≤ Delta := by nlinarith
  have hmfour : m ^ 4 ≤ Delta * m ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hmsqD)]
  have hzero : (0 : MatrixSpace p q) ∉ rankOneFrequencies p q := by
    simp [rankOneFrequencies]
  have hsplit (x : MatrixSpace p q) :
      projection (insert 0 (rankOneFrequencies p q)) f x =
        m + projection (rankOneFrequencies p q) f x := by
    simp [projection, hzero, m, matrixFourierCoeff_zero, matrixCharacter_zero]
  have henergy : projectionEnergy (insert 0 (rankOneFrequencies p q)) f = m ^ 2 + E := by
    simp [projectionEnergy, hzero, m, E, matrixFourierCoeff_zero]
  rw [henergy]
  calc
    Probability.avg (fun x => projection (insert 0 (rankOneFrequencies p q)) f x ^ 4) ≤
        Probability.avg (fun x => 8 * (m ^ 4 + projection (rankOneFrequencies p q) f x ^ 4)) := by
      apply Probability.avg_le_avg
      intro x
      rw [hsplit]
      set b := projection (rankOneFrequencies p q) f x
      nlinarith [sq_nonneg (m ^ 2 - b ^ 2), sq_nonneg (m + b),
        sq_nonneg ((m - b) * (m + b)), sq_nonneg ((m - b) ^ 2)]
    _ = 8 * (m ^ 4 + Probability.avg (fun x => projection (rankOneFrequencies p q) f x ^ 4)) := by
      rw [Probability.avg_mul_left, Probability.avg_add, Probability.avg_const]
    _ ≤ 88 * Delta * (m ^ 2 + E) := by
      nlinarith only [hmfour, hfourth, mul_nonneg hD (sq_nonneg m)]

end Grassmann.BilinearForms
