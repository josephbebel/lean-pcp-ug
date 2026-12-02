import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Fourier.RankOneMoment

/-! Signed mean-zero version of the rank-one matrix packet bound. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean
open scoped BigOperators

/-- Equation (3.2) for signed mean-zero input, using the absolute values
of its actual conditional averages. -/
theorem sum_rowRulingMarginal_fourth_le_of_mean_zero {p q : ℕ}
    (f : MatrixSpace p q → ℝ) (hmean : Probability.avg f = 0) (M : ℝ)
    (hrow : ∀ (a : NonzeroVector p) z, |conditionalRowAverage a.1 f z| ≤ M) :
    (∑ a : NonzeroVector p, Probability.avg (fun z => rowRulingMarginal f a z ^ 4)) ≤
      M ^ 2 * ∑ a : NonzeroVector p, ∑ b : NonzeroVector q,
        matrixFourierCoeff f (outerProduct a.1 b.1) ^ 2 := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  calc
    Probability.avg (fun z => rowRulingMarginal f a z ^ 4) ≤
        Probability.avg (fun z => M ^ 2 * rowRulingMarginal f a z ^ 2) := by
      apply Probability.avg_le_avg
      intro z
      have habs : |rowRulingMarginal f a z| ≤ M := by
        rw [rowRulingMarginal_eq_conditionalRowAverage_sub_avg, hmean, sub_zero]
        exact hrow a z
      have hM : 0 ≤ M := (abs_nonneg _).trans habs
      have hsq : rowRulingMarginal f a z ^ 2 ≤ M ^ 2 := by
        apply sq_le_sq.mpr
        rw [abs_of_nonneg hM]
        exact habs
      calc
        rowRulingMarginal f a z ^ 4 =
            rowRulingMarginal f a z ^ 2 * rowRulingMarginal f a z ^ 2 := by ring
        _ ≤ M ^ 2 * rowRulingMarginal f a z ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = M ^ 2 * ∑ b : NonzeroVector q,
        matrixFourierCoeff f (outerProduct a.1 b.1) ^ 2 := by
      rw [Probability.avg_mul_left, avg_rowRulingMarginal_sq]

/-- The signed rank-one convolution sector retains the constant four
under literal absolute row and column conditional-average bounds. -/
theorem sum_rankOne_convolution_sq_le_of_mean_zero {p q : ℕ}
    (f : MatrixSpace p q → ℝ) (hmean : Probability.avg f = 0) (M : ℝ)
    (hrow : ∀ (a : NonzeroVector p) z, |conditionalRowAverage a.1 f z| ≤ M)
    (hcol : ∀ (b : NonzeroVector q) z,
      |conditionalRowAverage b.1 (fun T : MatrixSpace q p => f T.transpose) z| ≤ M) :
    (∑ a : NonzeroVector p, ∑ b : NonzeroVector q,
      (∑ u : NonzeroVector p, ∑ v : NonzeroVector q,
        ∑ x : NonzeroVector p, ∑ y : NonzeroVector q,
          if outerProduct u.1 v.1 + outerProduct x.1 y.1 = outerProduct a.1 b.1
          then matrixFourierCoeff f (outerProduct u.1 v.1) *
            matrixFourierCoeff f (outerProduct x.1 y.1) else 0) ^ 2) ≤
      4 * M ^ 2 * (∑ a : NonzeroVector p, ∑ b : NonzeroVector q,
        matrixFourierCoeff f (outerProduct a.1 b.1) ^ 2) := by
  classical
  let c (a : NonzeroVector p) (b : NonzeroVector q) :=
    matrixFourierCoeff f (outerProduct a.1 b.1)
  have htrans (a : NonzeroVector p) (b : NonzeroVector q) :
      matrixFourierCoeff (fun T : MatrixSpace q p => f T.transpose)
        (outerProduct b.1 a.1) = c a b := by
    rw [← outerProduct_transpose, matrixFourierCoeff_transpose]
  have hrows : (∑ a : NonzeroVector p, Probability.avg (fun z : Fin q → F2 =>
      (∑ v : NonzeroVector q, c a v * f2Sign (dotProduct v.1 z)) ^ 4)) ≤
      M ^ 2 * ∑ a, ∑ b, c a b ^ 2 :=
    sum_rowRulingMarginal_fourth_le_of_mean_zero f hmean M hrow
  have hcols : (∑ b : NonzeroVector q, Probability.avg (fun z : Fin p → F2 =>
      (∑ u : NonzeroVector p, c u b * f2Sign (dotProduct u.1 z)) ^ 4)) ≤
      M ^ 2 * ∑ a, ∑ b, c a b ^ 2 := by
    have hmeanT : Probability.avg (fun T : MatrixSpace q p => f T.transpose) = 0 := by
      rw [avg_comp_matrixTranspose]
      exact hmean
    have h := sum_rowRulingMarginal_fourth_le_of_mean_zero
      (fun T : MatrixSpace q p => f T.transpose) hmeanT M hcol
    simp_rw [rowRulingMarginal, htrans] at h
    rw [Finset.sum_comm (f := fun b a => c a b ^ 2)] at h
    exact h
  have hsector := rankOneConvolution_sq_sum_le_packets c
  change _ ≤ 4 * M ^ 2 * (∑ a, ∑ b, c a b ^ 2)
  nlinarith only [hsector, hrows, hcols]

/-- The actual rank-one Fourier projection of a signed mean-zero matrix
function obeys the original constants seven and four. -/
theorem signedRankOneProjection_fourth_moment_le {p q : ℕ}
    (f : MatrixSpace p q → ℝ) (hmean : Probability.avg f = 0) (M : ℝ)
    (hrow : ∀ (a : NonzeroVector p) z, |conditionalRowAverage a.1 f z| ≤ M)
    (hcol : ∀ (b : NonzeroVector q) z,
      |conditionalRowAverage b.1 (fun T : MatrixSpace q p => f T.transpose) z| ≤ M) :
    Probability.avg (fun x => projection (rankOneFrequencies p q) f x ^ 4) ≤
      7 * projectionEnergy (rankOneFrequencies p q) f ^ 2 +
        4 * M ^ 2 * projectionEnergy (rankOneFrequencies p q) f := by
  classical
  let c (a : NonzeroVector p) (b : NonzeroVector q) :=
    matrixFourierCoeff f (outerProduct a.1 b.1)
  let E := ∑ a : NonzeroVector p, ∑ b : NonzeroVector q, c a b ^ 2
  let S (X : MatrixSpace p q) :=
    ∑ u : NonzeroVector p, ∑ v : NonzeroVector q,
      ∑ x : NonzeroVector p, ∑ y : NonzeroVector q,
        if outerProduct u.1 v.1 + outerProduct x.1 y.1 = X
        then c u v * c x y else 0
  have henergy : projectionEnergy (rankOneFrequencies p q) f = E := by
    unfold projectionEnergy
    exact sum_rankOneFrequencies_eq (fun A => matrixFourierCoeff f A ^ 2)
  have hmoment : Probability.avg (fun x => projection (rankOneFrequencies p q) f x ^ 4) =
      ∑ X : MatrixSpace p q, S X ^ 2 := by
    rw [projection_fourth_moment]
    simp_rw [sum_rankOneFrequencies_eq]
    rfl
  have hzero : S 0 = E := rankZero_convolution_eq_energy c
  have hone : (∑ X ∈ rankOneFrequencies p q, S X ^ 2) ≤ 4 * M ^ 2 * E := by
    rw [sum_rankOneFrequencies_eq]
    exact sum_rankOne_convolution_sq_le_of_mean_zero f hmean M hrow hcol
  have htwo : (∑ X : MatrixSpace p q, if 2 ≤ X.rank then S X ^ 2 else 0) ≤
      6 * E ^ 2 := sum_rankTwo_convolution_sq_le_six_energy_sq c
  have hsplit : (∑ X : MatrixSpace p q, S X ^ 2) =
      S 0 ^ 2 + (∑ X ∈ rankOneFrequencies p q, S X ^ 2) +
        ∑ X : MatrixSpace p q, if 2 ≤ X.rank then S X ^ 2 else 0 := by
    calc
      (∑ X : MatrixSpace p q, S X ^ 2) =
          ∑ X : MatrixSpace p q,
            ((if X = 0 then S 0 ^ 2 else 0) +
              (if X ∈ rankOneFrequencies p q then S X ^ 2 else 0) +
              (if 2 ≤ X.rank then S X ^ 2 else 0)) := by
        apply Finset.sum_congr rfl
        intro X _
        by_cases hX : X = 0
        · subst X
          simp [rankOneFrequencies]
        · by_cases hrank : 2 ≤ X.rank
          · have hnot : ¬X.rank ≤ 1 := by omega
            simp [rankOneFrequencies, hX, hrank, hnot]
          · have hle : X.rank ≤ 1 := by omega
            simp [rankOneFrequencies, hX, hrank, hle]
      _ = S 0 ^ 2 + (∑ X ∈ rankOneFrequencies p q, S X ^ 2) +
          ∑ X : MatrixSpace p q, if 2 ≤ X.rank then S X ^ 2 else 0 := by
        simp [Finset.sum_add_distrib]
  rw [hmoment, henergy, hsplit, hzero]
  nlinarith only [hone, htwo]

end Grassmann.BilinearForms
