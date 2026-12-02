import Grassmann.BilinearForms.RankOne.WalkInverse

/-!
# Exact Boolean degree-one classification

This file states the exact classification in Fourier-support language. A sign function on
`F₂^{p×q}` has Boolean matrix degree one (`IsBooleanMatrixDegreeOne`) when every Fourier
coefficient indexed by a matrix of rank at least two vanishes. For `p ≥ 1` these are exactly the
generalized crosses (`isBooleanMatrixDegreeOne_iff_isGeneralizedCross`), the classification
conjectured by Filmus and Ihringer. For balanced functions they are also exactly the functions
whose rank-one matrix walk acceptance equals `3/4`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- A Boolean sign function has matrix degree at most one when its Fourier support is
contained in the matrices of rank at most one. -/
def IsBooleanMatrixDegreeOne {p q : ℕ} (g : MatrixSpace p q → Sign) : Prop :=
  ∀ A : MatrixSpace p q, 2 ≤ A.rank →
    matrixFourierCoeff (fun T ↦ (g T : ℝ)) A = 0

/-- A sign function has Boolean matrix degree one iff its rank-at-least-two Fourier mass
`highRankTail` vanishes. -/
theorem isBooleanMatrixDegreeOne_iff_highRankTail_eq_zero
    {p q : ℕ} (g : MatrixSpace p q → Sign) :
    IsBooleanMatrixDegreeOne g ↔
      highRankTail (fun T ↦ (g T : ℝ)) = 0 := by
  constructor
  · intro hdegree
    unfold highRankTail
    apply Finset.sum_eq_zero
    intro A hA
    have hrank : 2 ≤ A.rank := (Finset.mem_filter.mp hA).2
    rw [hdegree A hrank]
    norm_num
  · intro htail A hrank
    have hmem : A ∈ (Finset.univ.filter fun B : MatrixSpace p q ↦ 2 ≤ B.rank) := by
      simp [hrank]
    have hsquareLe : (matrixFourierCoeff (fun T ↦ (g T : ℝ)) A) ^ 2 ≤
        ∑ B ∈ (Finset.univ.filter fun B : MatrixSpace p q ↦ 2 ≤ B.rank),
          (matrixFourierCoeff (fun T ↦ (g T : ℝ)) B) ^ 2 := by
      exact Finset.single_le_sum
        (fun B _ ↦ sq_nonneg (matrixFourierCoeff (fun T ↦ (g T : ℝ)) B)) hmem
    change (∑ B ∈ (Finset.univ.filter fun B : MatrixSpace p q ↦ 2 ≤ B.rank),
      (matrixFourierCoeff (fun T ↦ (g T : ℝ)) B) ^ 2) = 0 at htail
    rw [htail] at hsquareLe
    nlinarith [sq_nonneg (matrixFourierCoeff (fun T ↦ (g T : ℝ)) A)]

/-- Exact classification (conjectured by Filmus and Ihringer): for `p ≥ 1`, a sign function on
`F₂^{p×q}` has Boolean matrix degree one iff it is a generalized cross. -/
theorem isBooleanMatrixDegreeOne_iff_isGeneralizedCross
    (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (g : MatrixSpace p q → Sign) :
    IsBooleanMatrixDegreeOne g ↔ IsGeneralizedCross g := by
  rw [isBooleanMatrixDegreeOne_iff_highRankTail_eq_zero]
  constructor
  · exact exactGeneralizedCross_of_highRankTail_eq_zero p hp q g
  · exact IsGeneralizedCross.highRankTail_eq_zero

/-- Equality case of the rank-one matrix walk: for `p ≥ 1` and balanced `g` (mean zero), the
acceptance probability `rankOneMatrixWalkAcceptance g` equals `3/4` iff `g` is a generalized
cross. -/
theorem rankOneMatrixWalkAcceptance_eq_three_quarters_iff_isGeneralizedCross
    (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (g : MatrixSpace p q → Sign)
    (hbalanced : Probability.avg (fun T ↦ (g T : ℝ)) = 0) :
    rankOneMatrixWalkAcceptance g = 3 / 4 ↔ IsGeneralizedCross g := by
  constructor
  · intro hacceptance
    have hupper :=
      rankOneMatrixWalkAcceptance_le_three_quarters_sub_eighth_highRankTail
        g hbalanced
    have hnonneg := highRankTail_nonneg (fun T ↦ (g T : ℝ))
    have htail : highRankTail (fun T ↦ (g T : ℝ)) = 0 := by
      nlinarith
    exact exactGeneralizedCross_of_highRankTail_eq_zero p hp q g htail
  · intro hcross
    have htail : highRankTail (fun T ↦ (g T : ℝ)) = 0 :=
      hcross.highRankTail_eq_zero
    have hdegree : IsBooleanMatrixDegreeOne g :=
      (isBooleanMatrixDegreeOne_iff_highRankTail_eq_zero g).2 htail
    have hzeroCoeff : matrixFourierCoeff (fun T ↦ (g T : ℝ)) 0 = 0 := by
      rw [matrixFourierCoeff_zero]
      exact hbalanced
    have hweighted :
        ∑ A : MatrixSpace p q,
            ((2 : ℝ) ^ A.rank)⁻¹ *
              (matrixFourierCoeff (fun T ↦ (g T : ℝ)) A) ^ 2 = 1 / 2 := by
      calc
        ∑ A : MatrixSpace p q,
            ((2 : ℝ) ^ A.rank)⁻¹ *
              (matrixFourierCoeff (fun T ↦ (g T : ℝ)) A) ^ 2 =
            ∑ A : MatrixSpace p q,
              1 / 2 * (matrixFourierCoeff (fun T ↦ (g T : ℝ)) A) ^ 2 := by
          apply Finset.sum_congr rfl
          intro A _
          by_cases hrankZero : A.rank = 0
          · have hA : A = 0 := matrix_eq_zero_of_rank_eq_zero A hrankZero
            subst A
            rw [hzeroCoeff]
            norm_num
          · by_cases hhigh : 2 ≤ A.rank
            · rw [hdegree A hhigh]
              norm_num
            · have hrankOne : A.rank = 1 := by omega
              rw [hrankOne]
              norm_num
        _ = 1 / 2 * ∑ A : MatrixSpace p q,
            (matrixFourierCoeff (fun T ↦ (g T : ℝ)) A) ^ 2 := by
          rw [Finset.mul_sum]
        _ = 1 / 2 := by
          rw [sum_matrixFourierCoeff_sq_sign_eq_one]
          norm_num
    rw [rankOneMatrixWalkAcceptance_eq_half_add_half_avg,
      avg_mul_rankOneMatrixWalk_eq_fourierSum, hweighted]
    norm_num

end
end Grassmann.BilinearForms
