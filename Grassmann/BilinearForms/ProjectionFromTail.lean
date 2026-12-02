import Grassmann.BilinearForms.ConditionalRulingIdentification
import Grassmann.BilinearForms.RankTail

/-!
# The rank-at-most-one projection and the high-rank tail

This file relates the high-rank Fourier tail `highRankTail` to the rank-at-most-one Fourier
projection `rankAtMostOneProjection` of Lemma 2.1 (Exact ruling marginals) of "Dimension-Free
Stability of Boolean Degree One on Binary Bilinear Forms Graphs". Matrix frequencies are
partitioned into the zero frequency, the nonzero rank-one frequencies and the frequencies of rank
at least two. By Parseval, the squared distance from `f` to its projection is the high-rank tail
(`avg_sq_sub_rankAtMostOneProjection_eq_highRankTail`); in particular a function with zero tail
equals its projection, so a zero-tail sign function satisfies the marginal formula and the bound
`|a_u| ≤ 2` of Lemma 2.1.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

open scoped BigOperators

/-- Matrix frequencies of rank at most one, including zero. -/
abbrev RankAtMostOneMatrix (p q : ℕ) := {A : MatrixSpace p q // A.rank ≤ 1}

/-- Matrix frequencies of rank at least two. -/
abbrev RankAtLeastTwoMatrix (p q : ℕ) := {A : MatrixSpace p q // 2 ≤ A.rank}

/-- Adjoin the zero frequency to the nonzero rank-at-most-one frequencies. -/
def optionNonzeroRankOneEquivLowRank (p q : ℕ) :
    Option (NonzeroRankOneMatrix p q) ≃ RankAtMostOneMatrix p q :=
  Equiv.ofBijective
    (fun frequency => match frequency with
      | none => ⟨0, by simp⟩
      | some A => ⟨A.1, A.2.2⟩)
    ⟨by
      intro A B hAB
      cases A with
      | none =>
          cases B with
          | none => rfl
          | some B =>
              exfalso
              exact B.2.1 (Subtype.ext_iff.mp hAB).symm
      | some A =>
          cases B with
          | none =>
              exfalso
              exact A.2.1 (Subtype.ext_iff.mp hAB)
          | some B =>
              change (⟨A.1, A.2.2⟩ : RankAtMostOneMatrix p q) = ⟨B.1, B.2.2⟩ at hAB
              congr 1
              apply Subtype.ext
              exact congrArg (fun C : RankAtMostOneMatrix p q => C.1) hAB,
    by
      intro A
      by_cases hzero : A.1 = 0
      · refine ⟨none, ?_⟩
        apply Subtype.ext
        exact hzero.symm
      · refine ⟨some ⟨A.1, hzero, A.2⟩, ?_⟩
        rfl⟩

/-- Every matrix frequency is either rank at most one or rank at least two. -/
def lowRankSumHighRankEquivMatrix (p q : ℕ) :
    RankAtMostOneMatrix p q ⊕ RankAtLeastTwoMatrix p q ≃ MatrixSpace p q :=
  Equiv.ofBijective
    (Sum.elim Subtype.val Subtype.val)
    ⟨by
      intro A B hAB
      cases A with
      | inl A =>
          cases B with
          | inl B =>
              exact congrArg Sum.inl (Subtype.ext hAB)
          | inr B =>
              exfalso
              change A.1 = B.1 at hAB
              have hlow := A.2
              have hhigh := B.2
              rw [hAB] at hlow
              omega
      | inr A =>
          cases B with
          | inl B =>
              exfalso
              change A.1 = B.1 at hAB
              have hhigh := A.2
              have hlow := B.2
              rw [hAB] at hhigh
              omega
          | inr B =>
              exact congrArg Sum.inr (Subtype.ext hAB),
    by
      intro A
      by_cases hlow : A.rank ≤ 1
      · exact ⟨Sum.inl ⟨A, hlow⟩, rfl⟩
      · have hhigh : 2 ≤ A.rank := by omega
        exact ⟨Sum.inr ⟨A, hhigh⟩, rfl⟩⟩

/-- The rank-at-most-one projection is the character sum over all frequencies of rank at most
one. -/
theorem rankAtMostOneProjection_eq_sum_lowRank {p q : ℕ}
    (f : MatrixSpace p q → ℝ) (T : MatrixSpace p q) :
    rankAtMostOneProjection f T =
      ∑ A : RankAtMostOneMatrix p q,
        matrixFourierCoeff f A.1 * matrixCharacter A.1 T := by
  let e := optionNonzeroRankOneEquivLowRank p q
  rw [rankAtMostOneProjection]
  rw [← Equiv.sum_comp e
    (fun A : RankAtMostOneMatrix p q =>
      matrixFourierCoeff f A.1 * matrixCharacter A.1 T)]
  rw [Fintype.sum_option]
  have hnone : (e none).1 = 0 := rfl
  have hsome (A : NonzeroRankOneMatrix p q) : (e (some A)).1 = A.1 := rfl
  rw [hnone]
  simp_rw [hsome]
  simp

/-- The rank-at-most-one Fourier projection has no rank-at-least-two Fourier mass. -/
theorem highRankTail_rankAtMostOneProjection_eq_zero {p q : ℕ}
    (f : MatrixSpace p q → ℝ) :
    highRankTail (rankAtMostOneProjection f) = 0 := by
  unfold highRankTail
  apply Finset.sum_eq_zero
  intro A hA
  have hhigh : 2 ≤ A.rank := (Finset.mem_filter.mp hA).2
  rw [show rankAtMostOneProjection f = fun T =>
      ∑ B : RankAtMostOneMatrix p q,
        matrixFourierCoeff f B.1 * matrixCharacter B.1 T by
    funext T
    exact rankAtMostOneProjection_eq_sum_lowRank f T]
  rw [matrixFourierCoeff_sum]
  have hcoeff : (∑ B : RankAtMostOneMatrix p q,
      matrixFourierCoeff
        (fun T => matrixFourierCoeff f B.1 * matrixCharacter B.1 T) A) = 0 := by
    apply Finset.sum_eq_zero
    intro B hB
    rw [matrixFourierCoeff_const_mul, matrixFourierCoeff_character]
    have hne : B.1 ≠ A := by
      intro hBA
      have hlow := B.2
      rw [hBA] at hlow
      omega
    rw [ite_eq_right hne]
    ring
  rw [hcoeff]
  norm_num

/-- Fourier coefficient of the rank-at-most-one projection at an arbitrary frequency. -/
theorem matrixFourierCoeff_rankAtMostOneProjection {p q : ℕ}
    (f : MatrixSpace p q → ℝ) (A : MatrixSpace p q) :
    matrixFourierCoeff (rankAtMostOneProjection f) A =
      if A.rank ≤ 1 then matrixFourierCoeff f A else 0 := by
  classical
  rw [show rankAtMostOneProjection f = fun T =>
      ∑ B : RankAtMostOneMatrix p q,
        matrixFourierCoeff f B.1 * matrixCharacter B.1 T by
    funext T
    exact rankAtMostOneProjection_eq_sum_lowRank f T]
  rw [matrixFourierCoeff_sum]
  simp only [matrixFourierCoeff_const_mul, matrixFourierCoeff_character]
  by_cases hlow : A.rank ≤ 1
  · rw [ite_eq_left hlow]
    let B₀ : RankAtMostOneMatrix p q := ⟨A, hlow⟩
    calc
      (∑ B : RankAtMostOneMatrix p q,
          matrixFourierCoeff f B.1 * if B.1 = A then 1 else 0) =
          matrixFourierCoeff f B₀.1 * (if B₀.1 = A then 1 else 0) := by
        apply Finset.sum_eq_single B₀
        · intro B hB hne
          have hval : B.1 ≠ A := by
            intro hBA
            apply hne
            exact Subtype.ext hBA
          rw [ite_eq_right hval]
          ring
        · simp
      _ = matrixFourierCoeff f A := by simp [B₀]
  · rw [ite_eq_right hlow]
    apply Finset.sum_eq_zero
    intro B hB
    have hval : B.1 ≠ A := by
      intro hBA
      apply hlow
      rw [← hBA]
      exact B.2
    rw [ite_eq_right hval]
    ring

/-- Matrix Fourier coefficients commute with subtraction. -/
theorem matrixFourierCoeff_sub {p q : ℕ} (f g : MatrixSpace p q → ℝ)
    (A : MatrixSpace p q) :
    matrixFourierCoeff (fun T => f T - g T) A =
      matrixFourierCoeff f A - matrixFourierCoeff g A := by
  unfold matrixFourierCoeff
  rw [show (fun T => (f T - g T) * matrixCharacter A T) =
      fun T => f T * matrixCharacter A T - g T * matrixCharacter A T by
    funext T
    ring]
  exact Probability.avg_sub _ _

/-- Parseval identifies the squared error of the low-rank projection with the high-rank tail. -/
theorem avg_sq_sub_rankAtMostOneProjection_eq_highRankTail {p q : ℕ}
    (f : MatrixSpace p q → ℝ) :
    Probability.avg (fun T => (f T - rankAtMostOneProjection f T) ^ 2) = highRankTail f := by
  rw [matrixFourier_parseval]
  unfold highRankTail
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro A hA
  rw [matrixFourierCoeff_sub, matrixFourierCoeff_rankAtMostOneProjection]
  by_cases hhigh : 2 ≤ A.rank
  · have hnotLow : ¬A.rank ≤ 1 := by omega
    simp [hhigh, hnotLow]
  · have hlow : A.rank ≤ 1 := by omega
    simp [hhigh, hlow]

/-- Zero high-rank square mass kills every rank-at-least-two Fourier coefficient. -/
theorem matrixFourierCoeff_eq_zero_of_highRankTail_eq_zero {p q : ℕ}
    (f : MatrixSpace p q → ℝ) (htail : highRankTail f = 0)
    (A : MatrixSpace p q) (hA : 2 ≤ A.rank) :
    matrixFourierCoeff f A = 0 := by
  unfold highRankTail at htail
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun B _ => sq_nonneg (matrixFourierCoeff f B))).mp
    htail
  have hsquare : (matrixFourierCoeff f A) ^ 2 = 0 := by
    exact hall A (by simp [hA])
  exact sq_eq_zero_iff.mp hsquare

/-- Distance to any zero-tail function controls the high-rank Fourier tail. -/
theorem highRankTail_le_avg_sq_sub_of_highRankTail_eq_zero {p q : ℕ}
    (f h : MatrixSpace p q → ℝ) (hh : highRankTail h = 0) :
    highRankTail f ≤ Probability.avg (fun T => (f T - h T) ^ 2) := by
  let error : MatrixSpace p q → ℝ := fun T => f T - h T
  calc
    highRankTail f = ∑ A : MatrixSpace p q with 2 ≤ A.rank,
        (matrixFourierCoeff error A) ^ 2 := by
      unfold highRankTail
      apply Finset.sum_congr rfl
      intro A hA
      have hhigh : 2 ≤ A.rank := (Finset.mem_filter.mp hA).2
      unfold error
      rw [matrixFourierCoeff_sub,
        matrixFourierCoeff_eq_zero_of_highRankTail_eq_zero h hh A hhigh]
      ring
    _ ≤ ∑ A : MatrixSpace p q, (matrixFourierCoeff error A) ^ 2 := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun A hA hnot => sq_nonneg (matrixFourierCoeff error A))
    _ = Probability.avg (fun T => error T ^ 2) := (matrixFourier_parseval error).symm

/-- A function with zero high-rank tail equals its rank-at-most-one Fourier projection. -/
theorem eq_rankAtMostOneProjection_of_highRankTail_eq_zero {p q : ℕ}
    (f : MatrixSpace p q → ℝ) (htail : highRankTail f = 0) (T : MatrixSpace p q) :
    f T = rankAtMostOneProjection f T := by
  let e := lowRankSumHighRankEquivMatrix p q
  rw [matrixFourier_inversion f T]
  rw [← Equiv.sum_comp e
    (fun A : MatrixSpace p q => matrixFourierCoeff f A * matrixCharacter A T)]
  rw [Fintype.sum_sum_type]
  change
    (∑ A : RankAtMostOneMatrix p q,
      matrixFourierCoeff f A.1 * matrixCharacter A.1 T) +
      (∑ A : RankAtLeastTwoMatrix p q,
        matrixFourierCoeff f A.1 * matrixCharacter A.1 T) =
      rankAtMostOneProjection f T
  rw [← rankAtMostOneProjection_eq_sum_lowRank]
  have hhigh :
      (∑ A : RankAtLeastTwoMatrix p q,
        matrixFourierCoeff f A.1 * matrixCharacter A.1 T) = 0 := by
    apply Finset.sum_eq_zero
    intro A _
    rw [matrixFourierCoeff_eq_zero_of_highRankTail_eq_zero f htail A.1 A.2]
    ring
  rw [hhigh, add_zero]

/-- For a sign function `g` with zero high-rank tail, the row-ruling marginal is the conditional
row average minus the mean: `a_u(z) = E[g | uᵀT = z] - E g` (Lemma 2.1 of the stability paper). -/
theorem rowRulingMarginal_eq_conditionalRowAverage_sub_avg_of_highRankTail_eq_zero
    {p q : ℕ} (g : MatrixSpace p q → Sign)
    (htail : highRankTail (fun T => ((g T : Sign) : ℝ)) = 0)
    (u : NonzeroVector p) (z : Fin q → F2) :
    rowRulingMarginal (fun T => ((g T : Sign) : ℝ)) u z =
      conditionalRowAverage u.1 (fun T => ((g T : Sign) : ℝ)) z -
        Probability.avg (fun T => ((g T : Sign) : ℝ)) := by
  apply rowRulingMarginal_eq_conditionalRowAverage_sub_avg_of_eq_projection
  intro T
  exact eq_rankAtMostOneProjection_of_highRankTail_eq_zero _ htail T

/-- For a sign function with zero high-rank tail, every row-ruling marginal satisfies
`|a_u| ≤ 2`. -/
theorem abs_rowRulingMarginal_le_two_of_highRankTail_eq_zero {p q : ℕ}
    (g : MatrixSpace p q → Sign)
    (htail : highRankTail (fun T => ((g T : Sign) : ℝ)) = 0)
    (u : NonzeroVector p) (z : Fin q → F2) :
    |rowRulingMarginal (fun T => ((g T : Sign) : ℝ)) u z| ≤ 2 := by
  apply abs_rowRulingMarginal_le_two_of_eq_projection
  intro T
  exact eq_rankAtMostOneProjection_of_highRankTail_eq_zero _ htail T

end
end Grassmann.BilinearForms
