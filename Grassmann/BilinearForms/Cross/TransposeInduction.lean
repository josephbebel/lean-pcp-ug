import Grassmann.BilinearForms.Cross.Distance
import Grassmann.BilinearForms.RankTail

/-!
# Transposition in the width induction

The proof of the stability theorem restricts a `p × q` function to `p × d`, transposes the
restriction to `d × p`, and applies the induction hypothesis at the smaller row width `d`. This
file proves that transposition preserves the rank-at-least-two Fourier mass
(`highRankTail_transpose`) and transfers the resulting approximation by a generalized cross
back to `p × d` (`exists_cross_close_of_transpose_inductionHypothesis`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Transposing a real matrix function and its frequency preserves its Fourier coefficient. -/
@[simp] theorem matrixFourierCoeff_transpose {p q : ℕ} (f : MatrixSpace p q → ℝ)
    (A : MatrixSpace p q) :
    matrixFourierCoeff (fun T : MatrixSpace q p => f T.transpose) A.transpose =
      matrixFourierCoeff f A := by
  unfold matrixFourierCoeff
  rw [show
    (fun T : MatrixSpace q p => f T.transpose * matrixCharacter A.transpose T) =
      fun T : MatrixSpace q p => f T.transpose * matrixCharacter A T.transpose by
    funext T
    congr 1
    exact matrixCharacter_transpose A T.transpose]
  exact avg_comp_matrixTranspose (fun T => f T * matrixCharacter A T)

/-- Rank-at-least-two Fourier mass is invariant under matrix transposition. -/
@[simp] theorem highRankTail_transpose {p q : ℕ} (f : MatrixSpace p q → ℝ) :
    highRankTail (fun T : MatrixSpace q p => f T.transpose) = highRankTail f := by
  unfold highRankTail
  rw [show
    (∑ A : MatrixSpace q p with 2 ≤ A.rank,
      (matrixFourierCoeff (fun T : MatrixSpace q p => f T.transpose) A) ^ 2) =
      ∑ A : MatrixSpace q p,
        if 2 ≤ A.rank then
          (matrixFourierCoeff (fun T : MatrixSpace q p => f T.transpose) A) ^ 2
        else 0 by
    rw [Finset.sum_filter]]
  rw [show
    (∑ A : MatrixSpace p q with 2 ≤ A.rank, (matrixFourierCoeff f A) ^ 2) =
      ∑ A : MatrixSpace p q,
        if 2 ≤ A.rank then (matrixFourierCoeff f A) ^ 2 else 0 by
    rw [Finset.sum_filter]]
  rw [← Equiv.sum_comp (matrixTransposeEquiv p q)
    (fun A : MatrixSpace q p =>
      if 2 ≤ A.rank then
        (matrixFourierCoeff (fun T : MatrixSpace q p => f T.transpose) A) ^ 2
      else 0)]
  apply Finset.sum_congr rfl
  intro A _
  change
    (if 2 ≤ A.transpose.rank then
      (matrixFourierCoeff (fun T : MatrixSpace q p => f T.transpose) A.transpose) ^ 2
    else 0) =
      if 2 ≤ A.rank then (matrixFourierCoeff f A) ^ 2 else 0
  rw [Matrix.rank_transpose, matrixFourierCoeff_transpose]

/-- Transferring the induction hypothesis by transposition: if for every `q`, every sign function on
`d × q` matrices with high-rank tail below `η` is `δ`-close to a generalized cross, then so is
every sign function on `p × d` matrices with high-rank tail below `η`. This is how the
smaller-width induction hypothesis is applied after selecting a good affine restriction. -/
theorem exists_cross_close_of_transpose_inductionHypothesis
    {p d : ℕ} {δ η : ℝ}
    (hrobust : ∀ (q : ℕ) (g : MatrixSpace d q → Sign),
      highRankTail (fun T => ((g T : Sign) : ℝ)) < η →
        ∃ G : Cross d q, hammingDistance g (fun T => G T) < δ)
    (f : MatrixSpace p d → Sign)
    (htail : highRankTail (fun T => ((f T : Sign) : ℝ)) < η) :
    ∃ G : Cross p d, hammingDistance f (fun T => G T) < δ := by
  let fTranspose : MatrixSpace d p → Sign := fun T => f T.transpose
  have htailTranspose :
      highRankTail (fun T => ((fTranspose T : Sign) : ℝ)) < η := by
    exact lt_of_eq_of_lt
      (highRankTail_transpose (fun T : MatrixSpace p d => ((f T : Sign) : ℝ))) htail
  obtain ⟨H, hH⟩ := hrobust p fTranspose htailTranspose
  refine ⟨H.transpose, ?_⟩
  have hdistance := hammingDistance_transpose_cross f H.transpose
  simp at hdistance
  rw [show (fun T => H.transpose T) = fun T => H T.transpose by
    funext T
    simp]
  rw [← hdistance]
  exact hH

end
end Grassmann.BilinearForms
