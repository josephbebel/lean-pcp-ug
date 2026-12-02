import Grassmann.BilinearForms.Cross.FourierExpansion
import Grassmann.BilinearForms.RankOne.Factorization

/-!
# High-rank Fourier tail

This file defines the Fourier tail above rank one, `highRankTail f = ∑_{rank A ≥ 2} f̂(A)²` (the
quantity `ε(g)` of "Dimension-Free Stability of Boolean Degree One on Binary Bilinear Forms
Graphs"), shows that it lies in `[0, 1]` for sign functions, and proves the easy direction of the
classification: every generalized cross has zero high-rank tail. The proof uses the Fourier
expansion of a cross along its two rulings and the fact that every outer-product matrix has rank
at most one.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

open scoped BigOperators

/-- The Fourier tail above rank one: the squared Fourier mass `∑_{rank A ≥ 2} f̂(A)²` on matrix
frequencies of rank at least two. -/
def highRankTail {p q : ℕ} (f : MatrixSpace p q → ℝ) : ℝ :=
  ∑ A : MatrixSpace p q with 2 ≤ A.rank, (matrixFourierCoeff f A) ^ 2

theorem highRankTail_nonneg {p q : ℕ} (f : MatrixSpace p q → ℝ) :
    0 ≤ highRankTail f := by
  unfold highRankTail
  positivity

/-- The high-rank tail is bounded by the full squared `L²` mass. -/
theorem highRankTail_le_full_avg_sq {p q : ℕ} (f : MatrixSpace p q → ℝ) :
    highRankTail f ≤ Probability.avg (fun T ↦ f T ^ 2) := by
  unfold highRankTail
  calc
    (∑ A : MatrixSpace p q with 2 ≤ A.rank, (matrixFourierCoeff f A) ^ 2) ≤
        ∑ A : MatrixSpace p q, (matrixFourierCoeff f A) ^ 2 := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun A _ _ ↦ sq_nonneg (matrixFourierCoeff f A))
    _ = Probability.avg (fun T ↦ f T ^ 2) := (matrixFourier_parseval f).symm

/-- A sign-valued function has at most unit high-rank Fourier mass. -/
theorem highRankTail_sign_le_one {p q : ℕ} (g : MatrixSpace p q → Sign) :
    highRankTail (fun T ↦ ((g T : Sign) : ℝ)) ≤ 1 := by
  calc
    highRankTail (fun T ↦ ((g T : Sign) : ℝ)) ≤
        Probability.avg (fun T ↦ ((g T : Sign) : ℝ) ^ 2) :=
      highRankTail_le_full_avg_sq _
    _ = Probability.avg (fun _ : MatrixSpace p q ↦ (1 : ℝ)) := by
      apply Probability.avg_eq_of_const
      intro T
      rcases (g T).2 with h | h <;> rw [h] <;> norm_num
    _ = 1 := Probability.avg_const 1

/-- The high-rank Fourier tail of a sign function lies in `[0, 1]`. -/
theorem highRankTail_sign_mem_Icc {p q : ℕ} (g : MatrixSpace p q → Sign) :
    highRankTail (fun T ↦ ((g T : Sign) : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨highRankTail_nonneg _, highRankTail_sign_le_one g⟩

/-- A generalized cross has no Fourier mass on frequencies of rank at least two. -/
@[simp] theorem Cross.highRankTail_eq_zero {p q : ℕ} (G : Cross p q) :
    highRankTail (fun T => ((G T : Sign) : ℝ)) = 0 := by
  rcases G.exists_rulings_fourierCoeff_eq_zero with ⟨u, v, hcoeff⟩
  unfold highRankTail
  apply Finset.sum_eq_zero
  intro A hA
  have hrank : 2 ≤ A.rank := (Finset.mem_filter.mp hA).2
  have hrow : ∀ w, A ≠ outerProduct u w := by
    intro w hAw
    subst A
    have hle := rank_outerProduct_le_one u w
    omega
  have hcolumn : ∀ x, A ≠ outerProduct x v := by
    intro x hAx
    subst A
    have hle := rank_outerProduct_le_one x v
    omega
  rw [hcoeff A hrow hcolumn]
  norm_num

/-- Every function represented by explicit generalized-cross data has zero high-rank tail. -/
theorem IsGeneralizedCross.highRankTail_eq_zero {p q : ℕ} {f : MatrixSpace p q → Sign}
    (hf : IsGeneralizedCross f) :
    highRankTail (fun T => ((f T : Sign) : ℝ)) = 0 := by
  rcases hf with ⟨G, hG⟩
  rw [show (fun T => ((f T : Sign) : ℝ)) = fun T => ((G T : Sign) : ℝ) by
    funext T
    rw [hG T]]
  exact G.highRankTail_eq_zero

end
end Grassmann.BilinearForms
