import ForMathlib.Algebra.BigOperators.FiberSquares
import ForMathlib.LinearAlgebra.Matrix.RankOnePairCount
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Squared norms of rank-one convolutions

Sum the products of the input coefficients over each addition fiber.
On a fixed output rank the fiber counts give squared norm bounds for
two inputs and for a number of inputs equal to the output rank.
-/

open Classical

namespace Matrix

variable {K m n 𝕜 : Type*} [Field K] [Fintype m] [Fintype n] [Fintype K] [NormedField 𝕜]

/-- The convolution of a finite family of weights supported on rank-one matrices. -/
noncomputable def rankOneConvolution {ι : Type*} [Fintype ι]
    (c : ι → {B : Matrix m n K // B.rank = 1} → 𝕜) (A : Matrix m n K) : 𝕜 :=
  ∑ B : ι → {B : Matrix m n K // B.rank = 1},
    if ∑ i, (B i).val = A then ∏ i, c i (B i) else 0

/-- The product of the squared norms of the separate input weights. -/
noncomputable def rankOneInputEnergy {ι : Type*} [Fintype ι]
    (c : ι → {B : Matrix m n K // B.rank = 1} → 𝕜) : ℝ :=
  ∏ i, ∑ B, ‖c i B‖ ^ 2

/-- Total squared norm of the convolution on outputs of rank r. -/
noncomputable def rankOneConvolutionEnergy {ι : Type*} [Fintype ι]
    (c : ι → {B : Matrix m n K // B.rank = 1} → 𝕜) (r : ℕ) : ℝ :=
  ∑ A ∈ Finset.univ.filter (fun A : Matrix m n K => A.rank = r), ‖rankOneConvolution c A‖ ^ 2

/-- On a selected set of outputs, a uniform bound on the addition fibers
controls the squared convolution norm by a product of input energies. -/
theorem sum_rankOneConvolution_norm_sq_le_of_card_le {ι : Type*} [Fintype ι]
    (s : Finset (Matrix m n K)) (c : ι → {B : Matrix m n K // B.rank = 1} → 𝕜)
    (N : ℕ) (hN : ∀ A ∈ s,
      Nat.card {B : ι → {B : Matrix m n K // B.rank = 1} // ∑ i, (B i).val = A} ≤ N) :
    (∑ A ∈ s, ‖rankOneConvolution c A‖ ^ 2) ≤ (N : ℝ) * rankOneInputEnergy c := by
  let output (B : ι → {B : Matrix m n K // B.rank = 1}) : Matrix m n K := ∑ i, (B i).val
  have h := ForMathlib.sum_norm_fiber_sum_sq_le_of_card_le output
    (fun B => ∏ i, c i (B i)) s N (fun A hA => by
      rw [← Nat.card_eq_fintype_card]
      exact hN A hA)
  have henergy : (∑ B : ι → {B : Matrix m n K // B.rank = 1}, ‖∏ i, c i (B i)‖ ^ 2) =
      ∏ i, ∑ B, ‖c i B‖ ^ 2 := by
    simp_rw [norm_prod, ← Finset.prod_pow]
    exact (Fintype.prod_sum (fun i B => ‖c i B‖ ^ 2)).symm
  rw [henergy] at h
  exact h

/-- For two inputs the exact rank-dependent fiber size controls the squared
convolution norm at each output rank. -/
theorem sum_rankOneConvolution_two_norm_sq_le
    (c : Fin 2 → {B : Matrix m n K // B.rank = 1} → 𝕜) (r : ℕ) :
    rankOneConvolutionEnergy c r ≤
        (rankOneTwoSumsFiberSize (Fintype.card K) (Fintype.card m) (Fintype.card n) r : ℝ) *
          rankOneInputEnergy c := by
  unfold rankOneConvolutionEnergy
  apply sum_rankOneConvolution_norm_sq_le_of_card_le
  intro A hA
  rw [natCard_rankOneTwoSums, (Finset.mem_filter.mp hA).2]

/-- Keep a separate output weight and fiber size for each tuple of
summands. This retains the energy on the selected outputs. -/
theorem sum_mul_rankOneConvolution_norm_sq_le {ι : Type*} [Fintype ι]
    (c : ι → {B : Matrix m n K // B.rank = 1} → 𝕜)
    (s : Finset (Matrix m n K)) (w : Matrix m n K → ℝ) (hw : ∀ A ∈ s, 0 ≤ w A)
    (N : Matrix m n K → ℕ) (hN : ∀ A,
      Nat.card {B : ι → {B : Matrix m n K // B.rank = 1} // ∑ i, (B i).val = A} = N A) :
    (∑ A ∈ s, w A * ‖rankOneConvolution c A‖ ^ 2) ≤
      ∑ B : ι → {B : Matrix m n K // B.rank = 1},
        if (∑ i, (B i).val) ∈ s then
          (w (∑ i, (B i).val) * (N (∑ i, (B i).val) : ℝ)) * (∏ i, ‖c i (B i)‖ ^ 2)
        else 0 := by
  let output (B : ι → {B : Matrix m n K // B.rank = 1}) : Matrix m n K := ∑ i, (B i).val
  have hcard (A : Matrix m n K) : Fintype.card {B // output B = A} = N A := by
    rw [← Nat.card_eq_fintype_card]
    exact hN A
  refine (ForMathlib.sum_mul_norm_fiber_sum_sq_le output
    (fun B => ∏ i, c i (B i)) s w hw).trans_eq ?_
  apply Finset.sum_congr rfl
  intro B _
  rw [hcard, norm_prod, ← Finset.prod_pow]

/-- For r input weights, the rank-r output sector is controlled by the
count of minimal ordered rank-one decompositions. -/
theorem sum_rankOneConvolution_minimal_norm_sq_le (r : ℕ)
    (c : Fin r → {B : Matrix m n K // B.rank = 1} → 𝕜) :
    rankOneConvolutionEnergy c r ≤
        (((∏ i : Fin r, (Fintype.card K ^ r - Fintype.card K ^ i.val)) /
          (Fintype.card K - 1) ^ r : ℕ) : ℝ) * rankOneInputEnergy c := by
  unfold rankOneConvolutionEnergy
  apply sum_rankOneConvolution_norm_sq_le_of_card_le
  intro A hA
  exact (natCard_rankOneSums A r (Finset.mem_filter.mp hA).2).le

end Matrix
