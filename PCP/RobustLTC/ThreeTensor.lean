import PCP.RobustLTC.Tensor
import Mathlib.Data.Fintype.BigOperators

/-!
# The three-axis tensor line characterization

The three-axis case of the converse of Proposition 2.5 of Ben-Sasson–Sudan, *Robust Locally
Testable Codes and Products of Codes*: if `M₁` and `M₂` have full row rank and every axis-parallel
line of a three-axis word lies in the corresponding component code, the word is a codeword of the
three-fold tensor code (`flattenThreeAxisWord_mem_matrixTensorCode_of_axisSlices`). The proof
groups the first two generator matrices into one product generator `pairGeneratorMatrix M₁ M₂`
and applies the two-factor characterization `Tensor.matrixTensorCode_iff_rows_cols` twice.
-/

namespace PCP.RobustLTC
section
namespace ThreeTensor

open scoped BigOperators
open Tensor

noncomputable section

variable {F K₁ K₂ K₃ N₁ N₂ N₃ : Type*} [Field F]
  [Fintype K₃]
  [Fintype N₁] [Fintype N₂]
  [DecidableEq K₁] [DecidableEq K₂]

/-- The generator matrix of the tensor product of the codes of `M₁` and `M₂`, with entries
`M₂ k₂ n₂ * M₁ k₁ n₁`. -/
def pairGeneratorMatrix (M₁ : Matrix K₁ N₁ F) (M₂ : Matrix K₂ N₂ F) :
    Matrix (K₂ × K₁) (N₂ × N₁) F :=
  fun k n => M₂ k.1 n.1 * M₁ k.2 n.2

/-- The tensor product of two matrices `R₁` and `R₂`, with entries `R₂ n₂ k₂ * R₁ n₁ k₁`; a right
inverse of `pairGeneratorMatrix M₁ M₂` when `R₁`, `R₂` are right inverses of `M₁`, `M₂`. -/
def pairRightInverse (R₁ : Matrix N₁ K₁ F) (R₂ : Matrix N₂ K₂ F) :
    Matrix (N₂ × N₁) (K₂ × K₁) F :=
  fun n k => R₂ n.1 k.1 * R₁ n.2 k.2

/-- If `M₁ * R₁ = 1` and `M₂ * R₂ = 1`, then `pairRightInverse R₁ R₂` is a right inverse of
`pairGeneratorMatrix M₁ M₂`. -/
theorem pairGeneratorMatrix_mul_pairRightInverse
    (M₁ : Matrix K₁ N₁ F) (M₂ : Matrix K₂ N₂ F)
    (R₁ : Matrix N₁ K₁ F) (R₂ : Matrix N₂ K₂ F)
    (h₁ : M₁ * R₁ = 1) (h₂ : M₂ * R₂ = 1) :
    pairGeneratorMatrix M₁ M₂ * pairRightInverse R₁ R₂ = 1 := by
  ext k k'
  rcases k with ⟨k₂, k₁⟩
  rcases k' with ⟨k₂', k₁'⟩
  change ∑ n : N₂ × N₁,
      (M₂ k₂ n.1 * M₁ k₁ n.2) *
        (R₂ n.1 k₂' * R₁ n.2 k₁') =
      (1 : Matrix (K₂ × K₁) (K₂ × K₁) F) (k₂, k₁) (k₂', k₁')
  rw [Fintype.sum_prod_type]
  change ∑ n₂ : N₂, ∑ n₁ : N₁,
      (M₂ k₂ n₂ * M₁ k₁ n₁) *
        (R₂ n₂ k₂' * R₁ n₁ k₁') = _
  have hpoint (n₂ : N₂) (n₁ : N₁) :
      (M₂ k₂ n₂ * M₁ k₁ n₁) *
          (R₂ n₂ k₂' * R₁ n₁ k₁') =
        (M₂ k₂ n₂ * R₂ n₂ k₂') *
          (M₁ k₁ n₁ * R₁ n₁ k₁') := by
    ring
  simp_rw [hpoint]
  have hfactor :
      (∑ n₂ : N₂, ∑ n₁ : N₁,
        (M₂ k₂ n₂ * R₂ n₂ k₂') *
          (M₁ k₁ n₁ * R₁ n₁ k₁')) =
        (∑ n₂ : N₂, M₂ k₂ n₂ * R₂ n₂ k₂') *
          (∑ n₁ : N₁, M₁ k₁ n₁ * R₁ n₁ k₁') := by
    calc
      (∑ n₂ : N₂, ∑ n₁ : N₁,
          (M₂ k₂ n₂ * R₂ n₂ k₂') *
            (M₁ k₁ n₁ * R₁ n₁ k₁')) =
          ∑ n₂ : N₂, (M₂ k₂ n₂ * R₂ n₂ k₂') *
            (∑ n₁ : N₁, M₁ k₁ n₁ * R₁ n₁ k₁') := by
        apply Finset.sum_congr rfl
        intro n₂ hn₂
        rw [Finset.mul_sum]
      _ = (∑ n₂ : N₂, M₂ k₂ n₂ * R₂ n₂ k₂') *
          (∑ n₁ : N₁, M₁ k₁ n₁ * R₁ n₁ k₁') := by
        rw [Finset.sum_mul]
  rw [hfactor]
  have hh₂ :
      (∑ n₂ : N₂, M₂ k₂ n₂ * R₂ n₂ k₂') =
        (1 : Matrix K₂ K₂ F) k₂ k₂' := by
    simpa [Matrix.mul_apply] using congrFun (congrFun h₂ k₂) k₂'
  have hh₁ :
      (∑ n₁ : N₁, M₁ k₁ n₁ * R₁ n₁ k₁') =
        (1 : Matrix K₁ K₁ F) k₁ k₁' := by
    simpa [Matrix.mul_apply] using congrFun (congrFun h₁ k₁) k₁'
  rw [hh₂, hh₁]
  by_cases h₂' : k₂ = k₂'
  · by_cases h₁' : k₁ = k₁' <;> simp [Matrix.one_apply, h₂', h₁']
  · by_cases h₁' : k₁ = k₁' <;> simp [Matrix.one_apply, h₂', h₁']

variable [Fintype K₁] [Fintype K₂]

/-- Full row rank of the two component generators gives full row rank after
grouping them into one product generator. -/
theorem pairGeneratorMatrix_injective
    (M₁ : Matrix K₁ N₁ F) (M₂ : Matrix K₂ N₂ F)
    (hM₁ : Function.Injective M₁.vecMulLinear)
    (hM₂ : Function.Injective M₂.vecMulLinear) :
    Function.Injective (pairGeneratorMatrix M₁ M₂).vecMulLinear := by
  obtain ⟨R₁, h₁⟩ := exists_rightInverse_of_vecMulLinear_injective M₁ hM₁
  obtain ⟨R₂, h₂⟩ := exists_rightInverse_of_vecMulLinear_injective M₂ hM₂
  have hright := pairGeneratorMatrix_mul_pairRightInverse M₁ M₂ R₁ R₂ h₁ h₂
  intro u v huv
  have huv' : Matrix.vecMul u (pairGeneratorMatrix M₁ M₂) =
      Matrix.vecMul v (pairGeneratorMatrix M₁ M₂) := by
    simpa only [Matrix.vecMulLinear_apply] using huv
  have hmul := congrArg
    (fun w => Matrix.vecMul w (pairRightInverse R₁ R₂)) huv'
  rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hright,
    Matrix.vecMul_one, Matrix.vecMul_one] at hmul
  exact hmul

omit [Fintype N₁] [Fintype N₂] [DecidableEq K₁] [DecidableEq K₂] in
/-- A matrix tensor codeword is a codeword of the grouped product generator. -/
theorem flattenMatrix_mem_generatorCode_of_matrixTensorCode
    (M₁ : Matrix K₁ N₁ F) (M₂ : Matrix K₂ N₂ F)
    {r : Matrix N₂ N₁ F} (hr : r ∈ matrixTensorCode M₁ M₂) :
    (fun p : N₂ × N₁ => r p.1 p.2) ∈
      generatorCode (pairGeneratorMatrix M₁ M₂) := by
  rcases hr with ⟨X, hX⟩
  refine ⟨fun k => X k.1 k.2, ?_⟩
  funext p
  rcases p with ⟨n₂, n₁⟩
  change ∑ k : K₂ × K₁, X k.1 k.2 *
      (M₂ k.1 n₂ * M₁ k.2 n₁) = _
  have hXentry := congrFun (congrFun hX n₂) n₁
  rw [← hXentry]
  change ∑ k : K₂ × K₁,
      X k.1 k.2 * (M₂ k.1 n₂ * M₁ k.2 n₁) =
    ∑ k₁ : K₁, (∑ k₂ : K₂, M₂ k₂ n₂ * X k₂ k₁) * M₁ k₁ n₁
  rw [Fintype.sum_prod_type]
  change ∑ k₂ : K₂, ∑ k₁ : K₁,
      X k₂ k₁ * (M₂ k₂ n₂ * M₁ k₁ n₁) = _
  calc
    (∑ k₂ : K₂, ∑ k₁ : K₁,
        X k₂ k₁ * (M₂ k₂ n₂ * M₁ k₁ n₁)) =
        ∑ k₂ : K₂, ∑ k₁ : K₁,
          (M₂ k₂ n₂ * X k₂ k₁) * M₁ k₁ n₁ := by
      apply Finset.sum_congr rfl
      intro k₂ hk₂
      apply Finset.sum_congr rfl
      intro k₁ hk₁
      ring
    _ = ∑ k₁ : K₁, ∑ k₂ : K₂,
          (M₂ k₂ n₂ * X k₂ k₁) * M₁ k₁ n₁ := by
      rw [Finset.sum_comm]
    _ = ∑ k₁ : K₁,
          (∑ k₂ : K₂, M₂ k₂ n₂ * X k₂ k₁) * M₁ k₁ n₁ := by
      apply Finset.sum_congr rfl
      intro k₁ hk₁
      rw [Finset.sum_mul]

/-- A three-axis word viewed as a matrix with the first two coordinates
grouped into one column index. -/
def flattenThreeAxisWord (r : N₃ → N₂ → N₁ → F) :
    Matrix N₃ (N₂ × N₁) F :=
  fun n₃ p => r n₃ p.1 p.2

/-- If `M₁` and `M₂` have full row rank and every axis-parallel line of the three-axis word `r`
lies in the corresponding code (of `M₁`, `M₂` or `M₃`), then `r`, with its first two axes grouped,
is a codeword of the tensor code of `pairGeneratorMatrix M₁ M₂` and `M₃`. -/
theorem flattenThreeAxisWord_mem_matrixTensorCode_of_axisSlices
    (M₁ : Matrix K₁ N₁ F) (M₂ : Matrix K₂ N₂ F)
    (M₃ : Matrix K₃ N₃ F)
    (hM₁ : Function.Injective M₁.vecMulLinear)
    (hM₂ : Function.Injective M₂.vecMulLinear)
    {r : N₃ → N₂ → N₁ → F}
    (hline₁ : ∀ n₃ n₂,
      (fun n₁ => r n₃ n₂ n₁) ∈ generatorCode M₁)
    (hline₂ : ∀ n₃ n₁,
      (fun n₂ => r n₃ n₂ n₁) ∈ generatorCode M₂)
    (hline₃ : ∀ n₂ n₁,
      (fun n₃ => r n₃ n₂ n₁) ∈ generatorCode M₃) :
    flattenThreeAxisWord r ∈
      matrixTensorCode (pairGeneratorMatrix M₁ M₂) M₃ := by
  rw [matrixTensorCode_iff_rows_cols (pairGeneratorMatrix M₁ M₂) M₃
    (pairGeneratorMatrix_injective M₁ M₂ hM₁ hM₂)]
  constructor
  · intro n₃
    let slice : Matrix N₂ N₁ F := fun n₂ n₁ => r n₃ n₂ n₁
    have h12 : slice ∈ matrixTensorCode M₁ M₂ :=
      (matrixTensorCode_iff_rows_cols M₁ M₂ hM₁).2 ⟨
        (fun n₂ => hline₁ n₃ n₂),
        (fun n₁ => hline₂ n₃ n₁)⟩
    rcases h12 with ⟨X, hX⟩
    refine ⟨fun k => X k.1 k.2, ?_⟩
    funext p
    rcases p with ⟨n₂, n₁⟩
    change ∑ k : K₂ × K₁,
        X k.1 k.2 *
          (M₂ k.1 n₂ * M₁ k.2 n₁) = r n₃ n₂ n₁
    have hXentry := congrFun (congrFun hX n₂) n₁
    have hXentry' :
        (M₂.transpose * X * M₁) n₂ n₁ = r n₃ n₂ n₁ := by
      simpa [slice] using hXentry
    rw [← hXentry']
    change ∑ k : K₂ × K₁,
        X k.1 k.2 * (M₂ k.1 n₂ * M₁ k.2 n₁) =
      ∑ k₁ : K₁, (∑ k₂ : K₂, M₂ k₂ n₂ * X k₂ k₁) * M₁ k₁ n₁
    rw [Fintype.sum_prod_type]
    change ∑ k₂ : K₂, ∑ k₁ : K₁,
        X k₂ k₁ * (M₂ k₂ n₂ * M₁ k₁ n₁) = _
    calc
      (∑ k₂ : K₂, ∑ k₁ : K₁,
          X k₂ k₁ * (M₂ k₂ n₂ * M₁ k₁ n₁)) =
          ∑ k₂ : K₂, ∑ k₁ : K₁,
            (M₂ k₂ n₂ * X k₂ k₁) * M₁ k₁ n₁ := by
        apply Finset.sum_congr rfl
        intro k₂ hk₂
        apply Finset.sum_congr rfl
        intro k₁ hk₁
        ring
      _ = ∑ k₁ : K₁, ∑ k₂ : K₂,
            (M₂ k₂ n₂ * X k₂ k₁) * M₁ k₁ n₁ := by
        rw [Finset.sum_comm]
      _ = ∑ k₁ : K₁,
            (∑ k₂ : K₂, M₂ k₂ n₂ * X k₂ k₁) * M₁ k₁ n₁ := by
        apply Finset.sum_congr rfl
        intro k₁ hk₁
        rw [Finset.sum_mul]
  · intro p
    rcases p with ⟨n₂, n₁⟩
    exact hline₃ n₂ n₁

end
end ThreeTensor
end
end PCP.RobustLTC
