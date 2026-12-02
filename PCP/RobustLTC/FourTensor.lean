import PCP.RobustLTC.ThreeTensor

/-!
# The four-axis tensor line characterization

This file proves the four-axis case of the converse of Proposition 2.5 of Ben-Sasson–Sudan,
*Robust Locally Testable Codes and Products of Codes*: a four-axis word all of whose axis-parallel
lines lie in the component codes is a tensor codeword. The first three axes are grouped into one
index, the three-axis case (`PCP.RobustLTC.ThreeTensor`) is applied to each slice, and the
two-factor characterization is applied at the outer level.
-/

namespace PCP.RobustLTC
section
namespace FourTensor

open Tensor
open ThreeTensor

noncomputable section

variable {F K₁ K₂ K₃ K₄ N₁ N₂ N₃ N₄ : Type*} [Field F]
  [Fintype K₁] [Fintype K₂] [Fintype K₃] [Fintype K₄]
  [Fintype N₁] [Fintype N₂] [Fintype N₃]
  [DecidableEq K₁] [DecidableEq K₂] [DecidableEq K₃]

/-- A four-axis word viewed as a matrix with the first three coordinates
grouped into one column index. -/
def flattenFourAxisWord (r : N₄ → N₃ → N₂ → N₁ → F) :
    Matrix N₄ (N₃ × (N₂ × N₁)) F :=
  fun n₄ p => r n₄ p.1 p.2.1 p.2.2

/-- If `M₁, M₂, M₃` have full row rank and every axis-parallel line of the four-axis word `r`
lies in the corresponding component code, then `r`, with its first three coordinates grouped,
lies in the tensor code of the grouped generator `pairGeneratorMatrix (pairGeneratorMatrix M₁ M₂)
M₃` and `M₄`. -/
theorem flattenFourAxisWord_mem_matrixTensorCode_of_axisSlices
    (M₁ : Matrix K₁ N₁ F) (M₂ : Matrix K₂ N₂ F)
    (M₃ : Matrix K₃ N₃ F) (M₄ : Matrix K₄ N₄ F)
    (hM₁ : Function.Injective M₁.vecMulLinear)
    (hM₂ : Function.Injective M₂.vecMulLinear)
    (hM₃ : Function.Injective M₃.vecMulLinear)
    {r : N₄ → N₃ → N₂ → N₁ → F}
    (hline₁ : ∀ n₄ n₃ n₂,
      (fun n₁ => r n₄ n₃ n₂ n₁) ∈ generatorCode M₁)
    (hline₂ : ∀ n₄ n₃ n₁,
      (fun n₂ => r n₄ n₃ n₂ n₁) ∈ generatorCode M₂)
    (hline₃ : ∀ n₄ n₂ n₁,
      (fun n₃ => r n₄ n₃ n₂ n₁) ∈ generatorCode M₃)
    (hline₄ : ∀ n₃ n₂ n₁,
      (fun n₄ => r n₄ n₃ n₂ n₁) ∈ generatorCode M₄) :
    flattenFourAxisWord r ∈
      matrixTensorCode
        (pairGeneratorMatrix (pairGeneratorMatrix M₁ M₂) M₃) M₄ := by
  have hP₁₂ := pairGeneratorMatrix_injective M₁ M₂ hM₁ hM₂
  have hP₁₂₃ := pairGeneratorMatrix_injective
    (pairGeneratorMatrix M₁ M₂) M₃ hP₁₂ hM₃
  rw [matrixTensorCode_iff_rows_cols
    (pairGeneratorMatrix (pairGeneratorMatrix M₁ M₂) M₃) M₄ hP₁₂₃]
  constructor
  · intro n₄
    have h₃ :
        (fun (n₃ : N₃) (p : N₂ × N₁) => r n₄ n₃ p.1 p.2) ∈
          matrixTensorCode (pairGeneratorMatrix M₁ M₂) M₃ :=
      flattenThreeAxisWord_mem_matrixTensorCode_of_axisSlices
        M₁ M₂ M₃ hM₁ hM₂
        (fun n₃ n₂ => hline₁ n₄ n₃ n₂)
        (fun n₃ n₁ => hline₂ n₄ n₃ n₁)
        (fun n₂ n₁ => hline₃ n₄ n₂ n₁)
    exact flattenMatrix_mem_generatorCode_of_matrixTensorCode
      (pairGeneratorMatrix M₁ M₂) M₃ h₃
  · intro p
    rcases p with ⟨n₃, n₂n₁⟩
    rcases n₂n₁ with ⟨n₂, n₁⟩
    exact hline₄ n₃ n₂ n₁

end
end FourTensor
end
end PCP.RobustLTC
