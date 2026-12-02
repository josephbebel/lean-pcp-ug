import PCP.RobustLTC.Projection
import PCP.RobustLTC.Tensor

/-!
# Uniqueness of a two-factor tensor extension

This file proves the two-factor case of Proposition 3.1 of Ben-Sasson–Sudan, *Robust Locally
Testable Codes and Products of Codes*. Codes are given by generator matrices, and the tensor code
of `M₁, M₂` consists of the matrices `M₂ᵀ X M₁`. If each component code is determined by its
restriction to a retained coordinate set, then every word of the tensor code of the restricted
generators extends to exactly one word of the original tensor code; with Hamming-distance
hypotheses this is `existsUnique_tensorCode_extension_of_hammingDistance`.
-/

namespace PCP.RobustLTC
section
namespace ProjectionTensor

open Projection
open Tensor

noncomputable section

/-- Restrict the coordinate columns of a generator matrix. -/
def restrictGeneratorMatrix {F K N : Type*} (I : Finset N)
    (M : Matrix K N F) : Matrix K I F :=
  fun k i => M k i.1

/-- Restriction commutes with right multiplication by a generator matrix. -/
theorem restrict_vecMul_eq
    {F K N : Type*} [Field F] [Fintype K]
    (M : Matrix K N F) (I : Finset N) (u : K → F) :
    restrictWord I (M.vecMulLinear u) =
      (restrictGeneratorMatrix I M).vecMulLinear u := by
  funext i
  change (∑ k : K, u k * M k i.1) = ∑ k : K, u k * M k i.1
  rfl

/-- The restricted generator matrix generates the projected code. -/
theorem generatorCode_restrictGeneratorMatrix_eq_projectedCode
    {F K N : Type*} [Field F] [Fintype K]
    (M : Matrix K N F) (I : Finset N) :
    generatorCode (restrictGeneratorMatrix I M) =
      projectedCode (generatorCode M) I := by
  ext v
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨M.vecMulLinear u, ?_⟩
    constructor
    · exact ⟨u, rfl⟩
    · exact (restrict_vecMul_eq M I u).trans hu
  · rintro ⟨v₀, ⟨hv₀, hv⟩⟩
    rcases hv₀ with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    have hv' : restrictWord I (M.vecMulLinear u) = v := by
      rw [hu]
      exact hv
    exact (restrict_vecMul_eq M I u).symm.trans hv'

/-- Restrict a matrix to a finite rectangle of row and column coordinates. -/
def restrictMatrix {F N₁ N₂ : Type*} (I₂ : Finset N₂) (I₁ : Finset N₁)
    (r : Matrix N₂ N₁ F) : Matrix I₂ I₁ F :=
  fun i₂ i₁ => r i₂.1 i₁.1

/-- Restricting `M₂ᵀ X M₁` to the rectangle `I₂ × I₁` gives the same product with the
restricted generator matrices. -/
theorem restrictMatrix_tensor_eq
    {F K₁ K₂ N₁ N₂ : Type*} [Field F]
    [Fintype K₁] [Fintype K₂]
    (M₁ : Matrix K₁ N₁ F) (M₂ : Matrix K₂ N₂ F)
    (I₁ : Finset N₁) (I₂ : Finset N₂)
    (X : Matrix K₂ K₁ F) :
    restrictMatrix I₂ I₁ (M₂.transpose * X * M₁) =
      (restrictGeneratorMatrix I₂ M₂).transpose * X *
        restrictGeneratorMatrix I₁ M₁ := by
  ext i₂ i₁
  change
    (∑ k₁ : K₁, (∑ k₂ : K₂, M₂ k₂ i₂.1 * X k₂ k₁) * M₁ k₁ i₁.1) =
      ∑ k₁ : K₁, (∑ k₂ : K₂, M₂ k₂ i₂.1 * X k₂ k₁) * M₁ k₁ i₁.1
  rfl

/-- If restriction to `I₁` is injective on the code of `M₁` and restriction to `I₂` is injective
on the code of `M₂`, then restriction to `I₂ × I₁` is injective on their tensor code. -/
theorem restrictMatrix_injectiveOn_matrixTensorCode
    {F K₁ K₂ N₁ N₂ : Type*} [Field F]
    [Fintype K₁] [Fintype K₂]
    (M₁ : Matrix K₁ N₁ F) (M₂ : Matrix K₂ N₂ F)
    (I₁ : Finset N₁) (I₂ : Finset N₂)
    (hI₁ : Set.InjOn (restrictWord I₁) (generatorCode M₁))
    (hI₂ : Set.InjOn (restrictWord I₂) (generatorCode M₂)) :
    Set.InjOn (restrictMatrix I₂ I₁) (matrixTensorCode M₁ M₂) := by
  intro r hr s hs hEq
  have hrow_eq (i₂ : N₂) (hi₂ : i₂ ∈ I₂) :
      Matrix.row r i₂ = Matrix.row s i₂ := by
    apply hI₁ (matrixTensorCode_row_mem M₁ M₂ hr i₂)
      (matrixTensorCode_row_mem M₁ M₂ hs i₂)
    funext i₁
    have he := congrFun (congrFun hEq ⟨i₂, hi₂⟩) i₁
    simpa [restrictMatrix, restrictWord] using he
  have hcol_eq (i₁ : N₁) :
      Matrix.col r i₁ = Matrix.col s i₁ := by
    apply hI₂ (matrixTensorCode_col_mem M₁ M₂ hr i₁)
      (matrixTensorCode_col_mem M₁ M₂ hs i₁)
    funext i₂
    simpa [restrictWord] using congrFun (hrow_eq i₂.1 i₂.2) i₁
  ext i₂ i₁
  exact congrFun (hcol_eq i₁) i₂

/-- Every tensor word for the restricted generators extends to an original
tensor word by using the same coefficient matrix. -/
theorem exists_tensorCode_extension_of_projected
    {F K₁ K₂ N₁ N₂ : Type*} [Field F]
    [Fintype K₁] [Fintype K₂]
    (M₁ : Matrix K₁ N₁ F) (M₂ : Matrix K₂ N₂ F)
    (I₁ : Finset N₁) (I₂ : Finset N₂)
    {q : Matrix I₂ I₁ F}
    (hq : q ∈ matrixTensorCode
      (restrictGeneratorMatrix I₁ M₁) (restrictGeneratorMatrix I₂ M₂)) :
    ∃ r : Matrix N₂ N₁ F,
      r ∈ matrixTensorCode M₁ M₂ ∧ restrictMatrix I₂ I₁ r = q := by
  rcases hq with ⟨X, hX⟩
  refine ⟨M₂.transpose * X * M₁, ⟨X, rfl⟩, ?_⟩
  rw [restrictMatrix_tensor_eq]
  exact hX

/-- Two-factor case of Proposition 3.1: if restriction to `I₁` and to `I₂` is injective on the
two component codes, every word `q` of the tensor code of the restricted generators is the
restriction of exactly one word of the tensor code of `M₁, M₂`. -/
theorem existsUnique_tensorCode_extension_of_projected
    {F K₁ K₂ N₁ N₂ : Type*} [Field F]
    [Fintype K₁] [Fintype K₂]
    (M₁ : Matrix K₁ N₁ F) (M₂ : Matrix K₂ N₂ F)
    (I₁ : Finset N₁) (I₂ : Finset N₂)
    (hI₁ : Set.InjOn (restrictWord I₁) (generatorCode M₁))
    (hI₂ : Set.InjOn (restrictWord I₂) (generatorCode M₂))
    {q : Matrix I₂ I₁ F}
    (hq : q ∈ matrixTensorCode
      (restrictGeneratorMatrix I₁ M₁) (restrictGeneratorMatrix I₂ M₂)) :
    ∃! r : Matrix N₂ N₁ F,
      r ∈ matrixTensorCode M₁ M₂ ∧ restrictMatrix I₂ I₁ r = q := by
  obtain ⟨r, hr, hrestrict⟩ :=
    exists_tensorCode_extension_of_projected M₁ M₂ I₁ I₂ hq
  refine ⟨r, ⟨hr, hrestrict⟩, ?_⟩
  intro s hs
  exact (restrictMatrix_injectiveOn_matrixTensorCode M₁ M₂ I₁ I₂ hI₁ hI₂
    hr hs.1 (hrestrict.trans hs.2.symm)).symm

/-- Two-factor case of Proposition 3.1 from distance hypotheses: if distinct codewords of the
code of `Mᵢ` have Hamming distance at least `dᵢ` and `|Nᵢ| - dᵢ < |Iᵢ|`, every word of the tensor
code of the restricted generators extends uniquely to a word of the tensor code of `M₁, M₂`. -/
theorem existsUnique_tensorCode_extension_of_hammingDistance
    {F K₁ K₂ N₁ N₂ : Type*} [Field F] [DecidableEq F]
    [Fintype K₁] [Fintype K₂]
    [Fintype N₁] [DecidableEq N₁] [Fintype N₂] [DecidableEq N₂]
    (M₁ : Matrix K₁ N₁ F) (M₂ : Matrix K₂ N₂ F)
    (d₁ d₂ : ℕ)
    (hd₁ : d₁ ≤ Fintype.card N₁)
    (hsep₁ : ∀ ⦃x y⦄, x ∈ generatorCode M₁ → y ∈ generatorCode M₁ →
      x ≠ y → d₁ ≤ hammingDistance x y)
    (I₁ : Finset N₁) (hI₁ : Fintype.card N₁ - d₁ < I₁.card)
    (hd₂ : d₂ ≤ Fintype.card N₂)
    (hsep₂ : ∀ ⦃x y⦄, x ∈ generatorCode M₂ → y ∈ generatorCode M₂ →
      x ≠ y → d₂ ≤ hammingDistance x y)
    (I₂ : Finset N₂) (hI₂ : Fintype.card N₂ - d₂ < I₂.card)
    {q : Matrix I₂ I₁ F}
    (hq : q ∈ matrixTensorCode
      (restrictGeneratorMatrix I₁ M₁) (restrictGeneratorMatrix I₂ M₂)) :
    ∃! r : Matrix N₂ N₁ F,
      r ∈ matrixTensorCode M₁ M₂ ∧ restrictMatrix I₂ I₁ r = q := by
  exact existsUnique_tensorCode_extension_of_projected M₁ M₂ I₁ I₂
    (restrictWord_injectiveOn_of_hammingDistance
      (generatorCode M₁) d₁ hd₁ hsep₁ I₁ hI₁)
    (restrictWord_injectiveOn_of_hammingDistance
      (generatorCode M₂) d₂ hd₂ hsep₂ I₂ hI₂) hq

end
end ProjectionTensor
end
end PCP.RobustLTC
