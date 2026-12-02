import Grassmann.Pseudorandom.Eq30.Diagonal.RestrictedCoefficientConstraint

/-!
# Splitting the fourth frequency in the `K`-frequency sum

Part of the derivation of equation (30) in Section 7 of Khot–Minzer–Safra (KMS), "Pseudorandom
sets in Grassmann graph have near-perfect expansion" (ECCC TR18-006). The frequency on the full
coefficient index `K₄ ⊕ Static` of the fourth row is split into its `K₄` and static parts, and the
finite sums of `normalizedSourceDiagonal` are reordered
(`MainTheorem.Eq30.normalizedSourceDiagonal_eq_splitConstraint`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- Moving the outermost of four finite sums to the innermost position. -/
theorem MainTheorem.Eq30.sum_rotateFour
    {K4 K1 K2 K3 R : Type*}
    [Fintype K4] [Fintype K1] [Fintype K2] [Fintype K3]
    [AddCommMonoid R] (weight : K4 → K1 → K2 → K3 → R) :
    (∑ fourth, ∑ first, ∑ second, ∑ third,
        weight fourth first second third) =
      ∑ first, ∑ second, ∑ third, ∑ fourth,
        weight fourth first second third := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro first _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro second _
  rw [Finset.sum_comm]

/-- `normalizedSourceDiagonal` equals `splitRestrictedCoefficientConstraint`, the same sum with the
fourth frequency split into its `K₄` and static parts, the `K₁`, `K₂`, `K₃` sums outermost, and the
zero-frequency condition stated through `physicalFourSourceFrequency`. -/
theorem MainTheorem.Eq30.normalizedSourceDiagonal_eq_splitConstraint
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V) :
    MainTheorem.Eq30.normalizedSourceDiagonal data hnormal B F rows static =
      MainTheorem.Eq30.splitRestrictedCoefficientConstraint
        data hnormal B F rows static := by
  classical
  rw [MainTheorem.Eq30.normalizedSourceDiagonal]
  unfold MainTheorem.Eq30.normalizedDiagonalSummand
    MainTheorem.Eq30.splitRestrictedCoefficientConstraint
  rw [MainTheorem.Eq30.sum_rotateFour]
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  apply Finset.sum_congr rfl
  intro third _
  rw [MainTheorem.Eq30.sum_completeFourthFrequency data]
  apply Finset.sum_congr rfl
  intro fourth _
  apply Finset.sum_congr rfl
  intro fourthStatic _
  change
    MainTheorem.Eq30.normalizedCoefficientProduct data hnormal B F rows static
          (Sum.elim fourth fourthStatic) first second third *
        (if MainTheorem.Eq30.normalizedSourceFrequency data hnormal
            (Sum.elim fourth fourthStatic, first, second, third) = 0
          then 1 else 0) =
      MainTheorem.Eq30.normalizedCoefficientProduct data hnormal B F rows static
          (Sum.elim fourth fourthStatic) first second third *
        if data.source.physicalFourSourceFrequency A hnormal data.hUsup
            ((first, second, third, fourth), fourthStatic) = 0
          then 1 else 0
  apply congrArg (MainTheorem.Eq30.normalizedCoefficientProduct
      data hnormal B F rows static (Sum.elim fourth fourthStatic)
        first second third * ·)
  apply if_congr
  · exact MainTheorem.Eq30.restrictedSourceFrequency_zero_iff_physical
      data hnormal ((first, second, third, fourth), fourthStatic)
  · rfl
  · rfl

end Grassmann.Pseudorandom
