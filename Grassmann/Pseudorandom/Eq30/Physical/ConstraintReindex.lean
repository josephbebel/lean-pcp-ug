import Grassmann.Pseudorandom.Eq30.Diagonal.NormalizedConstraintReindex
import Grassmann.Pseudorandom.Eq30.Physical.SourceDiagonal

/-!
# Reindexing the physical coefficient constraint

This file identifies the physical equation-(29) four-source constraint sum, weighted by the
restricted Fourier coefficient product, with the split restricted-coefficient constraint
(`physicalConstraint_eq_splitConstraint`), and identifies the normalized four-coefficient diagonal
with the same physical constraint (`normalizedSourceDiagonal_eq_physicalConstraint`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The physical four-source constraint sum, weighted by the restricted Fourier coefficient
product, equals the split restricted-coefficient constraint
`MainTheorem.Eq30.splitRestrictedCoefficientConstraint`. -/
theorem MainTheorem.Eq30.physicalConstraint_eq_splitConstraint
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
    data.source.physicalConstraintSum A hnormal data.hUsup
        (MainTheorem.Eq30.restrictedSourceProduct
          data hnormal B F rows static) =
      MainTheorem.Eq30.splitRestrictedCoefficientConstraint
        data hnormal B F rows static := by
  classical
  unfold Basis26.Source.physicalConstraintSum
    MainTheorem.Eq30.restrictedSourceProduct
  have hcleared := Equiv.sum_comp
    (MainTheorem.Eq30.clearedSourceEquiv data V)
    (fun cleared ↦ ∑ fourthStatic,
      MainTheorem.Eq30.normalizedCoefficientProduct data hnormal B F rows static
          (data.source.completeFourthFrequency (cleared, fourthStatic))
          cleared.1 cleared.2.1 cleared.2.2.1 *
        if data.source.physicalFourSourceFrequency A hnormal data.hUsup
            (cleared, fourthStatic) = 0 then 1 else 0)
  rw [Fintype.sum_prod_type]
  rw [← hcleared]
  let K1 := Eq29.ClearedK1Index data.source.sharedA2.n1
    data.source.sharedA2.n2 data.source.sharedA2.n5
    data.source.sharedA2.n6 data.source.a7Rank
    data.source.a7ComplementCount data.source.delta1Count
  let K2 := Eq29.ClearedK2Index data.source.sharedA2.n1
    data.source.sharedA2.n3 data.source.sharedA2.n5 data.source.a7Rank
    data.source.a7ComplementCount data.source.delta1Count
  let K3 := Eq29.ClearedK3Index data.source.sharedA2.n1
    data.source.sharedA2.n2 data.source.sharedA2.n3
    data.source.sharedA2.n4 data.source.a7Rank
    data.source.a7ComplementCount data.source.delta1Count
  let K4 := Eq29.ClearedK4Index data.source.sharedA2.n1
    data.source.sharedA2.n2 data.source.sharedA2.n3
    data.source.sharedA2.n4 data.source.sharedA2.n5
    data.source.sharedA2.n6 data.source.a7Rank data.source.delta1Count
  let : Fintype (K1 → V) := Pi.instFintype
  let : Fintype (K2 → V) := Pi.instFintype
  let : Fintype (K3 → V) := Pi.instFintype
  let : Fintype (K4 → V) := Pi.instFintype
  let : Fintype (MainTheorem.Eq30.ClearedSourceProduct data V) :=
    instFintypeProd _ _
  have htuple := Equiv.sum_comp
    (MainTheorem.Eq30.clearedSourceTupleEquivProduct data V).symm
    (fun source ↦ ∑ fourthStatic,
      MainTheorem.Eq30.normalizedCoefficientProduct data hnormal B F rows static
          (data.source.completeFourthFrequency
            (MainTheorem.Eq30.clearedSourceEquiv data V source, fourthStatic))
          (MainTheorem.Eq30.clearedSourceEquiv data V source).1
          (MainTheorem.Eq30.clearedSourceEquiv data V source).2.1
          (MainTheorem.Eq30.clearedSourceEquiv data V source).2.2.1 *
        if data.source.physicalFourSourceFrequency A hnormal data.hUsup
            (MainTheorem.Eq30.clearedSourceEquiv data V source, fourthStatic) = 0
          then 1 else 0)
  rw [← htuple]
  unfold MainTheorem.Eq30.splitRestrictedCoefficientConstraint
  simp only [MainTheorem.Eq30.ClearedSourceProduct, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  apply Finset.sum_congr rfl
  intro third _
  apply Finset.sum_congr rfl
  intro fourth _
  apply Finset.sum_congr rfl
  intro fourthStatic _
  rfl

/-- The normalized four-coefficient diagonal is exactly the physical source
constraint with the restricted coefficient product as its weight. -/
theorem MainTheorem.Eq30.normalizedSourceDiagonal_eq_physicalConstraint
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
      data.source.physicalConstraintSum A hnormal data.hUsup
        (MainTheorem.Eq30.restrictedSourceProduct
          data hnormal B F rows static) := by
  rw [MainTheorem.Eq30.normalizedSourceDiagonal_eq_splitConstraint
    data hnormal B F rows static]
  exact (MainTheorem.Eq30.physicalConstraint_eq_splitConstraint
    data hnormal B F rows static).symm

end Grassmann.Pseudorandom
