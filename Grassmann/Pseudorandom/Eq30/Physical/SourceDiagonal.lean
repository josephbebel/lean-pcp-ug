import Grassmann.Pseudorandom.Eq30.Diagonal.CanonicalSourceReindex
import Grassmann.Pseudorandom.Eq30.Diagonal.ConstraintReindex

/-!
# Canonical to physical source diagonal

The complete fourth source is split as `K4 ⊕ Static`, and the four canonical fiber amplitudes are
multiplied into the weight `physicalSourceWeight` of the signed physical equation-(29)
constraint. The main result, `canonicalSourceDiagonal_eq_physicalConstraint`, identifies the
canonical source diagonal with that constraint sum.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The four cleared physical source frequencies, one `V`-valued function on each of the cleared
index sets `K1`, ..., `K4`, in the order of the paper. -/
structure MainTheorem.Eq30.ClearedSourceTuple
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) where
  first : Eq29.ClearedK1Index data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count → V
  second : Eq29.ClearedK2Index data.source.sharedA2.n1 data.source.sharedA2.n3
        data.source.sharedA2.n5 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count → V
  third : Eq29.ClearedK3Index data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count → V
  fourth : Eq29.ClearedK4Index data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.sharedA2.n3 data.source.sharedA2.n4
            data.source.sharedA2.n5 data.source.sharedA2.n6
            data.source.a7Rank data.source.delta1Count → V

/-- The cleared four-source tuple as an iterated product type, used to give
`ClearedSourceTuple` its `Fintype` instance. -/
abbrev MainTheorem.Eq30.ClearedSourceProduct
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  (Eq29.ClearedK1Index data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count → V) ×
    (Eq29.ClearedK2Index data.source.sharedA2.n1 data.source.sharedA2.n3
      data.source.sharedA2.n5 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count → V) ×
    (Eq29.ClearedK3Index data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count → V) ×
    (Eq29.ClearedK4Index data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
      data.source.delta1Count → V)

/-- `ClearedSourceTuple` is equivalent to the product `ClearedSourceProduct`. -/
def MainTheorem.Eq30.clearedSourceTupleEquivProduct
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :
    MainTheorem.Eq30.ClearedSourceTuple data V ≃
      MainTheorem.Eq30.ClearedSourceProduct data V where
  toFun source := (source.first, source.second, source.third, source.fourth)
  invFun source := ⟨source.1, source.2.1, source.2.2.1, source.2.2.2⟩
  left_inv := by rintro ⟨first, second, third, fourth⟩; rfl
  right_inv := by rintro ⟨first, second, third, fourth⟩; rfl

noncomputable instance MainTheorem.Eq30.instFintypeClearedSourceTuple
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) [Fintype V] :
    Fintype (MainTheorem.Eq30.ClearedSourceTuple data V) :=
  Fintype.ofEquiv (MainTheorem.Eq30.ClearedSourceProduct data V)
    (MainTheorem.Eq30.clearedSourceTupleEquivProduct data V).symm

/-- The direct four-source tuple reassociated as an element of `Eq29.ClearedSourceFour`. -/
def MainTheorem.Eq30.clearedSourceEquiv
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :
    MainTheorem.Eq30.ClearedSourceTuple data V ≃
      Eq29.ClearedSourceFour V
        data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count where
  toFun source := (source.first, source.second, source.third, source.fourth)
  invFun source :=
    ⟨source.1, source.2.1, source.2.2.1, source.2.2.2⟩
  left_inv := by
    rintro ⟨first, second, third, fourth⟩
    rfl
  right_inv := by
    rintro ⟨first, second, third, fourth⟩
    rfl

/-- The product of the four canonical source-fiber amplitudes at one fixed
simultaneous static assignment. -/
noncomputable def MainTheorem.Eq30.physicalSourceWeight
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (rowStatic : HVertex (data.source.simultaneousStaticIndex A) V)
    (source : Eq29.FullFourthSource V
      (Basis26.FourthRow.StaticIndex data.source.sharedA2
        data.source.finePartition)
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count) : ℝ :=
  deltaFiberValue
      (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 3 rowStatic)
      (MainTheorem.Eq30.Canonical.fourthSource data hnormal)
      (data.source.completeFourthFrequency source) *
    (deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 0 rowStatic)
        (MainTheorem.Eq30.Canonical.firstSource data) source.1.1 *
      (deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1 rowStatic)
          (MainTheorem.Eq30.Canonical.secondSource data hnormal) source.1.2.1 *
        deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2 rowStatic)
          (MainTheorem.Eq30.Canonical.thirdSource data hnormal)
          source.1.2.2.1))

/-- Splitting the complete fourth source and commuting the four finite sums
identifies the canonical diagonal with the physical Equation (29) source sum. -/
theorem MainTheorem.Eq30.canonicalSourceDiagonal_eq_physicalConstraint
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (rowStatic : HVertex (data.source.simultaneousStaticIndex A) V) :
    MainTheorem.Eq30.canonicalSourceDiagonal
        data hnormal B F rows rowStatic =
      data.source.physicalConstraintSum A hnormal data.hUsup
        (MainTheorem.Eq30.physicalSourceWeight
          data hnormal B F rows rowStatic) := by
  classical
  let completeFourthFintype :=
    MainTheorem.Eq30.Canonical.completeFourthFrequencyFintype data V
  let := completeFourthFintype
  let K4 := Eq29.ClearedK4Index data.source.sharedA2.n1
    data.source.sharedA2.n2 data.source.sharedA2.n3
    data.source.sharedA2.n4 data.source.sharedA2.n5
    data.source.sharedA2.n6 data.source.a7Rank data.source.delta1Count
  let FourthStatic := Basis26.FourthRow.StaticIndex
    data.source.sharedA2 data.source.finePartition
  let splitFourth := Equiv.sumArrowEquivProdArrow K4 FourthStatic V
  have splitFourthSum
      (weight : MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V → ℝ) :
      (∑ frequency, weight frequency) =
        ∑ fourth : K4 → V, ∑ fourthStatic : FourthStatic → V,
          weight (Sum.elim fourth fourthStatic) := by
    calc
      (∑ frequency, weight frequency) =
          ∑ pair, weight (splitFourth.symm pair) :=
        (@Equiv.sum_comp
          ((K4 → V) × (FourthStatic → V))
          (MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V) ℝ
          inferInstance completeFourthFintype inferInstance
          splitFourth.symm weight).symm
      _ = ∑ fourth : K4 → V, ∑ fourthStatic : FourthStatic → V,
          weight (Sum.elim fourth fourthStatic) := by
        rw [Fintype.sum_prod_type]
        rfl
  unfold MainTheorem.Eq30.canonicalSourceDiagonal
  unfold Basis26.Source.physicalConstraintSum
  conv_rhs => rw [Fintype.sum_prod_type]
  have hcleared := Equiv.sum_comp
    (MainTheorem.Eq30.clearedSourceEquiv data V)
    (fun cleared => ∑ fourthStatic,
      MainTheorem.Eq30.physicalSourceWeight data hnormal B F rows rowStatic
          (cleared, fourthStatic) *
        if data.source.physicalFourSourceFrequency A hnormal data.hUsup
            (cleared, fourthStatic) = 0 then 1 else 0)
  rw [← hcleared]
  let : Fintype (MainTheorem.Eq30.ClearedSourceProduct data V) :=
    instFintypeProd _ _
  have htuple := Equiv.sum_comp
    (MainTheorem.Eq30.clearedSourceTupleEquivProduct data V).symm
    (fun source => ∑ fourthStatic,
      MainTheorem.Eq30.physicalSourceWeight data hnormal B F rows rowStatic
          (MainTheorem.Eq30.clearedSourceEquiv data V source, fourthStatic) *
        if data.source.physicalFourSourceFrequency A hnormal data.hUsup
            (MainTheorem.Eq30.clearedSourceEquiv data V source, fourthStatic) = 0
          then 1 else 0)
  rw [← htuple]
  simp only [MainTheorem.Eq30.ClearedSourceProduct, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro first _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro second _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro third _
  rw [splitFourthSum]
  apply Finset.sum_congr rfl
  intro fourth _
  apply Finset.sum_congr rfl
  intro fourthStatic _
  change _ =
    MainTheorem.Eq30.physicalSourceWeight data hnormal B F rows rowStatic
        ((first, second, third, fourth), fourthStatic) *
      if data.source.physicalFourSourceFrequency A hnormal data.hUsup
          ((first, second, third, fourth), fourthStatic) = 0 then 1 else 0
  unfold MainTheorem.Eq30.physicalSourceWeight
    MainTheorem.Eq30.Canonical.constraint
    Basis26.Source.completeFourthFrequency
  have hphysical :
      data.source.physicalFourSourceFrequency A hnormal data.hUsup
          ((first, second, third, fourth), fourthStatic) =
        dualFrequencyAction (Basis26.FirstRow.k1Map data) first +
          dualFrequencyAction (Basis26.SecondRow.k2Map data) second +
            dualFrequencyAction (Basis26.ThirdRow.k3Map data) third +
              dualFrequencyAction
                (data.source.fourthSourceLiveMap A hnormal data.hUsup)
                (Sum.elim fourth fourthStatic) := by
    rfl
  have rotateZero
      (firstLive secondLive thirdLive fourthLive :
        data.source.simultaneousLiveIndex → V) :
      fourthLive + firstLive + secondLive + thirdLive = 0 ↔
        firstLive + secondLive + thirdLive + fourthLive = 0 := by
    constructor <;> intro h
    · rw [← h]
      ac_rfl
    · rw [← h]
      ac_rfl
  have hzero :
      dualFrequencyAction
                (data.source.fourthSourceLiveMap A hnormal data.hUsup)
                (Sum.elim fourth fourthStatic) +
              dualFrequencyAction (Basis26.FirstRow.k1Map data) first +
            dualFrequencyAction (Basis26.SecondRow.k2Map data) second +
          dualFrequencyAction (Basis26.ThirdRow.k3Map data) third = 0 ↔
        data.source.physicalFourSourceFrequency A hnormal data.hUsup
          ((first, second, third, fourth), fourthStatic) = 0 := by
    rw [hphysical]
    exact rotateZero _ _ _ _
  rw [if_congr hzero rfl rfl]
  ring

end Grassmann.Pseudorandom
