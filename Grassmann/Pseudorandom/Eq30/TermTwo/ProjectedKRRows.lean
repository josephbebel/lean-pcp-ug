import Grassmann.Pseudorandom.Eq30.TermTwo.ProjectedKRResidual

/-!
# Joint live/R pullbacks for the first three paper rows

The equation-(26) representatives expose both their genuine K-source rows and
the literal common-`R` source rows.  This file combines those two readouts and
proves that each physical paper row factors through its jointly injective
`K_s ⊕ R` source placement.  Step 1 preserves the combined readout.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

namespace MainTheorem.Eq30

/-- Combine a paper row's semantic live map and literal common-`R` readout. -/
def paperLiveRMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
    (Fin idx.1 → F2) →ₗ[F2]
      (data.source.simultaneousLiveIndex ⊕ data.RRowsIndex → F2) :=
  (sumInlCoordinateMap data.source.simultaneousLiveIndex data.RRowsIndex).comp
      (data.paperLiveMap C) +
    (sumInrCoordinateMap data.source.simultaneousLiveIndex data.RRowsIndex).comp
      (data.paperRRowsMap C)

/-- Read the jointly placed K1 and common-`R` coordinates from the first
matrix's physical source. -/
noncomputable def firstLiveRSourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Fin idx.1 → F2) →ₗ[F2]
      ((Eq29.ClearedK1Index data.source.sharedA2.n1
          data.source.sharedA2.n2 data.source.sharedA2.n5
          data.source.sharedA2.n6 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count ⊕
        data.RRowsIndex) → F2) :=
  LinearMap.funLeft F2 F2
    (Sum.elim
      (termOneFirstRowK1SourceRow (Basis26.FirstRow.sourceRows_le_rank data))
      (Basis26.FirstRow.rRowsSourceRows data))

/-- Read the jointly placed K2 and common-`R` coordinates from the second
matrix's physical source. -/
noncomputable def secondLiveRSourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Fin idx.1 → F2) →ₗ[F2]
      ((Eq29.ClearedK2Index data.source.sharedA2.n1
          data.source.sharedA2.n3 data.source.sharedA2.n5
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count ⊕ data.RRowsIndex) → F2) :=
  LinearMap.funLeft F2 F2
    (Sum.elim (Basis26.SecondRow.sourceRows data hnormal)
      (Basis26.SecondRow.rRowsSourceRows data))

/-- Read the jointly placed K3 and common-`R` coordinates from the third
matrix's physical source. -/
noncomputable def thirdLiveRSourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Fin idx.1 → F2) →ₗ[F2]
      ((Eq29.ClearedK3Index data.source.sharedA2.n1
          data.source.sharedA2.n2 data.source.sharedA2.n3
          data.source.sharedA2.n4 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count ⊕
        data.RRowsIndex) → F2) :=
  LinearMap.funLeft F2 F2
    (Sum.elim (Basis26.ThirdRow.sourceRows data hnormal)
      (Basis26.ThirdRow.rRowsSourceRows data))

/-- The physical K2 map together with the identity readout on its explicit
common-`R` source rows. -/
noncomputable def secondJointLiveRProjectedMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    ((Eq29.ClearedK2Index data.source.sharedA2.n1
          data.source.sharedA2.n3 data.source.sharedA2.n5
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count ⊕ data.RRowsIndex) → F2) →ₗ[F2]
      (data.source.simultaneousLiveIndex ⊕ data.RRowsIndex → F2) :=
  (sumInlCoordinateMap data.source.simultaneousLiveIndex data.RRowsIndex).comp
      ((Basis26.SecondRow.k2Map data).comp
        (LinearMap.funLeft F2 F2 Sum.inl)) +
    (sumInrCoordinateMap data.source.simultaneousLiveIndex data.RRowsIndex).comp
      (LinearMap.funLeft F2 F2 Sum.inr)

/-- The physical K3 map together with the identity readout on its explicit
common-`R` source rows. -/
noncomputable def thirdJointLiveRProjectedMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    ((Eq29.ClearedK3Index data.source.sharedA2.n1
          data.source.sharedA2.n2 data.source.sharedA2.n3
          data.source.sharedA2.n4 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count ⊕
        data.RRowsIndex) → F2) →ₗ[F2]
      (data.source.simultaneousLiveIndex ⊕ data.RRowsIndex → F2) :=
  (sumInlCoordinateMap data.source.simultaneousLiveIndex data.RRowsIndex).comp
      ((Basis26.ThirdRow.k3Map data).comp
        (LinearMap.funLeft F2 F2 Sum.inl)) +
    (sumInrCoordinateMap data.source.simultaneousLiveIndex data.RRowsIndex).comp
      (LinearMap.funLeft F2 F2 Sum.inr)

/-- Step 1 preserves both the semantic live readout and the literal
common-`R` readout of every paper row. -/
theorem paperLiveRMap_step1PaperRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (rows : Fin 4 →
      FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4) :
    paperLiveRMap data (step1PaperRows data rows s) =
      paperLiveRMap data (rows s) := by
  unfold paperLiveRMap
  rw [paperLiveMap_step1PaperRows, data.paperRRowsMap_step1PaperRows]

/-- A first-row representative with the separate K1 and R display laws has
the corresponding joint `K1 ⊕ R -> Live ⊕ R` factorization. -/
theorem firstPaperLiveRMap_eq_projected
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hlive : data.paperLiveMap C =
      (Basis26.FirstRow.k1Map data).comp
        (Basis26.FirstRow.sourceMap data))
    (hr : data.paperRRowsMap C =
      LinearMap.funLeft F2 F2 (Basis26.FirstRow.rRowsSourceRows data)) :
    paperLiveRMap data C =
      (firstLiveRProjectedMap data).comp
        (firstLiveRSourceMap data) := by
  unfold paperLiveRMap
  rw [hlive, hr]
  apply LinearMap.ext
  intro source
  funext coordinate
  rcases coordinate with live | r
  · have hsource :
        (LinearMap.funLeft F2 F2 Sum.inl)
            (firstLiveRSourceMap data source) =
          Basis26.FirstRow.sourceMap data source := by
      rfl
    simp [firstLiveRProjectedMap,
      LinearMap.add_apply, LinearMap.comp_apply, hsource]
  · simp [firstLiveRProjectedMap, firstLiveRSourceMap,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.funLeft_apply]

/-- A second-row representative with the separate K2 and R display laws has
the corresponding joint `K2 ⊕ R -> Live ⊕ R` factorization. -/
theorem secondPaperLiveRMap_eq_projected
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hlive : data.paperLiveMap C =
      (Basis26.SecondRow.k2Map data).comp
        (Basis26.SecondRow.sourceMap data hnormal))
    (hr : data.paperRRowsMap C =
      LinearMap.funLeft F2 F2 (Basis26.SecondRow.rRowsSourceRows data)) :
    paperLiveRMap data C =
      (secondJointLiveRProjectedMap data).comp
        (secondLiveRSourceMap data hnormal) := by
  unfold paperLiveRMap
  rw [hlive, hr]
  apply LinearMap.ext
  intro source
  funext coordinate
  rcases coordinate with live | r
  · have hsource :
        (LinearMap.funLeft F2 F2 Sum.inl)
            (secondLiveRSourceMap data hnormal source) =
          Basis26.SecondRow.sourceMap data hnormal source := by
      rfl
    simp [secondJointLiveRProjectedMap,
      LinearMap.add_apply, LinearMap.comp_apply, hsource]
  · simp [secondJointLiveRProjectedMap, secondLiveRSourceMap,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.funLeft_apply]

/-- A third-row representative with the separate K3 and R display laws has
the corresponding joint `K3 ⊕ R -> Live ⊕ R` factorization. -/
theorem thirdPaperLiveRMap_eq_projected
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hlive : data.paperLiveMap C =
      (Basis26.ThirdRow.k3Map data).comp
        (Basis26.ThirdRow.sourceMap data hnormal))
    (hr : data.paperRRowsMap C =
      LinearMap.funLeft F2 F2 (Basis26.ThirdRow.rRowsSourceRows data)) :
    paperLiveRMap data C =
      (thirdJointLiveRProjectedMap data).comp
        (thirdLiveRSourceMap data hnormal) := by
  unfold paperLiveRMap
  rw [hlive, hr]
  apply LinearMap.ext
  intro source
  funext coordinate
  rcases coordinate with live | r
  · have hsource :
        (LinearMap.funLeft F2 F2 Sum.inl)
            (thirdLiveRSourceMap data hnormal source) =
          Basis26.ThirdRow.sourceMap data hnormal source := by
      rfl
    simp [thirdJointLiveRProjectedMap,
      LinearMap.add_apply, LinearMap.comp_apply, hsource]
  · simp [thirdJointLiveRProjectedMap, thirdLiveRSourceMap,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.funLeft_apply]

end MainTheorem.Eq30

end Grassmann.Pseudorandom
