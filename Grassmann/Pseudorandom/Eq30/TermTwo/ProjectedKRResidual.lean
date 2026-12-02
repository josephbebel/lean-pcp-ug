import Grassmann.Pseudorandom.Eq30.SourceMass.RRowsKernelFrequency
import Grassmann.Pseudorandom.Eq30.ResidualTranslation

/-!
# The equation-(29) projected live/R residual factorization

The physical third row becomes the clean equation-(29) K3 map only after the
paper's simultaneous A4-to-Y shear.  This file extends that shear by the
identity on the literal common-`R` block and proves the resulting projected
first-three factorization of the complete fourth residual.

No coefficient is expanded, and no vanishing is asserted for the remaining
static complement.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

namespace MainTheorem.Eq30

/-- Restrict the M4 kernel graph to the common `R` background with its free
fourwise coordinate set to zero. -/
noncomputable def fourthKernelFixedRRowsSourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Basis26.FourthRow.CoefficientSplitIndex
        data.source.sharedA2 data.source.finePartition → F2) →ₗ[F2]
      (data.RRowsIndex → F2) :=
  (LinearMap.funLeft F2 F2
    (fun j : data.RRowsIndex =>
      (Sum.inr j : step1KernelBackgroundIndex data))).comp
    ((fourthKernelBackgroundCarrierMap data hnormal).comp
      (sumInlCoordinateMap
        (Basis26.FourthRow.CoefficientSplitIndex
          data.source.sharedA2 data.source.finePartition)
        (Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))))

/-- Project a joint first-row `K1 ⊕ R` coefficient source to the physical
live block and the literal common `R` block. -/
noncomputable def firstLiveRProjectedMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    ((Eq29.ClearedK1Index data.source.sharedA2.n1
          data.source.sharedA2.n2 data.source.sharedA2.n5
          data.source.sharedA2.n6 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count ⊕
        data.RRowsIndex) → F2) →ₗ[F2]
      (data.source.simultaneousLiveIndex ⊕ data.RRowsIndex → F2) :=
  (sumInlCoordinateMap data.source.simultaneousLiveIndex data.RRowsIndex).comp
      ((Basis26.FirstRow.k1Map data).comp
        (LinearMap.funLeft F2 F2 Sum.inl)) +
    (sumInrCoordinateMap data.source.simultaneousLiveIndex data.RRowsIndex).comp
      (LinearMap.funLeft F2 F2 Sum.inr)

/-- Put the complete fourth live residual in the K1 source through the
first-three section and put its retained kernel remainder in the explicit
first-row `R` source rows. -/
noncomputable def firstLiveRResidualShift
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Basis26.FourthRow.CoefficientSplitIndex
        data.source.sharedA2 data.source.finePartition → F2) →ₗ[F2]
      ((Eq29.ClearedK1Index data.source.sharedA2.n1
          data.source.sharedA2.n2 data.source.sharedA2.n5
          data.source.sharedA2.n6 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count ⊕
        data.RRowsIndex) → F2) :=
  (sumInlCoordinateMap
      (Eq29.ClearedK1Index data.source.sharedA2.n1
        data.source.sharedA2.n2 data.source.sharedA2.n5
        data.source.sharedA2.n6 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count)
      data.RRowsIndex).comp
      (firstResidualSourceShift data hnormal) +
    (sumInrCoordinateMap
      (Eq29.ClearedK1Index data.source.sharedA2.n1
        data.source.sharedA2.n2 data.source.sharedA2.n5
        data.source.sharedA2.n6 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count)
      data.RRowsIndex).comp
      (fourthKernelFixedRRowsSourceMap data hnormal)

/-- Project the physical second-row K2 map into the live side of
`Live ⊕ R`. -/
noncomputable def secondLiveRProjectedMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Eq29.ClearedK2Index data.source.sharedA2.n1
        data.source.sharedA2.n3 data.source.sharedA2.n5
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count → F2) →ₗ[F2]
      (data.source.simultaneousLiveIndex ⊕ data.RRowsIndex → F2) :=
  (sumInlCoordinateMap data.source.simultaneousLiveIndex data.RRowsIndex).comp
    (Basis26.SecondRow.k2Map data)

/-- Project the physical third-row map into the live side of `Live ⊕ R`. -/
noncomputable def thirdLiveRProjectedMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Eq29.ClearedK3Index data.source.sharedA2.n1
        data.source.sharedA2.n2 data.source.sharedA2.n3
        data.source.sharedA2.n4 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count → F2) →ₗ[F2]
      (data.source.simultaneousLiveIndex ⊕ data.RRowsIndex → F2) :=
  (sumInlCoordinateMap data.source.simultaneousLiveIndex data.RRowsIndex).comp
    (Basis26.ThirdRow.k3Map data)

/-- The complete fourth residual on the sheared live block together with its
retained common-`R` kernel component. -/
noncomputable def fourthLiveRProjectedResidualMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Basis26.FourthRow.CoefficientSplitIndex
        data.source.sharedA2 data.source.finePartition → F2) →ₗ[F2]
      (data.source.simultaneousLiveIndex ⊕ data.RRowsIndex → F2) :=
  (sumInlCoordinateMap data.source.simultaneousLiveIndex data.RRowsIndex).comp
      (data.source.fourthResidualAfterThirdShear
        A hnormal data.hUsup) +
    (sumInrCoordinateMap data.source.simultaneousLiveIndex data.RRowsIndex).comp
      (fourthKernelFixedRRowsSourceMap data hnormal)

/-- Extend the paper's A4-to-Y live shear by the identity on the retained
common-`R` block. -/
noncomputable def projectedA4YShear
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (data.source.simultaneousLiveIndex ⊕ data.RRowsIndex → F2) →ₗ[F2]
      (data.source.simultaneousLiveIndex ⊕ data.RRowsIndex → F2) :=
  (sumInlCoordinateMap data.source.simultaneousLiveIndex data.RRowsIndex).comp
      ((data.source.a4YShear A hnormal data.hUsup).toLinearMap.comp
        (LinearMap.funLeft F2 F2 Sum.inl)) +
    (sumInrCoordinateMap data.source.simultaneousLiveIndex data.RRowsIndex).comp
      (LinearMap.funLeft F2 F2 Sum.inr)

/-- Passing the joint first-row `K1 ⊕ R` residual shift through its projected
row map gives the live K1 residual together with the retained R kernel. -/
theorem firstLiveRProjectedMap_comp_residualShift
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (firstLiveRProjectedMap data).comp
        (firstLiveRResidualShift data hnormal) =
      (sumInlCoordinateMap data.source.simultaneousLiveIndex
          data.RRowsIndex).comp
          ((Basis26.FirstRow.k1Map data).comp
            (firstResidualSourceShift data hnormal)) +
        (sumInrCoordinateMap data.source.simultaneousLiveIndex
          data.RRowsIndex).comp
          (fourthKernelFixedRRowsSourceMap data hnormal) := by
  apply LinearMap.ext
  intro fourth
  funext coordinate
  rcases coordinate with live | r
  · have hleft :
        (LinearMap.funLeft F2 F2 Sum.inl)
            ((sumInlCoordinateMap _ data.RRowsIndex)
              (firstResidualSourceShift data hnormal fourth)) =
          firstResidualSourceShift data hnormal fourth := by
      rfl
    have hright :
        (LinearMap.funLeft F2 F2 Sum.inl)
            ((sumInrCoordinateMap
              (Eq29.ClearedK1Index data.source.sharedA2.n1
                data.source.sharedA2.n2 data.source.sharedA2.n5
                data.source.sharedA2.n6 data.source.a7Rank
                data.source.a7ComplementCount data.source.delta1Count)
              data.RRowsIndex)
              (fourthKernelFixedRRowsSourceMap data hnormal fourth)) =
          0 := by
      rfl
    simp [firstLiveRProjectedMap, firstLiveRResidualShift,
      LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply, map_add,
      hleft, hright]
  · simp [firstLiveRProjectedMap, firstLiveRResidualShift,
      LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply, map_add,
      LinearMap.funLeft_apply]

set_option maxRecDepth 2048 in
/-- After the paper's A4-to-Y shear, the physical first-three residual shifts
reconstruct the complete fourth live residual. -/
theorem sheared_firstThree_factor_fourthResidual
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    ((data.source.a4YShear A hnormal data.hUsup).toLinearMap.comp
          (Basis26.FirstRow.k1Map data)).comp
          (firstResidualSourceShift data hnormal) +
        ((data.source.a4YShear A hnormal data.hUsup).toLinearMap.comp
          (Basis26.SecondRow.k2Map data)).comp
          (secondResidualSourceShift data hnormal) +
      ((data.source.a4YShear A hnormal data.hUsup).toLinearMap.comp
        (Basis26.ThirdRow.k3Map data)).comp
        (thirdResidualSourceShift data hnormal) =
      data.source.fourthResidualAfterThirdShear
        A hnormal data.hUsup := by
  have hfirst :
      (data.source.a4YShear A hnormal data.hUsup).toLinearMap.comp
          (Basis26.FirstRow.k1Map data) =
        Basis26.FirstRow.k1Map data := by
    simpa [Basis26.FirstRow.k1Map] using
      data.source.a4YShear_comp_k1 A hnormal data.hUsup
  have hsecond :
      (data.source.a4YShear A hnormal data.hUsup).toLinearMap.comp
          (Basis26.SecondRow.k2Map data) =
        Basis26.SecondRow.k2Map data := by
    simpa [Basis26.SecondRow.k2Map] using
      data.source.a4YShear_comp_k2 A hnormal data.hUsup
  have hthird :
      (data.source.a4YShear A hnormal data.hUsup).toLinearMap.comp
          (Basis26.ThirdRow.k3Map data) =
        eq29ClearedK3Map data.source.sharedA2.n1
          data.source.sharedA2.n2 data.source.sharedA2.n3
          data.source.sharedA2.n4 data.source.sharedA2.n5
          data.source.sharedA2.n6 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count := by
    simpa [Basis26.ThirdRow.k3Map] using
      data.source.a4YShear_clears_thirdRow A hnormal data.hUsup
  rw [hfirst, hsecond, hthird]
  apply LinearMap.ext
  intro fourth
  have hsection := dualFrequencyAction_firstThreeSection
    data.source.sharedA2.n1 data.source.sharedA2.n2
    data.source.sharedA2.n3 data.source.sharedA2.n4
    data.source.sharedA2.n5 data.source.sharedA2.n6
    data.source.a7Rank data.source.a7ComplementCount
    data.source.delta1Count
    (data.source.fourthResidualAfterThirdShear
      A hnormal data.hUsup fourth)
  rw [dualFrequencyAction_eq_linearMap_apply,
    dualFrequencyAction_eq_linearMap_apply,
    dualFrequencyAction_eq_linearMap_apply] at hsection
  exact hsection

/-- Shear the physical live block, retain the common R block, and absorb the
complete fourth residual by the first-three source shifts. -/
theorem projected_firstThree_factor_fourthResidual
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (projectedA4YShear data hnormal).comp
        ((firstLiveRProjectedMap data).comp
              (firstLiveRResidualShift data hnormal) +
            (secondLiveRProjectedMap data).comp
              (secondResidualSourceShift data hnormal) +
          (thirdLiveRProjectedMap data).comp
            (thirdResidualSourceShift data hnormal)) =
      fourthLiveRProjectedResidualMap data hnormal := by
  rw [firstLiveRProjectedMap_comp_residualShift]
  apply LinearMap.ext
  intro fourth
  funext coordinate
  rcases coordinate with live | r
  · have hrestrictLive
        (x : data.source.simultaneousLiveIndex → F2) :
        (LinearMap.funLeft F2 F2 Sum.inl)
            ((sumInlCoordinateMap data.source.simultaneousLiveIndex
              data.RRowsIndex) x) = x := by
      rfl
    have hrestrictR
        (x : data.RRowsIndex → F2) :
        (LinearMap.funLeft F2 F2 Sum.inl)
            ((sumInrCoordinateMap data.source.simultaneousLiveIndex
              data.RRowsIndex) x) = 0 := by
      rfl
    have hlive := LinearMap.congr_fun
      (sheared_firstThree_factor_fourthResidual data hnormal) fourth
    simpa [projectedA4YShear, secondLiveRProjectedMap,
      thirdLiveRProjectedMap, fourthLiveRProjectedResidualMap,
      LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply, map_add,
      hrestrictLive, hrestrictR] using congrFun hlive live
  · simp [projectedA4YShear, secondLiveRProjectedMap,
      thirdLiveRProjectedMap, fourthLiveRProjectedResidualMap,
      LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply, map_add,
      LinearMap.funLeft_apply]

end MainTheorem.Eq30

end Grassmann.Pseudorandom
