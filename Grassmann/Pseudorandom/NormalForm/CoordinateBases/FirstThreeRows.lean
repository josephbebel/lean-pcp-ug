import Grassmann.HGraph.BasisPresentation
import Grassmann.Pseudorandom.NormalForm.FirstCoordinate.CompleteFirstPhysicalBasis
import Grassmann.Pseudorandom.NormalForm.FirstCoordinate.FirstRowPresentation
import Grassmann.Pseudorandom.NormalForm.SecondCoordinate.CompleteSecondPhysicalBasis
import Grassmann.Pseudorandom.NormalForm.ThirdCoordinate.CompleteThirdPaperRow

/-!
# Coordinate row spaces of the first three physical rows

The reindexed physical bases span exactly the transported paper row spaces.
For the block-ordered first row, a unit vector on the original finite carrier
selects the corresponding Lemma 3.20 basis vector.
-/

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

noncomputable section

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}

/-- The reindexed physical basis of row 1 spans its paper rowspace in ambient coordinates. -/
theorem CompleteBasis26.physicalFirstFinRow_rowSpace
    (construction : CompleteBasis26 A) :
    construction.physicalFirstFinRow.rowSpace =
      (Assembly.generatedFactorRowSpace A 0).map
        construction.ambientCoordinateEquiv.toLinearMap := by
  unfold CompleteBasis26.physicalFirstFinRow
  exact FullRowRankMap.rowSpace_ofRows_map_basis
    (Assembly.generatedFactorRowSpace A 0) construction.physicalFirstBasis
    construction.ambientCoordinateEquiv.toLinearMap construction.physicalFirstIndexEquiv.symm _

theorem CompleteBasis26.paperRows_first_rowSpace
    (construction : CompleteBasis26 A) :
    (construction.paperRows 0).rowSpace = construction.physicalFirstFinRow.rowSpace :=
  (construction.paperRows_rowSpace 0).trans construction.physicalFirstFinRow_rowSpace.symm

/-- The reindexed physical basis of row 2 spans its paper rowspace in ambient coordinates. -/
theorem CompleteBasis26.physicalSecondFinRow_rowSpace
    (construction : CompleteBasis26 A) :
    construction.physicalSecondFinRow.rowSpace =
      (Assembly.generatedFactorRowSpace A 1).map
        construction.ambientCoordinateEquiv.toLinearMap := by
  unfold CompleteBasis26.physicalSecondFinRow
  exact FullRowRankMap.rowSpace_ofRows_map_basis
    (Assembly.generatedFactorRowSpace A 1) construction.physicalSecondBasis
    construction.ambientCoordinateEquiv.toLinearMap construction.physicalSecondIndexEquiv.symm _

theorem CompleteBasis26.paperRows_second_rowSpace
    (construction : CompleteBasis26 A) :
    (construction.paperRows 1).rowSpace = construction.physicalSecondFinRow.rowSpace :=
  (construction.paperRows_rowSpace 1).trans construction.physicalSecondFinRow_rowSpace.symm

/-- The reindexed physical basis of row 3 spans its paper rowspace in ambient coordinates. -/
theorem CompleteBasis26.physicalThirdFinRow_rowSpace
    (construction : CompleteBasis26 A) :
    construction.physicalThirdFinRow.rowSpace =
      (Assembly.generatedFactorRowSpace A 2).map
        construction.ambientCoordinateEquiv.toLinearMap := by
  unfold CompleteBasis26.physicalThirdFinRow
  exact FullRowRankMap.rowSpace_ofRows_map_basis
    (Assembly.generatedFactorRowSpace A 2) construction.physicalThirdBasis
    construction.ambientCoordinateEquiv.toLinearMap construction.physicalThirdIndexEquiv.symm _

theorem CompleteBasis26.paperRows_third_rowSpace
    (construction : CompleteBasis26 A) :
    (construction.paperRows 2).rowSpace = construction.physicalThirdFinRow.rowSpace :=
  (construction.paperRows_rowSpace 2).trans construction.physicalThirdFinRow_rowSpace.symm

/-- The Lemma 3.20 block order preserves the physical M1 rowspace. -/
theorem CompleteBasis26.orderedFirstFinRow_rowSpace
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    (construction.orderedFirstFinRow hnormal).rowSpace =
      (Assembly.generatedFactorRowSpace A 0).map construction.ambientCoordinateEquiv.toLinearMap := by
  unfold CompleteBasis26.orderedFirstFinRow
  exact FullRowRankMap.rowSpace_ofRows_map_basis (Assembly.generatedFactorRowSpace A 0)
    (construction.firstLemma320Basis hnormal) construction.ambientCoordinateEquiv.toLinearMap
    (construction.firstLemma320SourceEquiv hnormal).symm _

theorem CompleteBasis26.paperRows_orderedFirst_rowSpace
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    (construction.paperRows 0).rowSpace = (construction.orderedFirstFinRow hnormal).rowSpace :=
  (construction.paperRows_rowSpace 0).trans (construction.orderedFirstFinRow_rowSpace hnormal).symm

theorem CompleteBasis26.orderedFirstFinRow_apply_single
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (j : construction.FirstLemma320Index hnormal) :
    (construction.orderedFirstFinRow hnormal :
      (Fin i → F2) →ₗ[F2] (construction.AmbientIndex → F2))
        (Pi.single (construction.firstLemma320SourceEquiv hnormal j) 1) =
      construction.orderedFirstRowVector hnormal j := by
  let e := construction.firstLemma320SourceEquiv hnormal
  let rows (k : Fin i) := construction.orderedFirstRowVector hnormal (e.symm k)
  have hRows : LinearIndependent F2 rows :=
    (((construction.firstLemma320Basis hnormal).linearIndependent.map'
      (Assembly.generatedFactorRowSpace A 0).subtype (Submodule.ker_subtype _)).map'
      construction.ambientCoordinateEquiv.toLinearMap (by simp)).comp e.symm e.symm.injective
  exact (FullRowRankMap.ofRows_apply_single rows hRows (e j)).trans
    (congrArg (construction.orderedFirstRowVector hnormal) (e.symm_apply_apply j))

end

end Grassmann.Pseudorandom.NormalForm.Generated
