import Grassmann.Pseudorandom.NormalForm.CoordinateBases.CompletePaperRows
import Grassmann.Pseudorandom.NormalForm.ThirdCoordinate.CompleteThirdPhysicalBasis

/-!
# The semantic M3 row on the paper source carrier

The exact physical M3 basis is reindexed to the original `Fin i` carrier and
transported to simultaneous basis-(26) coordinates without changing its
rowspace or its Section 5 basis vectors.
-/

noncomputable section

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

section


variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}

/-- The semantic M3 basis has the original paper row dimension. -/
noncomputable def CompleteBasis26.physicalThirdIndexEquiv
    (construction : CompleteBasis26 A) : construction.PhysicalThirdIndex ≃ Fin i := by
  letI : Fintype construction.PhysicalThirdIndex := Fintype.ofFinite _
  apply Fintype.equivOfCardEq
  exact (Module.finrank_eq_card_basis construction.physicalThirdBasis).symm.trans
    ((Assembly.generatedFactorRowSpace_finrank A 2).trans (Fintype.card_fin i).symm)

/-- One semantic M3 basis vector in simultaneous basis-(26) coordinates. -/
noncomputable def CompleteBasis26.physicalThirdRowVector
    (construction : CompleteBasis26 A) (index : construction.PhysicalThirdIndex) :
    construction.AmbientIndex → F2 :=
  construction.ambientCoordinateEquiv
    (construction.physicalThirdBasis index : GeneratedAmbient A)

/-- The form-(18) part of M3 retains the actual diagonal basis-(26) vector. -/
theorem CompleteBasis26.physicalThirdRowVector_form18
    (construction : CompleteBasis26 A) (index : construction.ThirdForm18Index) :
    construction.physicalThirdRowVector (Sum.inl (Sum.inl index)) =
      construction.ambientCoordinateEquiv
        (construction.thirdForm18Vector index) := by
  rw [CompleteBasis26.physicalThirdRowVector,
    construction.physicalThirdBasis_form18]

/-- Every present H3 row is the corresponding unit basis-(26) coordinate. -/
theorem CompleteBasis26.physicalThirdRowVector_present
    (construction : CompleteBasis26 A) [DecidableEq construction.AmbientIndex]
    (index : ThreeWisePresentIndex construction.removedBlock 2) :
    construction.physicalThirdRowVector (Sum.inl (Sum.inr index)) =
      Pi.single (Sum.inl (Sum.inr index.1)) 1 := by
  classical
  rw [CompleteBasis26.physicalThirdRowVector,
    construction.physicalThirdBasis_present]
  unfold CompleteBasis26.ambientCoordinateEquiv
  rw [LinearEquiv.trans_apply, construction.ambientBasis.repr_self,
    Finsupp.linearEquivFunOnFinite_single]

/-- Every common H4 row is the corresponding unit basis-(26) coordinate. -/
theorem CompleteBasis26.physicalThirdRowVector_common
    (construction : CompleteBasis26 A) [DecidableEq construction.AmbientIndex]
    (index : Fin (Module.finrank F2
      (Assembly.generatedFactorFourwiseIntersection A))) :
    construction.physicalThirdRowVector (Sum.inr index) =
      Pi.single (Sum.inr index) 1 := by
  classical
  rw [CompleteBasis26.physicalThirdRowVector,
    construction.physicalThirdBasis_common]
  unfold CompleteBasis26.ambientCoordinateEquiv
  rw [LinearEquiv.trans_apply, construction.ambientBasis.repr_self,
    Finsupp.linearEquivFunOnFinite_single]

/-- The semantic M3 row on the original finite paper carrier. -/
noncomputable def CompleteBasis26.physicalThirdFinRow
    (construction : CompleteBasis26 A) :
    FullRowRankMap (Fin i) construction.AmbientIndex :=
  FullRowRankMap.ofRows
    (fun row => construction.physicalThirdRowVector
      (construction.physicalThirdIndexEquiv.symm row))
    ((construction.physicalThirdBasis.linearIndependent.map'
        (Assembly.generatedFactorRowSpace A 2).subtype (Submodule.ker_subtype _)).map'
      construction.ambientCoordinateEquiv.toLinearMap (by simp) |>.comp
        construction.physicalThirdIndexEquiv.symm
        construction.physicalThirdIndexEquiv.symm.injective)

-- Technical limitation: transporting the rowspace through `physicalThirdFinRow`
-- encounters distinct `AddCommMonoid (construction.AmbientIndex → F2)` instance
-- paths: the independence proof uses `Pi.addCommGroup.toAddCommMonoid`, while
-- `FullRowRankMap.ofRows_apply_single` and `rowSpace_ofRows` use
-- `Pi.addCommMonoid`.  The definitions above remain available; this module
-- does not provide the corresponding transported basis and rowspace theorems.

end


end Grassmann.Pseudorandom.NormalForm.Generated
