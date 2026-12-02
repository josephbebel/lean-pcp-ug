import Grassmann.Pseudorandom.NormalForm.SecondCoordinate.CompleteSecondLiveCoordinates

/-!
# K2 coordinates for the completed second row

The genuine K2 basis and the semantic `{v,q,w,z}` support are two bases of
the same completed M2 coefficient space.  Their change of coordinates is the
exact reindexing needed in TR18-006 Lemma 7.3.
-/

noncomputable section

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

section

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
variable {removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)}
variable {htriple : ∀ missing,
  complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥}
variable {complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)}
variable {hdisjoint : Disjoint
  (completeThreeWiseQuotientRows A removedBlock 0 ⊔
    completeThreeWiseQuotientRows A removedBlock 1)
  complement}

/-- The coordinate-vector basis indexed by the semantic M2 support
`z ⊕ {v,q,w}`. -/
noncomputable def completeSecondLiveCoordinateBasis
    {removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)} :
    Module.Basis
      (CompleteForm18ZIndex A removedBlock ⊕
        CompleteSecondCoreIndex (A := A) (removedBlock := removedBlock))
      F2 (CompleteSecondLiveCoefficients (A := A) (removedBlock := removedBlock)) :=
  (Finsupp.basisSingleOne : Module.Basis
      (CompleteForm18ZIndex A removedBlock) F2
      (CompleteForm18ZIndex A removedBlock →₀ F2)).prod
    (Finsupp.basisSingleOne : Module.Basis
      (CompleteSecondCoreIndex (A := A) (removedBlock := removedBlock)) F2
      (CompleteSecondCoreIndex (A := A) (removedBlock := removedBlock) →₀ F2))

/-- The genuine K2 source coordinates are linearly equivalent to functions
on the exact semantic support of the completed M2 row. -/
noncomputable def CompleteFourthNormalForm.termTwoSupportedCoordinateEquiv
    (fourth : CompleteFourthNormalForm
      A removedBlock htriple complement hdisjoint) :
    (fourth.TermTwoSourceIndex → F2) ≃ₗ[F2]
      (CompleteSecondLiveIndex A removedBlock complement → F2) := by
  letI : Fintype fourth.TermTwoSourceIndex :=
    FiniteDimensional.fintypeBasisIndex fourth.termTwoSourceBasis
  exact fourth.termTwoSourceBasis.equivFun.symm.trans
    ((completeSecondLiveCoordinateBasis
        (A := A) (removedBlock := removedBlock)).equivFun.trans
      (LinearEquiv.funCongrLeft F2 F2
        (completeSecondLiveIndexEquiv A removedBlock complement)))

end

end Grassmann.Pseudorandom.NormalForm.Generated
