import Grassmann.Pseudorandom.NormalForm.FirstCoordinate.CompleteA3Partition

/-!
# The fourth-row core residual

The kernel of the matched `p,q` projection is the fourth-row `v,u,w` residual
in Section 5.4. This file defines the projection onto `u` and its image index.
-/

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

/-- The form-(18) pure-left index carrying the paper's `u` coordinates. -/
abbrev CompleteForm18UIndex {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)) :=
  NormalForm.BlockBridge.PureLeftIndex
    (completeThreeWiseQuotientRows A removedBlock 0)
    (completeThreeWiseQuotientRows A removedBlock 1)
    (completeForm18Core A removedBlock)

/-- Restrict a complete form-(18) coefficient vector to its `u` block. -/
noncomputable def completeUProjection {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)) :
    (CompleteForm18Index A removedBlock complement →₀ F2) →ₗ[F2]
      (CompleteForm18UIndex A removedBlock →₀ F2) :=
  let row0 := completeThreeWiseQuotientRows A removedBlock 0
  let row1 := completeThreeWiseQuotientRows A removedBlock 1
  let core := completeForm18Core A removedBlock
  let α := Module.Basis.ofVectorSpaceIndex F2 complement
  Finsupp.lcomapDomain (R := F2) (M := F2)
    (fun u : NormalForm.BlockBridge.PureLeftIndex row0 row1 core =>
      (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr u)))) :
        FirstThree.CoreTailFullVariableIndex row0 row1 core α))
    (fun _ _ h ↦ by simpa using h)

@[simp] theorem completeUProjection_apply {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (c : CompleteForm18Index A removedBlock complement →₀ F2)
    (index : CompleteForm18UIndex A removedBlock) :
    completeUProjection A removedBlock complement c index =
      c (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr index))))) :=
  rfl

/--
The fourth-row residual after the `p,q` quotient basis has been lifted.  Since
it lies in the core residual and has zero `p,q` projection, its only possible
form-(18) coordinates are `v,u,w`.
-/
noncomputable def completeFourthVUW {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement) : Submodule F2
        (completeFourthCore A removedBlock htriple complement hdisjoint) :=
  LinearMap.ker (completeCorePQMap A removedBlock htriple complement hdisjoint)

/-- The `u` projection restricted to the fourth-row `v,u,w` residual. -/
noncomputable def completeVUWUMap {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement) :
    completeFourthVUW A removedBlock htriple complement hdisjoint →ₗ[F2]
      (CompleteForm18UIndex A removedBlock →₀ F2) :=
  ((completeUProjection A removedBlock complement).comp
    (completeFourthCore A removedBlock htriple complement hdisjoint).subtype).comp
      (completeFourthVUW A removedBlock htriple complement hdisjoint).subtype

/-- The canonical index of the attained `u`-coordinate basis (`Γ` in Lemma 5.4). -/
abbrev CompleteUImageIndex {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement) :=
  Fin (Module.finrank F2
    (LinearMap.range (completeVUWUMap A removedBlock htriple complement hdisjoint)))

end Grassmann.Pseudorandom.NormalForm.Generated
