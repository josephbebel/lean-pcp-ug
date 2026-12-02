import Grassmann.Pseudorandom.NormalForm.FourthCoordinate.CompleteFourthBasis
import Grassmann.Pseudorandom.FinePartition.PQDecomposition

/-!
# The A7 coefficient graph in the complete Section 5 normal form

The chosen lift of each seventh Appendix A.2 row retains a genuine `p`
coefficient.  Projecting that coefficient to the unused `Delta0` block gives
the graph map used in Section 5.5.  Its single rank decomposition simultaneously
splits the `Psi7` domain and the `Delta0` codomain.
-/

noncomputable section

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

/-- Projection onto the semantic `Delta0` coordinates of a complete A.3
partition. -/
noncomputable def CompleteFourthPQPartition.delta0Projection {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)}
    {htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥}
    {complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)}
    {hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement}
    (partition : CompleteFourthPQPartition
      A removedBlock htriple complement hdisjoint) :
    (CompleteForm18PQIndex A removedBlock →₀ F2) →ₗ[F2]
      (partition.delta0 →₀ F2) :=
  (Finsupp.lcomapDomain
      (fun index : partition.delta0 =>
        partition.partition.symm
          (Sum.inl (Sum.inl (Sum.inl (Sum.inl index)))))
      (fun _ _ h => by
        have := congrArg partition.partition h
        simp at this
        exact this)).comp partition.pBasis.repr.toLinearMap

/-- The seventh Appendix A.2 `z` family is independent on its own. -/
theorem CompleteFourthNormalForm.z7_linearIndependent {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)}
    {htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥}
    {complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)}
    {hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement}
    (fourth : CompleteFourthNormalForm
      A removedBlock htriple complement hdisjoint) :
    LinearIndependent F2 fourth.z7 := by
  have h := fourth.zIndependent.comp (fun index => Sum.inr index) Sum.inr_injective
  simpa [AppendixA2.zFamily] using h

/-- The genuine `Psi7` graph domain spanned by the seventh A.2 coordinates. -/
noncomputable def CompleteFourthNormalForm.a7Span {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)}
    {htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥}
    {complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)}
    {hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement}
    (fourth : CompleteFourthNormalForm
      A removedBlock htriple complement hdisjoint) :=
  Submodule.span F2 (Set.range fourth.z7)

/-- The seventh A.2 family as a basis of its semantic graph domain. -/
noncomputable def CompleteFourthNormalForm.a7Basis {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)}
    {htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥}
    {complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)}
    {hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement}
    (fourth : CompleteFourthNormalForm
      A removedBlock htriple complement hdisjoint) :
    Module.Basis (Fin fourth.n7) F2 fourth.a7Span :=
  linearIndependentSpanBasis fourth.z7 fourth.z7_linearIndependent

/-- The `Delta0` coefficient retained by the chosen lift of one A7 row. -/
noncomputable def CompleteFourthNormalForm.a7GraphValue {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)}
    {htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥}
    {complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)}
    {hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement}
    (fourth : CompleteFourthNormalForm
      A removedBlock htriple complement hdisjoint)
    (index : Fin fourth.n7) : fourth.core.partition.delta0 →₀ F2 :=
  fourth.core.partition.delta0Projection
    (completePQProjection A removedBlock complement
      (fourth.basis (Sum.inl (Sum.inr (Sum.inr index))) :
        CompleteForm18Index A removedBlock complement →₀ F2)).1

/-- The concrete A7 graph map determined by the chosen complete fourth-row
basis. -/
noncomputable def CompleteFourthNormalForm.a7GraphMap {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)}
    {htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥}
    {complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)}
    {hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement}
    (fourth : CompleteFourthNormalForm
      A removedBlock htriple complement hdisjoint) :
    fourth.a7Span →ₗ[F2] (fourth.core.partition.delta0 →₀ F2) :=
  fourth.a7Basis.constr F2 fourth.a7GraphValue

@[simp] theorem CompleteFourthNormalForm.a7GraphMap_apply_basis {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)}
    {htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥}
    {complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)}
    {hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement}
    (fourth : CompleteFourthNormalForm
      A removedBlock htriple complement hdisjoint)
    (index : Fin fourth.n7) :
    fourth.a7GraphMap (fourth.a7Basis index) = fourth.a7GraphValue index := by
  exact fourth.a7Basis.constr_basis F2 fourth.a7GraphValue index

/-- The paper's simultaneous `Psi7a/Psi7b` and `Delta0'/Delta0''` split,
obtained from the one concrete A7 graph map. -/
noncomputable def CompleteFourthNormalForm.a7RankSplit {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)}
    {htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥}
    {complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)}
    {hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement}
    (fourth : CompleteFourthNormalForm
      A removedBlock htriple complement hdisjoint) :=
  letI : AddCommGroup ↥(completeForm18Coefficients A removedBlock htriple complement hdisjoint) :=
    Submodule.addCommGroup _
  letI : AddCommGroup ↥fourth.a7Span := Submodule.addCommGroup fourth.a7Span
  letI : Module.Finite F2 ↥fourth.a7Span := Module.Finite.of_basis fourth.a7Basis
  letI : Module.Finite F2 (fourth.core.partition.delta0 →₀ F2) := Module.Finite.finsupp
  FinePartition.PQ.a7GraphRankSplit (K := F2) fourth.a7GraphMap

end Grassmann.Pseudorandom.NormalForm.Generated
