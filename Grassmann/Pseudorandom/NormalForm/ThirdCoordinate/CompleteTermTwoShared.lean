import Grassmann.Pseudorandom.NormalForm.FourthCoordinate.CompleteA7Normalization
import Grassmann.Pseudorandom.FinePartition.Matched.Basis

/-!
# Shared second-row coordinates in the complete normal form

The shared variables in the second factor of equation (29) are the first,
third, fifth, and normalized range part of the seventh Appendix A.2 blocks.
Their `z` coordinates remain linearly independent after the A7 range/kernel
change of basis.  This is the linear-algebra input needed to extend those rows
to the paper's K2 basis in Lemma 7.3.
-/

noncomputable section

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

/-- Replacing the right branch of an independent sum family by any basis of
its span preserves linear independence. -/
theorem linearIndependent_sumElim_basisOfRightSpan
    {R : Type*} {M : Type*} {ι : Type*} {κ : Type*} {β : Type*}
    [DivisionRing R] [AddCommGroup M] [Module R M]
    (left : ι → M) (right : κ → M)
    (h : LinearIndependent R (Sum.elim left right))
    (basis : Module.Basis β R (Submodule.span R (Set.range right))) :
    LinearIndependent R
      (Sum.elim left fun index =>
        ((basis index : Submodule.span R (Set.range right)) : M)) := by
  have hparts :
      LinearIndependent R left ∧ LinearIndependent R right ∧
        Disjoint (Submodule.span R (Set.range left))
          (Submodule.span R (Set.range right)) := by
    simpa using linearIndependent_sum.mp h
  have hbasis : LinearIndependent R (fun index =>
      ((basis index : Submodule.span R (Set.range right)) : M)) :=
    basis.linearIndependent.map'
      (Submodule.span R (Set.range right)).subtype
      (Submodule.ker_subtype (Submodule.span R (Set.range right)))
  have hbasisSpan :
      Submodule.span R
          (Set.range fun index =>
            ((basis index : Submodule.span R (Set.range right)) : M)) =
        Submodule.span R (Set.range right) := by
    exact span_submodule_basis_coe (Submodule.span R (Set.range right)) basis
  apply linearIndependent_sum.mpr
  simpa [hbasisSpan] using And.intro hparts.1 (And.intro hbasis hparts.2.2)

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
variable (fourth : CompleteFourthNormalForm
  A removedBlock htriple complement hdisjoint)

/-- The four shared Term2 blocks: A1, A3, A5, and the A7 range branch. -/
abbrev CompleteFourthNormalForm.TermTwoSharedIndex :=
  ((Fin fourth.n1 ⊕ Fin fourth.n3) ⊕ Fin fourth.n5) ⊕
    Fin (Module.finrank F2 (LinearMap.range fourth.a7GraphMap))

/-- The `z` readouts of the four shared Term2 blocks. -/
noncomputable def CompleteFourthNormalForm.termTwoSharedZ :
    fourth.TermTwoSharedIndex →
      (CompleteForm18ZIndex A removedBlock →₀ F2) :=
  AppendixA2.zFamily fourth.z1 fourth.z3 fourth.z5
    (fun index =>
      ((fourth.a7NormalizedBasis
          (Sum.inl index :
            Fin (Module.finrank F2 (LinearMap.range fourth.a7GraphMap)) ⊕
              Fin (Module.finrank F2 (LinearMap.ker fourth.a7GraphMap))) :
          fourth.a7Span) : (CompleteForm18ZIndex A removedBlock →₀ F2)))

/-- The `z` readouts of the four shared Term2 blocks are independent.  For the
seventh block this uses precisely the range branch of the normalized A7 basis,
not an arbitrary cardinality-based relabeling. -/
theorem CompleteFourthNormalForm.termTwoSharedZ_linearIndependent :
    LinearIndependent F2 fourth.termTwoSharedZ := by
  let pref := Sum.elim (Sum.elim fourth.z1 fourth.z3) fourth.z5
  have horiginal : LinearIndependent F2 (Sum.elim pref fourth.z7) := by
    simpa [pref, AppendixA2.zFamily] using fourth.zIndependent
  have hnormalized := linearIndependent_sumElim_basisOfRightSpan
    pref fourth.z7 horiginal fourth.a7NormalizedBasis
  let includeRange : fourth.TermTwoSharedIndex →
      (((Fin fourth.n1 ⊕ Fin fourth.n3) ⊕ Fin fourth.n5) ⊕
        (Fin (Module.finrank F2 (LinearMap.range fourth.a7GraphMap)) ⊕
          Fin (Module.finrank F2 (LinearMap.ker fourth.a7GraphMap))))
    | Sum.inl index => Sum.inl index
    | Sum.inr index => Sum.inr (Sum.inl index)
  have includeRange_injective : Function.Injective includeRange := by
    intro x y hxy
    rcases x with x | x <;> rcases y with y | y
    · change Sum.inl x = Sum.inl y at hxy
      have h : x = y := Sum.inl_injective hxy
      subst y
      rfl
    · simp [includeRange] at hxy
    · simp [includeRange] at hxy
    · change Sum.inr (Sum.inl x) = Sum.inr (Sum.inl y) at hxy
      have h : x = y := Sum.inl_injective (Sum.inr_injective hxy)
      subst y
      rfl
  have hshared := hnormalized.comp includeRange includeRange_injective
  have hfamily :
      (Sum.elim pref (fun index =>
          ((fourth.a7NormalizedBasis index : fourth.a7Span) :
            (CompleteForm18ZIndex A removedBlock →₀ F2))) ∘ includeRange) =
        fourth.termTwoSharedZ := by
    funext index
    rcases index with index | index <;> rfl
  rw [← hfamily]
  exact hshared

/-- The canonical `{v,q,w}` coefficient carrier of the complete M2 core. -/
abbrev CompleteSecondCoreIndex :=
  FirstThree.SecondCoreForm18Index
    (completeThreeWiseQuotientRows A removedBlock 0)
    (completeThreeWiseQuotientRows A removedBlock 1)
    (completeForm18Core A removedBlock)

/-- The residual M2 source consists of the unused `z` basis directions and
the complete `{v,q,w}` core. -/
abbrev CompleteFourthNormalForm.TermTwoResidualIndex :=
  Module.Basis.sumExtendIndex fourth.termTwoSharedZ_linearIndependent ⊕
    CompleteSecondCoreIndex (A := A) (removedBlock := removedBlock)

/-- The paper's K2 source, grouped into the retained shared block and all
residual M2 directions. -/
abbrev CompleteFourthNormalForm.TermTwoSourceIndex :=
  fourth.TermTwoSharedIndex ⊕ fourth.TermTwoResidualIndex

/-- M2 live coefficients in the canonical `z`-tail/core product split. -/
abbrev CompleteSecondLiveCoefficients :=
  (CompleteForm18ZIndex A removedBlock →₀ F2) ×
    (CompleteSecondCoreIndex (A := A) (removedBlock := removedBlock) →₀ F2)

/-- The genuine K2 basis: extend the shared `z` readouts within the `z` tail,
then append the canonical basis of the second-row core. -/
noncomputable def CompleteFourthNormalForm.termTwoSourceBasis :
    Module.Basis fourth.TermTwoSourceIndex F2
      (CompleteSecondLiveCoefficients (A := A) (removedBlock := removedBlock)) :=
  ((Module.Basis.sumExtend fourth.termTwoSharedZ_linearIndependent).prod
      (Finsupp.basisSingleOne : Module.Basis
        (CompleteSecondCoreIndex (A := A) (removedBlock := removedBlock)) F2
        (CompleteSecondCoreIndex (A := A) (removedBlock := removedBlock) →₀ F2))).reindex
    (Equiv.sumAssoc fourth.TermTwoSharedIndex
      (Module.Basis.sumExtendIndex fourth.termTwoSharedZ_linearIndependent)
      (CompleteSecondCoreIndex (A := A) (removedBlock := removedBlock)))

/-- Each retained shared K2 source row has its genuine Appendix A.2 `z`
readout and no second-core component. -/
theorem CompleteFourthNormalForm.termTwoSourceBasis_shared
    (index : fourth.TermTwoSharedIndex) :
    fourth.termTwoSourceBasis (Sum.inl index) =
      (fourth.termTwoSharedZ index, 0) := by
  rw [CompleteFourthNormalForm.termTwoSourceBasis, Module.Basis.reindex_apply]
  change (((Module.Basis.sumExtend fourth.termTwoSharedZ_linearIndependent).prod
      (Finsupp.basisSingleOne : Module.Basis
        (CompleteSecondCoreIndex (A := A) (removedBlock := removedBlock)) F2
        (CompleteSecondCoreIndex (A := A) (removedBlock := removedBlock) →₀ F2)))
      (Sum.inl (Sum.inl index))) = _
  apply Prod.ext
  · rw [Module.Basis.prod_apply_inl_fst]
    exact Grassmann.Pseudorandom.FinePartition.sumExtend_inl_eq
      fourth.termTwoSharedZ_linearIndependent index
  · rw [Module.Basis.prod_apply_inl_snd]

/-- Any M2 live coefficient with zero `z` component has zero coordinate on
every retained shared K2 row.  In Lemma 7.3 this applies to the transported
M1/M3 residual, whose overlap with M2 is confined to the `{v,q,w}` core. -/
theorem CompleteFourthNormalForm.termTwoSourceBasis_repr_shared_eq_zero
    (coefficient : CompleteSecondLiveCoefficients
      (A := A) (removedBlock := removedBlock))
    (hz : coefficient.1 = 0) (index : fourth.TermTwoSharedIndex) :
    fourth.termTwoSourceBasis.repr coefficient (Sum.inl index) = 0 := by
  rcases coefficient with ⟨z, core⟩
  change z = 0 at hz
  subst z
  rw [CompleteFourthNormalForm.termTwoSourceBasis,
    Module.Basis.repr_reindex_apply]
  change (((Module.Basis.sumExtend fourth.termTwoSharedZ_linearIndependent).prod
      (Finsupp.basisSingleOne : Module.Basis
        (CompleteSecondCoreIndex (A := A) (removedBlock := removedBlock)) F2
        (CompleteSecondCoreIndex (A := A) (removedBlock := removedBlock) →₀ F2))).repr
          (0, core)) (Sum.inl (Sum.inl index)) = 0
  rw [Module.Basis.prod_repr_inl]
  simp

end

end Grassmann.Pseudorandom.NormalForm.Generated
