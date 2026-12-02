import Grassmann.Pseudorandom.NormalForm.FourthCoordinate.CompleteA7Normalization

/-!
# Splicing the normalized A7 family into the fourth-row basis

The complete fourth-row basis already contains the six unaffected Appendix
A.2 families, the seventh-family coefficient lifts, and the complete core.
This file replaces only the seventh family by its range/kernel normalization.
Thus the `Psi7a` vectors carry their matched `Delta0'` coefficients, the
`Psi7b` vectors carry none, and every other basis vector is unchanged.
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
variable (fourth : CompleteFourthNormalForm
  A removedBlock htriple complement hdisjoint)

/-- All complete fourth-row basis indices except the seventh Appendix A.2
family. -/
abbrev CompleteFourthNormalForm.A7RestIndex :=
  (((((Fin fourth.n1 ⊕ Fin fourth.n2) ⊕ Fin fourth.n3) ⊕ Fin fourth.n4) ⊕
      (Fin fourth.n5 ⊕ Fin fourth.n6)) ⊕ fourth.core.Index)

/-- The semantic range/kernel index replacing the original seventh family. -/
abbrev CompleteFourthNormalForm.A7NormalizedIndex :=
  Fin (Module.finrank F2 (LinearMap.range fourth.a7GraphMap)) ⊕
    Fin (Module.finrank F2 (LinearMap.ker fourth.a7GraphMap))

/-- The complete fourth-row index after the A7 normalization. -/
abbrev CompleteFourthNormalForm.A7SplicedIndex :=
  fourth.A7RestIndex ⊕ fourth.A7NormalizedIndex

/-- Isolate the old seventh family while preserving the constructors and order
of every other fourth-row basis block. -/
def CompleteFourthNormalForm.separateA7Index :
    (AppendixA2.SevenBlockIndex (Fin fourth.n1) (Fin fourth.n2)
        (Fin fourth.n3) (Fin fourth.n4) (Fin fourth.n5) (Fin fourth.n6)
        (Fin fourth.n7) ⊕ fourth.core.Index) ≃
      fourth.A7RestIndex ⊕ Fin fourth.n7 where
  toFun
    | Sum.inl (Sum.inl head) => Sum.inl (Sum.inl (Sum.inl head))
    | Sum.inl (Sum.inr (Sum.inl tail)) => Sum.inl (Sum.inl (Sum.inr tail))
    | Sum.inl (Sum.inr (Sum.inr index)) => Sum.inr index
    | Sum.inr core => Sum.inl (Sum.inr core)
  invFun
    | Sum.inl (Sum.inl (Sum.inl head)) => Sum.inl (Sum.inl head)
    | Sum.inl (Sum.inl (Sum.inr tail)) => Sum.inl (Sum.inr (Sum.inl tail))
    | Sum.inl (Sum.inr core) => Sum.inr core
    | Sum.inr index => Sum.inl (Sum.inr (Sum.inr index))
  left_inv index := by
    rcases index with (head | (tail | index)) | core <;> rfl
  right_inv index := by
    rcases index with ((head | tail) | core) | index <;> rfl

/-- Reindex the original complete fourth-row coordinates so that the old A7
block is the right summand. -/
noncomputable def CompleteFourthNormalForm.a7SeparatedCoordinates :
    ((AppendixA2.SevenBlockIndex (Fin fourth.n1) (Fin fourth.n2)
          (Fin fourth.n3) (Fin fourth.n4) (Fin fourth.n5) (Fin fourth.n6)
          (Fin fourth.n7) ⊕ fourth.core.Index) →₀ F2) ≃ₗ[F2]
      ((fourth.A7RestIndex ⊕ Fin fourth.n7) →₀ F2) :=
  Finsupp.domLCongr fourth.separateA7Index

/-- Change only the exposed A7 coefficient block from the original `z7` basis
to the range/kernel basis of its concrete graph map. -/
noncomputable def CompleteFourthNormalForm.a7SpliceCoordinates :
    ((fourth.A7RestIndex ⊕ Fin fourth.n7) →₀ F2) ≃ₗ[F2]
      (fourth.A7SplicedIndex →₀ F2) :=
  (Finsupp.sumFinsuppLEquivProdFinsupp F2).trans
    (((LinearEquiv.refl F2 _).prodCongr
      (fourth.a7Basis.repr.symm.trans fourth.a7NormalizedBasis.repr)).trans
        (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm)

/-- Exact original fourth-row basis coordinates of a lifted semantic A7
vector. -/
theorem CompleteFourthNormalForm.basis_repr_a7CoefficientLift
    (x : fourth.a7Span) :
    fourth.basis.repr (fourth.a7CoefficientLift x) =
      Finsupp.mapDomain fourth.a7BasisIndex (fourth.a7Basis.repr x) := by
  let left := fourth.basis.repr.toLinearMap.comp fourth.a7CoefficientLift
  let right : fourth.a7Span →ₗ[F2]
      ((AppendixA2.SevenBlockIndex (Fin fourth.n1) (Fin fourth.n2)
          (Fin fourth.n3) (Fin fourth.n4) (Fin fourth.n5) (Fin fourth.n6)
          (Fin fourth.n7) ⊕ fourth.core.Index) →₀ F2) :=
    (Finsupp.lmapDomain F2 F2
      fourth.a7BasisIndex).comp
        fourth.a7Basis.repr.toLinearMap
  change left x = right x
  apply LinearMap.congr_fun (fourth.a7Basis.ext ?_) x
  intro index
  dsimp [left, right]
  rw [CompleteFourthNormalForm.a7CoefficientLift_apply_basis]
  rw [fourth.basis.repr_self, fourth.a7Basis.repr_self]
  rw [Finsupp.mapDomain_single]

/-- After isolating A7, a coefficient lift has only its original `z7`
coordinates on the right summand. -/
theorem CompleteFourthNormalForm.a7SeparatedCoordinates_coefficientLift
    (x : fourth.a7Span) :
    fourth.a7SeparatedCoordinates
        (fourth.basis.repr (fourth.a7CoefficientLift x)) =
      Finsupp.mapDomain Sum.inr (fourth.a7Basis.repr x) := by
  let left := fourth.a7SeparatedCoordinates.toLinearMap.comp
    (fourth.basis.repr.toLinearMap.comp fourth.a7CoefficientLift)
  let right : fourth.a7Span →ₗ[F2]
      ((fourth.A7RestIndex ⊕ Fin fourth.n7) →₀ F2) :=
    (Finsupp.lmapDomain F2 F2
      (fun index => (Sum.inr index : fourth.A7RestIndex ⊕ Fin fourth.n7))).comp
        fourth.a7Basis.repr.toLinearMap
  change left x = right x
  apply LinearMap.congr_fun (fourth.a7Basis.ext ?_) x
  intro index
  dsimp [left, right]
  rw [CompleteFourthNormalForm.a7CoefficientLift_apply_basis]
  rw [fourth.basis.repr_self, fourth.a7Basis.repr_self]
  simp [CompleteFourthNormalForm.a7SeparatedCoordinates,
    CompleteFourthNormalForm.separateA7Index,
    CompleteFourthNormalForm.a7BasisIndex]

/-- The splice fixes every coordinate supported on a non-A7 block. -/
theorem CompleteFourthNormalForm.a7SpliceCoordinates_single_rest
    (index : fourth.A7RestIndex) :
    fourth.a7SpliceCoordinates (Finsupp.single (Sum.inl index) 1) =
      Finsupp.single (Sum.inl index) 1 := by
  ext target
  rcases target with rest | a7
  · simp [CompleteFourthNormalForm.a7SpliceCoordinates]
  · simp [CompleteFourthNormalForm.a7SpliceCoordinates]

/-- On the A7 summand, the splice is exactly the change from the original
`z7` basis to its range/kernel normalization. -/
theorem CompleteFourthNormalForm.a7SpliceCoordinates_a7
    (x : fourth.a7Span) :
    fourth.a7SpliceCoordinates
        (Finsupp.mapDomain Sum.inr (fourth.a7Basis.repr x)) =
      Finsupp.mapDomain Sum.inr (fourth.a7NormalizedBasis.repr x) := by
  ext target
  rcases target with rest | a7
  · simp [CompleteFourthNormalForm.a7SpliceCoordinates]
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
  · simp [CompleteFourthNormalForm.a7SpliceCoordinates]
    rw [Finsupp.comapDomain_mapDomain Sum.inr Sum.inr_injective]
    rw [fourth.a7Basis.linearCombination_repr]
    rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective]

/-- The complete coordinate equivalence after the paper's A7 basis change. -/
noncomputable def CompleteFourthNormalForm.a7SplicedRepr :
    completeForm18Coefficients A removedBlock htriple complement hdisjoint ≃ₗ[F2]
      (fourth.A7SplicedIndex →₀ F2) :=
  fourth.basis.repr.trans
    (fourth.a7SeparatedCoordinates.trans fourth.a7SpliceCoordinates)

/-- The complete fourth-row basis after the paper's A7 range/kernel basis
change. -/
noncomputable def CompleteFourthNormalForm.a7SplicedBasis :
    Module.Basis fourth.A7SplicedIndex F2
      (completeForm18Coefficients A removedBlock htriple complement hdisjoint) :=
  Module.Basis.ofRepr fourth.a7SplicedRepr

/-- The original basis vector indexed by a non-A7 block. -/
noncomputable def CompleteFourthNormalForm.a7RestBasisVector
    (index : fourth.A7RestIndex) :
    completeForm18Coefficients A removedBlock htriple complement hdisjoint :=
  fourth.basis (fourth.separateA7Index.symm (Sum.inl index))

/-- The intended complete fourth-row family after the splice: every old block
is preserved, while A7 is replaced by the normalized coefficient basis. -/
noncomputable def CompleteFourthNormalForm.a7SplicedFamily :
    fourth.A7SplicedIndex →
      completeForm18Coefficients A removedBlock htriple complement hdisjoint
  | Sum.inl index => fourth.a7RestBasisVector index
  | Sum.inr index => fourth.a7NormalizedCoefficientBasis index

/-- Each intended spliced vector has the corresponding unit coordinate in the
new representation. -/
theorem CompleteFourthNormalForm.a7SplicedRepr_family
    (index : fourth.A7SplicedIndex) :
    fourth.a7SplicedRepr (fourth.a7SplicedFamily index) =
      Finsupp.single index 1 := by
  rcases index with rest | a7
  · change fourth.a7SpliceCoordinates
      (fourth.a7SeparatedCoordinates
        (fourth.basis.repr (fourth.a7RestBasisVector rest))) = _
    rw [CompleteFourthNormalForm.a7RestBasisVector, fourth.basis.repr_self]
    simp only [CompleteFourthNormalForm.a7SeparatedCoordinates,
      Finsupp.domLCongr_single, Equiv.apply_symm_apply]
    exact fourth.a7SpliceCoordinates_single_rest rest
  · rw [CompleteFourthNormalForm.a7SplicedFamily]
    rw [CompleteFourthNormalForm.a7NormalizedCoefficientBasis_apply]
    change fourth.a7SpliceCoordinates
      (fourth.a7SeparatedCoordinates
        (fourth.basis.repr
          (fourth.a7CoefficientLift (fourth.a7NormalizedBasis a7)))) = _
    rw [fourth.a7SeparatedCoordinates_coefficientLift]
    rw [fourth.a7SpliceCoordinates_a7]
    rw [fourth.a7NormalizedBasis.repr_self]
    rw [Finsupp.mapDomain_single]

/-- The constructed basis is exactly the intended family, so the A7 exchange
preserves all other blocks and installs the genuine normalized coefficients. -/
theorem CompleteFourthNormalForm.coe_a7SplicedBasis :
    (fourth.a7SplicedBasis : fourth.A7SplicedIndex →
      completeForm18Coefficients A removedBlock htriple complement hdisjoint) =
        fourth.a7SplicedFamily := by
  funext index
  apply fourth.a7SplicedRepr.injective
  change fourth.a7SplicedBasis.repr (fourth.a7SplicedBasis index) = _
  rw [fourth.a7SplicedBasis.repr_self]
  exact (fourth.a7SplicedRepr_family index).symm

end


end Grassmann.Pseudorandom.NormalForm.Generated
