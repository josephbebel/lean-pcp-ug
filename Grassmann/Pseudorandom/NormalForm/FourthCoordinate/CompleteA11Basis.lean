import Grassmann.Pseudorandom.NormalForm.FourthCoordinate.CompleteA11Clearing
import Grassmann.Pseudorandom.NormalForm.FourthCoordinate.CompleteA7Splice

/-!
# Exposing and normalizing A11 inside the A7-spliced basis

This file preserves every block of the A7-normalized complete fourth-row basis,
isolates its A11/Omega2 block, and replaces only that block by the residual
range/kernel basis.  It is the basis-level input to the triangular A12 clearing
shear.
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

/-- The six non-A7 Appendix A.2 families. -/
abbrev CompleteFourthNormalForm.A7OuterIndex :=
  ((((Fin fourth.n1 ⊕ Fin fourth.n2) ⊕ Fin fourth.n3) ⊕ Fin fourth.n4) ⊕
    (Fin fourth.n5 ⊕ Fin fourth.n6))

/-- The four Appendix A.3 blocks preceding A11. -/
abbrev CompleteFourthNormalForm.A11PrefixIndex :=
  ((fourth.core.partition.delta1 ⊕ fourth.core.partition.deltaTail) ⊕
    (fourth.core.partition.omega1 ⊕ fourth.core.partition.omega2))

/-- All A7-spliced indices except the old A11 block. -/
abbrev CompleteFourthNormalForm.A11RestIndex :=
  (((fourth.A7OuterIndex ⊕ fourth.A11PrefixIndex) ⊕
      (CompleteUImageIndex A removedBlock htriple complement hdisjoint ⊕
        CompleteVWKernelIndex A removedBlock htriple complement hdisjoint)) ⊕
    fourth.A7NormalizedIndex)

/-- The index after both the A7 normalization and the A11 range/kernel
normalization, before the triangular A12 clearing shear. -/
abbrev CompleteFourthNormalForm.A7A11NormalizedIndex :=
  fourth.A11RestIndex ⊕ fourth.A11NormalizedIndex

/-- Expose the old A11 block inside the A7-spliced index. -/
def CompleteFourthNormalForm.separateA11AfterA7Index :
    fourth.A7SplicedIndex ≃ fourth.A11RestIndex ⊕ fourth.core.partition.omega2 where
  toFun
    | Sum.inl (Sum.inl outer) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl outer)))
    | Sum.inl (Sum.inr (Sum.inl (Sum.inl pref))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inr pref)))
    | Sum.inl (Sum.inr (Sum.inl (Sum.inr a11))) => Sum.inr a11
    | Sum.inl (Sum.inr (Sum.inr tail)) =>
        Sum.inl (Sum.inl (Sum.inr tail))
    | Sum.inr a7 => Sum.inl (Sum.inr a7)
  invFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl outer))) =>
        Sum.inl (Sum.inl outer)
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr pref))) =>
        Sum.inl (Sum.inr (Sum.inl (Sum.inl pref)))
    | Sum.inl (Sum.inl (Sum.inr tail)) =>
        Sum.inl (Sum.inr (Sum.inr tail))
    | Sum.inl (Sum.inr a7) => Sum.inr a7
    | Sum.inr a11 => Sum.inl (Sum.inr (Sum.inl (Sum.inr a11)))
  left_inv index := by
    rcases index with ((outer | ((pref | a11) | tail)) | a7) <;> rfl
  right_inv index := by
    rcases index with ((((outer | pref) | tail) | a7) | a11) <;> rfl

/-- Reindex the A7-spliced coordinates so that A11 is the right summand. -/
noncomputable def CompleteFourthNormalForm.a11SeparatedCoordinates :
    (fourth.A7SplicedIndex →₀ F2) ≃ₗ[F2]
      ((fourth.A11RestIndex ⊕ fourth.core.partition.omega2) →₀ F2) :=
  Finsupp.domLCongr fourth.separateA11AfterA7Index

/-- Change only A11 from its original basis to the quotient range/kernel
basis. -/
noncomputable def CompleteFourthNormalForm.a11NormalizeCoordinates :
    ((fourth.A11RestIndex ⊕ fourth.core.partition.omega2) →₀ F2) ≃ₗ[F2]
      (fourth.A7A11NormalizedIndex →₀ F2) :=
  (Finsupp.sumFinsuppLEquivProdFinsupp F2).trans
    (((LinearEquiv.refl F2 _).prodCongr
      (fourth.a11Basis.repr.symm.trans fourth.a11NormalizedBasis.repr)).trans
        (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm)

/-- The A11 position in the rest block of the A7 splice. -/
def CompleteFourthNormalForm.a11AsA7RestIndex
    (index : fourth.core.partition.omega2) : fourth.A7RestIndex :=
  Sum.inr (Sum.inl (Sum.inr index))

/-- The A7 splice leaves each original A11 basis vector unchanged. -/
theorem CompleteFourthNormalForm.a7SplicedBasis_a11
    (index : fourth.core.partition.omega2) :
    fourth.a7SplicedBasis (Sum.inl (fourth.a11AsA7RestIndex index)) =
      fourth.a11Coefficient index := by
  rw [congrFun fourth.coe_a7SplicedBasis]
  rfl

/-- After the A7 splice and A11 separation, a semantic A11 vector has exactly
its old A11 coordinates on the right summand. -/
theorem CompleteFourthNormalForm.a11SeparatedCoordinates_apply
    (x : fourth.a11Span) :
    fourth.a11SeparatedCoordinates
        (fourth.a7SplicedRepr (x :
          completeForm18Coefficients A removedBlock htriple complement hdisjoint)) =
      Finsupp.mapDomain Sum.inr (fourth.a11Basis.repr x) := by
  let left : fourth.a11Span →ₗ[F2]
      ((fourth.A11RestIndex ⊕ fourth.core.partition.omega2) →₀ F2) :=
    fourth.a11SeparatedCoordinates.toLinearMap.comp
      (fourth.a7SplicedRepr.toLinearMap.comp
        fourth.a11Span.subtype)
  let right : fourth.a11Span →ₗ[F2]
      ((fourth.A11RestIndex ⊕ fourth.core.partition.omega2) →₀ F2) :=
    (Finsupp.lmapDomain F2 F2
      (fun index => (Sum.inr index :
        fourth.A11RestIndex ⊕ fourth.core.partition.omega2))).comp
      fourth.a11Basis.repr.toLinearMap
  change left x = right x
  apply LinearMap.congr_fun (fourth.a11Basis.ext ?_) x
  intro index
  dsimp only [left, right, LinearMap.comp_apply]
  have hcoefficient : fourth.a11Span.subtype (fourth.a11Basis index) =
      fourth.a11Coefficient index := fourth.coe_a11Basis index
  rw [hcoefficient]
  rw [← fourth.a7SplicedBasis_a11]
  change fourth.a11SeparatedCoordinates
      (fourth.a7SplicedBasis.repr
        (fourth.a7SplicedBasis (Sum.inl (fourth.a11AsA7RestIndex index)))) =
    Finsupp.mapDomain Sum.inr (fourth.a11Basis.repr (fourth.a11Basis index))
  rw [fourth.a7SplicedBasis.repr_self]
  rw [fourth.a11Basis.repr_self]
  simp [CompleteFourthNormalForm.a11SeparatedCoordinates,
    CompleteFourthNormalForm.separateA11AfterA7Index,
    CompleteFourthNormalForm.a11AsA7RestIndex]

/-- A unit coordinate on any non-A11 block is fixed by A11 normalization. -/
theorem CompleteFourthNormalForm.a11NormalizeCoordinates_single_rest
    (index : fourth.A11RestIndex) :
    fourth.a11NormalizeCoordinates (Finsupp.single (Sum.inl index) 1) =
      Finsupp.single (Sum.inl index) 1 := by
  ext target
  rcases target with rest | a11
  · simp [CompleteFourthNormalForm.a11NormalizeCoordinates]
  · simp [CompleteFourthNormalForm.a11NormalizeCoordinates]

/-- On the A11 block, normalization is exactly the change from the old basis
to its quotient range/kernel basis. -/
theorem CompleteFourthNormalForm.a11NormalizeCoordinates_a11
    (x : fourth.a11Span) :
    fourth.a11NormalizeCoordinates
        (Finsupp.mapDomain Sum.inr (fourth.a11Basis.repr x)) =
      Finsupp.mapDomain Sum.inr (fourth.a11NormalizedBasis.repr x) := by
  ext index
  rcases index with rest | a11
  · simp [CompleteFourthNormalForm.a11NormalizeCoordinates]
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
  · simp [CompleteFourthNormalForm.a11NormalizeCoordinates]
    rw [Finsupp.comapDomain_mapDomain Sum.inr Sum.inr_injective]
    rw [fourth.a11Basis.linearCombination_repr]
    rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective]

/-- The complete coordinate representation after both range/kernel basis
changes and before A12 clearing. -/
noncomputable def CompleteFourthNormalForm.a7A11NormalizedRepr :
    completeForm18Coefficients A removedBlock htriple complement hdisjoint ≃ₗ[F2]
      (fourth.A7A11NormalizedIndex →₀ F2) :=
  fourth.a7SplicedRepr.trans
    (fourth.a11SeparatedCoordinates.trans fourth.a11NormalizeCoordinates)

/-- The basis after both the A7 and A11 range/kernel changes. -/
noncomputable def CompleteFourthNormalForm.a7A11NormalizedBasis :
    Module.Basis fourth.A7A11NormalizedIndex F2
      (completeForm18Coefficients A removedBlock htriple complement hdisjoint) :=
  Module.Basis.ofRepr fourth.a7A11NormalizedRepr

/-- The pre-existing A7-spliced vector represented by one non-A11 index. -/
noncomputable def CompleteFourthNormalForm.a11RestVector
    (index : fourth.A11RestIndex) :
    completeForm18Coefficients A removedBlock htriple complement hdisjoint :=
  fourth.a7SplicedBasis (fourth.separateA11AfterA7Index.symm (Sum.inl index))

/-- Every non-A11 vector is preserved by the combined range/kernel basis
change. -/
theorem CompleteFourthNormalForm.a7A11NormalizedBasis_rest
    (index : fourth.A11RestIndex) :
    fourth.a7A11NormalizedBasis (Sum.inl index) = fourth.a11RestVector index := by
  apply fourth.a7A11NormalizedRepr.injective
  change fourth.a7A11NormalizedBasis.repr
      (fourth.a7A11NormalizedBasis (Sum.inl index)) = _
  rw [fourth.a7A11NormalizedBasis.repr_self]
  change Finsupp.single (Sum.inl index) 1 =
    fourth.a11NormalizeCoordinates
      (fourth.a11SeparatedCoordinates
        (fourth.a7SplicedBasis.repr
          (fourth.a7SplicedBasis
            (fourth.separateA11AfterA7Index.symm (Sum.inl index)))))
  rw [fourth.a7SplicedBasis.repr_self]
  simp only [CompleteFourthNormalForm.a11SeparatedCoordinates,
    Finsupp.domLCongr_single, Equiv.apply_symm_apply]
  exact (fourth.a11NormalizeCoordinates_single_rest index).symm

/-- The A12 location inside the non-A11 rest block. -/
def CompleteFourthNormalForm.a12AsA11RestIndex
    (index : CompleteUImageIndex A removedBlock htriple complement hdisjoint) :
    fourth.A11RestIndex :=
  Sum.inl (Sum.inr (Sum.inl index))

/-- The retained rest vector at an A12 location is the actual A12 coefficient
row. -/
theorem CompleteFourthNormalForm.a11RestVector_a12
    (index : CompleteUImageIndex A removedBlock htriple complement hdisjoint) :
    fourth.a11RestVector (fourth.a12AsA11RestIndex index) =
      fourth.a12Coefficient index := by
  rw [CompleteFourthNormalForm.a11RestVector]
  rw [congrFun fourth.coe_a7SplicedBasis]
  rfl

/-- The combined normalized basis contains exactly the semantic normalized A11
family on its right block. -/
theorem CompleteFourthNormalForm.a7A11NormalizedBasis_a11
    (index : fourth.A11NormalizedIndex) :
    fourth.a7A11NormalizedBasis (Sum.inr index) =
      (fourth.a11NormalizedBasis index : fourth.a11Span) := by
  apply fourth.a7A11NormalizedRepr.injective
  change fourth.a7A11NormalizedBasis.repr
      (fourth.a7A11NormalizedBasis (Sum.inr index)) = _
  rw [fourth.a7A11NormalizedBasis.repr_self]
  change Finsupp.single (Sum.inr index) 1 =
    fourth.a11NormalizeCoordinates
      (fourth.a11SeparatedCoordinates
        (fourth.a7SplicedRepr (fourth.a11NormalizedBasis index)))
  rw [fourth.a11SeparatedCoordinates_apply]
  rw [fourth.a11NormalizeCoordinates_a11]
  rw [fourth.a11NormalizedBasis.repr_self]
  rw [Finsupp.mapDomain_single]

end

end Grassmann.Pseudorandom.NormalForm.Generated
