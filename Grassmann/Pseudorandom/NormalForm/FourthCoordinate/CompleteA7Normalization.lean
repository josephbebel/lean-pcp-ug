import Grassmann.Pseudorandom.NormalForm.FourthCoordinate.CompleteA7Graph
import Grassmann.Pseudorandom.NormalForm.Pullback.RangeBasis

/-!
# Normalizing the complete A7 graph

The seventh Appendix A.2 family is lifted back to the genuine fourth-row
coefficient space.  Its `Delta0` readout is exactly the concrete A7 graph map.
Splitting this map into range and kernel therefore gives the paired
`Psi7a`/`Delta0'` basis vectors and the pure `Psi7b` basis vectors required in
equation (26).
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

/-- The seventh Appendix A.2 block inside the complete fourth-row basis index. -/
def CompleteFourthNormalForm.a7BasisIndex (index : Fin fourth.n7) :
    AppendixA2.SevenBlockIndex (Fin fourth.n1) (Fin fourth.n2)
        (Fin fourth.n3) (Fin fourth.n4) (Fin fourth.n5) (Fin fourth.n6)
        (Fin fourth.n7) ⊕ fourth.core.Index :=
  Sum.inl (Sum.inr (Sum.inr index))

/-- Lift the semantic `Psi7` coordinate space back into the actual fourth-row
coefficient space. -/
noncomputable def CompleteFourthNormalForm.a7CoefficientLift :
    fourth.a7Span →ₗ[F2]
      completeForm18Coefficients A removedBlock htriple complement hdisjoint :=
  fourth.a7Basis.constr F2 fun index =>
    fourth.basis (fourth.a7BasisIndex index)

@[simp] theorem CompleteFourthNormalForm.a7CoefficientLift_apply_basis
    (index : Fin fourth.n7) :
    fourth.a7CoefficientLift (fourth.a7Basis index) =
      fourth.basis (fourth.a7BasisIndex index) := by
  exact fourth.a7Basis.constr_basis F2
    (fun k => fourth.basis (fourth.a7BasisIndex k)) index

/-- Read the `p_Delta0` coordinate of a genuine fourth-row coefficient vector.
Naming this projection keeps the complete form-(18) dependent type out of the
normalization theorems. -/
noncomputable def CompleteFourthNormalForm.delta0Readout :
    completeForm18Coefficients A removedBlock htriple complement hdisjoint →ₗ[F2]
      (fourth.core.partition.delta0 →₀ F2) :=
  fourth.core.partition.delta0Projection.comp
    ((LinearMap.fst F2 _ _).comp
      ((completePQProjection A removedBlock complement).comp
        (completeForm18Coefficients
          A removedBlock htriple complement hdisjoint).subtype))

/-- The concrete `Delta0` readout of the lifted seventh family is exactly its
A7 graph map.  This is the coefficient-space content behind the simultaneous
`Psi7`/`Delta0` split in Section 5.5. -/
theorem CompleteFourthNormalForm.delta0Readout_comp_a7CoefficientLift :
    fourth.delta0Readout.comp fourth.a7CoefficientLift = fourth.a7GraphMap := by
  apply fourth.a7Basis.ext
  intro index
  simp only [LinearMap.comp_apply, CompleteFourthNormalForm.a7CoefficientLift_apply_basis,
    CompleteFourthNormalForm.a7GraphMap_apply_basis]
  rfl

/-- The range and kernel completion of the A7 coefficient map. -/
noncomputable def CompleteFourthNormalForm.a7Completion :=
  letI : AddCommGroup ↥(completeForm18Coefficients A removedBlock htriple complement hdisjoint) :=
    Submodule.addCommGroup _
  letI : AddCommGroup ↥fourth.a7Span := Submodule.addCommGroup fourth.a7Span
  letI : Module.Finite F2 ↥fourth.a7Span := Module.Finite.of_basis fourth.a7Basis
  finiteDomainCompletion fourth.a7GraphMap

/-- The matched `Delta0'` basis for the A7 coefficient map. -/
noncomputable def CompleteFourthNormalForm.a7ImageBasis :=
  letI : AddCommGroup ↥(completeForm18Coefficients A removedBlock htriple complement hdisjoint) :=
    Submodule.addCommGroup _
  letI : AddCommGroup ↥fourth.a7Span := Submodule.addCommGroup fourth.a7Span
  letI : Module.Finite F2 ↥fourth.a7Span := Module.Finite.of_basis fourth.a7Basis
  finiteDomainRangeBasis fourth.a7GraphMap

/-- The normalized `Psi7a/Psi7b` basis of the actual A7 domain.  Its first
branch maps bijectively to the chosen range basis in `Delta0`; its second branch
is the kernel. -/
noncomputable def CompleteFourthNormalForm.a7NormalizedBasis :
    Module.Basis
      (Fin (Module.finrank F2 (LinearMap.range fourth.a7GraphMap)) ⊕
        Fin (Module.finrank F2 (LinearMap.ker fourth.a7GraphMap)))
      F2 fourth.a7Span :=
  fourth.a7Completion.val

/-- The coefficient lift is injective because it sends its defining basis to a
subfamily of the complete fourth-row basis. -/
theorem CompleteFourthNormalForm.a7CoefficientLift_injective :
    Function.Injective fourth.a7CoefficientLift := by
  apply fourth.a7Basis.injective_constr_of_linearIndependent
  exact fourth.basis.linearIndependent.comp
    fourth.a7BasisIndex (by
      intro a b h
      exact Sum.inr_injective (Sum.inr_injective (Sum.inl_injective h)))

/-- The normalized A7 basis inside the genuine fourth-row coefficient space.
This is the basis that replaces the original seventh Appendix A.2 family in
the final basis-(26) assembly. -/
noncomputable def CompleteFourthNormalForm.a7NormalizedCoefficientBasis :
    Module.Basis
      (Fin (Module.finrank F2 (LinearMap.range fourth.a7GraphMap)) ⊕
        Fin (Module.finrank F2 (LinearMap.ker fourth.a7GraphMap)))
      F2 (LinearMap.range fourth.a7CoefficientLift) :=
  fourth.a7NormalizedBasis.map
    (LinearEquiv.ofInjective fourth.a7CoefficientLift
      fourth.a7CoefficientLift_injective)

@[simp] theorem CompleteFourthNormalForm.a7NormalizedCoefficientBasis_apply
    (index : Fin (Module.finrank F2 (LinearMap.range fourth.a7GraphMap)) ⊕
      Fin (Module.finrank F2 (LinearMap.ker fourth.a7GraphMap))) :
    ((fourth.a7NormalizedCoefficientBasis index :
        LinearMap.range fourth.a7CoefficientLift) :
      completeForm18Coefficients A removedBlock htriple complement hdisjoint) =
        fourth.a7CoefficientLift (fourth.a7NormalizedBasis index) := by
  simp [CompleteFourthNormalForm.a7NormalizedCoefficientBasis,
    LinearEquiv.ofInjective_apply]

/-- A normalized `Psi7a` coefficient basis vector has exactly its matched
`Delta0'` basis vector as readout. -/
theorem CompleteFourthNormalForm.delta0Readout_a7NormalizedRange
    (index : Fin (Module.finrank F2 (LinearMap.range fourth.a7GraphMap))) :
    fourth.delta0Readout
        ((fourth.a7NormalizedCoefficientBasis (Sum.inl index) :
            LinearMap.range fourth.a7CoefficientLift) :
          completeForm18Coefficients A removedBlock htriple complement hdisjoint) =
      (fourth.a7ImageBasis index :
        fourth.core.partition.delta0 →₀ F2) := by
  rw [CompleteFourthNormalForm.a7NormalizedCoefficientBasis_apply]
  rw [← LinearMap.comp_apply]
  rw [fourth.delta0Readout_comp_a7CoefficientLift]
  exact fourth.a7Completion.property.1 index

/-- A normalized `Psi7b` coefficient basis vector has no `Delta0` component. -/
theorem CompleteFourthNormalForm.delta0Readout_a7NormalizedKernel
    (index : Fin (Module.finrank F2 (LinearMap.ker fourth.a7GraphMap))) :
    fourth.delta0Readout
        ((fourth.a7NormalizedCoefficientBasis (Sum.inr index) :
            LinearMap.range fourth.a7CoefficientLift) :
          completeForm18Coefficients A removedBlock htriple complement hdisjoint) = 0 := by
  rw [CompleteFourthNormalForm.a7NormalizedCoefficientBasis_apply]
  rw [← LinearMap.comp_apply]
  rw [fourth.delta0Readout_comp_a7CoefficientLift]
  exact fourth.a7Completion.property.2.1 index

end

end Grassmann.Pseudorandom.NormalForm.Generated
