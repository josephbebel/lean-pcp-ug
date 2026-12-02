import Grassmann.Pseudorandom.NormalForm.FourthCoordinate.CompleteA11Shear
import Grassmann.Pseudorandom.NormalForm.FirstCoordinate.FirstRowA2Basis

/-!
# The `u_Gamma` and `u_GammaBar` basis

Section 5.5 enlarges the original A12 `u` pivots by the residual-image branch
of A11.  Extending this independent family to the full form-(18) `u` axis
produces the complementary `GammaBar` variables used by Lemma 7.2.
-/

noncomputable section

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

section


variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
variable (construction : CompleteBasis26 A)

/-- The final `Gamma` pivots: original A12 pivots followed by the A11 image. -/
abbrev CompleteBasis26.FirstGammaIndex :=
  CompleteUImageIndex A construction.removedBlock
      construction.tripleIntersectionVanishes construction.complement
      construction.complement_disjoint ⊕
    construction.fourth.A12ExtensionIndex

/-- The genuine `u` coefficient of one final `Gamma` pivot. -/
noncomputable def CompleteBasis26.firstGammaU :
    construction.FirstGammaIndex →
      (CompleteForm18UIndex A construction.removedBlock →₀ F2)
  | Sum.inl index =>
      completeVUWRangeBasis A construction.removedBlock
        construction.tripleIntersectionVanishes construction.complement
        construction.complement_disjoint index
  | Sum.inr index =>
      completeA11ResidualSection (A := A) (removedBlock := construction.removedBlock)
        (htriple := construction.tripleIntersectionVanishes)
        (complement := construction.complement)
        (hdisjoint := construction.complement_disjoint)
        (construction.fourth.a11ImageBasis index)

/-- The final `Gamma` coefficient family is linearly independent. -/
theorem CompleteBasis26.firstGammaU_linearIndependent :
    LinearIndependent F2 construction.firstGammaU := by
  let uMap := completeVUWUMap A construction.removedBlock
    construction.tripleIntersectionVanishes construction.complement
    construction.complement_disjoint
  let uGamma := LinearMap.range uMap
  let uBasis := completeVUWRangeBasis A construction.removedBlock
    construction.tripleIntersectionVanishes construction.complement
    construction.complement_disjoint
  let quotient := uGamma.mkQ
  let extension := fun index : construction.fourth.A12ExtensionIndex =>
    construction.firstGammaU (Sum.inr index)
  let original := fun index : CompleteUImageIndex A construction.removedBlock
      construction.tripleIntersectionVanishes construction.complement
      construction.complement_disjoint =>
    construction.firstGammaU (Sum.inl index)
  have hextensionImage : quotient ∘ extension = fun index =>
      (construction.fourth.a11ImageBasis index :
        CompleteA11ResidualUSpace (A := A) (removedBlock := construction.removedBlock)
          (htriple := construction.tripleIntersectionVanishes)
          (complement := construction.complement)
          (hdisjoint := construction.complement_disjoint)) := by
    funext index
    exact completeA11ResidualSection_rightInverse
      (A := A) (removedBlock := construction.removedBlock)
      (htriple := construction.tripleIntersectionVanishes)
      (complement := construction.complement)
      (hdisjoint := construction.complement_disjoint)
      (construction.fourth.a11ImageBasis index)
  have hextension : LinearIndependent F2 (quotient ∘ extension) := by
    rw [hextensionImage]
    exact linearIndependent_submodule_basis_coe _
      (construction.fourth.a11ImageBasis)
  have horiginal : LinearIndependent F2 original := by
    exact linearIndependent_submodule_basis_coe _ (uBasis)
  have horiginalKernel :
      Submodule.span F2 (Set.range original) ≤ LinearMap.ker quotient := by
    rw [Submodule.span_le]
    rintro _ ⟨index, rfl⟩
    change quotient (original index) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (uBasis index).property
  have hswapped : LinearIndependent F2 (Sum.elim extension original) :=
    NormalForm.PullbackBasis.linearIndependent_pullback_completion
      quotient extension original hextension horiginal horiginalKernel
  have hfamily : construction.firstGammaU =
      (Sum.elim extension original) ∘ Equiv.sumComm _ _ := by
    funext index
    rcases index with index | index <;> rfl
  rw [hfamily]
  exact hswapped.comp (Equiv.sumComm _ _) (Equiv.sumComm _ _).injective

/-- The untouched complement of the final `Gamma` family is `GammaBar`. -/
abbrev CompleteBasis26.FirstGammaBarIndex :=
  Module.Basis.sumExtendIndex construction.firstGammaU_linearIndependent

/-- The full first-row `u` index, in paper order `Gamma, GammaBar`. -/
abbrev CompleteBasis26.FirstUIndex :=
  construction.FirstGammaIndex ⊕ construction.FirstGammaBarIndex

/-- The paper's full `u_Gamma, u_GammaBar` basis. -/
noncomputable def CompleteBasis26.firstUBasis :
    Module.Basis construction.FirstUIndex F2
      (CompleteForm18UIndex A construction.removedBlock →₀ F2) :=
  Module.Basis.sumExtend construction.firstGammaU_linearIndependent

end

end Grassmann.Pseudorandom.NormalForm.Generated
