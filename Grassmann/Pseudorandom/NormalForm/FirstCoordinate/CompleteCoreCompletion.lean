import Grassmann.Pseudorandom.NormalForm.FirstCoordinate.CoreResidual
import Grassmann.Pseudorandom.NormalForm.Pullback.CanonicalBasis

/-! The two basis blocks of the fourth-row residual in Lemma 5.4. -/

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

/-- The number of coordinates required to index a basis of a linear map's kernel. -/
noncomputable def kerDim {E F : Type*} [AddCommMonoid E] [AddCommMonoid F]
    [Module F2 E] [Module F2 F] (f : E →ₗ[F2] F) : ℕ :=
  Module.finrank F2 f.ker

section

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module F2 E] [Module F2 F]

/-- A basis of the attained range of a map with finite-dimensional domain. -/
noncomputable def finiteDomainRangeBasis [Module.Finite F2 E] (f : E →ₗ[F2] F) :=
  linearMapRangeFinBasis f

/-- A lifted range basis followed by a kernel basis, with the range and kernel's
finite dimensionality deduced from that of the domain. -/
def IsFiniteDomainCompletion [Module.Finite F2 E] (f : E →ₗ[F2] F)
    (B : Module.Basis (Fin (Module.finrank F2 f.range) ⊕ Fin (kerDim f)) F2 E) : Prop :=
  NormalForm.PullbackBasis.IsCanonicalCompletion f B

theorem exists_finiteDomainCompletion [Module.Finite F2 E] (f : E →ₗ[F2] F) :
    ∃ B, IsFiniteDomainCompletion f B :=
  ⟨NormalForm.PullbackBasis.canonicalCompletionBasis f,
    NormalForm.PullbackBasis.canonicalCompletionBasis_spec f⟩

/-- The canonical completion and its range and kernel laws for a finite domain. -/
noncomputable def finiteDomainCompletion [Module.Finite F2 E] (f : E →ₗ[F2] F) :
    { B // IsFiniteDomainCompletion f B } :=
  ⟨NormalForm.PullbackBasis.canonicalCompletionBasis f,
    NormalForm.PullbackBasis.canonicalCompletionBasis_spec f⟩

end

section

variable {i l : ℕ}
variable (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
variable (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
variable (htriple : ∀ missing,
  complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
variable (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
variable (hdisjoint : Disjoint
  (completeThreeWiseQuotientRows A removedBlock 0 ⊔ completeThreeWiseQuotientRows A removedBlock 1)
  complement)

local notation "Core" => completeFourthCore A removedBlock htriple complement hdisjoint
local notation "Residual" => completeFourthVUW A removedBlock htriple complement hdisjoint
local notation "UMap" => completeVUWUMap A removedBlock htriple complement hdisjoint
local notation "UCoordinates" => (CompleteForm18UIndex A removedBlock →₀ F2)

/-- Use the additive monoid already carried by the residual's linear maps. -/
noncomputable abbrev completeFourthVUWGroup : AddCommGroup ↥Residual :=
  @Module.addCommMonoidToAddCommGroup F2 ↥Residual _ (Residual).addCommMonoid (Residual).module

local notation "ResidualGroup" =>
  completeFourthVUWGroup A removedBlock htriple complement hdisjoint

/-- The fourth-row residual is a subspace of the finite form-(18) coefficient space. -/
theorem completeFourthVUW_finite : Module.Finite F2 ↥Residual := by
  have hAmbient : Module.Finite F2 (CompleteForm18Index A removedBlock complement →₀ F2) :=
    inferInstance
  have hCore : Module.Finite F2 ↥Core :=
    Module.Finite.of_injective (Core).subtype Subtype.val_injective
  exact Module.Finite.of_injective (Residual).subtype Subtype.val_injective

/-- The canonical index of the final fourth-row `v,w` kernel basis. -/
abbrev CompleteVWKernelIndex :=
  Fin (@kerDim ↥Residual UCoordinates (Residual).addCommMonoid _ (Residual).module _ UMap)

/-- The attained `u`-coordinate basis used by the fourth-row residual completion. -/
noncomputable def completeVUWRangeBasis :=
  @finiteDomainRangeBasis ↥Residual UCoordinates ResidualGroup _ (Residual).module _
    (completeFourthVUW_finite A removedBlock htriple complement hdisjoint) UMap

/-- The paper-facing `A₁₂/A₁₃` laws for a basis of the fourth-row `v,u,w` residual. -/
def IsCompleteCoreCompletion :=
  @IsFiniteDomainCompletion ↥Residual UCoordinates ResidualGroup _ (Residual).module _
    (completeFourthVUW_finite A removedBlock htriple complement hdisjoint) UMap

/-- The fourth-row residual has a basis whose first block lifts the attained
`u`-coordinate basis and whose second block spans exactly the zero-`u` kernel. -/
theorem exists_completeFourthVUWCompletionBasis :
    ∃ B, IsCompleteCoreCompletion A removedBlock htriple complement hdisjoint B :=
  @exists_finiteDomainCompletion ↥Residual UCoordinates ResidualGroup _
    (Residual).module _ (completeFourthVUW_finite A removedBlock htriple complement hdisjoint) UMap

end

end Grassmann.Pseudorandom.NormalForm.Generated
