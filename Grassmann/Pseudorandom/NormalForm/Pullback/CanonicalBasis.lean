import Grassmann.Pseudorandom.NormalForm.Pullback.Basis

/-! Canonical lifts of a basis of the range of a linear map, completed by a kernel basis. -/

namespace Grassmann.Pseudorandom

universe u v w

/-- Chosen lifts of a finite basis of `range f` remain independent after applying `f`. -/
theorem NormalForm.PullbackBasis.rangeBasisLift_image_linearIndependent
    {K : Type u} {E : Type v} {F : Type w}
    [DivisionRing K] [AddCommGroup E] [AddCommGroup F] [Module K E] [Module K F]
    (f : E →ₗ[K] F) [Module.Finite K (LinearMap.range f)] :
    LinearIndependent K (f ∘ linearMapRangeBasisLift f) := by
  have hfun : f ∘ linearMapRangeBasisLift f =
      fun index => (linearMapRangeFinBasis f index : F) := by
    funext index
    exact linearMapRangeBasisLift_apply f index
  rw [hfun]
  exact LinearIndependent.map' (linearMapRangeFinBasis f).linearIndependent
    (LinearMap.range f).subtype (Submodule.ker_subtype (LinearMap.range f))

/-- The canonical basis obtained by lifting a finite range basis and adjoining a kernel basis. -/
noncomputable def NormalForm.PullbackBasis.canonicalCompletionBasis
    {K : Type u} {E : Type v} {F : Type w}
    [DivisionRing K] [AddCommGroup E] [AddCommGroup F] [Module K E] [Module K F]
    (f : E →ₗ[K] F) [Module.Finite K (LinearMap.range f)]
    [Module.Finite K (LinearMap.ker f)] :
    Module.Basis
      (Fin (Module.finrank K (LinearMap.range f)) ⊕
        Fin (Module.finrank K (LinearMap.ker f))) K E :=
  NormalForm.PullbackBasis.pullbackCompletionBasis f
    (linearMapRangeBasisLift f) (linearMapKernelBasisInclusion f)
    (NormalForm.PullbackBasis.rangeBasisLift_image_linearIndependent f)
    (linearMapRangeBasisLift_span f)
    (linearMapKernelBasisInclusion_linearIndependent f)
    (linearMapKernelBasisInclusion_span f)

@[simp] theorem NormalForm.PullbackBasis.canonicalCompletionBasis_apply_inl
    {K : Type u} {E : Type v} {F : Type w}
    [DivisionRing K] [AddCommGroup E] [AddCommGroup F] [Module K E] [Module K F]
    (f : E →ₗ[K] F) [Module.Finite K (LinearMap.range f)]
    [Module.Finite K (LinearMap.ker f)]
    (index : Fin (Module.finrank K (LinearMap.range f))) :
    NormalForm.PullbackBasis.canonicalCompletionBasis f (Sum.inl index) =
      linearMapRangeBasisLift f index := by
  simp [NormalForm.PullbackBasis.canonicalCompletionBasis,
    NormalForm.PullbackBasis.pullbackCompletionBasis]

@[simp] theorem NormalForm.PullbackBasis.canonicalCompletionBasis_apply_inr
    {K : Type u} {E : Type v} {F : Type w}
    [DivisionRing K] [AddCommGroup E] [AddCommGroup F] [Module K E] [Module K F]
    (f : E →ₗ[K] F) [Module.Finite K (LinearMap.range f)]
    [Module.Finite K (LinearMap.ker f)]
    (index : Fin (Module.finrank K (LinearMap.ker f))) :
    NormalForm.PullbackBasis.canonicalCompletionBasis f (Sum.inr index) =
      linearMapKernelBasisInclusion f index := by
  simp [NormalForm.PullbackBasis.canonicalCompletionBasis,
    NormalForm.PullbackBasis.pullbackCompletionBasis]

/-- The second block of the canonical completion basis spans exactly `ker f`. -/
theorem NormalForm.PullbackBasis.canonicalCompletionBasis_kernel_span
    {K : Type u} {E : Type v} {F : Type w}
    [DivisionRing K] [AddCommGroup E] [AddCommGroup F] [Module K E] [Module K F]
    (f : E →ₗ[K] F) [Module.Finite K (LinearMap.range f)]
    [Module.Finite K (LinearMap.ker f)] :
    Submodule.span K (Set.range fun index =>
      NormalForm.PullbackBasis.canonicalCompletionBasis f (Sum.inr index)) =
        LinearMap.ker f := by
  rw [show (fun index => NormalForm.PullbackBasis.canonicalCompletionBasis f (Sum.inr index)) =
      linearMapKernelBasisInclusion f by
    funext index
    exact NormalForm.PullbackBasis.canonicalCompletionBasis_apply_inr f index]
  exact linearMapKernelBasisInclusion_span f

/-- The image and kernel laws characterizing a canonical pullback completion basis. -/
def NormalForm.PullbackBasis.IsCanonicalCompletion
    {K : Type u} {E : Type v} {F : Type w}
    [DivisionRing K] [AddCommGroup E] [AddCommGroup F] [Module K E] [Module K F]
    (f : E →ₗ[K] F) [Module.Finite K (LinearMap.range f)]
    [Module.Finite K (LinearMap.ker f)]
    (B : Module.Basis
      (Fin (Module.finrank K (LinearMap.range f)) ⊕
        Fin (Module.finrank K (LinearMap.ker f))) K E) : Prop :=
  (∀ index, f (B (Sum.inl index)) = linearMapRangeFinBasis f index) ∧
    (∀ index, f (B (Sum.inr index)) = 0) ∧
    Submodule.span K (Set.range fun index => B (Sum.inr index)) = LinearMap.ker f

/-- The canonical range-lift/kernel basis satisfies the pullback completion laws. -/
theorem NormalForm.PullbackBasis.canonicalCompletionBasis_spec
    {K : Type u} {E : Type v} {F : Type w}
    [DivisionRing K] [AddCommGroup E] [AddCommGroup F] [Module K E] [Module K F]
    (f : E →ₗ[K] F) [Module.Finite K (LinearMap.range f)]
    [Module.Finite K (LinearMap.ker f)] :
    NormalForm.PullbackBasis.IsCanonicalCompletion f
      (NormalForm.PullbackBasis.canonicalCompletionBasis f) := by
  refine ⟨?_, ?_, NormalForm.PullbackBasis.canonicalCompletionBasis_kernel_span f⟩
  · intro index
    rw [NormalForm.PullbackBasis.canonicalCompletionBasis_apply_inl]
    exact linearMapRangeBasisLift_apply f index
  · intro index
    rw [NormalForm.PullbackBasis.canonicalCompletionBasis_apply_inr]
    exact (linearMapKernelFinBasis f index).2

end Grassmann.Pseudorandom
