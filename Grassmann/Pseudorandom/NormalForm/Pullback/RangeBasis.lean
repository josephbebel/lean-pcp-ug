import Grassmann.Pseudorandom.NormalForm.Pullback.Basis

/-!
# Pulling back a chosen basis of a linear-map range

Given a basis of `range f` and a basis of `ker f`, this file constructs the corresponding basis
of the domain: chosen preimages of the range basis followed by the kernel basis. It is used in
§5.4 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), where the Appendix A.3 basis is lifted through the `p, q` projection.
-/

noncomputable section

namespace Grassmann.Pseudorandom.NormalForm.PullbackBasis

universe u v w x y

variable {K : Type u} {E : Type v} {F : Type w} {ι : Type x} {κ : Type y}
variable [DivisionRing K] [AddCommGroup E] [AddCommGroup F]
variable [Module K E] [Module K F]

/-- A chosen lift to the domain of each vector in a basis of `range f`. -/
noncomputable def chosenRangeBasisLift (f : E →ₗ[K] F)
    (imageBasis : Module.Basis ι K (LinearMap.range f)) (index : ι) : E :=
  Classical.choose (imageBasis index).2

@[simp] theorem map_chosenRangeBasisLift (f : E →ₗ[K] F)
    (imageBasis : Module.Basis ι K (LinearMap.range f)) (index : ι) :
    f (chosenRangeBasisLift f imageBasis index) = (imageBasis index : F) :=
  Classical.choose_spec (imageBasis index).2

/-- A range-basis lift and an included kernel basis form a basis of the domain. -/
noncomputable def rangeKernelBasis (f : E →ₗ[K] F)
    (imageBasis : Module.Basis ι K (LinearMap.range f))
    (kernelBasis : Module.Basis κ K (LinearMap.ker f)) :
    Module.Basis (ι ⊕ κ) K E := by
  let lift := chosenRangeBasisLift f imageBasis
  let kernel : κ → E := fun index => kernelBasis index
  have hliftIndependent : LinearIndependent K (f ∘ lift) := by
    rw [show f ∘ lift = fun index => (imageBasis index : F) by
      funext index
      exact map_chosenRangeBasisLift f imageBasis index]
    exact LinearIndependent.map' imageBasis.linearIndependent
      (LinearMap.range f).subtype (Submodule.ker_subtype (LinearMap.range f))
  have hliftSpan :
      (Submodule.span K (Set.range lift)).map f = LinearMap.range f := by
    rw [Submodule.map_span, ← Set.range_comp]
    rw [show f ∘ lift = fun index => (imageBasis index : F) by
      funext index
      exact map_chosenRangeBasisLift f imageBasis index]
    exact submodule_span_subtype_basis_eq (LinearMap.range f) imageBasis
  have hkernelIndependent : LinearIndependent K kernel :=
    LinearIndependent.map' kernelBasis.linearIndependent
      (LinearMap.ker f).subtype (Submodule.ker_subtype (LinearMap.ker f))
  have hkernelSpan : Submodule.span K (Set.range kernel) = LinearMap.ker f :=
    submodule_span_subtype_basis_eq (LinearMap.ker f) kernelBasis
  exact pullbackCompletionBasis f lift kernel
    hliftIndependent hliftSpan hkernelIndependent hkernelSpan

@[simp] theorem rangeKernelBasis_apply_inl (f : E →ₗ[K] F)
    (imageBasis : Module.Basis ι K (LinearMap.range f))
    (kernelBasis : Module.Basis κ K (LinearMap.ker f)) (index : ι) :
    rangeKernelBasis f imageBasis kernelBasis (Sum.inl index) =
      chosenRangeBasisLift f imageBasis index := by
  simp [rangeKernelBasis, pullbackCompletionBasis]

@[simp] theorem rangeKernelBasis_apply_inr (f : E →ₗ[K] F)
    (imageBasis : Module.Basis ι K (LinearMap.range f))
    (kernelBasis : Module.Basis κ K (LinearMap.ker f)) (index : κ) :
    rangeKernelBasis f imageBasis kernelBasis (Sum.inr index) = kernelBasis index := by
  simp [rangeKernelBasis, pullbackCompletionBasis]

/--
The defining properties of `rangeKernelBasis`: `f` sends the `Sum.inl index` vector to
`imageBasis index` and the `Sum.inr` vectors to `0`, and the `Sum.inr` vectors span `ker f`.
-/
theorem rangeKernelBasis_spec (f : E →ₗ[K] F)
    (imageBasis : Module.Basis ι K (LinearMap.range f))
    (kernelBasis : Module.Basis κ K (LinearMap.ker f)) :
    (∀ index, f (rangeKernelBasis f imageBasis kernelBasis (Sum.inl index)) =
      (imageBasis index : F)) ∧
    (∀ index, f (rangeKernelBasis f imageBasis kernelBasis (Sum.inr index)) = 0) ∧
    Submodule.span K
        (Set.range fun index => rangeKernelBasis f imageBasis kernelBasis (Sum.inr index)) =
      LinearMap.ker f := by
  refine ⟨?_, ?_, ?_⟩
  · intro index
    rw [rangeKernelBasis_apply_inl, map_chosenRangeBasisLift]
  · intro index
    rw [rangeKernelBasis_apply_inr]
    exact (kernelBasis index).2
  · rw [show (fun index => rangeKernelBasis f imageBasis kernelBasis (Sum.inr index)) =
        fun index => (kernelBasis index : E) by
      funext index
      rw [rangeKernelBasis_apply_inr]]
    exact submodule_span_subtype_basis_eq (LinearMap.ker f) kernelBasis

end Grassmann.Pseudorandom.NormalForm.PullbackBasis
