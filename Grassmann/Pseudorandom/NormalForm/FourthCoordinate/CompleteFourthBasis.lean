import Grassmann.Pseudorandom.NormalForm.FirstCoordinate.CompleteCoreBasis
import Grassmann.Pseudorandom.FinePartition.Core.PQLift

/-!
# The complete fourth-row basis of Section 5

One Appendix A.2 seven-block basis is lifted from the `a,y,z` quotient and
completed by the already-assembled Appendix A.3/Lemma 5.4 core basis.  The
result retains the actual displayed rows and the actual kernel basis in a
single fourth-row basis.
-/

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

/-- The index carried by an assembled Section 5.4 core normal form. -/
abbrev CompleteCoreNormalForm.Index {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)}
    {htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥}
    {complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)}
    {hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement}
    (core : CompleteCoreNormalForm A removedBlock htriple complement hdisjoint) :=
  CompleteFourthPQBasisIndex core.partition ⊕
    (CompleteUImageIndex A removedBlock htriple complement hdisjoint ⊕
    CompleteVWKernelIndex A removedBlock htriple complement hdisjoint)

/-- The Appendix A.2 projection restricted to the complete fourth-row coefficient space. -/
noncomputable def completeFourthA2Map {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement) :
    completeForm18Coefficients A removedBlock htriple complement hdisjoint →ₗ[F2]
      CompleteA2Space A removedBlock complement :=
  (completeA2Projection A removedBlock complement).comp
    (completeForm18Coefficients A removedBlock htriple complement hdisjoint).subtype

/-- The restricted A.2 map has exactly the previously constructed A.2 image. -/
theorem completeFourthA2Map_range {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement) :
    LinearMap.range (completeFourthA2Map A removedBlock htriple complement hdisjoint) =
      completeFourthA2 A removedBlock htriple complement hdisjoint := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w, w.2, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩

/-- Mapping the restricted A.2 kernel into coefficient space gives exactly the core residual. -/
theorem completeFourthA2Map_kernel_image {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement) :
    (LinearMap.ker (completeFourthA2Map A removedBlock htriple complement hdisjoint)).map
        (completeForm18Coefficients A removedBlock htriple complement hdisjoint).subtype =
      completeFourthCore A removedBlock htriple complement hdisjoint := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, hw⟩
  · rintro ⟨hx, hzero⟩
    exact ⟨⟨x, hx⟩, hzero, rfl⟩

/-- The complete, paper-shaped fourth-row normal form from Lemmas 5.2--5.4. -/
structure CompleteFourthNormalForm {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement) where
  core : CompleteCoreNormalForm A removedBlock htriple complement hdisjoint
  n1 : ℕ
  n2 : ℕ
  n3 : ℕ
  n4 : ℕ
  n5 : ℕ
  n6 : ℕ
  n7 : ℕ
  a1 : Fin n1 → (Module.Basis.ofVectorSpaceIndex F2 complement →₀ F2)
  y1 : Fin n1 → (CompleteForm18YIndex A removedBlock →₀ F2)
  z1 : Fin n1 → (CompleteForm18ZIndex A removedBlock →₀ F2)
  a2 : Fin n2 → (Module.Basis.ofVectorSpaceIndex F2 complement →₀ F2)
  y2 : Fin n2 → (CompleteForm18YIndex A removedBlock →₀ F2)
  a3 : Fin n3 → (Module.Basis.ofVectorSpaceIndex F2 complement →₀ F2)
  z3 : Fin n3 → (CompleteForm18ZIndex A removedBlock →₀ F2)
  a4 : Fin n4 → (Module.Basis.ofVectorSpaceIndex F2 complement →₀ F2)
  sigma4 : Fin n4 → (CompleteForm18YIndex A removedBlock →₀ F2)
  y5 : Fin n5 → (CompleteForm18YIndex A removedBlock →₀ F2)
  z5 : Fin n5 → (CompleteForm18ZIndex A removedBlock →₀ F2)
  y6 : Fin n6 → (CompleteForm18YIndex A removedBlock →₀ F2)
  z7 : Fin n7 → (CompleteForm18ZIndex A removedBlock →₀ F2)
  aIndependent : LinearIndependent F2 (AppendixA2.aFamily a1 a2 a3 a4)
  yIndependent : LinearIndependent F2 (AppendixA2.yFamily y1 y2 y5 y6)
  zIndependent : LinearIndependent F2 (AppendixA2.zFamily z1 z3 z5 z7)
  sigma4_mem : ∀ index,
    sigma4 index ∈ Submodule.span F2 (Set.range (Sum.elim y1 y5))
  a2Span : Submodule.span F2
      (Set.range
        (AppendixA2.sevenBlockFamily a1 y1 z1 a2 y2 a3 z3 a4 sigma4 y5 z5 y6 z7)) =
    completeFourthA2 A removedBlock htriple complement hdisjoint
  basis : Module.Basis
    (AppendixA2.SevenBlockIndex (Fin n1) (Fin n2) (Fin n3) (Fin n4)
        (Fin n5) (Fin n6) (Fin n7) ⊕ core.Index) F2
    (completeForm18Coefficients A removedBlock htriple complement hdisjoint)
  a2Projection : ∀ index,
    completeFourthA2Map A removedBlock htriple complement hdisjoint
        (basis (Sum.inl index)) =
      AppendixA2.sevenBlockFamily a1 y1 z1 a2 y2 a3 z3 a4 sigma4 y5 z5 y6 z7 index
  coreBasis : ∀ index,
    (basis (Sum.inr index) : CompleteForm18Index A removedBlock complement →₀ F2) =
      core.basis index

/--
**TR18-006 Lemmas 5.2--5.4, complete basis theorem.**  The fourth quotient row
admits one basis whose first seven blocks are the displayed Appendix A.2 rows
and whose remaining rows are exactly the assembled `p,q`, `u`, and `v,w`
normal form.  All blocks arise from one sequence of quotient pullbacks.
-/
theorem exists_completeFourthNormalForm {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement) :
    Nonempty (CompleteFourthNormalForm A removedBlock htriple complement hdisjoint) := by
  classical
  let W := completeForm18Coefficients A removedBlock htriple complement hdisjoint
  let : AddCommGroup ↥W := W.addCommGroup
  let image := completeFourthA2 A removedBlock htriple complement hdisjoint
  let projection := completeFourthA2Map A removedBlock htriple complement hdisjoint
  have hrange : LinearMap.range projection = image :=
    completeFourthA2Map_range A removedBlock htriple complement hdisjoint
  obtain ⟨core⟩ := exists_completeCoreBasis A removedBlock htriple complement hdisjoint
  obtain ⟨n1, n2, n3, n4, n5, n6, n7,
      a1, y1, z1, a2, y2, a3, z3, a4, sigma4, y5, z5, y6, z7,
      ha, hy, hz, hsigma, hspan⟩ := AppendixA2.exists_fin_sevenBlockFamily (K := F2) image
  let displayed :=
    AppendixA2.sevenBlockFamily a1 y1 z1 a2 y2 a3 z3 a4 sigma4 y5 z5 y6 z7
  have hpreimage : ∀ index, ∃ x : W, projection x = displayed index := by
    intro index
    have himage : displayed index ∈ image := by
      rw [← hspan]
      exact Submodule.subset_span ⟨index, rfl⟩
    rw [← hrange] at himage
    exact himage
  let lift := fun index => Classical.choose (hpreimage index)
  have hlift : ∀ index, projection (lift index) = displayed index :=
    fun index => Classical.choose_spec (hpreimage index)
  let kernel : core.Index → W := fun index =>
    ⟨(core.basis index : CompleteForm18Index A removedBlock complement →₀ F2),
      (core.basis index).2.1⟩
  let S := completeFourthCore A removedBlock htriple complement hdisjoint
  have hkernelCoe : W.subtype ∘ kernel = fun index : core.Index =>
      (core.basis index : CompleteForm18Index A removedBlock complement →₀ F2) := rfl
  have hdisplayedIndependent : LinearIndependent F2 displayed :=
    AppendixA2.sevenBlockFamily_linearIndependent_of_components
      a1 y1 z1 a2 y2 a3 z3 a4 sigma4 y5 z5 y6 z7 ha hy hz
  have hliftIndependent : LinearIndependent F2 (projection ∘ lift) := by
    rw [show projection ∘ lift = displayed by funext index; exact hlift index]
    exact hdisplayedIndependent
  have hliftSpan :
      (Submodule.span F2 (Set.range lift)).map projection = LinearMap.range projection := by
    rw [Submodule.map_span, ← Set.range_comp]
    rw [show projection ∘ lift = displayed by funext index; exact hlift index]
    rw [hspan, ← hrange]
  have hkernelIndependent : LinearIndependent F2 kernel := by
    apply LinearIndependent.of_comp W.subtype
    rw [hkernelCoe]
    exact submoduleBasis_coe_linearIndependent S core.basis
  have hkernelSpan : Submodule.span F2 (Set.range kernel) = LinearMap.ker projection := by
    apply Submodule.map_injective_of_injective W.subtype_injective
    calc
      _ = Submodule.span F2 (Set.range (W.subtype ∘ kernel)) := by
        rw [Submodule.map_span, ← Set.range_comp]
      _ = S := by
        rw [hkernelCoe]
        exact submodule_span_subtype_basis_eq S core.basis
      _ = _ := (completeFourthA2Map_kernel_image A removedBlock htriple complement hdisjoint).symm
  let basis := NormalForm.PullbackBasis.pullbackCompletionBasis (K := F2) projection lift kernel
    hliftIndependent hliftSpan hkernelIndependent hkernelSpan
  refine ⟨{
    core := core
    n1 := n1
    n2 := n2
    n3 := n3
    n4 := n4
    n5 := n5
    n6 := n6
    n7 := n7
    a1 := a1
    y1 := y1
    z1 := z1
    a2 := a2
    y2 := y2
    a3 := a3
    z3 := z3
    a4 := a4
    sigma4 := sigma4
    y5 := y5
    z5 := z5
    y6 := y6
    z7 := z7
    aIndependent := ha
    yIndependent := hy
    zIndependent := hz
    sigma4_mem := hsigma
    a2Span := hspan
    basis := basis
    a2Projection := ?_
    coreBasis := ?_ }⟩
  · intro index
    rw [show basis (Sum.inl index) = lift index by
      simp [basis, NormalForm.PullbackBasis.pullbackCompletionBasis]]
    exact hlift index
  · intro index
    rw [show basis (Sum.inr index) = kernel index by
      simp [basis, NormalForm.PullbackBasis.pullbackCompletionBasis]]

end Grassmann.Pseudorandom.NormalForm.Generated
