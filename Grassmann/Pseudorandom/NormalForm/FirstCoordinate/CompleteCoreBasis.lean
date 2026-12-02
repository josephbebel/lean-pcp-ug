import Grassmann.Pseudorandom.NormalForm.FirstCoordinate.CompleteCoreCompletion
import Grassmann.Pseudorandom.NormalForm.Pullback.RangeBasis

/-!
# The complete Section 5.4 fourth-row core basis

The Appendix A.3 `p,q` basis is pulled back using the paper's Lemma 5.4
`u + σ(v,w)` / `v,w` basis as its kernel completion.  Together with the
quotient data from the first two steps, this gives one basis of the fourth-row
core and exposes the paper's `u`, `v`, and `w` coordinates directly.
-/

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

@[simp] theorem completeCorePQMap_apply {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement)
    (x : completeFourthCore A removedBlock htriple complement hdisjoint) :
    completeCorePQMap A removedBlock htriple complement hdisjoint x =
      completePQProjection A removedBlock complement x := rfl

@[simp] theorem completeVUWUMap_apply {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement)
    (x : completeFourthVUW A removedBlock htriple complement hdisjoint) :
    completeVUWUMap A removedBlock htriple complement hdisjoint x =
      completeUProjection A removedBlock complement x := rfl

/-- The final fourth-row `v,w` block, embedded back into form-(18) coefficient space. -/
noncomputable def completeFourthVW {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement) : Submodule F2 (CompleteForm18Index A removedBlock complement →₀ F2) :=
  let core := completeFourthCore A removedBlock htriple complement hdisjoint
  let vuw := completeFourthVUW A removedBlock htriple complement hdisjoint
  let uMap := completeVUWUMap A removedBlock htriple complement hdisjoint
  (LinearMap.ker uMap).map (core.subtype.comp vuw.subtype)

/-- The combined Lemmas 5.3--5.4 laws for a basis of the fourth-row core. -/
def IsCompleteCoreBasis {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement)
    (partition : CompleteFourthPQPartition
      A removedBlock htriple complement hdisjoint)
    (B : Module.Basis
      (CompleteFourthPQBasisIndex partition ⊕
        (CompleteUImageIndex A removedBlock htriple complement hdisjoint ⊕
        CompleteVWKernelIndex A removedBlock htriple complement hdisjoint)) F2
      (completeFourthCore A removedBlock htriple complement hdisjoint)) : Prop :=
  let pqProjection := completePQProjection A removedBlock complement
  let uProjection := completeUProjection A removedBlock complement
  let uBasis := completeVUWRangeBasis A removedBlock htriple complement hdisjoint
  (∀ index, pqProjection (B (Sum.inl index)) =
      (partition.wBasis index : CompletePQSpace A removedBlock)) ∧
    (∀ index, pqProjection (B (Sum.inr index)) = 0) ∧
    (∀ index, uProjection (B (Sum.inr (Sum.inl index))) =
      (uBasis index : CompleteForm18UIndex A removedBlock →₀ F2)) ∧
    (∀ index, uProjection (B (Sum.inr (Sum.inr index))) = 0) ∧
    Submodule.span F2
        (Set.range fun index =>
          (B (Sum.inr (Sum.inr index)) :
            CompleteForm18Index A removedBlock complement →₀ F2)) =
      completeFourthVW A removedBlock htriple complement hdisjoint

/-- The fully assembled, concrete Section 5.4 normal-form data. -/
structure CompleteCoreNormalForm {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement) where
  partition : CompleteFourthPQPartition
    A removedBlock htriple complement hdisjoint
  terminalSemantic : FinePartition.terminalQSemantic partition
  basisMatch : partition.qBasis = partition.pBasis
  basis : Module.Basis
    (CompleteFourthPQBasisIndex partition ⊕
      (CompleteUImageIndex A removedBlock htriple complement hdisjoint ⊕
      CompleteVWKernelIndex A removedBlock htriple complement hdisjoint)) F2
    (completeFourthCore A removedBlock htriple complement hdisjoint)
  laws : IsCompleteCoreBasis A removedBlock htriple complement hdisjoint
    partition basis

/--
**TR18-006 Lemmas 5.3--5.4, assembled.**  The complete fourth-row core has one
basis carrying the triangular Appendix A.3 `p,q` blocks, the attained
`u + σ(v,w)` block, and a final block spanning exactly the embedded `v,w`
intersection.  No arbitrary kernel basis remains in this assembled statement.
-/
theorem exists_completeCoreBasis {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement) :
    Nonempty (CompleteCoreNormalForm A removedBlock htriple complement hdisjoint) := by
  classical
  let core := completeFourthCore A removedBlock htriple complement hdisjoint
  let pqProjection := completePQProjection A removedBlock complement
  let pqMap := completeCorePQMap A removedBlock htriple complement hdisjoint
  let : AddCommGroup ↥core := Submodule.addCommGroup core
  let vuw := completeFourthVUW A removedBlock htriple complement hdisjoint
  let uMap := completeVUWUMap A removedBlock htriple complement hdisjoint
  let uBasis := completeVUWRangeBasis A removedBlock htriple complement hdisjoint
  obtain ⟨partition, hterminalSemantic, hbasisMatch⟩ :=
    exists_completeFourthPQPartition A removedBlock htriple complement hdisjoint
  let quotientBasis := partition.wBasis
  obtain ⟨vuwBasis, hvuw⟩ :=
    exists_completeFourthVUWCompletionBasis A removedBlock htriple complement hdisjoint
  unfold IsCompleteCoreCompletion IsFiniteDomainCompletion
    NormalForm.PullbackBasis.IsCanonicalCompletion at hvuw
  rcases hvuw with ⟨hu, huZero, hvwSpan⟩
  have hpqZero (index) :
      pqProjection
          (vuwBasis index : CompleteForm18Index A removedBlock complement →₀ F2) = 0 := by
    have hzero : completeCorePQMap A removedBlock htriple complement hdisjoint
        (vuwBasis index : core) = 0 := by
      exact (vuwBasis index).2
    calc
      pqProjection
          (vuwBasis index : CompleteForm18Index A removedBlock complement →₀ F2) =
          completeCorePQMap A removedBlock htriple complement hdisjoint
            (vuwBasis index : core) :=
        (completeCorePQMap_apply A removedBlock htriple complement hdisjoint _).symm
      _ = 0 := hzero
  have huAmbient (index) :
      completeUProjection A removedBlock complement
          (vuwBasis (Sum.inl index) :
            CompleteForm18Index A removedBlock complement →₀ F2) =
        (uBasis index : CompleteForm18UIndex A removedBlock →₀ F2) := by
    calc
      completeUProjection A removedBlock complement
          (vuwBasis (Sum.inl index) :
            CompleteForm18Index A removedBlock complement →₀ F2) =
          completeVUWUMap A removedBlock htriple complement hdisjoint
            (vuwBasis (Sum.inl index)) :=
        (completeVUWUMap_apply A removedBlock htriple complement hdisjoint _).symm
      _ = _ := hu index
  have huZeroAmbient (index) :
      completeUProjection A removedBlock complement
          (vuwBasis (Sum.inr index) :
            CompleteForm18Index A removedBlock complement →₀ F2) = 0 := by
    calc
      completeUProjection A removedBlock complement
          (vuwBasis (Sum.inr index) :
            CompleteForm18Index A removedBlock complement →₀ F2) =
          completeVUWUMap A removedBlock htriple complement hdisjoint
            (vuwBasis (Sum.inr index)) :=
        (completeVUWUMap_apply A removedBlock htriple complement hdisjoint _).symm
      _ = 0 := huZero index
  let B := NormalForm.PullbackBasis.rangeKernelBasis (K := F2) pqMap quotientBasis vuwBasis
  have hleft (index : CompleteFourthPQBasisIndex partition) :
      pqProjection (B (Sum.inl index)) =
      (quotientBasis index : CompletePQSpace A removedBlock) := by
    change pqMap (B (Sum.inl index)) = _
    exact (NormalForm.PullbackBasis.rangeKernelBasis_spec
      pqMap quotientBasis vuwBasis).1 index
  have hright (index) : B (Sum.inr index) = vuwBasis index := by
    exact NormalForm.PullbackBasis.rangeKernelBasis_apply_inr
      pqMap quotientBasis vuwBasis index
  refine ⟨{
    partition := partition
    terminalSemantic := hterminalSemantic
    basisMatch := hbasisMatch
    basis := B
    laws := ?_ }⟩
  unfold IsCompleteCoreBasis
  refine ⟨hleft, ?_, ?_, ?_, ?_⟩
  · intro index
    calc
      pqProjection (B (Sum.inr index)) =
          pqProjection
            (vuwBasis index : CompleteForm18Index A removedBlock complement →₀ F2) := by
              exact congrArg (fun x : ↥core => pqProjection x) (hright index)
      _ = 0 := hpqZero index
  · intro index
    calc
      completeUProjection A removedBlock complement (B (Sum.inr (Sum.inl index))) =
          completeUProjection A removedBlock complement
            (vuwBasis (Sum.inl index) :
              CompleteForm18Index A removedBlock complement →₀ F2) := by
                exact congrArg (fun x : ↥core => completeUProjection A removedBlock complement x)
                  (hright (Sum.inl index))
      _ = _ := huAmbient index
  · intro index
    calc
      completeUProjection A removedBlock complement (B (Sum.inr (Sum.inr index))) =
          completeUProjection A removedBlock complement
            (vuwBasis (Sum.inr index) :
              CompleteForm18Index A removedBlock complement →₀ F2) := by
                exact congrArg (fun x : ↥core => completeUProjection A removedBlock complement x)
                  (hright (Sum.inr index))
      _ = 0 := huZeroAmbient index
  · let inclusion : vuw →ₗ[F2]
        (CompleteForm18Index A removedBlock complement →₀ F2) :=
      core.subtype.comp vuw.subtype
    calc
      Submodule.span F2
          (Set.range fun index =>
            (B (Sum.inr (Sum.inr index)) :
              CompleteForm18Index A removedBlock complement →₀ F2)) =
          Submodule.span F2
            (Set.range (inclusion ∘ fun index => vuwBasis (Sum.inr index))) := by
          apply congrArg (fun f : CompleteVWKernelIndex A removedBlock htriple complement hdisjoint →
              (CompleteForm18Index A removedBlock complement →₀ F2) =>
            Submodule.span F2 (Set.range f))
          funext index
          exact congrArg (fun x : ↥core =>
            (x : CompleteForm18Index A removedBlock complement →₀ F2)) (hright (Sum.inr index))
      _ = (Submodule.span F2
          (Set.range fun index => vuwBasis (Sum.inr index))).map inclusion := by
            rw [Submodule.map_span, ← Set.range_comp]
      _ = (LinearMap.ker uMap).map inclusion :=
        congrArg (fun P : Submodule F2 ↥vuw => P.map inclusion) hvwSpan
      _ = completeFourthVW A removedBlock htriple complement hdisjoint := rfl

end Grassmann.Pseudorandom.NormalForm.Generated
