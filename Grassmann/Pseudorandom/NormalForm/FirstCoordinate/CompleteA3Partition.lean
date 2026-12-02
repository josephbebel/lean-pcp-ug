import Grassmann.Pseudorandom.NormalForm.FirstCoordinate.CompleteA2Partition
import Grassmann.Pseudorandom.FinePartition.Descent.Recursion

/-!
# Appendix A.3 on the complete fourth-row residual

After the Appendix A.2 coordinates `a`, `y`, and `z` have been removed, the
remaining fourth-row coefficient space is supported on the form-(18) core
coordinates `v,p,u,q,w`.  Quotienting further by `v,u,w` is the projection onto
the matched `p,q` coordinates used in Section 5.4.  This file constructs that
submodule and applies Appendix A.3 to it.
-/

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

/-- The common index of the matched form-(18) `p` and `q` coordinates. -/
abbrev CompleteForm18PQIndex {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)) :=
  NormalForm.BlockBridge.MixedLeftIndex
    (completeThreeWiseQuotientRows A removedBlock 0)
    (completeThreeWiseQuotientRows A removedBlock 1)
    (completeForm18Core A removedBlock)

/-- The matched `P × Q` coefficient ambient of Section 5.4. -/
abbrev CompletePQSpace {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)) :=
  (CompleteForm18PQIndex A removedBlock →₀ F2) ×
    (CompleteForm18PQIndex A removedBlock →₀ F2)

/-- Restrict a complete form-(18) coefficient vector to its matched `p,q` blocks. -/
noncomputable def completePQProjection {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)) :
    (CompleteForm18Index A removedBlock complement →₀ F2) →ₗ[F2]
      CompletePQSpace A removedBlock :=
  let row0 := completeThreeWiseQuotientRows A removedBlock 0
  let row1 := completeThreeWiseQuotientRows A removedBlock 1
  let core := completeForm18Core A removedBlock
  let α := Module.Basis.ofVectorSpaceIndex F2 complement
  let keepP := Finsupp.lcomapDomain (R := F2) (M := F2)
    (fun p : NormalForm.BlockBridge.MixedLeftIndex row0 row1 core =>
      (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl p)))) :
        FirstThree.CoreTailFullVariableIndex row0 row1 core α))
    (fun _ _ h ↦ by simpa using h)
  let keepQ := Finsupp.lcomapDomain (R := F2) (M := F2)
    (fun q : NormalForm.BlockBridge.MixedRightIndex row0 row1 core =>
      (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl q)))) :
        FirstThree.CoreTailFullVariableIndex row0 row1 core α))
    (fun _ _ h ↦ by simpa using h)
  keepP.prod keepQ

@[simp] theorem completePQProjection_apply_p {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (c : CompleteForm18Index A removedBlock complement →₀ F2)
    (index : CompleteForm18PQIndex A removedBlock) :
    (completePQProjection A removedBlock complement c).1 index =
      c (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl index))))) :=
  rfl

@[simp] theorem completePQProjection_apply_q {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (c : CompleteForm18Index A removedBlock complement →₀ F2)
    (index : CompleteForm18PQIndex A removedBlock) :
    (completePQProjection A removedBlock complement c).2 index =
      c (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl index))))) :=
  rfl

/--
The fourth-row residual after removing the Section 5.3 `a,y,z` quotient.  Its
elements are precisely the fourth-row coefficient vectors whose Appendix A.2
projection vanishes, hence the coefficient realization of
`rowspan(M₄) ∩ Span(v,p,u,q,w)`.
-/
noncomputable def completeFourthCore {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement) : Submodule F2 (CompleteForm18Index A removedBlock complement →₀ F2) :=
  completeForm18Coefficients A removedBlock htriple complement hdisjoint ⊓
    LinearMap.ker (completeA2Projection A removedBlock complement)

/-- The `p,q` quotient map restricted to the complete fourth-row core. -/
noncomputable def completeCorePQMap {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement) :
    completeFourthCore A removedBlock htriple complement hdisjoint →ₗ[F2]
      CompletePQSpace A removedBlock :=
  (completePQProjection A removedBlock complement).comp
    (completeFourthCore A removedBlock htriple complement hdisjoint).subtype

/--
The genuine Section 5.4 submodule obtained by pretending `v=u=w=0` in the
fourth-row core residual.  Both factors use the same mixed-coordinate index,
so this is the paper's matched `P × Q`, not a cardinality surrogate.
-/
noncomputable def completeFourthPQ {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement) : Submodule F2 (CompletePQSpace A removedBlock) :=
  LinearMap.range (completeCorePQMap A removedBlock htriple complement hdisjoint)

/--
The complete fourth-row `p,q` partition from Appendix A.3.  Its five index
blocks are the paper's `Delta0`, `Delta1`, `DeltaTail`, `Omega1`, and `Omega2`.
-/
abbrev CompleteFourthPQPartition {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement) :=
  FinePartition.TriangularPartition
    (K := F2)
    (P := CompleteForm18PQIndex A removedBlock →₀ F2)
    (Q := CompleteForm18PQIndex A removedBlock →₀ F2)
    rfl
    (completeFourthPQ A removedBlock htriple complement hdisjoint)

/-- The four displayed Appendix A.3 basis blocks `A8`, `A9`, `A10`, and `A11`. -/
abbrev CompleteFourthPQBasisIndex {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)}
    {htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥}
    {complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)}
    {hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement}
    (partition : CompleteFourthPQPartition
      A removedBlock htriple complement hdisjoint) :=
  ((partition.delta1 ⊕ partition.deltaTail) ⊕
    (partition.omega1 ⊕ partition.omega2)) ⊕ partition.omega2

/--
**Lemma 5.3.** The complete-H3 fourth-row `p,q` residual admits the full
Appendix A.3 five-block partition, with matched `p,q` bases and the semantic
terminal-`q` support laws.
-/
theorem exists_completeFourthPQPartition {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement) :
    ∃ partition : CompleteFourthPQPartition
        A removedBlock htriple complement hdisjoint,
      FinePartition.terminalQSemantic partition ∧
        partition.qBasis = partition.pBasis := by
  classical
  obtain ⟨partition, hsemantic, hbasis⟩ :=
    FinePartition.exists_matchedTriangularPartition
      (K := F2)
      rfl
      (LinearEquiv.refl F2 (CompleteForm18PQIndex A removedBlock →₀ F2))
      (completeFourthPQ A removedBlock htriple complement hdisjoint)
  refine ⟨partition, hsemantic, ?_⟩
  calc
    partition.qBasis = partition.pBasis.map
        (LinearEquiv.refl F2 (CompleteForm18PQIndex A removedBlock →₀ F2)) := hbasis
    _ = partition.pBasis := by
      ext index
      rfl

end Grassmann.Pseudorandom.NormalForm.Generated
