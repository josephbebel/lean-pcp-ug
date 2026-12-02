import Grassmann.Pseudorandom.Basis26.SecondRow.Space
import Grassmann.Pseudorandom.Basis26.SecondRow.QCoordinates
import Grassmann.Pseudorandom.Basis26.SecondRowZ.Coordinates

/-!
# Second-row coordinate axes

In the basis-(26) construction of Khot–Minzer–Safra (*Pseudorandom sets in Grassmann graph have
near-perfect expansion*, Section 5.5), the vectors whose form-(18) coordinates lie on the `q`
axis, or on the `z` axis, belong to the second rowspace
`(FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace`. These facts give the preimages of the
seven K2 basis vectors.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- A vector whose form-(18) coordinates lie entirely on the `q` axis belongs to the second
rowspace. -/
theorem Basis26.fullQAxis_mem_secondRowSpace
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (q : NormalForm.BlockCount.CoreQ A) :
    (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (Basis26.fullQAxisMap A U q)) ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace := by
  classical
  apply Basis26.span_secondRowBlock_le_secondRowSpace A hnormal hPairDis hUsup
  let AmbientIndex : Type :=
    ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
      Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
  let secondRowBlock : Set AmbientIndex := {j | Sum.elim
    (Sum.elim Basis26.isSecondRowVariable (fun _ => True))
    (fun _ => True) j}
  change _ ∈ Submodule.span F2
    ((NormalForm.ambientBasis A hnormal hPairDis hUsup : _ → _) '' secondRowBlock)
  apply (NormalForm.ambientBasis A hnormal hPairDis hUsup).mem_span_image.mpr
  rw [LinearEquiv.apply_symm_apply]
  intro j hj
  rw [Finsupp.support_embDomain] at hj
  obtain ⟨fullIndex, hfullSupport, hindex⟩ := Finset.mem_map.mp hj
  subst j
  change fullIndex ∈ (Finsupp.mapDomain (Basis26.FullQIndex A U) q).support
    at hfullSupport
  have hj' := Finsupp.mapDomain_support hfullSupport
  obtain ⟨qIndex, _, rfl⟩ := Finset.mem_image.mp hj'
  change True
  trivial

/-- A vector whose form-(18) coordinates lie entirely on the `z` axis belongs to the second
rowspace. -/
theorem Basis26.fullZAxis_mem_secondRowSpace
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (z : NormalForm.BlockCount.ZIndex A →₀ F2) :
    (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (Basis26.fullZAxisMap A U z)) ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace := by
  classical
  apply Basis26.span_secondRowBlock_le_secondRowSpace A hnormal hPairDis hUsup
  let AmbientIndex : Type :=
    ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
      Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
  let secondRowBlock : Set AmbientIndex := {j | Sum.elim
    (Sum.elim Basis26.isSecondRowVariable (fun _ => True))
    (fun _ => True) j}
  change _ ∈ Submodule.span F2
    ((NormalForm.ambientBasis A hnormal hPairDis hUsup : _ → _) '' secondRowBlock)
  apply (NormalForm.ambientBasis A hnormal hPairDis hUsup).mem_span_image.mpr
  rw [LinearEquiv.apply_symm_apply]
  intro j hj
  rw [Finsupp.support_embDomain] at hj
  obtain ⟨fullIndex, hfullSupport, hindex⟩ := Finset.mem_map.mp hj
  subst j
  change fullIndex ∈ (Finsupp.mapDomain (Basis26.FullZIndex A U) z).support
    at hfullSupport
  have hj' := Finsupp.mapDomain_support hfullSupport
  obtain ⟨zIndex, _, rfl⟩ := Finset.mem_image.mp hj'
  change True
  trivial

end Grassmann.Pseudorandom
