import Grassmann.Pseudorandom.Basis26.FirstRow.PhysicalReadout

/-!
# Form-(18) coordinates of the final pure-left vectors

The final `Γ`/`Γ̄` vectors `Basis26.finalPureLeftAmbientVector` of the first row (§5.5 of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*, ECCC
TR18-006), that is, the basis of the pure-left `u` variables (the form-(18) family in `M₁` and
`M₃`) produced by Step 3, have zero `NormalForm.ambientBasis` coordinate outside the pure-left
block.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- A final pure-left row has zero `NormalForm.ambientBasis` coordinate at every index outside
the pure-left block. -/
theorem Basis26.finalPureLeftAmbientVector_repr_eq_zero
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
    (H : Basis26.FinePartition A hPairDis)
    (pureLeftIndex :
      Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount A H) ⊕
        Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount A H))
    (index :
      ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))))
    (hindex :
      ∀ pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A,
        index ≠ Sum.inl (Sum.inl
          (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable
            A U pl))) :
    (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr
        (Basis26.finalPureLeftAmbientVector A hnormal hUsup H pureLeftIndex)
        index = 0 := by
  classical
  rw [Basis26.finalPureLeftAmbientVector, Basis26.physicalPureLeftVector,
    LinearEquiv.apply_symm_apply]
  let pureLeftEmbedding :
      NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A ↪
        NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U :=
    ⟨FinePartition.FourthRowRank.pureLeftVariableIncl A U,
      FinePartition.FourthRowRank.pureLeftVariableIncl_injective A U⟩
  let outerEmbedding :
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ↪
        ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) :=
    Function.Embedding.inl.trans Function.Embedding.inl
  rw [FinePartition.A11.AmbientShear.pureLeftAxisMap,
    Finsupp.lmapDomain_apply]
  have hmap :
      Finsupp.mapDomain
          (FinePartition.FourthRowRank.pureLeftVariableIncl A U)
          (FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericBasis
            A H pureLeftIndex) =
        Finsupp.embDomain pureLeftEmbedding
          (FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericBasis
            A H pureLeftIndex) := by
    rw [Finsupp.embDomain_eq_mapDomain]
    rfl
  rw [hmap]
  change Finsupp.embDomain outerEmbedding
      (Finsupp.embDomain pureLeftEmbedding
        (FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericBasis
          A H pureLeftIndex)) index = 0
  rw [← Finsupp.embDomain_trans_apply]
  apply Finsupp.embDomain_of_notMem_range
  rintro ⟨pl, hpl⟩
  apply hindex pl
  exact hpl.symm

end Grassmann.Pseudorandom
