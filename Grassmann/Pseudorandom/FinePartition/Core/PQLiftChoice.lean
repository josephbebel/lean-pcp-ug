import Grassmann.Pseudorandom.FinePartition.FourthRowRank

/-!
# Choice of the core P/Q row lifts

In §5.4 of Khot–Minzer–Safra (ECCC TR18-006) the Lemma A.3 partition of the core `P × Q` image
(the matched `p`, `q` variables of form (18)) gives the families `A₈ … A₁₁` of basis (19). This
file contains only the chosen representatives of these rows in `fourthA2Kernel` (the
fourth-row coefficient vectors with zero Lemma A.2 projection, i.e. left after the blocks
`A₁ … A₇` are split off) and their projection law. The pullback-basis completion is in
`Grassmann.Pseudorandom.FinePartition.Core.PQLift`; Step 3 of §5.5 needs the representatives but
not that completion.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The index `A₈ ⊕ A₉ ⊕ A₁₀ ⊕ A₁₁` of the rows of a Lemma A.3 partition. -/
abbrev FinePartition.CorePQLift.FineCorePQIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :=
  (((H.delta1 ⊕ H.deltaTail) ⊕ (H.omega1 ⊕ H.omega2)) ⊕ H.omega2)

/-- Every row of the Lemma A.3 basis `H.wBasis` has a preimage in `fourthA2Kernel`. -/
theorem FinePartition.CorePQLift.fineCorePQLift_exists
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (j : FinePartition.CorePQLift.FineCorePQIndex H) :
    ∃ x : NormalForm.BlockCount.fourthA2Kernel A hPairDis,
      FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis x =
        H.wBasis j := by
  rcases (H.wBasis j).2 with ⟨x, hx, hproj⟩
  exact ⟨⟨x, hx⟩, hproj⟩

/-- A chosen preimage in `fourthA2Kernel` of each row of the Lemma A.3 basis `H.wBasis`. -/
noncomputable def FinePartition.CorePQLift.fineCorePQLift
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (j : FinePartition.CorePQLift.FineCorePQIndex H) :
    NormalForm.BlockCount.fourthA2Kernel A hPairDis :=
  Classical.choose (FinePartition.CorePQLift.fineCorePQLift_exists A H j)

/-- The chosen preimage maps to its Lemma A.3 basis row. -/
@[simp] theorem FinePartition.CorePQLift.corePQProjOnFineCorePQLift
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (j : FinePartition.CorePQLift.FineCorePQIndex H) :
    FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis
        (FinePartition.CorePQLift.fineCorePQLift A H j) =
      H.wBasis j :=
  Classical.choose_spec (FinePartition.CorePQLift.fineCorePQLift_exists A H j)

end Grassmann.Pseudorandom
