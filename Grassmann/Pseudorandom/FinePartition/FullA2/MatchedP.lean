import Grassmann.Pseudorandom.FinePartition.FullA2.Decomposition
import Grassmann.Pseudorandom.FinePartition.Matched.CoreCoordinates

/-!
# Matched `p`-coordinates after Lemma A.2

The Lemma A.2 change of coordinates (Appendix A, applied in §5.3 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion*, ECCC TR18-006) affects only
the `a`, `y`, `z` blocks. So reading a matched `p`-coordinate (a coordinate in the Lemma A.3
basis `H.pBasis` of `Span(p)`, §5.4) after it gives exactly the corresponding `H.pBasis`
coefficient of the original form-(18) core-`p` projection.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The matched Lemma A.3 `p`-coordinate `j` inside the complete index after Lemma A.2. -/
def FinePartition.SevenBlockData.fullA2FineMatchedPIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A)
        (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (j : FinePartition.MatchedCoreCoordinates.FineMatchedIndex H) :
    FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H :=
  Sum.inl (Sum.inr (Sum.inl (Sum.inl j)))

/-- Reading a matched `p`-coordinate after the full Lemma A.2 change recovers exactly
the corresponding coefficient of the original core-`p` projection. -/
theorem FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv_apply_pCoordinate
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
    (S : FinePartition.SevenBlockData A hPairDis)
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A)
        (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (j : FinePartition.MatchedCoreCoordinates.FineMatchedIndex H) :
    S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H x
        (S.fullA2FineMatchedPIndex H j) =
      H.pBasis.repr (NormalForm.BlockCount.corePProj A U x) (H.partition.symm j) := by
  let core :=
    NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection A U x
  let a2 :=
    S.a2DisplayedCoordinateEquiv A hnormal hUsup
      (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
        (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x))
  have hdisplay :
      S.fullA2DisplayedCoordinateEquiv A hnormal hUsup x =
        Finsupp.mapDomain Sum.inl core + Finsupp.mapDomain Sum.inr a2 := by
    rw [FinePartition.SevenBlockData.fullA2DisplayedCoordinateEquiv]
    simp only [LinearEquiv.trans_apply]
    rw [FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv_apply]
    simp [core, a2, Finsupp.sumElim_eq_add]
  have hmatched :
      S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H x =
        Finsupp.mapDomain Sum.inl
            (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H core) +
          Finsupp.mapDomain Sum.inr a2 := by
    rw [FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv,
      LinearEquiv.trans_apply, hdisplay, map_add]
    congr 1
    · rw [LinearEquiv.trans_apply,
        FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inl,
        LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
        LinearEquiv.refl_apply]
      simp [Finsupp.sumElim_eq_add]
    · rw [LinearEquiv.trans_apply,
        FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inr,
        LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
        LinearEquiv.refl_apply]
      simp [Finsupp.sumElim_eq_add]
  rw [hmatched]
  change
    ((Finsupp.mapDomain Sum.inl
        (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H core) +
      Finsupp.mapDomain Sum.inr a2) :
        FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H →₀ F2)
        (Sum.inl (Sum.inr (Sum.inl (Sum.inl j)))) =
      H.pBasis.repr (NormalForm.BlockCount.corePProj A U x) (H.partition.symm j)
  rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
  rw [show
      (Finsupp.mapDomain Sum.inr a2 :
        FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H →₀ F2)
          (Sum.inl (Sum.inr (Sum.inl (Sum.inl j)))) = 0 by
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨k, h⟩
    simp at h]
  rw [add_zero]
  rw [FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv_apply]
  simp [FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinates,
    FinePartition.MatchedCoreCoordinates.changeCoreBases,
    Finsupp.domLCongr_apply, Finsupp.domCongr_apply]
  congr 2
  ext p
  rfl

end Grassmann.Pseudorandom
