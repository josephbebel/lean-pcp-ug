import Grassmann.Pseudorandom.Basis26.SecondRow.QCoordinates
import Grassmann.Pseudorandom.FinePartition.FullA2.Decomposition

/-!
# Matched `q`-coordinates after Lemma A.2

The Lemma A.2 change of coordinates (Appendix A, applied in §5.3 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion*, ECCC TR18-006) affects only
the `a`, `y`, `z` blocks. So reading a matched `q`-coordinate (a coordinate in the Lemma A.3
basis `H.qBasis` of `Span(q)`, §5.4) after it gives exactly the corresponding `H.qBasis`
coefficient of the original form-(18) core-`q` projection.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- Reading a matched `q`-coordinate after the full Lemma A.2 change recovers exactly
the corresponding coefficient of the original core-`q` projection. -/
theorem FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv_apply_qCoordinate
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
    (H : Basis26.FinePartition A hPairDis)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (j : FinePartition.MatchedCoreCoordinates.FineMatchedIndex H) :
    S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H x
        (S.fullA2FineMatchedQIndex H j) =
      H.qBasis.repr (NormalForm.BlockCount.coreQProj A U x) (H.partition.symm j) := by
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
        (Sum.inl (Sum.inr (Sum.inr (Sum.inl j)))) =
      H.qBasis.repr (NormalForm.BlockCount.coreQProj A U x) (H.partition.symm j)
  rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
  rw [show
      (Finsupp.mapDomain Sum.inr a2 :
        FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H →₀ F2)
          (Sum.inl (Sum.inr (Sum.inr (Sum.inl j)))) = 0 by
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨k, h⟩
    simp at h]
  rw [add_zero]
  rw [FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv_apply]
  simp [FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinates,
    FinePartition.MatchedCoreCoordinates.changeCoreBases,
    Finsupp.domLCongr_apply, Finsupp.domCongr_apply]
  congr 2
  ext q
  rfl

end Grassmann.Pseudorandom
