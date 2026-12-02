import Grassmann.Pseudorandom.FinePartition.A7.CoefficientShear

/-!
# Coordinates fixed by the A7 coordinate change

The A7 coordinate change of Section 5.5, Step 2 of Khot–Minzer–Safra (ECCC TR18-006) acts only
on the seventh Lemma A.2 block `z_{Ψ₇}` (the family `A₇ = {z_k : k ∈ Ψ₇}` of basis (19))
together with the matched `Δ₀` block `p_{Δ₀}` of `P`. This file shows that it fixes every other
coordinate (the index `a7CoefficientRestIndex`), including the `P`-coordinates outside `Δ₀` used
by the fourth row (`M₄`) of basis (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- `a7MatchedCoordinateEquiv` fixes every coordinate outside `z_{Ψ₇} ⊕ p_{Δ₀}`, read through
the reindexing `separateA7CoefficientIndexEquiv`. -/
theorem FinePartition.SevenBlockData.a7MatchedCoordinateEquiv_apply_rest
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
    (x : FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H →₀ F2)
    (j : S.a7CoefficientRestIndex H) :
    S.a7MatchedCoordinateEquiv H x (Sum.inl j) =
      x ((S.separateA7CoefficientIndexEquiv H).symm (Sum.inl j)) := by
  simp only [FinePartition.SevenBlockData.a7MatchedCoordinateEquiv,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
    Finsupp.sumFinsuppLEquivProdFinsupp_symm_inl,
    Finsupp.fst_sumFinsuppLEquivProdFinsupp, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

/-- In particular, `a7MatchedCoordinateEquiv` fixes every matched `P`-coordinate outside `Δ₀`,
with the reindexing of the five matched blocks written out. -/
theorem FinePartition.SevenBlockData.a7MatchedCoordinateEquiv_apply_nonDeltaP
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
    (x : FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H →₀ F2)
    (j : FinePartition.A7.CoefficientShear.FineNonDeltaIndex H) :
    S.a7MatchedCoordinateEquiv H x
        (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl j))))) =
      x (Sum.inl (Sum.inr (Sum.inl (Sum.inl
        ((FinePartition.Wiring.fiveBlockHeadEquiv
          H.delta0 H.delta1 H.deltaTail H.omega1 H.omega2).symm (Sum.inr j)))))) := by
  rw [S.a7MatchedCoordinateEquiv_apply_rest]
  rfl

end Grassmann.Pseudorandom
