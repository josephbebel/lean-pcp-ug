import Grassmann.Pseudorandom.Basis26.SecondRow.A7QSplit

/-!
# `Q`-coordinates fixed by the simultaneous A7 refinement

In Step 2 of Section 5.5 of Khot–Minzer–Safra (ECCC TR18-006) the A7 change of `p_{Δ₀}` into
range/complement coordinates `Δ₀' ⊕ Δ₀''` is repeated on the matched `q_{Δ₀}` block. The
simultaneous A7 refinement `fullA7SimultaneousCoordinateEquiv` performs this change; it acts only
on the `q`-side (the `q` copy) `Δ₀` block, so every `Q`-coordinate outside `Δ₀` keeps its value.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The simultaneous A7 refinement fixes every `Q`-coordinate outside `Δ₀`. -/
theorem FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_apply_nonDeltaQ
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (x : S.fullA7CoefficientIndex H →₀ F2)
    (j : FinePartition.A7.CoefficientShear.FineNonDeltaIndex H) :
    S.fullA7SimultaneousCoordinateEquiv H x
        (S.a7QHeadTargetIndex H (Sum.inr j)) =
      x (Sum.inl (S.a7QRestIndex H
        ((FinePartition.Wiring.fiveBlockHeadEquiv
          H.delta0 H.delta1 H.deltaTail H.omega1 H.omega2).symm
            (Sum.inr j)))) := by
  let fine :=
    (FinePartition.Wiring.fiveBlockHeadEquiv
      H.delta0 H.delta1 H.deltaTail H.omega1 H.omega2).symm (Sum.inr j)
  have hseparate :
      S.separateQDelta0Equiv H (S.a7QRestIndex H fine) =
        Sum.inl (S.a7QNonDeltaRestIndex H j) :=
    S.separateQDelta0Equiv_a7QRest_nonDelta H j
  have hinverse :
      (S.separateQDelta0Equiv H).symm
          (Sum.inl (S.a7QNonDeltaRestIndex H j)) =
        S.a7QRestIndex H fine := by
    apply (S.separateQDelta0Equiv H).injective
    rw [(S.separateQDelta0Equiv H).apply_symm_apply, hseparate]
  change
    Basis26.refineLeftFinsuppEquiv
        (S.a7SimultaneousRestCoordinateEquiv H) x
        (Sum.inl (Sum.inl (S.a7QNonDeltaRestIndex H j))) =
      x (Sum.inl (S.a7QRestIndex H fine))
  rw [Basis26.refineLeftFinsuppEquiv, LinearEquiv.trans_apply]
  change
    S.a7SimultaneousRestCoordinateEquiv H
        ((Finsupp.sumFinsuppLEquivProdFinsupp F2 x).1)
        (Sum.inl (S.a7QNonDeltaRestIndex H j)) =
      x (Sum.inl (S.a7QRestIndex H fine))
  rw [FinePartition.SevenBlockData.a7SimultaneousRestCoordinateEquiv,
    Basis26.isolateAndRefineRightFinsuppEquiv, LinearEquiv.trans_apply]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  simp only [LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
    Finsupp.sumFinsuppLEquivProdFinsupp_symm_inl,
    Finsupp.fst_sumFinsuppLEquivProdFinsupp,
    Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply, hinverse]

end Grassmann.Pseudorandom
