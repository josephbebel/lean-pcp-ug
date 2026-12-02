import Grassmann.Pseudorandom.Basis26.FirstRowSupport.A11Delta
import Grassmann.Pseudorandom.FinePartition.FullA2.MatchedP
import Grassmann.Pseudorandom.FinePartition.FullA2.MatchedQ
import Grassmann.Pseudorandom.FinePartition.A7.RestCoordinates
import Grassmann.Pseudorandom.FinePartition.A7.SimultaneousPCoordinates
import Grassmann.Pseudorandom.FinePartition.A7.SimultaneousQCoordinates

/-!
# Private Delta-tail readouts in basis (26)

This file is part of the construction of basis (26) of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006): the coordinates of `M₁x, …, M₄x`
displayed at the start of §7, produced by the normal-form steps of §§5.1–5.5. It shows that the
private static coordinates `p_{Δ_[2:m]}` and `q_{Δ_[2:m]}` of basis (26), where
`Δ_[2:m] = Δ₂ ∪ … ∪ Δ_m` is the tail of the Lemma A.3 partition, are the corresponding Lemma A.3
tail coefficients of the core `P`/`Q` projections (onto the matched `p` and `q` variables) of the
original form-(18) coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The private readout at a `p_{Δ_[2:m]}` slot is the matching `Δ_[2:m]`
coefficient of the core-`P` projection. -/
theorem Basis26.Source.privateDeltaReadout_pDeltaTail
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
    (source : Basis26.Source A hPairDis)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (j : source.finePartition.deltaTail) :
    source.privateDeltaReadout A hnormal hUsup
        (Sum.inl (source.deltaTailIndexEquiv j)) x =
      source.finePartition.pBasis.repr
        (NormalForm.BlockCount.corePProj A U x)
        (FinePartition.tailOmegaPIndex source.finePartition (Sum.inl j)) := by
  let slot : CleanKStaticPrivatePQIndex source.deltaTailCount
      source.omega1Count source.omega2Count :=
    Sum.inl (Sum.inl (source.deltaTailIndexEquiv j))
  have hrouted :
      source.nonDeltaCountEquiv (Sum.inl (Sum.inl (Sum.inr j))) =
        Sum.inl (Sum.inl (Sum.inr
          (source.deltaTailIndexEquiv j))) := by
    unfold Basis26.Source.nonDeltaCountEquiv
    rfl
  have hhead :
      source.privateStaticHeadIndex A slot =
        Sum.inr (Sum.inl (Sum.inl (Sum.inr j))) := by
    unfold Basis26.Source.privateStaticHeadIndex
      Basis26.Source.privateStaticFineIndex slot
    change Sum.inr
        (source.nonDeltaCountEquiv.symm
          (Sum.inl (Sum.inl (Sum.inr
            (source.deltaTailIndexEquiv j))))) =
      Sum.inr (Sum.inl (Sum.inl (Sum.inr j)))
    congr 1
    rw [← hrouted]
    exact source.nonDeltaCountEquiv.symm_apply_apply _
  have hroute := source.privateStaticPHead_route A slot
  have hinverse :
      (source.simultaneousStaticLiveEquiv A).symm
          (Sum.inl (source.privateDeltaStaticIndex A (Sum.inl
            (source.deltaTailIndexEquiv j)))) =
        Sum.inl (Sum.inl
          (source.sharedA2.a7SimultaneousPHeadTargetIndex
            source.finePartition (source.privateStaticHeadIndex A slot))) := by
    apply (source.simultaneousStaticLiveEquiv A).injective
    rw [(source.simultaneousStaticLiveEquiv A).apply_symm_apply]
    exact hroute.symm
  unfold Basis26.Source.privateDeltaReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply, Finsupp.lapply_apply]
  unfold Basis26.Source.simultaneousStaticLiveCoordinateEquiv
  rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply]
  rw [hinverse]
  rw [hhead]
  change
    (Finsupp.mapDomain
      (Function.Embedding.inl.trans Function.Embedding.inl)
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullA7CoordinateEquiv
          A hnormal hUsup source.finePartition x)))
      ((Function.Embedding.inl.trans Function.Embedding.inl)
        (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition
          (Sum.inr (Sum.inl (Sum.inl (Sum.inr j)))))) = _
  rw [Finsupp.mapDomain_apply_of_injective
    (Function.Embedding.inl.trans Function.Embedding.inl).injective]
  let fine :
      FinePartition.A7.CoefficientShear.FineNonDeltaIndex
        source.finePartition :=
    Sum.inl (Sum.inl (Sum.inr j))
  change
    (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
      (source.sharedA2.fullA7CoordinateEquiv
        A hnormal hUsup source.finePartition x))
      (Sum.inl (Sum.inl (Sum.inl (Sum.inr
        (Sum.inl (Sum.inl fine)))))) = _
  rw [source.sharedA2.fullA7SimultaneousCoordinateEquiv_apply_nonDeltaP]
  rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply]
  rw [source.sharedA2.a7MatchedCoordinateEquiv_apply_nonDeltaP]
  let matched :
      FinePartition.MatchedCoreCoordinates.FineMatchedIndex
        source.finePartition :=
    Sum.inl (Sum.inl (Sum.inr j))
  change
    (source.sharedA2.fullA2FineMatchedCoordinateEquiv
      A hnormal hUsup source.finePartition x)
      (source.sharedA2.fullA2FineMatchedPIndex
        source.finePartition matched) = _
  rw [source.sharedA2.fullA2FineMatchedCoordinateEquiv_apply_pCoordinate]
  rfl

/-- The private readout at a `q_{Δ_[2:m]}` slot is the matching `Δ_[2:m]`
coefficient of the core-`Q` projection. -/
theorem Basis26.Source.privateDeltaReadout_qDeltaTail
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
    (source : Basis26.Source A hPairDis)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (j : source.finePartition.deltaTail) :
    source.privateDeltaReadout A hnormal hUsup
        (Sum.inr (source.deltaTailIndexEquiv j)) x =
      source.finePartition.qBasis.repr
        (NormalForm.BlockCount.coreQProj A U x)
        (FinePartition.deltaTailQIndex source.finePartition j) := by
  let slot : CleanKStaticPrivatePQIndex source.deltaTailCount
      source.omega1Count source.omega2Count :=
    Sum.inl (Sum.inl (source.deltaTailIndexEquiv j))
  have hrouted :
      source.nonDeltaCountEquiv (Sum.inl (Sum.inl (Sum.inr j))) =
        Sum.inl (Sum.inl (Sum.inr
          (source.deltaTailIndexEquiv j))) := by
    unfold Basis26.Source.nonDeltaCountEquiv
    rfl
  have hhead :
      source.privateStaticHeadIndex A slot =
        Sum.inr (Sum.inl (Sum.inl (Sum.inr j))) := by
    unfold Basis26.Source.privateStaticHeadIndex
      Basis26.Source.privateStaticFineIndex slot
    change Sum.inr
        (source.nonDeltaCountEquiv.symm
          (Sum.inl (Sum.inl (Sum.inr
            (source.deltaTailIndexEquiv j))))) =
      Sum.inr (Sum.inl (Sum.inl (Sum.inr j)))
    congr 1
    rw [← hrouted]
    exact source.nonDeltaCountEquiv.symm_apply_apply _
  have hroute := source.privateStaticQHead_route A slot
  have hinverse :
      (source.simultaneousStaticLiveEquiv A).symm
          (Sum.inl (source.privateDeltaStaticIndex A (Sum.inr
            (source.deltaTailIndexEquiv j)))) =
        Sum.inl (Sum.inl
          (source.sharedA2.a7QHeadTargetIndex
            source.finePartition (source.privateStaticHeadIndex A slot))) := by
    apply (source.simultaneousStaticLiveEquiv A).injective
    rw [(source.simultaneousStaticLiveEquiv A).apply_symm_apply]
    exact hroute.symm
  unfold Basis26.Source.privateDeltaReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply, Finsupp.lapply_apply]
  unfold Basis26.Source.simultaneousStaticLiveCoordinateEquiv
  rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply]
  rw [hinverse]
  rw [hhead]
  change
    (Finsupp.mapDomain
      (Function.Embedding.inl.trans Function.Embedding.inl)
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullA7CoordinateEquiv
          A hnormal hUsup source.finePartition x)))
      ((Function.Embedding.inl.trans Function.Embedding.inl)
        (source.sharedA2.a7QHeadTargetIndex source.finePartition
          (Sum.inr (Sum.inl (Sum.inl (Sum.inr j)))))) = _
  rw [Finsupp.mapDomain_apply_of_injective
    (Function.Embedding.inl.trans Function.Embedding.inl).injective]
  let nonDelta :
      FinePartition.A7.CoefficientShear.FineNonDeltaIndex
        source.finePartition :=
    Sum.inl (Sum.inl (Sum.inr j))
  change
    (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
      (source.sharedA2.fullA7CoordinateEquiv
        A hnormal hUsup source.finePartition x))
      (source.sharedA2.a7QHeadTargetIndex source.finePartition
        (Sum.inr nonDelta)) = _
  rw [source.sharedA2.fullA7SimultaneousCoordinateEquiv_apply_nonDeltaQ]
  rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply]
  let fine :=
    (FinePartition.Wiring.fiveBlockHeadEquiv
      source.finePartition.delta0 source.finePartition.delta1
      source.finePartition.deltaTail source.finePartition.omega1
      source.finePartition.omega2).symm (Sum.inr nonDelta)
  change
    (source.sharedA2.a7MatchedCoordinateEquiv source.finePartition
      (source.sharedA2.fullA2FineMatchedCoordinateEquiv
        A hnormal hUsup source.finePartition x))
      (Sum.inl (source.sharedA2.a7QRestIndex
        source.finePartition fine)) = _
  rw [source.sharedA2.a7MatchedCoordinateEquiv_apply_rest]
  change
    (source.sharedA2.fullA2FineMatchedCoordinateEquiv
      A hnormal hUsup source.finePartition x)
      (source.sharedA2.fullA2FineMatchedQIndex
        source.finePartition fine) = _
  rw [source.sharedA2.fullA2FineMatchedCoordinateEquiv_apply_qCoordinate]
  rfl

end Grassmann.Pseudorandom
