import Grassmann.Pseudorandom.Eq29.Renaming.Copies
import Grassmann.Pseudorandom.Eq29.FirstRow.BlockRouting

/-!
# The residual bijection of the equation-(29) ambient renaming

After the matched `A, Y, Z` copies are extracted, the equation-(29) ambient renaming of §5.5 of
Khot–Minzer–Safra (ECCC TR18-006) still has to match the residual source
`Eq29.ResidualSourceIndex` (the `v`-block, the `Ψ₇` tail and the two intersection blocks) with
the residual target `Eq29.ResidualTargetIndex` (static coordinates and `P, Q` copies). This file
proves that such a bijection exists by counting (`eq29AmbientResidualEquiv_ofSplits`) and
defines the explicit bijection `eq29AmbientResidualEquivOfSplitsWithRouting`, together with its
factors `eMixSplitRouted` and `vBlockBasisIndexEquiv`.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

-- The heartbeat limits are raised because elaboration times out at `whnf` with the defaults:
-- the `change` at the start of the proof is checked by unfolding the large nested
-- `ResidualSourceIndex`/`ResidualTargetIndex` types.
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 1600000 in
/--
The residual source and target of the equation-(29) ambient renaming are in bijection,
given the splits `hZ7Domain`, `eDelta0` and the counts `hdelta1`, `hgamma`, `hv`, `hw`. The
bijection is obtained from a cardinality argument (`Eq29.residualAtomEquiv`), so only its
existence is asserted; `eq29AmbientResidualEquivOfSplitsWithRouting` is an explicit one.
-/
theorem Eq29.AmbientRenaming.eq29AmbientResidualEquiv_ofSplits
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (n7 : ℕ)
    (delta1 deltaTail omega1 omega2 : ℕ)
    (gamma gammaBar : ℕ)
    (v w psi7a psi7b : ℕ)
    (d0Right : ℕ)
    (hZ7Domain : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (hdelta1 : delta1 + deltaTail + omega1 + omega2 = Fintype.card D.delta1)
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A) :
    Nonempty
      (Eq29.ResidualSourceIndex A n7 ≃
        Eq29.ResidualTargetIndex A v deltaTail omega1 omega2
          gamma gammaBar w psi7b psi7a d0Right delta1) := by
  classical
  change
    Nonempty
      ((((Eq29.VBlockIndex A ⊕ Fin n7) ⊕
          (Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))) ≃
        (CleanKAmbientStaticIndex
            (Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
            (Module.finrank F2
                (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) + 0 + 0 + 0)
            v deltaTail omega1 omega2 gamma gammaBar w psi7b ⊕
          CleanKPQCopiesIndex psi7a d0Right delta1)))
  set Q0 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 with hQ0
  set Q1 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 with hQ1
  set Cpair := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A with hCpair
  set A0 := Grassmann.Pseudorandom.NormalForm.FirstThree.firstInteractiveCore Q0 Q1 Cpair with hA0
  set B0 := Grassmann.Pseudorandom.NormalForm.FirstThree.secondInteractiveCore Q0 Q1 Cpair with hB0
  have hVblkBasisIndex :
      Eq29.VBlockIndex A ≃
        (Module.Basis.ofVectorSpaceIndex F2 ↥(A0 ⊓ B0) ⊕
          ((Module.Basis.ofVectorSpaceIndex F2
                (productFstRange (ThreeRowNormalForm.mixedComplement A0 B0 Cpair)) ⊕
              Module.Basis.ofVectorSpaceIndex F2
                (productPureLeftCoord (quotientByInfThirdPairCoordinates A0 B0 Cpair))) ⊕
            (Module.Basis.ofVectorSpaceIndex F2
                (productFstRange (ThreeRowNormalForm.mixedComplement A0 B0 Cpair)) ⊕
              Module.Basis.ofVectorSpaceIndex F2
                (productPureRightCoord
                  (quotientByInfThirdPairCoordinates A0 B0 Cpair))))) := by
    rw [Eq29.VBlockIndex, hA0, hB0]
    exact
      Equiv.sumCongr (Fintype.equivFin _).symm
        (Equiv.sumCongr
          (Equiv.sumCongr (Fintype.equivFin _).symm (Fintype.equivFin _).symm)
          (Equiv.sumCongr (Fintype.equivFin _).symm (Fintype.equivFin _).symm))
  set cInf : ℕ :=
    Fintype.card (Module.Basis.ofVectorSpaceIndex F2 ↥(A0 ⊓ B0)) with hcInf
  set cPureL : ℕ :=
    Fintype.card (Module.Basis.ofVectorSpaceIndex F2
      ↥(productPureLeftCoord (quotientByInfThirdPairCoordinates A0 B0 Cpair)))
    with hcPureL
  set cPureR : ℕ :=
    Fintype.card (Module.Basis.ofVectorSpaceIndex F2
      ↥(productPureRightCoord (quotientByInfThirdPairCoordinates A0 B0 Cpair)))
    with hcPureR
  have eCoreP :
      NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A ≃ D.delta0 ⊕ D.delta1 :=
    (D.pBasis.indexEquiv (Finsupp.basisSingleOne)).symm
  have eMixSplit :
      (Module.Basis.ofVectorSpaceIndex F2
          (productFstRange (ThreeRowNormalForm.mixedComplement A0 B0 Cpair))) ≃
        (Fin psi7a ⊕ Fin d0Right) ⊕ Fin (Fintype.card D.delta1) :=
    eCoreP.trans (Equiv.sumCongr eDelta0 (Fintype.equivFin D.delta1))
  refine ⟨(Equiv.sumCongr
      (Equiv.sumCongr
        (hVblkBasisIndex.trans
          (Equiv.sumCongr (Fintype.equivFin _)
            (Equiv.sumCongr
              (Equiv.sumCongr eMixSplit (Fintype.equivFin _))
              (Equiv.sumCongr eMixSplit (Fintype.equivFin _)))))
        hZ7Domain)
      (Equiv.refl _)).trans ?_⟩
  have hvCard : v = cInf := by
    have hcount : NormalForm.BlockCounts.coreIntersectionCount A = cInf := by
      rw [NormalForm.BlockCounts.coreIntersectionCount, hcInf, Nat.card_eq_fintype_card]
    exact hv.trans hcount
  have hgammaCard : gamma + gammaBar = cPureL := by
    have hcount : NormalForm.BlockCounts.pureLeftCount A = cPureL := by
      rw [NormalForm.BlockCounts.pureLeftCount, hcPureL, Nat.card_eq_fintype_card]
    exact hgamma.trans hcount
  have hwCard : w = cPureR := by
    have hcount : NormalForm.BlockCounts.pureRightCount A = cPureR := by
      rw [NormalForm.BlockCounts.pureRightCount, hcPureR, Nat.card_eq_fintype_card]
    exact hw.trans hcount
  exact Classical.choice
    (Eq29.residualAtomEquiv
      (Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      cInf cPureL cPureR (Fintype.card D.delta1) v deltaTail omega1 omega2 gamma
      gammaBar w psi7b psi7a d0Right delta1 hvCard hgammaCard hwCard hdelta1)

/-- The split of the core mixed-left `p`-coordinate basis index
`NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A` into the sub-blocks
`(Δ₀' = Ψ₇a ⊕ Δ₀'' = d0Right) ⊕ (((Δ₁ ⊕ Δ_{[2:m]}) ⊕ Ω₁) ⊕ Ω₂)`: the basis change `D` splits
the index as `D.delta0 ⊕ D.delta1`, and `eDelta0`, `delta1Equiv` split the two parts. It is a
factor of `eq29AmbientResidualEquivOfSplitsWithRouting`. -/
noncomputable def Eq29.AmbientRenaming.eMixSplitRouted
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (delta1 deltaTail omega1 omega2 psi7a d0Right : ℕ)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2)) :
    NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A ≃
      (Fin psi7a ⊕ Fin d0Right) ⊕
        (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2) :=
  ((D.pBasis.indexEquiv (Finsupp.basisSingleOne)).symm).trans
    (Equiv.sumCongr eDelta0 delta1Equiv)

/-- The reindexing of the `v`-block index `Eq29.VBlockIndex A` (a sum of `Fin` types) onto its
basis-index summands `core ⊕ ((mixedLeft ⊕ pureLeft) ⊕ (mixedRight ⊕ pureRight))`. It is a
factor of `eq29AmbientResidualEquivOfSplitsWithRouting`. -/
noncomputable def Eq29.AmbientRenaming.vBlockBasisIndexEquiv
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Eq29.VBlockIndex A ≃
      (NormalForm.BlockBridge.VIndex
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
          (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) ⊕
        ((NormalForm.BlockBridge.MixedLeftIndex
              (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
              (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
              (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) ⊕
            NormalForm.BlockBridge.PureLeftIndex
              (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
              (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
              (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) ⊕
          (NormalForm.BlockBridge.MixedRightIndex
              (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
              (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
              (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) ⊕
            NormalForm.BlockBridge.PureRightIndex
              (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
              (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
              (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)))) := by
  rw [Eq29.VBlockIndex]
  exact
    Equiv.sumCongr (Fintype.equivFin _).symm
      (Equiv.sumCongr
        (Equiv.sumCongr (Fintype.equivFin _).symm (Fintype.equivFin _).symm)
        (Equiv.sumCongr (Fintype.equivFin _).symm (Fintype.equivFin _).symm))

-- The heartbeat limits are raised for the same reason as for
-- `eq29AmbientResidualEquiv_ofSplits`: elaborating the statement unfolds the large nested
-- `Residual*Index` types.
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 1600000 in
/--
An explicit bijection between the residual source and target of the equation-(29) ambient
renaming. It is the composite of `vBlockBasisIndexEquiv`, the splits of the core
(`coreIntersectionSplit`), mixed (`eMixSplitRouted`, used on both the left and right sides),
pure-left (`pureLeftGammaSplit`, from `hgamma`) and pure-right blocks, `hZ7Domain`, and the
explicit atom bijection `Eq29.routedResidualAtomEquiv`. Because the mixed blocks are split by
`eDelta0` and `delta1Equiv`, the `P` positions `Δ₀'`, `Δ₀''`, `Δ₁` are sent to the copies
`cleanKPQ_P*Index`, as the lemmas `eq29AmbientResidualEquivOfSplitsWithRouting_apply_*` show.
-/
noncomputable def Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (n7 : ℕ)
    (delta1 deltaTail omega1 omega2 : ℕ)
    (gamma gammaBar : ℕ)
    (v w psi7a psi7b : ℕ)
    (d0Right : ℕ)
    (hZ7Domain : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A) :
    Eq29.ResidualSourceIndex A n7 ≃
        Eq29.ResidualTargetIndex A v deltaTail omega1 omega2
          gamma gammaBar w psi7b psi7a d0Right delta1 := by
  classical
  change
      ((((Eq29.VBlockIndex A ⊕ Fin n7) ⊕
          (Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))) ≃
        (CleanKAmbientStaticIndex
            (Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
            (Module.finrank F2
                (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) + 0 + 0 + 0)
            v deltaTail omega1 omega2 gamma gammaBar w psi7b ⊕
          CleanKPQCopiesIndex psi7a d0Right delta1)))
  set Q0 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 with hQ0
  set Q1 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 with hQ1
  set Cpair := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A with hCpair
  set A0 := Grassmann.Pseudorandom.NormalForm.FirstThree.firstInteractiveCore Q0 Q1 Cpair with hA0
  set B0 := Grassmann.Pseudorandom.NormalForm.FirstThree.secondInteractiveCore Q0 Q1 Cpair with hB0
  have hVblkBasisIndex :
      Eq29.VBlockIndex A ≃
        (Module.Basis.ofVectorSpaceIndex F2 ↥(A0 ⊓ B0) ⊕
          ((Module.Basis.ofVectorSpaceIndex F2
                (productFstRange (ThreeRowNormalForm.mixedComplement A0 B0 Cpair)) ⊕
              Module.Basis.ofVectorSpaceIndex F2
                (productPureLeftCoord (quotientByInfThirdPairCoordinates A0 B0 Cpair))) ⊕
            (Module.Basis.ofVectorSpaceIndex F2
                (productFstRange (ThreeRowNormalForm.mixedComplement A0 B0 Cpair)) ⊕
              Module.Basis.ofVectorSpaceIndex F2
                (productPureRightCoord
                  (quotientByInfThirdPairCoordinates A0 B0 Cpair))))) :=
    Eq29.AmbientRenaming.vBlockBasisIndexEquiv A
  set cInf : ℕ :=
    Fintype.card (Module.Basis.ofVectorSpaceIndex F2 ↥(A0 ⊓ B0)) with hcInf
  set cPureL : ℕ :=
    Fintype.card (Module.Basis.ofVectorSpaceIndex F2
      ↥(productPureLeftCoord (quotientByInfThirdPairCoordinates A0 B0 Cpair)))
    with hcPureL
  set cPureR : ℕ :=
    Fintype.card (Module.Basis.ofVectorSpaceIndex F2
      ↥(productPureRightCoord (quotientByInfThirdPairCoordinates A0 B0 Cpair)))
    with hcPureR
  have eMixSplit_routed :
      (Module.Basis.ofVectorSpaceIndex F2
          (productFstRange (ThreeRowNormalForm.mixedComplement A0 B0 Cpair))) ≃
        (Fin psi7a ⊕ Fin d0Right) ⊕
          (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2) :=
    Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a d0Right
      eDelta0 delta1Equiv
  have hwCard : w = cPureR := by
    have hcount : NormalForm.BlockCounts.pureRightCount A = cPureR := by
      rw [NormalForm.BlockCounts.pureRightCount, hcPureR, Nat.card_eq_fintype_card]
    exact hw.trans hcount
  exact ((Equiv.sumCongr
      (Equiv.sumCongr
        (hVblkBasisIndex.trans
          (Equiv.sumCongr (Eq29.ResidualSplits.coreIntersectionSplit A v hv)
            (Equiv.sumCongr
              (Equiv.sumCongr eMixSplit_routed
                (Eq29.ResidualSplits.pureLeftGammaSplit A gamma gammaBar hgamma))
              (Equiv.sumCongr eMixSplit_routed
                ((Fintype.equivFin _).trans (finCongr hwCard.symm))))))
        hZ7Domain)
      (Equiv.refl _)).trans
    (Eq29.routedResidualAtomEquiv
      (Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2))


end

end Grassmann.Pseudorandom
