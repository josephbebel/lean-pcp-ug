import Grassmann.Pseudorandom.Basis26.FirstRow.Counts
import Grassmann.Pseudorandom.Eq29.CoreBlockCounts
import Grassmann.Pseudorandom.Eq29.Routing.PureLeft

/-!
# Equation (29) routing construction

This file constructs `Basis26.routingData`, the equation-(29) routing record
(`Basis26.RoutingData`) of Section 5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion*: the renaming of the ambient coordinate blocks (the bijection
sending each form-(18) variable family to its basis-(26) block) and the three
block-preserving row displays (identifications of the `i` rows of `M₁`, `M₂`, `M₃` with
the row blocks displayed in (26)), with every eq. (26) block count taken from one common choice of
geometric data.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Fourier.NormalForm
open Grassmann.Pseudorandom.FinePartition.A11.FinalPureLeftBasis Boolean

noncomputable section

universe u

-- `maxHeartbeats` is raised because the definition runs the whole §5.1–§5.5 count
-- construction against a `Nonempty (record)` goal (see the comment in the body for why that
-- shape is used); the cost is in the construction itself. `maxSynthPendingDepth 2`
-- is a separate nested-typeclass depth setting.
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 1600000 in
set_option maxSynthPendingDepth 2 in
/--
The §5.5 eq. (29) routing data: the ambient block renaming and the three row displays, all at
the same block counts.

Every eq. (26) block count is drawn from the same geometric data:

* the common Lemma A.2 matched partition `m` and the A₇ rank split `hsplitA7`
  (`FinePartition.exists_sevenBlockData`), where the A₇ rank split is the Step 2 splitting of
  `Ψ₇` and `Δ₀` by the rank of the map `f : z_{Ψ₇} → p_{Δ₀}`;
* the fine `Δ/Ω` routing `R` (`FinePartition.exists_deltaOmegaRouting D hsplitA7`), supplying
  `d0Left = R.d0Left = hsplitA7.rank` (`R.hpsi`), `d0Right`, and the fine
  `delta1/deltaTail/omega1/omega2` with `R.hdelta1` their partition of `card D.delta1`;
* the pure-left A₁₂ split (`gamma + gammaBar = card pureLeft`).

The ambient renaming is `Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting` at
these counts, and the row displays (proved from the §5.1 removed-row split, the σ/ψ routed
cardinality identities and the core decomposition) use the same counts, so that each row count
equals `i`.
-/

noncomputable def Basis26.routingData
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hi : 0 < i)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Basis26.RoutingData A hi hnormal hPairDis hUsup :=
  -- The geometric construction destructures `Nonempty`/`∃` witnesses, which cannot
  -- eliminate into a `Type` goal. The construction therefore runs against the `Prop`
  -- goal `Nonempty (record)` and takes `.some`. Because the routing facts are fields of
  -- the record, every inhabitant carries its own routing proofs.
  Nonempty.some (by
  classical
  have _hi : 0 < i := hi
  -- (1) The §5.2 disjointness `Disjoint (Form18Core A) U`, derived from `hPairDis`.
  have hUdis : Disjoint (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) U :=
    hPairDis.mono_left (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_le_pairSpan A)
  -- (2) The common Lemma A.2 matched partition `m` and the A₇ rank split.
  let basisSource :=
    Basis26.source A hPairDis
  let S := basisSource.sharedA2
  let H := basisSource.finePartition
  have hS_n1 : S.n1 = basisSource.sharedA2.n1 := rfl
  have hS_n2 : S.n2 = basisSource.sharedA2.n2 := rfl
  have hS_n3 : S.n3 = basisSource.sharedA2.n3 := rfl
  have hS_n4 : S.n4 = basisSource.sharedA2.n4 := rfl
  have hS_n5 : S.n5 = basisSource.sharedA2.n5 := rfl
  have hS_n6 : S.n6 = basisSource.sharedA2.n6 := rfl
  have hS_n7 : S.n7 = basisSource.sharedA2.n7 := rfl
  let hsplitA7 := basisSource.a7GraphSplit
  let m := S.matchedPartition hnormal hUsup
  have hmn1 : m.n1 = S.n1 := rfl
  have hmn2 : m.n2 = S.n2 := rfl
  have hmn3 : m.n3 = S.n3 := rfl
  have hmn4 : m.n4 = S.n4 := rfl
  have hmn5 : m.n5 = S.n5 := rfl
  have hmn6 : m.n6 = S.n6 := rfl
  have hmn7 : m.n7 = S.n7 := rfl
  let D := NormalForm.BlockCount.PDelta0BasisChange.ofGeneralFinePartition H
  have : FiniteDimensional F2 ↥S.a7Domain :=
    FiniteDimensional.span_of_finite F2 (Set.finite_range _)
  let σ := m.toSigma
  let ψ := m.toPsi
  -- (3) The §5.1 removed-row splits.
  have hsplit3 :=
    Eq29.firstThreeRemovedRowSplit A 2 (by decide)
  have hsplit2 :=
    Eq29.firstThreeRemovedRowSplit A 1 (by decide)
  -- (4) The σ/ψ routed cardinality identities.
  have hsigmaRouted :=
    Eq29.card_thirdRowSigma A σ hUdis hUsup
  have hpsiRouted :=
    Eq29.card_secondRowPsi A ψ
  -- (5) The fine Δ/Ω routing at the same `H` and A₇ rank split, and the final
  -- `Γ`/`Γ̄` counts.
  let R := basisSource.fineRouting
  let gamma := finalGammaCount A H
  let gammaBar := finalGammaBarCount A H
  have hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A :=
    finalGamma_add_finalGammaBar A H
  have hFinalGammaFit :
      FinePartition.FourthRowRank.fineNonDeltaCount H + gamma ≤
        Module.finrank F2 (NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    fineNonDelta_add_finalGamma_le_fourthA2Kernel_finrank A H
  have hFourthRankFit :=
    FinePartition.FourthRowRank.sharedEq29A7_fourthRankFit
      A hnormal hPairDis hUsup S H gamma hFinalGammaFit
  -- The §5.2 pure-right (`w`) and core-intersection (`v`) counts, as dimensions.
  let wCount : ℕ := NormalForm.BlockCounts.pureRightCount A
  have hwCount : wCount = NormalForm.BlockCounts.pureRightCount A := rfl
  let vCount : ℕ := NormalForm.BlockCounts.coreIntersectionCount A
  have hvCount : vCount = NormalForm.BlockCounts.coreIntersectionCount A := rfl
  have hwCountFinrank : wCount =
      Module.finrank F2
        ↥(productPureRightCoord (quotientByInfThirdPairCoordinates
          (NormalForm.FirstThree.firstInteractiveCore
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
            (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
          (NormalForm.FirstThree.secondInteractiveCore
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
            (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
          (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))) := by
    rw [hwCount, NormalForm.BlockCounts.pureRightCount, Nat.card_eq_fintype_card,
      ← NormalForm.finrank_eq_basisIndex_card]
  have hvCountFinrank : vCount =
      Module.finrank F2
        ↥(NormalForm.FirstThree.firstInteractiveCore
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
            (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) ⊓
          NormalForm.FirstThree.secondInteractiveCore
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
            (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) := by
    rw [hvCount, NormalForm.BlockCounts.coreIntersectionCount, Nat.card_eq_fintype_card,
      ← NormalForm.finrank_eq_basisIndex_card]
  -- (6) The core block-count decomposition: |ThirdCore| and |SecondCore| in terms of the
  -- `R` counts, with the pure-left identity `hgamma`.
  obtain ⟨hcore3, hcore2⟩ :=
    Eq29.coreBlockCountDecomposition
      (A := A) (hPairDis := hPairDis) H hsplitA7 R hgamma
  -- The z-tail count identity `m.n7 = hsplitA7.rank + hsplitA7.psi7b`.
  have hn7eq :
      m.n7 = Module.finrank F2 basisSource.sharedA2.z7Submodule := by
    calc
      m.n7 = S.n7 := hmn7
      _ = basisSource.sharedA2.n7 := hS_n7
      _ = Module.finrank F2 basisSource.sharedA2.z7Submodule :=
        basisSource.sharedA2.z7Submodule_finrank.symm
  have hZ7Domain : Fin m.n7 ≃ Fin hsplitA7.rank ⊕ Fin hsplitA7.psi7b :=
    (finCongr hn7eq).trans hsplitA7.domainSplit
  have hn7 : m.n7 = hsplitA7.rank + hsplitA7.psi7b := by
    have hc := Fintype.card_congr hZ7Domain
    simpa [Fintype.card_sum, Fintype.card_fin] using hc
  have hTermTwoRank :
      FinePartition.FourthRowRank.termTwoRankBlockCount 0 R.deltaTail R.omega1 R.omega2 gamma
        hsplitA7.psi7b m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hsplitA7.rank R.delta1 ≤ i := by
    have hFineCount :
        FinePartition.FourthRowRank.fineNonDeltaCount H =
          R.delta1 + R.deltaTail + R.omega1 + R.omega2 := by
      simp [H, FinePartition.FourthRowRank.fineNonDeltaCount, R.hdelta1, R.hdeltaTail,
        R.homega1, R.homega2, Nat.card_eq_fintype_card]
    unfold FinePartition.FourthRowRank.termTwoRankBlockCount
    omega
  have hfd : Module.finrank F2 (D.delta0 →₀ F2) = Fintype.card D.delta0 := by simp
  have eDelta0 : D.delta0 ≃ Fin hsplitA7.rank ⊕ Fin hsplitA7.d0Right :=
    (Fintype.equivFin D.delta0).trans ((finCongr hfd.symm).trans hsplitA7.codomainSplit)
  -- (7) The ambient renaming at these counts, kept as a named `let` so that the
  -- `blockRenaming` field of the record is this specific equivalence.
  let bRen :
        (Eq29.AmbientSourceIndex A U ≃
          Eq29.AmbientTargetIndex A vCount R.deltaTail R.omega1 R.omega2
            gamma gammaBar wCount hsplitA7.psi7b m.n1 m.n2 m.n3 m.n4 m.n5 m.n6
            hsplitA7.rank hsplitA7.d0Right R.delta1) :=
    Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting
      A hPairDis m D
      R.delta1 R.deltaTail R.omega1 R.omega2 gamma gammaBar R.nonDeltaEquiv
      hgamma vCount wCount hsplitA7.rank hsplitA7.psi7b
      hsplitA7.d0Right m.n1 m.n2 m.n3 m.n4 m.n5 m.n6 hZ7Domain eDelta0
      hvCount hwCount rfl rfl rfl rfl rfl rfl
  -- (7b) The M₁ routing of `bRen`: the seven live P/Y source injections and their
  -- routing facts, which fill the corresponding fields of the record.
  obtain ⟨sP0, sP0pp, sP1, sY1, sY2, sY5, sY6, hsP0M1, hsP0ppM1, hsP1M1, hsY1M1,
      hsY2M1, hsY5M1, hsY6M1, hM1Routing⟩ :=
    Eq29.AmbientRenaming.eq29AmbientRenaming_m1Routing A hPairDis m D
      R.delta1 R.deltaTail R.omega1 R.omega2 gamma gammaBar R.nonDeltaEquiv
      hgamma vCount wCount hsplitA7.rank hsplitA7.psi7b hsplitA7.d0Right
      hZ7Domain eDelta0 hvCount hwCount
  -- (8) The eq. (26) counts: `d0Left := psi7a := hsplitA7.rank`,
  -- `d0Right := hsplitA7.d0Right`, `delta1/deltaTail/omega1/omega2 := R.*`,
  -- `gamma/gammaBar` the final pure-left split, `v/w` the §5.2 core counts,
  -- `sigma := m.n*`, `phi5 := m.n5`, `phi6 := m.n6`. First, the third-row count identity
  -- `thirdInputRows … = i`.
  have hthird :
      FourWiseGeneral.thirdInputRows
          (Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
            0 + 0)
          m.n1 m.n2 m.n3 m.n4 hsplitA7.rank hsplitA7.d0Right R.delta1 R.deltaTail
          R.omega1 R.omega2 gamma gammaBar wCount = i := by
    have hcard3 := hsigmaRouted
    have hsig1 : σ.sigma1 = m.n1 := rfl
    have hsig2 : σ.sigma2 = m.n2 := rfl
    have hsig3 : σ.sigma3 = m.n3 := rfl
    have hsig4 : σ.sigma4 = m.n4 := rfl
    have hpsiTie : R.d0Left = hsplitA7.rank := R.hpsi
    have hd0RightTie : R.d0Right = hsplitA7.d0Right := R.hd0Right
    dsimp [FourWiseGeneral.thirdInputRows]
    omega
  -- Second-row count identity `secondInputRows … = i`.
  have hsecond :
      FourWiseGeneral.secondInputRows
          (Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
            0 + 0)
          vCount hsplitA7.rank hsplitA7.d0Right R.delta1 R.deltaTail R.omega1
          R.omega2 wCount m.n1 m.n3 m.n5 hsplitA7.rank hsplitA7.psi7b = i := by
    have hpsi1 : ψ.psi1 = m.n1 := rfl
    have hpsi3 : ψ.psi3 = m.n3 := rfl
    have hpsi5 : ψ.psi5 = m.n5 := rfl
    have hpsi7 : ψ.psi7 = m.n7 := rfl
    have hcard2 := hpsiRouted
    have hpsiTie : R.d0Left = hsplitA7.rank := R.hpsi
    have hd0RightTie : R.d0Right = hsplitA7.d0Right := R.hd0Right
    have hn7tie : m.n7 = hsplitA7.rank + hsplitA7.psi7b := hn7
    dsimp [FourWiseGeneral.secondInputRows]
    omega
  -- First-row count identity `firstInputRows … = i` (the M₁ display, the only one of
  -- the three that involves `phi6`), from the row-0 removed-row split and the first-row
  -- Φ-routed cardinality identity `card_firstRowPhiRouted`.
  have hfirst :
      FourWiseGeneral.firstInputRows
          (Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
            0 + 0 + 0)
          vCount hsplitA7.rank hsplitA7.d0Right R.delta1 R.deltaTail R.omega1
          R.omega2 gamma gammaBar m.n1 m.n2 m.n5 m.n6 = i := by
    have hsplit1 :=
      Eq29.firstThreeRemovedRowSplit A 0 (by decide)
    have hphiRouted :=
      card_firstRowPhiRouted
        (A := A) (hPairDis := hPairDis) H hsplitA7 R m.toPhi hgamma
    have hphi1 : (m.toPhi).phi1 = m.n1 := rfl
    have hphi2 : (m.toPhi).phi2 = m.n2 := rfl
    have hphi5 : (m.toPhi).phi5 = m.n5 := rfl
    have hphi6 : (m.toPhi).phi6 = m.n6 := rfl
    have hpsiTie : R.d0Left = hsplitA7.rank := R.hpsi
    have hd0RightTie : R.d0Right = hsplitA7.d0Right := R.hd0Right
    dsimp [FourWiseGeneral.firstInputRows]
    omega
  -- Assemble the record: the ambient renaming and the three row displays.
  exact ⟨
    { g := Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A)
      v := vCount
      d0Left := hsplitA7.rank
      d0Right := hsplitA7.d0Right
      delta1 := R.delta1
      deltaTail := R.deltaTail
      omega1 := R.omega1
      omega2 := R.omega2
      gamma := gamma
      gammaBar := gammaBar
      w := wCount
      sigma1 := m.n1
      sigma2 := m.n2
      sigma3 := m.n3
      sigma4 := m.n4
      phi5 := m.n5
      phi6 := m.n6
      psi7a := hsplitA7.rank
      psi7b := hsplitA7.psi7b
      n0 := Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)
      n1 := 0
      n2 := 0
      n3 := 0
      termTwoRankBlocks_le := hTermTwoRank
      hpsi := rfl
      blockRenaming := bRen
      pureLeftIndexEquiv :=
        Eq29.ResidualSplits.pureLeftGammaSplit A gamma gammaBar hgamma
      blockRenaming_apply_pureLeft :=
        Eq29.FirstRowRouting.eq29AmbientRenaming_apply_pureLeft A hPairDis m D
          R.delta1 R.deltaTail R.omega1 R.omega2 gamma gammaBar R.nonDeltaEquiv
          hgamma vCount wCount hsplitA7.rank hsplitA7.psi7b hsplitA7.d0Right
          hZ7Domain eDelta0 hvCount hwCount
      thirdRowEquiv :=
        Fintype.equivOfCardEq (by
          simp only [Fintype.card_fin, card_thirdInputRowsIndex]; exact hthird.symm)
      secondRowEquiv :=
        Fintype.equivOfCardEq (by
          simp only [Fintype.card_fin, card_secondInputRowsIndex]; exact hsecond.symm)
      firstRowEquiv :=
        Fintype.equivOfCardEq (by
          simp only [Fintype.card_fin, card_firstInputRowsIndex]; exact hfirst.symm)
      firstRowSemanticTargetsAreM1 :=
        Eq29.FirstRowRouting.eq29AmbientRenaming_semanticFirstRow_isM1
          A hPairDis m D R.delta1 R.deltaTail R.omega1 R.omega2 gamma gammaBar
          R.nonDeltaEquiv hgamma vCount wCount hsplitA7.rank hsplitA7.psi7b
          hsplitA7.d0Right hZ7Domain eDelta0 hvCount hwCount
      -- The `M₂` block classification of `blockRenaming`, the slot-wise analogue of
      -- `firstRowSemanticTargetsAreM1`.
      m2SemanticSlotsAreM2 :=
        Eq29.SecondRowRouting.eq29AmbientRenaming_semanticM2Slots_isM2
          A hPairDis m D R.delta1 R.deltaTail R.omega1 R.omega2 gamma gammaBar
          R.nonDeltaEquiv hgamma vCount wCount hsplitA7.rank hsplitA7.psi7b
          hsplitA7.d0Right hZ7Domain eDelta0 hvCount hwCount
      -- The `M₃` block classification of `blockRenaming`.
      m3SemanticSlotsAreM3 :=
        Eq29.ThirdRowRouting.eq29AmbientRenaming_semanticM3Slots_isM3
          A hPairDis m D R.delta1 R.deltaTail R.omega1 R.omega2 gamma gammaBar
          R.nonDeltaEquiv hgamma vCount wCount hsplitA7.rank hsplitA7.psi7b
          hsplitA7.d0Right hZ7Domain eDelta0 hvCount hwCount
      sourceP0 := sP0
      sourceP0pp := sP0pp
      sourceP1 := sP1
      sourceY1 := sY1
      sourceY2 := sY2
      sourceY5 := sY5
      sourceY6 := sY6
      sourceP0_isM1 := hsP0M1
      sourceP0pp_isM1 := hsP0ppM1
      sourceP1_isM1 := hsP1M1
      sourceY1_isM1 := hsY1M1
      sourceY2_isM1 := hsY2M1
      sourceY5_isM1 := hsY5M1
      sourceY6_isM1 := hsY6M1
      m1Routing := hM1Routing
      m1LiveSupport := fun live hM1 =>
        Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_live_is_K1 A hPairDis m D R.delta1
          R.deltaTail R.omega1 R.omega2 gamma gammaBar R.nonDeltaEquiv hgamma
          vCount wCount hsplitA7.rank hsplitA7.psi7b hsplitA7.d0Right hZ7Domain
          eDelta0 hvCount hwCount live hM1
      m3LiveSupport := fun live hM3 =>
        Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m3_live_is_M3 A hPairDis m D R.delta1
          R.deltaTail R.omega1 R.omega2 gamma gammaBar R.nonDeltaEquiv hgamma
          vCount wCount hsplitA7.rank hsplitA7.psi7b hsplitA7.d0Right hZ7Domain
          eDelta0 hvCount hwCount live hM3
      m3MatchedPQCopyRoutes := by
        let eMix :=
          Eq29.AmbientRenaming.eMixSplitRouted A D R.delta1 R.deltaTail R.omega1
            R.omega2 hsplitA7.rank hsplitA7.d0Right eDelta0 R.nonDeltaEquiv
        unfold Basis26.RoutingData.matchedPQRoutes
        refine ⟨?_, ?_, ?_⟩
        · intro j
          let mi := eMix.symm (Sum.inl (Sum.inl j))
          refine ⟨mi, ?_, ?_⟩
          · have hxP :
                NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
                    m.toSigma m.toPhi m.toPsi
                    (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi) =
                  Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
                    (Sum.inr (Sum.inl (Sum.inl
                      (eMix.symm (Sum.inl (Sum.inl j)))))))) := by
              simpa [mi, eMix, NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable] using
                Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedLeft A U m.toSigma m.toPhi
                  m.toPsi mi
            have happly :=
              Eq29.AmbientRenaming.blockRenaming_apply_P0 A hPairDis m D R.delta1
                R.deltaTail R.omega1 R.omega2 gamma gammaBar R.nonDeltaEquiv
                hgamma vCount wCount hsplitA7.rank hsplitA7.psi7b
                hsplitA7.d0Right hZ7Domain eDelta0 hvCount hwCount
                (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi) j hxP
            exact bRen.symm_apply_eq.mpr happly.symm
          · have hxQ :
                NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
                    m.toSigma m.toPhi m.toPsi
                    (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi) =
                  Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
                    (Sum.inr (Sum.inr (Sum.inl
                      (eMix.symm (Sum.inl (Sum.inl j)))))))) := by
              simpa [mi, eMix, NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable] using
                Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedRight A U m.toSigma m.toPhi
                  m.toPsi mi
            have happly :=
              Eq29.AmbientRenaming.blockRenaming_apply_Q0 A hPairDis m D R.delta1
                R.deltaTail R.omega1 R.omega2 gamma gammaBar R.nonDeltaEquiv
                hgamma vCount wCount hsplitA7.rank hsplitA7.psi7b
                hsplitA7.d0Right hZ7Domain eDelta0 hvCount hwCount
                (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi) j hxQ
            exact bRen.symm_apply_eq.mpr happly.symm
        · intro j
          let mi := eMix.symm (Sum.inl (Sum.inr j))
          refine ⟨mi, ?_, ?_⟩
          · have hxP :
                NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
                    m.toSigma m.toPhi m.toPsi
                    (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi) =
                  Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
                    (Sum.inr (Sum.inl (Sum.inl
                      (eMix.symm (Sum.inl (Sum.inr j)))))))) := by
              simpa [mi, eMix, NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable] using
                Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedLeft A U m.toSigma m.toPhi
                  m.toPsi mi
            have happly :=
              Eq29.AmbientRenaming.blockRenaming_apply_P0pp A hPairDis m D R.delta1
                R.deltaTail R.omega1 R.omega2 gamma gammaBar R.nonDeltaEquiv
                hgamma vCount wCount hsplitA7.rank hsplitA7.psi7b
                hsplitA7.d0Right hZ7Domain eDelta0 hvCount hwCount
                (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi) j hxP
            exact bRen.symm_apply_eq.mpr happly.symm
          · have hxQ :
                NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
                    m.toSigma m.toPhi m.toPsi
                    (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi) =
                  Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
                    (Sum.inr (Sum.inr (Sum.inl
                      (eMix.symm (Sum.inl (Sum.inr j)))))))) := by
              simpa [mi, eMix, NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable] using
                Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedRight A U m.toSigma m.toPhi
                  m.toPsi mi
            have happly :=
              Eq29.AmbientRenaming.blockRenaming_apply_Q0pp A hPairDis m D R.delta1
                R.deltaTail R.omega1 R.omega2 gamma gammaBar R.nonDeltaEquiv
                hgamma vCount wCount hsplitA7.rank hsplitA7.psi7b
                hsplitA7.d0Right hZ7Domain eDelta0 hvCount hwCount
                (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi) j hxQ
            exact bRen.symm_apply_eq.mpr happly.symm
        · intro j
          let mi := eMix.symm (Sum.inr (Sum.inl (Sum.inl (Sum.inl j))))
          refine ⟨mi, ?_, ?_⟩
          · have hxP :
                NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
                    m.toSigma m.toPhi m.toPsi
                    (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi) =
                  Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
                    (Sum.inr (Sum.inl (Sum.inl
                      (eMix.symm (Sum.inr (Sum.inl (Sum.inl (Sum.inl j)))))))))) := by
              simpa [mi, eMix, NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable] using
                Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedLeft A U m.toSigma m.toPhi
                  m.toPsi mi
            have happly :=
              Eq29.AmbientRenaming.blockRenaming_apply_P1 A hPairDis m D R.delta1
                R.deltaTail R.omega1 R.omega2 gamma gammaBar R.nonDeltaEquiv
                hgamma vCount wCount hsplitA7.rank hsplitA7.psi7b
                hsplitA7.d0Right hZ7Domain eDelta0 hvCount hwCount
                (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi) j hxP
            exact bRen.symm_apply_eq.mpr happly.symm
          · have hxQ :
                NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
                    m.toSigma m.toPhi m.toPsi
                    (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi) =
                  Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
                    (Sum.inr (Sum.inr (Sum.inl
                      (eMix.symm (Sum.inr (Sum.inl (Sum.inl (Sum.inl j)))))))))) := by
              simpa [mi, eMix, NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable] using
                Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedRight A U m.toSigma m.toPhi
                  m.toPsi mi
            have happly :=
              Eq29.AmbientRenaming.blockRenaming_apply_Q1 A hPairDis m D R.delta1
                R.deltaTail R.omega1 R.omega2 gamma gammaBar R.nonDeltaEquiv
                hgamma vCount wCount hsplitA7.rank hsplitA7.psi7b
                hsplitA7.d0Right hZ7Domain eDelta0 hvCount hwCount
                (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi) j hxQ
            exact bRen.symm_apply_eq.mpr happly.symm
      m3MatchedStaticPQCopyRoutes := by
        let eMix :=
          Eq29.AmbientRenaming.eMixSplitRouted A D R.delta1 R.deltaTail R.omega1
            R.omega2 hsplitA7.rank hsplitA7.d0Right eDelta0 R.nonDeltaEquiv
        unfold Basis26.RoutingData.matchedStaticPQRoutes
        intro slot
        let mi := eMix.symm
          (Eq29.StaticPQWiring.privateStaticFineSlot hsplitA7.rank
            hsplitA7.d0Right R.delta1 R.deltaTail R.omega1 R.omega2 slot)
        refine ⟨mi, ?_, ?_⟩
        · have happly :=
            Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
              R.delta1 R.deltaTail R.omega1 R.omega2 gamma gammaBar
              R.nonDeltaEquiv hgamma vCount wCount hsplitA7.rank
              hsplitA7.psi7b hsplitA7.d0Right hZ7Domain eDelta0 hvCount hwCount
              _ _
              (cleanKStaticPrivatePIndex
                (NormalForm.BlockCounts.fourwiseIntersectionCount A)
                (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
                vCount R.deltaTail R.omega1 R.omega2 gamma gammaBar wCount
                hsplitA7.psi7b slot)
              (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
                (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
                  m.toSigma m.toPhi m.toPsi) _ _ _
                (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedLeft A U m.toSigma
                  m.toPhi m.toPsi mi))
              (Eq29.StaticPQWiring.eq29AmbientResidual_apply_privateP A D m.n7
                R.delta1 R.deltaTail R.omega1 R.omega2 gamma gammaBar vCount
                wCount hsplitA7.rank hsplitA7.psi7b hsplitA7.d0Right hZ7Domain
                eDelta0 R.nonDeltaEquiv hgamma hvCount hwCount slot)
          exact bRen.symm_apply_eq.mpr happly.symm
        · have happly :=
            Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
              R.delta1 R.deltaTail R.omega1 R.omega2 gamma gammaBar
              R.nonDeltaEquiv hgamma vCount wCount hsplitA7.rank
              hsplitA7.psi7b hsplitA7.d0Right hZ7Domain eDelta0 hvCount hwCount
              _ _
              (cleanKStaticPrivateQIndex
                (NormalForm.BlockCounts.fourwiseIntersectionCount A)
                (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
                vCount R.deltaTail R.omega1 R.omega2 gamma gammaBar wCount
                hsplitA7.psi7b slot)
              (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
                (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
                  m.toSigma m.toPhi m.toPsi) _ _ _
                (Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedRight A U m.toSigma
                  m.toPhi m.toPsi mi))
              (Eq29.StaticPQWiring.eq29AmbientResidual_apply_privateQ A D m.n7
                R.delta1 R.deltaTail R.omega1 R.omega2 gamma gammaBar vCount
                wCount hsplitA7.rank hsplitA7.psi7b hsplitA7.d0Right hZ7Domain
                eDelta0 R.nonDeltaEquiv hgamma hvCount hwCount slot)
          exact bRen.symm_apply_eq.mpr happly.symm
      countsMatch :=
        { g_eq := rfl
          rRows_eq := by simp
          v_eq := rfl
          gamma_eq := rfl
          gammaBar_eq := rfl
          w_eq := rfl
          sigma1_eq := hmn1.trans hS_n1
          sigma2_eq := hmn2.trans hS_n2
          sigma3_eq := hmn3.trans hS_n3
          sigma4_eq := hmn4.trans hS_n4
          phi5_eq := hmn5.trans hS_n5
          phi6_eq := hmn6.trans hS_n6
          psi7a_eq := rfl
          psi7b_eq := rfl
          d0Right_eq := rfl
          delta1_eq := R.hdelta1
          deltaTail_eq := R.hdeltaTail
          omega1_eq := R.homega1
          omega2_eq := R.homega2 }
      hn1 := rfl
      hn2 := rfl
      hn3 := rfl }⟩)
end

end Grassmann.Pseudorandom
