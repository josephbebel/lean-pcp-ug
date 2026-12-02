import Grassmann.Pseudorandom.Basis26.Routing.GraphBasis
import Grassmann.Pseudorandom.Eq29.Renaming.Copies
import Grassmann.Pseudorandom.Eq29.Routing.ResidualEquiv
import Grassmann.Pseudorandom.Eq29.ResidualSplits

/-!
# Static/live split of the simultaneous basis

Part of the construction of basis (26) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). The simultaneous basis is ordered by the
coordinates of Lemma A.2 (the blocks `A₁ … A₇`), of Lemma A.3 (the matched `p`/`q` blocks
`A₈ … A₁₁`, changed simultaneously on the `p` and `q` copies), of the Step 2 split of `A₇` and
of the Step 3 split of `A₁₁` in §5.5. This file composes that ordering with the residual routing
of equation (29), which sends each remaining variable family to its basis-(26) block. The result
indexes basis (26) by `static ⊕ CleanKVariableIndex`: the static coordinates (held fixed in §7)
followed by the live coordinates (the variables of the `K₁ … K₄` expansion)
(`Basis26.Source.basis26StaticLiveOriginalAmbientBasis`), and `basis26LiveCoordinateMap` reads
off the live coefficients.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The index type of the static coordinates, at the block counts determined by a basis-(26)
source. -/
abbrev Basis26.Source.simultaneousStaticIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :=
  CleanKAmbientStaticIndex
    (Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A)
    source.deltaTailCount source.omega1Count source.omega2Count
    (FinePartition.FourthRowRank.fourthGamma A hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
    (NormalForm.BlockCounts.pureRightCount A) source.a7KernelCount

/-- The index type of the live coordinates (`CleanKVariableIndex`), at the Lemma A.2, Step 2
(`A₇`) and fine-partition counts of the source. -/
abbrev Basis26.Source.simultaneousLiveIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :=
  CleanKVariableIndex source.sharedA2.n1 source.sharedA2.n2
    source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
    source.sharedA2.n6 source.a7Rank source.a7ComplementCount
    source.delta1Count

/-- The index type of the simultaneous basis split into static and live coordinates. -/
abbrev Basis26.Source.simultaneousSplitIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :=
  source.simultaneousStaticIndex A ⊕ source.simultaneousLiveIndex

/-- A bijection of the `Δ₁` block of the fine partition with `Fin delta1Count`. -/
noncomputable def Basis26.Source.deltaOneIndexEquiv
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :
    source.finePartition.delta1 ≃ Fin source.delta1Count :=
  Fintype.equivFinOfCardEq (by
    simp [Basis26.Source.delta1Count, Nat.card_eq_fintype_card])

/-- A bijection of the `Δtail` block of the fine partition with `Fin deltaTailCount`. -/
noncomputable def Basis26.Source.deltaTailIndexEquiv
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :
    source.finePartition.deltaTail ≃ Fin source.deltaTailCount :=
  Fintype.equivFinOfCardEq (by
    simp [Basis26.Source.deltaTailCount, Nat.card_eq_fintype_card])

/-- A bijection of the non-`Δ₀` fine blocks with the four numbered blocks
`delta1`, `deltaTail`, `omega1`, `omega2`. -/
noncomputable def Basis26.Source.nonDeltaCountEquiv
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :
    FinePartition.A7.CoefficientShear.FineNonDeltaIndex source.finePartition ≃
      (((Fin source.delta1Count ⊕ Fin source.deltaTailCount) ⊕
        Fin source.omega1Count) ⊕ Fin source.omega2Count) := by
  let omega1Equiv :
      source.finePartition.omega1 ≃ Fin source.omega1Count :=
    Fintype.equivFinOfCardEq (by
      simp [Basis26.Source.omega1Count, Nat.card_eq_fintype_card])
  let omega2Equiv :
      source.finePartition.omega2 ≃ Fin source.omega2Count :=
    Fintype.equivFinOfCardEq (by
      simp [Basis26.Source.omega2Count, Nat.card_eq_fintype_card])
  exact Equiv.sumCongr
    (Equiv.sumCongr
      (Equiv.sumCongr source.deltaOneIndexEquiv source.deltaTailIndexEquiv)
      omega1Equiv)
    omega2Equiv

/-- The index type of the `p` copy in the routed residual source, before the static/live split:
the `Δ₀` blocks `psi7a ⊕ d0Right`, the non-`Δ₀` blocks, and the pure-left blocks
`gamma ⊕ gammaBar`. -/
abbrev Basis26.RoutedPrivateSourceIndex
    (gamma gammaBar psi7a d0Right delta1 deltaTail omega1 omega2 : ℕ) :=
  (((Fin psi7a ⊕ Fin d0Right) ⊕
      (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2)) ⊕
    (Fin gamma ⊕ Fin gammaBar))

/-- A bijection of the simultaneous `p`-copy index with the numbered Lemma A.3 blocks used by
the equation-(29) residual permutation. -/
noncomputable def Basis26.Source.simultaneousPRoutingEquiv
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :
    source.sharedA2.simultaneousPIndex source.finePartition ≃
      Basis26.RoutedPrivateSourceIndex
        (FinePartition.FourthRowRank.fourthGamma A hPairDis)
        (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
        source.a7Rank source.a7ComplementCount source.delta1Count
        source.deltaTailCount source.omega1Count source.omega2Count := by
  have hgamma := FinePartition.FourthRowRank.fourthGamma_add_fourthGammaBar A hPairDis
  let ePureLeft := Eq29.ResidualSplits.pureLeftGammaSplit A
    (FinePartition.FourthRowRank.fourthGamma A hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A hPairDis) hgamma
  let eDelta0 :
      source.sharedA2.qDelta0SplitIndex source.finePartition ≃
        (Fin source.a7Rank ⊕ Fin source.a7ComplementCount) :=
    by
      change (Fin source.a7Rank ⊕ Fin source.a7ComplementCount) ≃
        (Fin source.a7Rank ⊕ Fin source.a7ComplementCount)
      exact Equiv.refl _
  exact Equiv.sumCongr (Equiv.sumCongr eDelta0 source.nonDeltaCountEquiv)
    ePureLeft

/-- A bijection of the simultaneous `q`-copy index with the numbered Lemma A.3 blocks (and the
pure-right block) used by the equation-(29) residual permutation. -/
noncomputable def Basis26.Source.simultaneousQRoutingEquiv
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :
    source.sharedA2.simultaneousQIndex source.finePartition ≃
      (((Fin source.a7Rank ⊕ Fin source.a7ComplementCount) ⊕
        (((Fin source.delta1Count ⊕ Fin source.deltaTailCount) ⊕
          Fin source.omega1Count) ⊕ Fin source.omega2Count)) ⊕
        Fin (NormalForm.BlockCounts.pureRightCount A)) := by
  let eDelta0 :
      source.sharedA2.qDelta0SplitIndex source.finePartition ≃
        (Fin source.a7Rank ⊕ Fin source.a7ComplementCount) :=
    by
      change (Fin source.a7Rank ⊕ Fin source.a7ComplementCount) ≃
        (Fin source.a7Rank ⊕ Fin source.a7ComplementCount)
      exact Equiv.refl _
  let ePureRight :
      NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A ≃
        Fin (NormalForm.BlockCounts.pureRightCount A) :=
    Fintype.equivFinOfCardEq (by
      simp [NormalForm.BlockCounts.pureRightCount, Nat.card_eq_fintype_card])
  exact Equiv.sumCongr (Equiv.sumCongr eDelta0 source.nonDeltaCountEquiv)
    ePureRight

/-- A bijection of the simultaneous residual index with the input index
`Eq29.RoutedResidualSourceIndex` of the equation-(29) residual routing. -/
noncomputable def Basis26.Source.simultaneousResidualRoutingEquiv
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :
    source.sharedA2.simultaneousResidualIndex A source.finePartition ≃
      Eq29.RoutedResidualSourceIndex
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        (NormalForm.BlockCounts.coreIntersectionCount A)
        (FinePartition.FourthRowRank.fourthGamma A hPairDis)
        (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
        (NormalForm.BlockCounts.pureRightCount A) source.a7KernelCount
        source.a7Rank source.a7ComplementCount source.delta1Count
        source.deltaTailCount source.omega1Count source.omega2Count := by
  let eCore := Eq29.ResidualSplits.coreIntersectionSplit A
    (NormalForm.BlockCounts.coreIntersectionCount A) rfl
  let eZ :
      source.sharedA2.simultaneousZ7Index source.finePartition ≃
        (Fin source.a7Rank ⊕ Fin source.a7KernelCount) :=
    Equiv.refl _
  let eKernels :
      Basis26.GraphKernelIndex A ≃
        (Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) :=
    Equiv.refl _
  exact Equiv.sumCongr
    (Equiv.sumCongr
      (Equiv.sumCongr eCore
        (Equiv.sumCongr (source.simultaneousPRoutingEquiv A)
          (source.simultaneousQRoutingEquiv A)))
      eZ)
    eKernels

/-- The equation-(26) static/live split of the index of the simultaneous original-ambient
basis: the residual routing followed by the residual permutation of equation (29). -/
noncomputable def Basis26.Source.simultaneousStaticLiveEquiv
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :
    ((source.sharedA2.fullA7SimultaneousCoefficientIndex source.finePartition ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) ≃
      source.simultaneousSplitIndex A := by
  let S := source.sharedA2
  let H := source.finePartition
  let residual :=
    Eq29.routedResidualAtomEquiv
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      (FinePartition.FourthRowRank.fourthGamma A hPairDis)
      (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
      (NormalForm.BlockCounts.pureRightCount A) source.a7KernelCount
      source.a7Rank source.a7ComplementCount source.delta1Count
      source.deltaTailCount source.omega1Count source.omega2Count
  exact (S.separateSimultaneousResidualEquiv A H).trans <|
    (Equiv.sumCongr (source.simultaneousResidualRoutingEquiv A)
      (Equiv.refl _)).trans <|
    (Equiv.sumCongr residual (Equiv.refl _)).trans <|
    Eq29.staticPqAyzSwap _ _ _

/-- The linear equivalence of coefficient spaces induced by `simultaneousStaticLiveEquiv`. -/
noncomputable def
    Basis26.Source.simultaneousStaticLiveCoordinateEquiv
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :
    (((source.sharedA2.fullA7SimultaneousCoefficientIndex source.finePartition ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) →₀ F2) ≃ₗ[F2]
      (source.simultaneousSplitIndex A →₀ F2) :=
  Finsupp.domLCongr (source.simultaneousStaticLiveEquiv A)

namespace Basis26.Source

/-- The first-three intersection kernel belongs to the static part of basis
(26), so its coordinate vectors vanish on every live coordinate. -/
theorem simultaneousStaticLiveCoordinateEquiv_single_firstKernel_live
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (firstKernel : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))
    (a : F2) (c : source.simultaneousLiveIndex) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (Sum.inl (Sum.inr firstKernel)) a) (Sum.inr c) = 0 := by
  let staticKernel : source.simultaneousStaticIndex A :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inr firstKernel))))))))
  have hroute :
      source.simultaneousStaticLiveEquiv A (Sum.inl (Sum.inr firstKernel)) =
        Sum.inl staticKernel := by
    rfl
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, hroute]
  simp

/-- The fourwise intersection kernel belongs to the static `g` part of basis
(26), so its coordinate vectors vanish on every live coordinate. -/
theorem simultaneousStaticLiveCoordinateEquiv_single_fourwiseKernel_live
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (fourwiseKernel : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
    (a : F2) (c : source.simultaneousLiveIndex) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (Sum.inr fourwiseKernel) a) (Sum.inr c) = 0 := by
  let staticKernel : source.simultaneousStaticIndex A :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inl fourwiseKernel))))))))
  have hroute :
      source.simultaneousStaticLiveEquiv A (Sum.inr fourwiseKernel) =
        Sum.inl staticKernel := by
    rfl
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, hroute]
  simp

end Basis26.Source

/-- Basis (26) of TR18-006 (displayed in §7, built in §5.5) on the original ambient space,
indexed by its static and live coordinates. -/
noncomputable def
    Basis26.Source.basis26StaticLiveOriginalAmbientBasis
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
    (source : Basis26.Source A hPairDis) :
    Module.Basis (source.simultaneousSplitIndex A) F2
      (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) :=
  (source.sharedA2.basis26SimultaneousOriginalAmbientBasis
    A hnormal hUsup source.finePartition).reindex
      (source.simultaneousStaticLiveEquiv A)

/-- The coordinates of a vector in basis (26): first the Lemma A.2, Lemma A.3, `A₇` and `A₁₁`
coordinate changes, then the static/live reindexing. -/
theorem Basis26.Source.basis26StaticLiveOriginalAmbientBasis_repr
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
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) :
    (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr x =
      source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          ((NormalForm.ambientBasis
            A hnormal hPairDis hUsup).repr x)) := by
  rfl

/-- The live coefficients of a vector in basis (26). -/
noncomputable def Basis26.Source.basis26LiveCoordinateMap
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
    (source : Basis26.Source A hPairDis) :
    (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) →ₗ[F2]
      (source.simultaneousLiveIndex → F2) :=
  (Finsupp.linearEquivFunOnFinite F2 F2
    source.simultaneousLiveIndex).toLinearMap.comp
      ((Finsupp.lcomapDomain (M := F2) Sum.inr Sum.inr_injective).comp
        (source.basis26StaticLiveOriginalAmbientBasis
          A hnormal hUsup).repr.toLinearMap)

end Grassmann.Pseudorandom
