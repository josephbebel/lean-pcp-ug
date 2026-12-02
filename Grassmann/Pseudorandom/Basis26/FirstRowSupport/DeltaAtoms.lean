import Grassmann.Pseudorandom.Basis26.DeltaCoordinates
import Grassmann.Pseudorandom.Basis26.FirstRowSupport.K1Support

/-!
# First-row atoms away from the Q-Delta tail

In the basis-(26) construction of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), the A₁₁ correction of an `M₁` basis vector (its
change under Step 3 of §5.5) is a combination of common-`v`, pure-left (`u`), tied Q-Omega2 and
pure-right (`w`) *atoms* (standard basis vectors of the simultaneous coefficient space, i.e. of
the coordinates after the Step 2 change of `p_{Δ₀}` and its repetition on `q_{Δ₀}`). Here the
tied Q-Omega2 atom is the coordinate `q_ω` of the A₁₁ generator indexed by `ω ∈ Ω₂`. This file
proves that none of those atoms, nor any matched P-head atom (a coordinate vector of a matched
`p` pivot), has a nonzero coordinate on the static Q copy of `Delta_[2:m]` in the simultaneous
basis, i.e. on the coordinates `q_j` with `j ∈ Δ₂ ∪ … ∪ Δ_m` (the Lean block `deltaTail`, which
unlike the paper's `Δ_{[2:m]}` does not include `Ω₁, Ω₂`); the pure-left and tied Q-Omega2 atoms
also vanish on the P copy.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- A routed P index never lands in the Q-Delta tail. -/
theorem Basis26.routedP_ne_qDelta
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1
      omega2 : ℕ)
    (p : Basis26.RoutedPrivateSourceIndex gamma gammaBar psi7a d0Right
      delta1 deltaTail omega1 omega2)
    (delta : Fin deltaTail) :
    Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b psi7a
        d0Right delta1 deltaTail omega1 omega2
        (Basis26.routedPrivateSource p) ≠
      Sum.inl (cleanKStaticDeltaTailQIndex g rRows v deltaTail omega1 omega2
        gamma gammaBar w psi7b delta) := by
  rcases p with ((p0 | p0pp) |
      (((deltaOne | deltaTail) | omegaOne) | omegaTwo)) | (gamma | gammaBar) <;>
    simp [Basis26.routedPrivateSource, Eq29.routedResidualAtomEquiv,
      cleanKStaticDeltaTailQIndex]

/-- Every matched P-head atom has zero Q-Delta coefficient. -/
theorem Basis26.Source.pHead_qDelta_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (j : source.sharedA2.a7PHeadIndex source.finePartition) (a : F2)
    (delta : Fin source.deltaTailCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.a7SimultaneousPHeadTargetIndex
              source.finePartition j))) a)
        (Sum.inl (source.qDeltaStaticIndex A delta)) = 0 := by
  rw [source.a7PHeadTarget_eq_simultaneousOriginalPIndex A]
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, Basis26.Source.simultaneousOriginalPIndex]
  have hroute := source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A
    (source.sharedA2.simultaneousResidualPIndex A source.finePartition
      (source.sharedA2.a7PHeadSimultaneousPIndex source.finePartition j))
  rw [Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_p] at hroute
  rw [hroute]
  let atom :=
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
      (Basis26.routedPrivateSource
        (source.simultaneousPRoutingEquiv A
          (source.sharedA2.a7PHeadSimultaneousPIndex source.finePartition j)))
  have hatom : atom ≠ Sum.inl (source.qDeltaStaticIndex A delta) := by
    exact Basis26.routedP_ne_qDelta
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
      (source.simultaneousPRoutingEquiv A
        (source.sharedA2.a7PHeadSimultaneousPIndex source.finePartition j)) delta
  exact Finsupp.single_eq_of_ne (Ne.symm
    (Eq29.staticPqAyzSwap_inl_ne_static atom
      (source.qDeltaStaticIndex A delta) hatom))

/-- An arbitrary matched-P coordinate vector has zero static Q-Delta
coordinate. -/
theorem Basis26.Source.a7PFullCoordinateMap_qDelta_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (p : NormalForm.BlockCount.CoreP A)
    (delta : Fin source.deltaTailCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv A
          source.finePartition
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (source.sharedA2.a7PFullCoordinateMap source.finePartition p)))
        (Sum.inl (source.qDeltaStaticIndex A delta)) = 0 := by
  rw [FinePartition.SevenBlockData.a7PFullCoordinateMap,
    LinearMap.comp_apply]
  generalize
    source.sharedA2.a7PHeadCoordinateEquiv source.finePartition p = head
  induction head using Finsupp.induction with
  | zero => simp
  | single_add j a head hj ha ih =>
      simp only [map_add, Finsupp.embDomain_add]
      rw [show
        (Finsupp.lmapDomain F2 F2
            (source.sharedA2.a7PHeadTargetIndex source.finePartition))
            (Finsupp.single j a) =
          Finsupp.single
            (source.sharedA2.a7PHeadTargetIndex source.finePartition j) a by
        simp]
      have hatom :
          source.simultaneousStaticLiveCoordinateEquiv A
              (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv A
                source.finePartition
                (Finsupp.embDomain
                  (Function.Embedding.inl.trans Function.Embedding.inl)
                  (Finsupp.single
                    (source.sharedA2.a7PHeadTargetIndex
                      source.finePartition j) a)))
              (Sum.inl (source.qDeltaStaticIndex A delta)) = 0 := by
        rw [Finsupp.embDomain_single]
        change
          source.simultaneousStaticLiveCoordinateEquiv A
              (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv A
                source.finePartition
                (Finsupp.single (Sum.inl (Sum.inl
                  (source.sharedA2.a7PHeadTargetIndex
                    source.finePartition j))) a))
              (Sum.inl (source.qDeltaStaticIndex A delta)) = 0
        rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old,
          FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_pHead,
          Finsupp.embDomain_single]
        exact source.pHead_qDelta_eq_zero A j a delta
      simp only [Finsupp.add_apply]
      rw [hatom, ih, zero_add]

/-- A common-V atom has zero Q-Delta coefficient. -/
theorem Basis26.Source.vAtom_qDelta_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) (a : F2)
    (delta : Fin source.deltaTailCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.fullA7SimultaneousVIndex source.finePartition v))) a)
        (Sum.inl (source.qDeltaStaticIndex A delta)) = 0 := by
  let vFin := Eq29.ResidualSplits.coreIntersectionSplit A
    (NormalForm.BlockCounts.coreIntersectionCount A) rfl v
  let staticV : source.simultaneousStaticIndex A :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inr vFin)))))))
  have hroute :
      source.simultaneousStaticLiveEquiv A
          (Sum.inl (Sum.inl
            (source.sharedA2.fullA7SimultaneousVIndex source.finePartition v))) =
        Sum.inl staticV := by
    rfl
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, hroute]
  simp [staticV, Basis26.Source.qDeltaStaticIndex,
    Basis26.Source.privateQStaticIndex, cleanKStaticPrivateQIndex,
    cleanKStaticDeltaTailQIndex]

/-- A pure-left P atom has zero Q-Delta coefficient. -/
theorem Basis26.Source.pureLeftAtom_qDelta_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A)
    (a : F2) (delta : Fin source.deltaTailCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (source.simultaneousOriginalPIndex A (Sum.inr u)) a)
        (Sum.inl (source.qDeltaStaticIndex A delta)) = 0 := by
  obtain ⟨routed, hrouted⟩ :=
    source.simultaneousPRoutingEquiv_apply_pureLeft A u
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, Basis26.Source.simultaneousOriginalPIndex,
    Basis26.Source.simultaneousStaticLiveEquiv_apply_originalResidualIndex,
    Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_p, hrouted]
  rcases routed with gamma | gammaBar
  · change
      (Finsupp.single
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr gamma))))) a)
        (Sum.inl (source.qDeltaStaticIndex A delta)) = 0
    simp [Basis26.Source.qDeltaStaticIndex,
      Basis26.Source.privateQStaticIndex, cleanKStaticPrivateQIndex,
      cleanKStaticDeltaTailQIndex]
  · change
      (Finsupp.single
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr gammaBar)))) a)
        (Sum.inl (source.qDeltaStaticIndex A delta)) = 0
    simp [Basis26.Source.qDeltaStaticIndex,
      Basis26.Source.privateQStaticIndex, cleanKStaticPrivateQIndex,
      cleanKStaticDeltaTailQIndex]

/-- A pure-left P atom has zero P-Delta coefficient. -/
theorem Basis26.Source.pureLeftAtom_pDelta_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A)
    (a : F2) (delta : Fin source.deltaTailCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (source.simultaneousOriginalPIndex A (Sum.inr u)) a)
        (Sum.inl (source.pDeltaStaticIndex A delta)) = 0 := by
  obtain ⟨routed, hrouted⟩ :=
    source.simultaneousPRoutingEquiv_apply_pureLeft A u
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, Basis26.Source.simultaneousOriginalPIndex,
    Basis26.Source.simultaneousStaticLiveEquiv_apply_originalResidualIndex,
    Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_p, hrouted]
  rcases routed with gamma | gammaBar
  · change
      (Finsupp.single
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr gamma))))) a)
        (Sum.inl (source.pDeltaStaticIndex A delta)) = 0
    simp [Basis26.Source.pDeltaStaticIndex,
      Basis26.Source.privatePStaticIndex, cleanKStaticPrivatePIndex,
      cleanKStaticDeltaTailPIndex]
  · change
      (Finsupp.single
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr gammaBar)))) a)
        (Sum.inl (source.pDeltaStaticIndex A delta)) = 0
    simp [Basis26.Source.pDeltaStaticIndex,
      Basis26.Source.privatePStaticIndex, cleanKStaticPrivatePIndex,
      cleanKStaticDeltaTailPIndex]

/-- The tied Q-Omega2 atom in an A₁₁ generator has zero Q-Delta coefficient. -/
theorem Basis26.Source.qOmegaTwoAtom_qDelta_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) (omega : source.finePartition.omega2)
    (a : F2) (delta : Fin source.deltaTailCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (source.simultaneousOriginalQIndex A
            (Sum.inl (Sum.inr (Sum.inr omega)))) a)
        (Sum.inl (source.qDeltaStaticIndex A delta)) = 0 := by
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, Basis26.Source.simultaneousOriginalQIndex,
    Basis26.Source.simultaneousStaticLiveEquiv_apply_originalResidualIndex]
  obtain ⟨routed, hrouted⟩ :=
    source.simultaneousResidualRoutingEquiv_apply_qOmega2 A omega
  rw [Basis26.Source.simultaneousRoutedResidualIndex, hrouted]
  simp [Basis26.Source.qDeltaStaticIndex,
    Basis26.Source.privateQStaticIndex, cleanKStaticPrivateQIndex,
    cleanKStaticDeltaTailQIndex, Eq29.routedResidualAtomEquiv,
    Eq29.staticPqAyzSwap]

/-- The tied Q-Omega2 atom in an A₁₁ generator has zero P-Delta coefficient. -/
theorem Basis26.Source.qOmegaTwoAtom_pDelta_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) (omega : source.finePartition.omega2)
    (a : F2) (delta : Fin source.deltaTailCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (source.simultaneousOriginalQIndex A
            (Sum.inl (Sum.inr (Sum.inr omega)))) a)
        (Sum.inl (source.pDeltaStaticIndex A delta)) = 0 := by
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, Basis26.Source.simultaneousOriginalQIndex,
    Basis26.Source.simultaneousStaticLiveEquiv_apply_originalResidualIndex]
  obtain ⟨routed, hrouted⟩ :=
    source.simultaneousResidualRoutingEquiv_apply_qOmega2 A omega
  rw [Basis26.Source.simultaneousRoutedResidualIndex, hrouted]
  simp [Basis26.Source.pDeltaStaticIndex,
    Basis26.Source.privatePStaticIndex, cleanKStaticPrivatePIndex,
    cleanKStaticDeltaTailPIndex, Eq29.routedResidualAtomEquiv,
    Eq29.staticPqAyzSwap]

/-- A pure-right atom in an A₁₁ generator has zero Q-Delta coefficient. -/
theorem Basis26.Source.pureRightAtom_qDelta_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A)
    (a : F2) (delta : Fin source.deltaTailCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (source.simultaneousOriginalQIndex A (Sum.inr w)) a)
        (Sum.inl (source.qDeltaStaticIndex A delta)) = 0 := by
  obtain ⟨routed, hrouted⟩ :=
    source.simultaneousQRoutingEquiv_apply_pureRight A w
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, Basis26.Source.simultaneousOriginalQIndex,
    Basis26.Source.simultaneousStaticLiveEquiv_apply_originalResidualIndex,
    Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_q, hrouted]
  simp [Basis26.Source.qDeltaStaticIndex,
    Basis26.Source.privateQStaticIndex, cleanKStaticPrivateQIndex,
    cleanKStaticDeltaTailQIndex, Eq29.routedResidualAtomEquiv,
    Eq29.staticPqAyzSwap]

end Grassmann.Pseudorandom
