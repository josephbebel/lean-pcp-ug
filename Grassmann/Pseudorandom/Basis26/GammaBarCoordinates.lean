import Grassmann.Pseudorandom.Basis26.SecondRowSupport.DeltaAtoms
import Grassmann.Pseudorandom.Eq30.StaticBatch.GammaBar

/-!
# GammaBar coordinates in basis (26)

This file is part of the construction of basis (26) in Appendix A of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006). It names
the `GammaBar` coordinates among the simultaneous static coordinates of basis (26)
(`Basis26.Source.gammaBarStaticIndex`) and proves that every semantic `M₂` generator outside the
pure-left `P` block (the matched `Q`-head, common-`V`, pure-right, `Z` and quotient-kernel atoms)
has zero `GammaBar` coefficient.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The index of a semantic `GammaBar` coordinate among the simultaneous static coordinates. -/
def Basis26.Source.gammaBarStaticIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (gammaBar : Fin (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)) :
    source.simultaneousStaticIndex A :=
  cleanKStaticGammaBarIndex
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A) source.deltaTailCount
    source.omega1Count source.omega2Count
    (FinePartition.FourthRowRank.fourthGamma A hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
    (NormalForm.BlockCounts.pureRightCount A) source.a7KernelCount gammaBar

/-- Every matched Q-head atom has zero `GammaBar` coefficient. -/
theorem Basis26.Source.qHead_gammaBar_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (j : source.sharedA2.a7QHeadIndex source.finePartition) (a : F2)
    (gammaBar : Fin (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.a7QHeadTargetIndex source.finePartition j))) a)
        (Sum.inl (source.gammaBarStaticIndex A gammaBar)) = 0 := by
  have hindex :
      Sum.inl (Sum.inl
          (source.sharedA2.a7QHeadTargetIndex source.finePartition j)) =
        source.simultaneousOriginalQIndex A (Sum.inl j) := by
    rcases j with deltaZero | nonDelta <;> rfl
  rw [hindex, Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, Basis26.Source.simultaneousOriginalQIndex]
  have hroute := source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A
    (source.sharedA2.simultaneousResidualQIndex A source.finePartition
      (Sum.inl j))
  rw [Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_q] at hroute
  rw [hroute]
  let routed := source.simultaneousQRoutingEquiv A (Sum.inl j)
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
      (Basis26.routedQSource routed)
  have hatom : atom ≠ Sum.inl (source.gammaBarStaticIndex A gammaBar) := by
    dsimp only [atom]
    rcases routed with ((q0 | q0pp) |
        (((deltaOne | deltaTail) | omegaOne) | omegaTwo)) | pureRight <;>
      simp [Basis26.routedQSource, Eq29.routedResidualAtomEquiv,
        Basis26.Source.gammaBarStaticIndex, cleanKStaticGammaBarIndex]
  exact Finsupp.single_eq_of_ne (Ne.symm
    (Eq29.staticPqAyzSwap_inl_ne_static atom
      (source.gammaBarStaticIndex A gammaBar) hatom))

/-- A common-V atom has zero `GammaBar` coefficient. -/
theorem Basis26.Source.vAtom_gammaBar_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) (a : F2)
    (gammaBar : Fin (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.fullA7SimultaneousVIndex source.finePartition v))) a)
        (Sum.inl (source.gammaBarStaticIndex A gammaBar)) = 0 := by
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
  simp [staticV, Basis26.Source.gammaBarStaticIndex,
    cleanKStaticGammaBarIndex]

/-- A pure-right atom has zero `GammaBar` coefficient. -/
theorem Basis26.Source.pureRightAtom_gammaBar_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A)
    (a : F2)
    (gammaBar : Fin (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (source.simultaneousOriginalQIndex A (Sum.inr w)) a)
        (Sum.inl (source.gammaBarStaticIndex A gammaBar)) = 0 := by
  obtain ⟨routed, hrouted⟩ :=
    source.simultaneousQRoutingEquiv_apply_pureRight A w
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, Basis26.Source.simultaneousOriginalQIndex,
    Basis26.Source.simultaneousStaticLiveEquiv_apply_originalResidualIndex,
    Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_q, hrouted]
  simp [Basis26.Source.gammaBarStaticIndex, cleanKStaticGammaBarIndex,
    Eq29.routedResidualAtomEquiv, Eq29.staticPqAyzSwap]

/-- Every semantic Z atom has zero `GammaBar` coefficient. -/
theorem Basis26.Source.zAtom_gammaBar_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (z : source.sharedA2.a7ZIndex source.finePartition) (a : F2)
    (gammaBar : Fin (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.a7ZTargetIndex source.finePartition z))) a)
        (Sum.inl (source.gammaBarStaticIndex A gammaBar)) = 0 := by
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single]
  rcases z with (((z1 | z3) | z5) | (z0 | z7b))
  · change (Finsupp.single (Sum.inr _) a) (Sum.inl _) = 0
    simp
  · change (Finsupp.single (Sum.inr _) a) (Sum.inl _) = 0
    simp
  · change (Finsupp.single (Sum.inr _) a) (Sum.inl _) = 0
    simp
  · change (Finsupp.single (Sum.inr _) a) (Sum.inl _) = 0
    simp
  · let staticPsi : source.simultaneousStaticIndex A := Sum.inr z7b
    change (Finsupp.single (Sum.inl staticPsi) a)
      (Sum.inl (source.gammaBarStaticIndex A gammaBar)) = 0
    simp [staticPsi, Basis26.Source.gammaBarStaticIndex,
      cleanKStaticGammaBarIndex]

/-- A first-three quotient-kernel atom has zero `GammaBar` coefficient. -/
theorem Basis26.Source.firstKernelAtom_gammaBar_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (firstKernel : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))
    (a : F2)
    (gammaBar : Fin (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (Sum.inl (Sum.inr firstKernel)) a)
        (Sum.inl (source.gammaBarStaticIndex A gammaBar)) = 0 := by
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single]
  let staticKernel : source.simultaneousStaticIndex A :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inr firstKernel))))))))
  change (Finsupp.single (Sum.inl staticKernel) a)
    (Sum.inl (source.gammaBarStaticIndex A gammaBar)) = 0
  simp [staticKernel, Basis26.Source.gammaBarStaticIndex,
    cleanKStaticGammaBarIndex]

/-- A fourwise quotient-kernel atom has zero `GammaBar` coefficient. -/
theorem Basis26.Source.fourwiseKernelAtom_gammaBar_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (fourwiseKernel : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
    (a : F2)
    (gammaBar : Fin (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (Sum.inr fourwiseKernel) a)
        (Sum.inl (source.gammaBarStaticIndex A gammaBar)) = 0 := by
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single]
  let staticKernel : source.simultaneousStaticIndex A :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inl fourwiseKernel))))))))
  change (Finsupp.single (Sum.inl staticKernel) a)
    (Sum.inl (source.gammaBarStaticIndex A gammaBar)) = 0
  simp [staticKernel, Basis26.Source.gammaBarStaticIndex,
    cleanKStaticGammaBarIndex]

/-- Every matched `Q`-head coordinate vector has zero `gammaBar` coefficient.

§5.5 Step 1 of the paper adds such a `Q`-head term to the second row's `z` readout, so the `z`
support argument uses this together with `zAtom_gammaBar_eq_zero`. -/
theorem Basis26.Source.qHeadCoordinates_gammaBar_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (q : source.sharedA2.a7QHeadIndex source.finePartition →₀ F2)
    (gammaBar : Fin (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain
          (fun j => Sum.inl (Sum.inl
            (source.sharedA2.a7QHeadTargetIndex source.finePartition j))) q)
        (Sum.inl (source.gammaBarStaticIndex A gammaBar)) = 0 := by
  induction q using Finsupp.induction with
  | zero => simp
  | single_add j a q hj ha ih =>
      simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add,
        Finsupp.add_apply]
      rw [source.qHead_gammaBar_eq_zero A j a gammaBar, ih, zero_add]

end Grassmann.Pseudorandom
