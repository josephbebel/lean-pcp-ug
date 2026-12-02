import Grassmann.Pseudorandom.Basis26.DeltaCoordinates
import Grassmann.Pseudorandom.Basis26.SecondRowSupport.K2Support

/-!
# Second-row atoms away from the `P`-`Delta` tail

In basis (26) of Khot–Minzer–Safra (*Pseudorandom sets in Grassmann graph have near-perfect
expansion*, Section 5.5), the `Q`, `V`, `Z`, pure-right and kernel atoms that span the second
rowspace have zero coefficient on the simultaneous static `P`-`Delta` block.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- A routed `Q` atom never lands in the `P`-`Delta` tail. -/
theorem Basis26.routedQ_ne_pDelta
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1
      omega2 : ℕ)
    (q : Basis26.RoutedQSourceIndex w psi7a d0Right delta1 deltaTail omega1
      omega2)
    (delta : Fin deltaTail) :
    Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b psi7a
        d0Right delta1 deltaTail omega1 omega2 (Basis26.routedQSource q) ≠
      Sum.inl (cleanKStaticDeltaTailPIndex g rRows v deltaTail omega1 omega2
        gamma gammaBar w psi7b delta) := by
  rcases q with ((q0 | q0pp) |
      (((deltaOne | deltaTail) | omegaOne) | omegaTwo)) | pureRight <;>
    simp [Basis26.routedQSource, Eq29.routedResidualAtomEquiv,
      cleanKStaticDeltaTailPIndex]

/-- Every matched Q-head atom has zero P-Delta coefficient. -/
theorem Basis26.Source.qHead_pDelta_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (j : source.sharedA2.a7QHeadIndex source.finePartition) (a : F2)
    (delta : Fin source.deltaTailCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.a7QHeadTargetIndex source.finePartition j))) a)
        (Sum.inl (source.pDeltaStaticIndex A delta)) = 0 := by
  have hindex :
      Sum.inl (Sum.inl
          (source.sharedA2.a7QHeadTargetIndex source.finePartition j)) =
        source.simultaneousOriginalQIndex A (Sum.inl j) := by
    rcases j with deltaZero | nonDelta <;> rfl
  rw [hindex]
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, Basis26.Source.simultaneousOriginalQIndex]
  have hroute := source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A
    (source.sharedA2.simultaneousResidualQIndex A source.finePartition
      (Sum.inl j))
  rw [Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_q] at hroute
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
      (Basis26.routedQSource
        (source.simultaneousQRoutingEquiv A (Sum.inl j)))
  have hatom : atom ≠ Sum.inl (source.pDeltaStaticIndex A delta) := by
    exact Basis26.routedQ_ne_pDelta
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
      (source.simultaneousQRoutingEquiv A (Sum.inl j)) delta
  exact Finsupp.single_eq_of_ne (Ne.symm
    (Eq29.staticPqAyzSwap_inl_ne_static atom
      (source.pDeltaStaticIndex A delta) hatom))

/-- A common-V atom has zero P-Delta coefficient. -/
theorem Basis26.Source.vAtom_pDelta_eq_zero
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
        (Sum.inl (source.pDeltaStaticIndex A delta)) = 0 := by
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
  simp [staticV, Basis26.Source.pDeltaStaticIndex,
    Basis26.Source.privatePStaticIndex, cleanKStaticPrivatePIndex,
    cleanKStaticDeltaTailPIndex]

/-- A pure-right atom has zero P-Delta coefficient. -/
theorem Basis26.Source.pureRightAtom_pDelta_eq_zero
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
        (Sum.inl (source.pDeltaStaticIndex A delta)) = 0 := by
  obtain ⟨routed, hrouted⟩ :=
    source.simultaneousQRoutingEquiv_apply_pureRight A w
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, Basis26.Source.simultaneousOriginalQIndex,
    Basis26.Source.simultaneousStaticLiveEquiv_apply_originalResidualIndex,
    Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_q, hrouted]
  simp [Basis26.Source.pDeltaStaticIndex,
    Basis26.Source.privatePStaticIndex, cleanKStaticPrivatePIndex,
    cleanKStaticDeltaTailPIndex, Eq29.routedResidualAtomEquiv,
    Eq29.staticPqAyzSwap]

/-- Every `Z` atom has zero P-Delta coefficient. -/
theorem Basis26.Source.zAtom_pDelta_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (z : source.sharedA2.a7ZIndex source.finePartition) (a : F2)
    (delta : Fin source.deltaTailCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.a7ZTargetIndex source.finePartition z))) a)
        (Sum.inl (source.pDeltaStaticIndex A delta)) = 0 := by
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single]
  rcases z with (((z1 | z3) | z5) | (z0 | z7b))
  · have hroute :
        source.simultaneousStaticLiveEquiv A
            (Sum.inl (Sum.inl
              (source.sharedA2.a7ZTargetIndex source.finePartition
                (Sum.inl (Sum.inl (Sum.inl z1)))))) =
          Sum.inr (eq29ClearedK2Target
            (sigma2 := source.sharedA2.n2) (sigma4 := source.sharedA2.n4)
            (phi6 := source.sharedA2.n6) (eq29ClearedK2_Z1 z1)) := by
      rfl
    rw [hroute]
    simp
  · have hroute :
        source.simultaneousStaticLiveEquiv A
            (Sum.inl (Sum.inl
              (source.sharedA2.a7ZTargetIndex source.finePartition
                (Sum.inl (Sum.inl (Sum.inr z3)))))) =
          Sum.inr (eq29ClearedK2Target
            (sigma2 := source.sharedA2.n2) (sigma4 := source.sharedA2.n4)
            (phi6 := source.sharedA2.n6) (eq29ClearedK2_Z3 z3)) := by
      rfl
    rw [hroute]
    simp
  · have hroute :
        source.simultaneousStaticLiveEquiv A
            (Sum.inl (Sum.inl
              (source.sharedA2.a7ZTargetIndex source.finePartition
                (Sum.inl (Sum.inr z5))))) =
          Sum.inr (eq29ClearedK2Target
            (sigma2 := source.sharedA2.n2) (sigma4 := source.sharedA2.n4)
            (phi6 := source.sharedA2.n6) (eq29ClearedK2_Z5 z5)) := by
      rfl
    rw [hroute]
    simp
  · have hroute :
        source.simultaneousStaticLiveEquiv A
            (Sum.inl (Sum.inl
              (source.sharedA2.a7ZTargetIndex source.finePartition
                (Sum.inr (Sum.inl z0))))) =
          Sum.inr (eq29ClearedK2Target
            (sigma2 := source.sharedA2.n2) (sigma4 := source.sharedA2.n4)
            (phi6 := source.sharedA2.n6) (eq29ClearedK2_Z0 z0)) := by
      rfl
    rw [hroute]
    simp
  · let staticPsi : source.simultaneousStaticIndex A := Sum.inr z7b
    have hroute :
        source.simultaneousStaticLiveEquiv A
            (Sum.inl (Sum.inl
              (source.sharedA2.a7ZTargetIndex source.finePartition
                (Sum.inr (Sum.inr z7b))))) =
          Sum.inl staticPsi := by
      rfl
    rw [hroute]
    simp [staticPsi, Basis26.Source.pDeltaStaticIndex,
      Basis26.Source.privatePStaticIndex, cleanKStaticPrivatePIndex,
      cleanKStaticDeltaTailPIndex]

end Grassmann.Pseudorandom
