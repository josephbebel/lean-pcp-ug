import Grassmann.Pseudorandom.Basis26.FirstRowSupport.DeltaAtoms
import Grassmann.Pseudorandom.Basis26.SecondRowSupport.DeltaAtoms

/-!
# Second-row axes away from the `P`-`Delta` tail

In basis (26) of Khot–Minzer–Safra (*Pseudorandom sets in Grassmann graph have near-perfect
expansion*, Section 5.5), the original `Q`, pure-right and `Z` axis vectors have zero
coefficient on the simultaneous static `P` copy of `Delta_[2:m]` after the complete change of
coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- Every vector on the `Q` head has zero P-Delta coefficient. -/
theorem Basis26.Source.qHeadCoordinates_pDelta_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (q : source.sharedA2.a7QHeadIndex source.finePartition →₀ F2)
    (delta : Fin source.deltaTailCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain
          (fun j => Sum.inl (Sum.inl
            (source.sharedA2.a7QHeadTargetIndex source.finePartition j))) q)
        (Sum.inl (source.pDeltaStaticIndex A delta)) = 0 := by
  induction q using Finsupp.induction with
  | zero => simp
  | single_add j a q hj ha ih =>
      simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add,
        Finsupp.add_apply]
      rw [source.qHead_pDelta_eq_zero A j a delta, ih, zero_add]

/-- A Q-axis atom has zero P-Delta coefficient after the complete transform. -/
theorem Basis26.Source.qAxisAtom_pDelta_eq_zero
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
    (q : NormalForm.BlockCount.CoreQIndex A) (a : F2)
    (delta : Fin source.deltaTailCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single (Sum.inl (Sum.inl (Basis26.FullQIndex A U q))) a))
        (Sum.inl (source.pDeltaStaticIndex A delta)) = 0 := by
  simp only [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  rw [show Finsupp.single (Basis26.FullQIndex A U q) a =
      Basis26.fullQAxisMap A U (Finsupp.single q a) by
    ext j
    simp [Basis26.fullQAxisMap]]
  rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_qAxis]
  rw [FinePartition.SevenBlockData.a7QFullCoordinateMap,
    LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
  exact source.qHeadCoordinates_pDelta_eq_zero A
    (source.sharedA2.a7QHeadCoordinateEquiv source.finePartition
      (Finsupp.single q a)) delta

/-- A pure-right axis atom has zero private-Delta coefficient. -/
theorem Basis26.Source.pureRightAxisAtom_privateDelta_eq_zero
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
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A)
    (a : F2)
    (slot : Fin source.deltaTailCount ⊕ Fin source.deltaTailCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single
            (Sum.inl (Sum.inl
              (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable
                A U w))) a))
        (Sum.inl (source.privateDeltaStaticIndex A slot)) = 0 := by
  simp only [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  rw [show
    Finsupp.single
        (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U w) a =
      Basis26.fullPureRightAxisMap A U (Finsupp.single w a) by
    ext j
    simp [Basis26.fullPureRightAxisMap]]
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.Step1.step1AmbientShear_apply_pureRightAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1YAmbientShear_apply_pureRightAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1ZAmbientShear_apply_pureRightAxis,
    FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply, Basis26.ambientShear_apply_pureRightAxis,
    FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv_apply_pureRightAxis,
    Finsupp.mapDomain_single,
    FinePartition.SevenBlockData.a7MatchedCoordinateEquiv_single_pureRight]
  rw [Finsupp.embDomain_single,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv]
  change
    source.simultaneousStaticLiveCoordinateEquiv A
        (extendFinsuppLinearEquivByTwoKernelBlocks
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition)
          (Finsupp.single
            (Sum.inl (Sum.inl
              (source.sharedA2.pureRightA7Index source.finePartition w))) a))
        (Sum.inl (source.privateDeltaStaticIndex A slot)) = 0
  rw [extendFinsuppLinearEquivByTwoKernelBlocks_single_old,
    FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_pureRight,
    Finsupp.embDomain_single]
  change
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (source.simultaneousOriginalQIndex A (Sum.inr w)) a)
        (Sum.inl (source.privateDeltaStaticIndex A slot)) = 0
  rcases slot with delta | delta
  · exact source.pureRightAtom_pDelta_eq_zero A w a delta
  · exact source.pureRightAtom_qDelta_eq_zero A w a delta

/-- Every `Z`-coordinate vector has zero P-Delta coefficient. -/
theorem Basis26.Source.zCoordinates_pDelta_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (z : source.sharedA2.a7ZIndex source.finePartition →₀ F2)
    (delta : Fin source.deltaTailCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain
          (fun j => Sum.inl (Sum.inl
            (source.sharedA2.a7ZTargetIndex source.finePartition j))) z)
        (Sum.inl (source.pDeltaStaticIndex A delta)) = 0 := by
  induction z using Finsupp.induction with
  | zero => simp
  | single_add j a z hj ha ih =>
      simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add,
        Finsupp.add_apply]
      rw [source.zAtom_pDelta_eq_zero A j a delta, ih, zero_add]

/-- A Z-axis atom has zero P-Delta coefficient after the complete transform. -/
theorem Basis26.Source.zAxisAtom_pDelta_eq_zero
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
    (z : NormalForm.BlockCount.ZIndex A) (a : F2)
    (delta : Fin source.deltaTailCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single (Sum.inl (Sum.inl (Basis26.FullZIndex A U z))) a))
        (Sum.inl (source.pDeltaStaticIndex A delta)) = 0 := by
  simp only [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  rw [show Finsupp.single (Basis26.FullZIndex A U z) a =
      Basis26.fullZAxisMap A U (Finsupp.single z a) by
    ext j
    simp [Basis26.fullZAxisMap]]
  rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_zAxis,
    Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_add, map_add,
    Finsupp.add_apply]
  refine Basis26.Source.add_eq_zero_of_eq_zero ?_ ?_
  · rw [FinePartition.SevenBlockData.a7ZFullCoordinateMap,
      LinearMap.comp_apply, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    exact source.zCoordinates_pDelta_eq_zero A
      (source.sharedA2.a7ZCoordinateEquiv A hnormal hUsup
        source.finePartition (Finsupp.single z a)) delta
  · rw [FinePartition.SevenBlockData.a7QFullCoordinateMap,
      LinearMap.comp_apply, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    exact source.qHeadCoordinates_pDelta_eq_zero A
      (source.sharedA2.a7QHeadCoordinateEquiv source.finePartition
        (FinePartition.Step1.step1ZTailCorrection source.sharedA2
          source.finePartition (Finsupp.single z a))) delta

end Grassmann.Pseudorandom
