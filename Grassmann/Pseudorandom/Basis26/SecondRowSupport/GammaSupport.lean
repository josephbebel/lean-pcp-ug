import Grassmann.Pseudorandom.Basis26.SecondRowSupport.GammaBarSupport

/-!
# `Γ` coordinates in basis (26), and second-row support away from them

In basis (26) of Khot–Minzer–Safra (*Pseudorandom sets in Grassmann graph have near-perfect
expansion*, ECCC TR18-006, Section 5.5), the pure-left variables `u` (those in `rowspan(M₁)` and
`rowspan(M₃)` only) split as `u_Γ`, the pivots of the family `A₁₂ = {u_i + σ(v,w) : i ∈ Γ}`, and
the remaining `u_{Γ̄}` (`Gamma`, `GammaBar` in Lean; `|u| = |Γ| + |Γ̄|` is
`FinePartition.FourthRowRank.fourthGammaSplitEquiv`).
`Basis26.Source.secondRow_gammaBar_eq_zero` treats the `Γ̄` half. This file treats the `Γ`
half: the second rowspace `rowspan(M₂)` has no pure-left component, so every vector of it has
zero coefficient on `Γ` as well (`Basis26.Source.secondRow_gamma_eq_zero`).

The `Γ` half is needed separately because Step 3 of §5.5 re-splits the pure-left pair
(`Basis26.NormalForm.semanticPureLeftPairEquivFinal`), enlarging `Γ` by the directions of
`A₁₁` that it merges into `A₁₂`. A vanishing statement for the initial `Γ̄` coordinates is
therefore not the same as one for the final `Γ̄` coordinates, unless the vector vanishes on the
whole pair. These lemmas give the `Γ` half of that vanishing for the second row; see
`MainTheorem.Eq30.avg_finalUniformPostDelta_le_finalClearedPostDelta`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The index of the `Γ` coordinate `gamma` in the simultaneous static index type. -/
def Basis26.Source.gammaStaticIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (gamma : Fin (FinePartition.FourthRowRank.fourthGamma A hPairDis)) :
    source.simultaneousStaticIndex A :=
  cleanKStaticGammaIndex
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A) source.deltaTailCount
    source.omega1Count source.omega2Count
    (FinePartition.FourthRowRank.fourthGamma A hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
    (NormalForm.BlockCounts.pureRightCount A) source.a7KernelCount gamma

/-- Every matched `q`-head atom (a basis vector at a matched `q` coordinate after the A₇ change)
has zero `Γ` coefficient. -/
theorem Basis26.Source.qHead_gamma_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (j : source.sharedA2.a7QHeadIndex source.finePartition) (a : F2)
    (gamma : Fin (FinePartition.FourthRowRank.fourthGamma A hPairDis)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.a7QHeadTargetIndex source.finePartition j))) a)
        (Sum.inl (source.gammaStaticIndex A gamma)) = 0 := by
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
  have hatom : atom ≠ Sum.inl (source.gammaStaticIndex A gamma) := by
    dsimp only [atom]
    rcases routed with ((q0 | q0pp) |
        (((deltaOne | deltaTail) | omegaOne) | omegaTwo)) | pureRight <;>
      simp [Basis26.routedQSource, Eq29.routedResidualAtomEquiv,
        Basis26.Source.gammaStaticIndex, cleanKStaticGammaIndex]
  exact Finsupp.single_eq_of_ne (Ne.symm
    (Eq29.staticPqAyzSwap_inl_ne_static atom
      (source.gammaStaticIndex A gamma) hatom))

/-- Every vector on the matched `q`-head coordinates has zero `Γ` coefficient.

The `z` clause of Step 1 of §5.5 adds such a `q`-head term to the second row's `z` readout, so
the `z` support argument needs this together with its `z` part. -/
theorem Basis26.Source.qHeadCoordinates_gamma_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (q : source.sharedA2.a7QHeadIndex source.finePartition →₀ F2)
    (gamma : Fin (FinePartition.FourthRowRank.fourthGamma A hPairDis)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain
          (fun j => Sum.inl (Sum.inl
            (source.sharedA2.a7QHeadTargetIndex source.finePartition j))) q)
        (Sum.inl (source.gammaStaticIndex A gamma)) = 0 := by
  induction q using Finsupp.induction with
  | zero => simp
  | single_add j a q hj ha ih =>
      simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add,
        Finsupp.add_apply]
      rw [source.qHead_gamma_eq_zero A j a gamma, ih, zero_add]


/-- A basis vector at a common `v` coordinate (the variables shared by `M₁` and `M₂`) has zero
`Γ` coefficient. -/
theorem Basis26.Source.vAtom_gamma_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) (a : F2)
    (gamma : Fin (FinePartition.FourthRowRank.fourthGamma A hPairDis)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.fullA7SimultaneousVIndex source.finePartition v))) a)
        (Sum.inl (source.gammaStaticIndex A gamma)) = 0 := by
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
  simp [staticV, Basis26.Source.gammaStaticIndex,
    cleanKStaticGammaIndex]

/-- A basis vector at a pure-right `w` coordinate has zero `Γ` coefficient. -/
theorem Basis26.Source.pureRightAtom_gamma_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A)
    (a : F2)
    (gamma : Fin (FinePartition.FourthRowRank.fourthGamma A hPairDis)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (source.simultaneousOriginalQIndex A (Sum.inr w)) a)
        (Sum.inl (source.gammaStaticIndex A gamma)) = 0 := by
  obtain ⟨routed, hrouted⟩ :=
    source.simultaneousQRoutingEquiv_apply_pureRight A w
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, Basis26.Source.simultaneousOriginalQIndex,
    Basis26.Source.simultaneousStaticLiveEquiv_apply_originalResidualIndex,
    Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_q, hrouted]
  simp [Basis26.Source.gammaStaticIndex, cleanKStaticGammaIndex,
    Eq29.routedResidualAtomEquiv, Eq29.staticPqAyzSwap]

/-- A basis vector at a `z` coordinate after the A₇ change has zero `Γ` coefficient. -/
theorem Basis26.Source.zAtom_gamma_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (z : source.sharedA2.a7ZIndex source.finePartition) (a : F2)
    (gamma : Fin (FinePartition.FourthRowRank.fourthGamma A hPairDis)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.a7ZTargetIndex source.finePartition z))) a)
        (Sum.inl (source.gammaStaticIndex A gamma)) = 0 := by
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
      (Sum.inl (source.gammaStaticIndex A gamma)) = 0
    simp [staticPsi, Basis26.Source.gammaStaticIndex,
      cleanKStaticGammaIndex]

/-- A basis vector of the static `generatedFactorFirstThreeIntersection` block has zero `Γ`
coefficient. -/
theorem Basis26.Source.firstKernelAtom_gamma_eq_zero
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
    (gamma : Fin (FinePartition.FourthRowRank.fourthGamma A hPairDis)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (Sum.inl (Sum.inr firstKernel)) a)
        (Sum.inl (source.gammaStaticIndex A gamma)) = 0 := by
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single]
  let staticKernel : source.simultaneousStaticIndex A :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inr firstKernel))))))))
  change (Finsupp.single (Sum.inl staticKernel) a)
    (Sum.inl (source.gammaStaticIndex A gamma)) = 0
  simp [staticKernel, Basis26.Source.gammaStaticIndex,
    cleanKStaticGammaIndex]

/-- A basis vector of the static `generatedFactorFourwiseIntersection` block has zero `Γ`
coefficient. -/
theorem Basis26.Source.fourwiseKernelAtom_gamma_eq_zero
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
    (gamma : Fin (FinePartition.FourthRowRank.fourthGamma A hPairDis)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (Sum.inr fourwiseKernel) a)
        (Sum.inl (source.gammaStaticIndex A gamma)) = 0 := by
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single]
  let staticKernel : source.simultaneousStaticIndex A :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inl fourwiseKernel))))))))
  change (Finsupp.single (Sum.inl staticKernel) a)
    (Sum.inl (source.gammaStaticIndex A gamma)) = 0
  simp [staticKernel, Basis26.Source.gammaStaticIndex,
    cleanKStaticGammaIndex]


/-- Equation (26): every vector of the second rowspace `(fourRowSpaceFactorMap A 1).rowSpace`
has zero coefficient on every simultaneous static `Γ` coordinate. -/
theorem Basis26.Source.secondRow_gamma_eq_zero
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
    (x : (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace)
    (gamma : Fin (FinePartition.FourthRowRank.fourthGamma A hPairDis)) :
    (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr
        (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
        (Sum.inl (source.gammaStaticIndex A gamma)) = 0 := by
  rw [source.basis26StaticLiveOriginalAmbientBasis_repr A hnormal hUsup]
  have hxspan :
      (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ∈
        Submodule.span F2
          (NormalForm.ambientBasis A hnormal hPairDis hUsup ''
            (Set.ofPred <| Sum.elim
                (Sum.elim Basis26.isSecondRowVariable (fun _ => True))
                (fun _ => True) :
              Set ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
                  A U ⊕ Fin (Module.finrank F2
                    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
                Fin (Module.finrank F2
                  (NormalForm.Assembly.generatedFactorFourwiseIntersection A))))) :=
    Basis26.secondRowSpace_le_span_secondRowBlock
      A hnormal hPairDis hUsup x.property
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hxspan
  · rintro z ⟨j, hj, rfl⟩
    rw [(NormalForm.ambientBasis A hnormal hPairDis hUsup).repr_self]
    rcases j with (j | firstKernel) | fourwiseKernel
    · rcases j with a | ((v | ((p | u) | (q | w))) | (y | z))
      · exact False.elim hj
      · simp only [
          FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
          LinearEquiv.trans_apply,
          FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
        rw [show Sum.inr (Sum.inl (Sum.inl v)) = Basis26.FullVIndex A U v by rfl]
        rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_single_v]
        rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv_single_v]
        exact source.vAtom_gamma_eq_zero A v 1 gamma
      · exact False.elim hj
      · exact False.elim hj
      · simp only [
          FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
          LinearEquiv.trans_apply,
          FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
        rw [show Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl q)))) =
            Basis26.FullQIndex A U q by rfl]
        rw [show Finsupp.single (Basis26.FullQIndex A U q) 1 =
            Basis26.fullQAxisMap A U (Finsupp.single q 1) by
          ext j
          simp [Basis26.fullQAxisMap]]
        rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
          Basis26.extendByKernelBlocks_apply_fullVariables,
          FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_qAxis]
        rw [FinePartition.SevenBlockData.a7QFullCoordinateMap,
          LinearMap.comp_apply, Finsupp.lmapDomain_apply,
          Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
        let qCoordinates := source.sharedA2.a7QHeadCoordinateEquiv
          source.finePartition (Finsupp.single q 1)
        change source.simultaneousStaticLiveCoordinateEquiv A
            (Finsupp.mapDomain
              (fun j => Sum.inl (Sum.inl
                (source.sharedA2.a7QHeadTargetIndex source.finePartition j)))
              qCoordinates)
            (Sum.inl (source.gammaStaticIndex A gamma)) = 0
        induction qCoordinates using Finsupp.induction with
        | zero => simp
        | single_add j a qCoordinates hj ha ih =>
            simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add,
              Finsupp.add_apply]
            rw [source.qHead_gamma_eq_zero A j a gamma, ih, zero_add]
      · simp only [
          FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
          LinearEquiv.trans_apply,
          FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
        rw [show
          Finsupp.single
              (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U w) 1 =
            Basis26.fullPureRightAxisMap A U (Finsupp.single w 1) by
          ext j
          simp [Basis26.fullPureRightAxisMap]]
        rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
          LinearEquiv.trans_apply,
          FinePartition.Step1.step1AmbientShear_apply_pureRightAxis,
          LinearEquiv.trans_apply,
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
        change source.simultaneousStaticLiveCoordinateEquiv A
            (extendFinsuppLinearEquivByTwoKernelBlocks
              (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition)
              (Finsupp.single
                (Sum.inl (Sum.inl
                  (source.sharedA2.pureRightA7Index source.finePartition w))) 1))
            (Sum.inl (source.gammaStaticIndex A gamma)) = 0
        rw [extendFinsuppLinearEquivByTwoKernelBlocks_single_old,
          FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_pureRight,
          Finsupp.embDomain_single]
        exact source.pureRightAtom_gamma_eq_zero A w 1 gamma
      · exact False.elim hj
      · simp only [
          FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
          LinearEquiv.trans_apply,
          FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
        rw [show Sum.inr (Sum.inr (Sum.inr z)) = Basis26.FullZIndex A U z by rfl]
        rw [show Finsupp.single (Basis26.FullZIndex A U z) 1 =
            Basis26.fullZAxisMap A U (Finsupp.single z 1) by
          ext j
          simp [Basis26.fullZAxisMap]]
        rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
          Basis26.extendByKernelBlocks_apply_fullVariables,
          FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_zAxis,
          Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_add, map_add,
          Finsupp.add_apply]
        refine Basis26.Source.add_eq_zero_of_eq_zero ?_ ?_
        · rw [FinePartition.SevenBlockData.a7ZFullCoordinateMap,
            LinearMap.comp_apply, Finsupp.lmapDomain_apply,
            ← Finsupp.mapDomain_comp]
          let zCoordinates := source.sharedA2.a7ZCoordinateEquiv A hnormal hUsup
            source.finePartition (Finsupp.single z 1)
          change source.simultaneousStaticLiveCoordinateEquiv A
              (Finsupp.mapDomain
                (fun j => Sum.inl (Sum.inl
                  (source.sharedA2.a7ZTargetIndex source.finePartition j)))
                zCoordinates)
              (Sum.inl (source.gammaStaticIndex A gamma)) = 0
          induction zCoordinates using Finsupp.induction with
          | zero => simp
          | single_add j a zCoordinates hj ha ih =>
              simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add,
                Finsupp.add_apply]
              rw [source.zAtom_gamma_eq_zero A j a gamma, ih, zero_add]
        · rw [FinePartition.SevenBlockData.a7QFullCoordinateMap,
            LinearMap.comp_apply, Finsupp.lmapDomain_apply,
            ← Finsupp.mapDomain_comp]
          exact source.qHeadCoordinates_gamma_eq_zero A _ gamma
    · simp only [
        FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
        LinearEquiv.trans_apply,
        FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
        FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
        extendFinsuppLinearEquivByTwoKernelBlocks_single_firstKernel]
      exact source.firstKernelAtom_gamma_eq_zero
        A firstKernel 1 gamma
    · simp only [
        FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
        LinearEquiv.trans_apply,
        FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
        FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
        extendFinsuppLinearEquivByTwoKernelBlocks_single_fourwiseKernel]
      exact source.fourwiseKernelAtom_gamma_eq_zero
        A fourwiseKernel 1 gamma
  · simp
  · intro u v _ _ hu hv
    simp [map_add, hu, hv]
  · intro a v _ hv
    simp [map_smul, hv]

end Grassmann.Pseudorandom
