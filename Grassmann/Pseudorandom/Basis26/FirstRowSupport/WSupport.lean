import Grassmann.Pseudorandom.Basis26.FirstRowSupport.PrivateQSupport

/-!
# First-row support away from the pure-right `w` block

In the proof of Lemma 7.2, Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), state that `λ₁` does not depend on `q_{Ω₁∪Ω₂}` and
`w`. `Basis26.Source.firstRow_privateQ_eq_zero` is the first half; this file proves the second
(`Basis26.Source.firstRow_w_eq_zero`): every vector of `rowspan(M₁)` has zero basis-(26)
coordinate on the static pure-right `w` block (the form-(18) variables `w`, which lie in `M₂`
and `M₃` only) of the simultaneous basis, the basis in which the Lemma A.3 change of basis is
applied to the matched `p` and `q` variables at once.

This is the `M₁` analogue of `Basis26.Source.basis26ThirdRowV_eq_zero`. It is not enough that
`Basis26.isFirstRowVariable` is false at the pure-right full variable: the span induction
runs over the whole `M₁` block, so every other atom (single basis vector) must be shown to have
zero `w` coordinate. The six atom types are handled as follows:

| atom | where it is sent | lemma |
|---|---|---|
| `v` | static `v` block | `vAtom_w_eq_zero` |
| `p` | matched `P` head, routed private source | `pAxisAtom_w_eq_zero` |
| `u` | `Γ`/`Γ̄` | `pureLeftAxisAtom_w_eq_zero` |
| `y` | `y` target | `yAxisAtom_w_eq_zero` |
| first kernel | static `rRows` block | `firstKernelAtom_w_eq_zero` |
| fourwise kernel | static `g` block | `fourwiseKernelAtom_w_eq_zero` |

The "matched `P` head" is the coordinate of a matched `p` pivot (an index of the matched
`p`/`q` block of Lemma A.3). The pure-left `u` atom passes through the coordinate changes of
Lemma A.2, of Step 2 of §5.5 (the A7 changes, which split `A₇ = {z_k}` along its `p_{Δ₀}`
components) and of Step 3 (the A11 shear, which moves part of `Span(A₁₁)`, `A₁₁ = {q_j}`, into
`A₁₂`); the last section follows it through each.

Only the pure-right atom itself reaches the `w` block, and it is excluded from the `M₁` block
by `Basis26.isFirstRowVariable` (which holds precisely on `{v, p, u, y}`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The index of the `j`-th pure-right `w` coordinate in the static part of the simultaneous
basis. -/
def Basis26.Source.wStaticIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (j : Fin (NormalForm.BlockCounts.pureRightCount A)) :
    source.simultaneousStaticIndex A :=
  Sum.inl (Sum.inr j)

/-! ## The routed atoms never land in the `w` block -/

/-- The residual routing never sends a routed private-source (`P`-copy) index to the static `w`
block. -/
theorem Basis26.routedPrivateSource_ne_staticW
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1
      omega2 : ℕ)
    (p : Basis26.RoutedPrivateSourceIndex gamma gammaBar psi7a d0Right
      delta1 deltaTail omega1 omega2)
    (j : Fin w) :
    Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b psi7a
        d0Right delta1 deltaTail omega1 omega2
        (Basis26.routedPrivateSource p) ≠
      Sum.inl (Sum.inl (Sum.inr j)) := by
  rcases p with ((p0 | p0pp) |
      (((deltaOne | deltaTail) | omegaOne) | omegaTwo)) | (gamma | gammaBar) <;>
    simp [Basis26.routedPrivateSource, Eq29.routedResidualAtomEquiv]

/-! ## The `M₁` atoms -/

/-- An atom of the common `v` block (the form-(18) variables shared by `M₁` and `M₂`) has zero
`w` coefficient. -/
theorem Basis26.Source.vAtom_w_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) (a : F2)
    (j : Fin (NormalForm.BlockCounts.pureRightCount A)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.fullA7SimultaneousVIndex source.finePartition v))) a)
        (Sum.inl (source.wStaticIndex A j)) = 0 := by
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
  simp [staticV, Basis26.Source.wStaticIndex]

/-- No first-three quotient-kernel atom reaches the `w` block. -/
theorem Basis26.Source.firstKernelAtom_w_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (firstKernel : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))
    (a : F2) (j : Fin (NormalForm.BlockCounts.pureRightCount A)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (Sum.inl (Sum.inr firstKernel)) a)
        (Sum.inl (source.wStaticIndex A j)) = 0 := by
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single]
  let staticKernel : source.simultaneousStaticIndex A :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inr firstKernel))))))))
  have hroute :
      source.simultaneousStaticLiveEquiv A (Sum.inl (Sum.inr firstKernel)) =
        Sum.inl staticKernel := by
    rfl
  rw [hroute]
  simp [staticKernel, Basis26.Source.wStaticIndex]

/-- No fourwise quotient-kernel atom reaches the `w` block. -/
theorem Basis26.Source.fourwiseKernelAtom_w_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (fourwiseKernel : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
    (a : F2) (j : Fin (NormalForm.BlockCounts.pureRightCount A)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (Sum.inr fourwiseKernel) a)
        (Sum.inl (source.wStaticIndex A j)) = 0 := by
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single]
  let staticKernel : source.simultaneousStaticIndex A :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inl fourwiseKernel))))))))
  have hroute :
      source.simultaneousStaticLiveEquiv A (Sum.inr fourwiseKernel) =
        Sum.inl staticKernel := by
    rfl
  rw [hroute]
  simp [staticKernel, Basis26.Source.wStaticIndex]

/-- A pure-left `u` atom, indexed through the `P`-side original index, has zero `w`
coefficient: it routes into `Γ`/`Γ̄`. -/
theorem Basis26.Source.pureLeftAtom_w_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A)
    (a : F2) (j : Fin (NormalForm.BlockCounts.pureRightCount A)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (source.simultaneousOriginalPIndex A (Sum.inr u)) a)
        (Sum.inl (source.wStaticIndex A j)) = 0 := by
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
        (Sum.inl (source.wStaticIndex A j)) = 0
    simp [Basis26.Source.wStaticIndex]
  · change
      (Finsupp.single
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr gammaBar)))) a)
        (Sum.inl (source.wStaticIndex A j)) = 0
    simp [Basis26.Source.wStaticIndex]

/-- A matched `P`-head atom cannot reach the `w` block. -/
theorem Basis26.Source.pHead_w_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (k : source.sharedA2.a7PHeadIndex source.finePartition) (a : F2)
    (j : Fin (NormalForm.BlockCounts.pureRightCount A)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.a7SimultaneousPHeadTargetIndex
              source.finePartition k))) a)
        (Sum.inl (source.wStaticIndex A j)) = 0 := by
  rw [source.a7PHeadTarget_eq_simultaneousOriginalPIndex A]
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, Basis26.Source.simultaneousOriginalPIndex]
  have hroute := source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A
    (source.sharedA2.simultaneousResidualPIndex A source.finePartition
      (source.sharedA2.a7PHeadSimultaneousPIndex source.finePartition k))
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
          (source.sharedA2.a7PHeadSimultaneousPIndex source.finePartition k)))
  have hatom : atom ≠ Sum.inl (source.wStaticIndex A j) := by
    change atom ≠ Sum.inl (Sum.inl (Sum.inr j))
    exact Basis26.routedPrivateSource_ne_staticW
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
        (source.sharedA2.a7PHeadSimultaneousPIndex source.finePartition k)) j
  exact Finsupp.single_eq_of_ne (Ne.symm
    (Eq29.staticPqAyzSwap_inl_ne_static atom
      (source.wStaticIndex A j) hatom))

/-- An arbitrary coordinate vector on the matched `p` block has zero static `w`
coordinate. -/
theorem Basis26.Source.a7PFullCoordinateMap_w_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (p : NormalForm.BlockCount.CoreP A)
    (j : Fin (NormalForm.BlockCounts.pureRightCount A)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv A
          source.finePartition
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (source.sharedA2.a7PFullCoordinateMap source.finePartition p)))
        (Sum.inl (source.wStaticIndex A j)) = 0 := by
  rw [FinePartition.SevenBlockData.a7PFullCoordinateMap,
    LinearMap.comp_apply]
  generalize
    source.sharedA2.a7PHeadCoordinateEquiv source.finePartition p = head
  induction head using Finsupp.induction with
  | zero => simp
  | single_add k a head hk ha ih =>
      simp only [map_add, Finsupp.embDomain_add]
      rw [show
        (Finsupp.lmapDomain F2 F2
            (source.sharedA2.a7PHeadTargetIndex source.finePartition))
            (Finsupp.single k a) =
          Finsupp.single
            (source.sharedA2.a7PHeadTargetIndex source.finePartition k) a by
        simp]
      have hatom :
          source.simultaneousStaticLiveCoordinateEquiv A
              (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv A
                source.finePartition
                (Finsupp.embDomain
                  (Function.Embedding.inl.trans Function.Embedding.inl)
                  (Finsupp.single
                    (source.sharedA2.a7PHeadTargetIndex
                      source.finePartition k) a)))
              (Sum.inl (source.wStaticIndex A j)) = 0 := by
        rw [Finsupp.embDomain_single]
        change
          source.simultaneousStaticLiveCoordinateEquiv A
              (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv A
                source.finePartition
                (Finsupp.single (Sum.inl (Sum.inl
                  (source.sharedA2.a7PHeadTargetIndex
                    source.finePartition k))) a))
              (Sum.inl (source.wStaticIndex A j)) = 0
        rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old,
          FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_pHead,
          Finsupp.embDomain_single]
        exact source.pHead_w_eq_zero A k a j
      simp only [Finsupp.add_apply]
      rw [hatom, ih, zero_add]

/-- An original `P`-axis atom has zero `w` coefficient. -/
theorem Basis26.Source.pAxisAtom_w_eq_zero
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
    (p : NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A)
    (a : F2) (j : Fin (NormalForm.BlockCounts.pureRightCount A)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single (Sum.inl (Sum.inl (Basis26.FullPIndex A U p))) a))
        (Sum.inl (source.wStaticIndex A j)) = 0 := by
  simp only [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  rw [show Finsupp.single (Basis26.FullPIndex A U p) a =
      Basis26.fullPAxisMap A U (Finsupp.single p a) by
    ext k
    simp [Basis26.fullPAxisMap]]
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_pAxis,
    Finsupp.embDomain_add, map_add, map_add, Finsupp.add_apply,
    Basis26.Source.a7PureLeftFullCoordinateMap_apply_eq_zero source _ _
      (fun u b => source.pureLeftAtom_w_eq_zero A u b j),
    add_zero]
  rw [FinePartition.SevenBlockData.a7PFullCoordinateMap]
  simp only [LinearMap.comp_apply]
  generalize source.sharedA2.a7PHeadCoordinateEquiv source.finePartition
      (Finsupp.single p a) = head
  induction head using Finsupp.induction with
  | zero => simp
  | single_add k b head hk hb ih =>
      simp only [map_add, Finsupp.embDomain_add]
      rw [show
        (Finsupp.lmapDomain F2 F2
            (source.sharedA2.a7PHeadTargetIndex source.finePartition))
            (Finsupp.single k b) =
          Finsupp.single
            (source.sharedA2.a7PHeadTargetIndex source.finePartition k) b by
        simp]
      rw [Finsupp.embDomain_single, Finsupp.add_apply]
      rw [
        FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
        show
          (Function.Embedding.inl.trans Function.Embedding.inl)
              (source.sharedA2.a7PHeadTargetIndex source.finePartition k) =
            Sum.inl (Sum.inl
              (source.sharedA2.a7PHeadTargetIndex source.finePartition k)) by
          rfl,
        extendFinsuppLinearEquivByTwoKernelBlocks_single_old,
        FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_pHead,
        Finsupp.embDomain_single,
        show
          (Function.Embedding.inl.trans Function.Embedding.inl)
              (source.sharedA2.a7SimultaneousPHeadTargetIndex
                source.finePartition k) =
            Sum.inl (Sum.inl
              (source.sharedA2.a7SimultaneousPHeadTargetIndex
                source.finePartition k)) by
          rfl,
        source.pHead_w_eq_zero A k b j,
        zero_add]
      rw [← FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv]
      exact ih

/-- An original `Y`-axis atom has zero `w` coefficient. -/
theorem Basis26.Source.yAxisAtom_w_eq_zero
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
    (y : NormalForm.BlockCount.YIndex A) (a : F2)
    (j : Fin (NormalForm.BlockCounts.pureRightCount A)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single (Sum.inl (Sum.inl (Basis26.FullYIndex A U y))) a))
        (Sum.inl (source.wStaticIndex A j)) = 0 := by
  simp only [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  rw [show Finsupp.single (Basis26.FullYIndex A U y) a =
      Basis26.fullYAxisMap A U (Finsupp.single y a) by
    ext k
    simp [Basis26.fullYAxisMap]]
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.Step1.step1AmbientShear_apply_yAxis,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  let pCorrection : NormalForm.BlockCount.CoreP A :=
    FinePartition.Step1.step1YSupportedCorrection source.sharedA2
      source.finePartition
      (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
        (Basis26.fullYAxisMap A U (Finsupp.single y a)))
  have hshearY :
      FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
            source.finePartition)
          (Basis26.fullYAxisMap A U (Finsupp.single y a)) =
        Basis26.fullYAxisMap A U (Finsupp.single y a) +
          Basis26.fullPAxisMap A U pCorrection := by
    change
      Basis26.fullYAxisMap A U (Finsupp.single y a) +
          FinePartition.Step1.corePAxisMap A U pCorrection =
        Basis26.fullYAxisMap A U (Finsupp.single y a) +
          Basis26.fullPAxisMap A U pCorrection
    rfl
  have hshear :
      FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
            source.finePartition)
          (FinePartition.Step1.step1YAmbientShear A U
            (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
              source.finePartition)
            (Basis26.fullYAxisMap A U (Finsupp.single y a))) =
        Basis26.fullYAxisMap A U (Finsupp.single y a) +
          Basis26.fullPAxisMap A U pCorrection := by
    rw [hshearY, map_add,
      FinePartition.Step1.step1ZAmbientShear_apply_yAxis,
      FinePartition.Step1.step1ZAmbientShear_apply_pAxis]
  rw [hshear]
  simp only [map_add, Finsupp.embDomain_add, Finsupp.add_apply]
  have hpCorrection_w :
      source.simultaneousStaticLiveCoordinateEquiv A
          (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv A
            source.finePartition
            (Finsupp.embDomain
              (Function.Embedding.inl.trans Function.Embedding.inl)
              (source.sharedA2.postStep1Basis26CoordinateEquiv
                A hnormal hUsup source.finePartition
                (Basis26.fullPAxisMap A U pCorrection))))
          (Sum.inl (source.wStaticIndex A j)) = 0 := by
    rw [FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv_apply_pAxis]
    exact source.a7PFullCoordinateMap_w_eq_zero A pCorrection j
  rw [hpCorrection_w, add_zero]
  rw [FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply, Basis26.ambientShear_apply_yAxis,
    FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv_apply_yAxis,
    FinePartition.SevenBlockData.a2YCoordinateMap_eq]
  simp only [LinearMap.comp_apply]
  generalize (source.sharedA2.yCoordinateBasis A hnormal hUsup).repr
      (Finsupp.single y a) = head
  induction head using Finsupp.induction with
  | zero => simp
  | single_add k b head hk hb ih =>
      simp only [map_add, Finsupp.mapDomain_add, Finsupp.embDomain_add]
      rw [show
        (Finsupp.lmapDomain F2 F2 source.sharedA2.a2YTargetIndex)
            (Finsupp.single k b) =
          Finsupp.single (source.sharedA2.a2YTargetIndex k) b by simp]
      rw [Finsupp.mapDomain_single,
        FinePartition.SevenBlockData.a7MatchedCoordinateEquiv_single_yTarget,
        Finsupp.embDomain_single, Finsupp.add_apply]
      rw [
        FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
        show
          (Function.Embedding.inl.trans Function.Embedding.inl)
              (source.sharedA2.a7YTargetIndex source.finePartition k) =
            Sum.inl (Sum.inl
              (source.sharedA2.a7YTargetIndex source.finePartition k)) by
          rfl,
        extendFinsuppLinearEquivByTwoKernelBlocks_single_old,
        FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_yTarget,
        Finsupp.embDomain_single]
      rw [show
        (Function.Embedding.inl.trans Function.Embedding.inl)
            (source.sharedA2.a7SimultaneousYTargetIndex
              source.finePartition k) =
          Sum.inl (Sum.inl
            (source.sharedA2.a7SimultaneousYTargetIndex
              source.finePartition k)) by rfl]
      have hy :
          source.simultaneousStaticLiveCoordinateEquiv A
              (Finsupp.single
                (Sum.inl (Sum.inl
                  (source.sharedA2.a7SimultaneousYTargetIndex
                    source.finePartition k))) b)
              (Sum.inl (source.wStaticIndex A j)) = 0 := by
        have hroute := source.simultaneousStaticLiveEquiv_apply_yTarget A k
        rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
          Finsupp.domLCongr_single, hroute]
        simp [Basis26.Source.wStaticIndex]
      rw [hy, zero_add]
      rw [← FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv]
      exact ih

/-! ## The pure-left axis atom through the A11 shear -/

/-- The static `w` coordinate `j` of a form-(18) coefficient vector after the Lemma A.2 and both
A7 (Step 2) coordinate changes, before the A11 shear of Step 3; the `w` analogue of
`Basis26.Source.privateStaticReadout`. -/
noncomputable def Basis26.Source.wStaticReadout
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
    (j : Fin (NormalForm.BlockCounts.pureRightCount A)) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
      F2) →ₗ[F2] F2 :=
  (Finsupp.lapply (Sum.inl (source.wStaticIndex A j))).comp
    ((source.simultaneousStaticLiveCoordinateEquiv A).toLinearMap.comp
      ((Finsupp.lmapDomain F2 F2
        (Function.Embedding.inl.trans Function.Embedding.inl)).comp
        ((source.sharedA2.fullA7SimultaneousCoordinateEquiv
          source.finePartition).toLinearMap.comp
          (source.sharedA2.fullA7CoordinateEquiv
            A hnormal hUsup source.finePartition).toLinearMap)))

/-- A pure-left coefficient vector has zero `w` readout before the A11 shear. -/
theorem Basis26.Source.pureLeftAxis_w_eq_zero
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
    (x : FinePartition.FourthRowRank.PureLeftCoeff A)
    (j : Fin (NormalForm.BlockCounts.pureRightCount A)) :
    source.wStaticReadout A hnormal hUsup j
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A U x) = 0 := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add u a x hu ha ih =>
      simp only [map_add]
      rw [ih, add_eq_zero_iff_eq_neg]
      rw [Basis26.Source.wStaticReadout]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Finsupp.lmapDomain_apply]
      rw [FinePartition.A11.AmbientShear.pureLeftAxisMap,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        FinePartition.SevenBlockData.fullA7CoordinateEquiv,
        LinearEquiv.trans_apply,
        Basis26.PureLeft.matchedA2_single A hnormal hUsup,
        Basis26.PureLeft.simultaneousA7_single, Finsupp.mapDomain_single]
      change source.simultaneousStaticLiveCoordinateEquiv A
          (Finsupp.single (source.simultaneousOriginalPIndex A (Sum.inr u)) a)
          (Sum.inl (source.wStaticIndex A j)) = -0
      rw [source.pureLeftAtom_w_eq_zero A u a j, neg_zero]

/-- The full A11 shear of a pure-left vector has zero `w` readout. -/
theorem Basis26.Source.shearedPureLeft_w_eq_zero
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
    (x : FinePartition.FourthRowRank.PureLeftCoeff A)
    (j : Fin (NormalForm.BlockCounts.pureRightCount A)) :
    source.wStaticReadout A hnormal hUsup j
        (FinePartition.A11.AmbientShear.fineA11AmbientShear A
          source.finePartition
          (FinePartition.A11.AmbientShear.pureLeftAxisMap A U x)) = 0 := by
  rw [FinePartition.A11.AmbientShear.fineA11AmbientShear_apply,
    source.pureLeftAxis_w_eq_zero A hnormal hUsup]

/-- A pure-left atom has zero `w` coefficient after the full basis-(26) transform. -/
theorem Basis26.Source.pureLeftAxisAtom_w_eq_zero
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
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A)
    (a : F2) (j : Fin (NormalForm.BlockCounts.pureRightCount A)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single
            (Sum.inl (Sum.inl
              (FinePartition.FourthRowRank.pureLeftVariableIncl A U u))) a))
        (Sum.inl (source.wStaticIndex A j)) = 0 := by
  simp only [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply]
  rw [show
    Finsupp.single (FinePartition.FourthRowRank.pureLeftVariableIncl A U u) a =
      FinePartition.A11.AmbientShear.pureLeftAxisMap A U
        (Finsupp.single u a) by
    rw [FinePartition.A11.AmbientShear.pureLeftAxisMap,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]]
  rw [
    FinePartition.Step1.step1AmbientShear_apply_pureLeftAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1YAmbientShear_apply_pureLeftAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1ZAmbientShear_apply_pureLeftAxis,
    FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.A11.AmbientShear.pureLeftAxisMap,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  let y := source.sharedA2.fullA7CoordinateEquiv
    A hnormal hUsup source.finePartition
    (FinePartition.A11.AmbientShear.fineA11AmbientShear A source.finePartition
      (Finsupp.single (FinePartition.FourthRowRank.pureLeftVariableIncl A U u) a))
  change source.simultaneousStaticLiveCoordinateEquiv A
      (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv
        A source.finePartition
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl) y))
      (Sum.inl (source.wStaticIndex A j)) = 0
  have hrefine :
      source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv
          A source.finePartition
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl) y) =
        Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv
            source.finePartition y) := by
    induction y using Finsupp.induction with
    | zero => simp
    | single_add k b y hk hb ih =>
        simp only [Finsupp.embDomain_add, map_add]
        rw [ih, Finsupp.embDomain_single]
        rw [show
          (Function.Embedding.inl.trans Function.Embedding.inl) k =
            Sum.inl (Sum.inl k) by rfl]
        rw [
          FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  rw [hrefine, Finsupp.embDomain_eq_mapDomain]
  have hs := source.shearedPureLeft_w_eq_zero
    A hnormal hUsup (Finsupp.single u a) j
  rw [Basis26.Source.wStaticReadout] at hs
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply] at hs
  rw [FinePartition.A11.AmbientShear.pureLeftAxisMap,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at hs
  exact hs

/-! ## The `M₁` support statement -/

/-- TR18-006, proof of Lemma 7.2 ("λ₁ does not depend on ... `w`"), second half.
Every vector of M₁'s rowspace has zero basis-(26) coordinate on the simultaneous static
pure-right `w` block. -/
theorem Basis26.Source.firstRow_w_eq_zero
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
    (x : (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace)
    (j : Fin (NormalForm.BlockCounts.pureRightCount A)) :
    (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr
        (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
        (Sum.inl (source.wStaticIndex A j)) = 0 := by
  rw [source.basis26StaticLiveOriginalAmbientBasis_repr A hnormal hUsup]
  have hxspan :
      (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ∈
        Submodule.span F2
          (NormalForm.ambientBasis A hnormal hPairDis hUsup ''
            (Set.ofPred <| Sum.elim
                (Sum.elim Basis26.isFirstRowVariable (fun _ => True))
                (fun _ => True) :
              Set ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
                  A U ⊕ Fin (Module.finrank F2
                    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
                Fin (Module.finrank F2
                  (NormalForm.Assembly.generatedFactorFourwiseIntersection A))))) :=
    Basis26.firstRowSpace_le_span_firstRowBlock
      A hnormal hPairDis hUsup x.property
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hxspan
  · rintro z ⟨k, hk, rfl⟩
    rw [(NormalForm.ambientBasis A hnormal hPairDis hUsup).repr_self]
    rcases k with (k | firstKernel) | fourwiseKernel
    · rcases k with a | ((v | ((p | u) | (q | w))) | (y | z))
      · exact False.elim hk
      · simp only [
          FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
          LinearEquiv.trans_apply,
          FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
        rw [show Sum.inr (Sum.inl (Sum.inl v)) = Basis26.FullVIndex A U v by rfl]
        rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_single_v]
        rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv_single_v]
        exact source.vAtom_w_eq_zero A v 1 j
      · exact source.pAxisAtom_w_eq_zero A hnormal hUsup p 1 j
      · exact source.pureLeftAxisAtom_w_eq_zero A hnormal hUsup u 1 j
      · exact False.elim hk
      · exact False.elim hk
      · exact source.yAxisAtom_w_eq_zero A hnormal hUsup y 1 j
      · exact False.elim hk
    · simp only [
        FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
        LinearEquiv.trans_apply,
        FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
        FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
        extendFinsuppLinearEquivByTwoKernelBlocks_single_firstKernel]
      exact source.firstKernelAtom_w_eq_zero A firstKernel 1 j
    · simp only [
        FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
        LinearEquiv.trans_apply,
        FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
        FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
        extendFinsuppLinearEquivByTwoKernelBlocks_single_fourwiseKernel]
      exact source.fourwiseKernelAtom_w_eq_zero A fourwiseKernel 1 j
  · simp
  · intro u v _ _ hu hv
    simp [map_add, hu, hv]
  · intro a v _ hv
    simp [map_smul, hv]

end Grassmann.Pseudorandom
