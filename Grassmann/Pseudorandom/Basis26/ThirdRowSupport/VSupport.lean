import Grassmann.Pseudorandom.Basis26.ThirdRowSupport.PsiSupport
import Grassmann.Pseudorandom.Basis26.ThirdRowSupport.DeltaAxes

/-!
# Third-row support away from the `v` block

Display (26) in §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), gives `M₃x = g, r(3), a, p+q, u, w`: the interactive-core variable
`v` (the form-(18) variables common to `M₁` and `M₂`) does not occur.  This file proves the
corresponding coefficient statement: every vector of the third rowspace has zero basis-(26)
coordinate on the *static* `v` block, one of the blocks held fixed in the §7 Fourier expansion
(`Basis26.Source.basis26ThirdRowV_eq_zero`). The analogous statement for the `Ψ₇b` block is
`Basis26.Source.basis26ThirdRowPsi_eq_zero`.

The proof checks each atom (basis vector) of the `M₃` block of the ambient basis.  For the
pure-left (`u`) atoms, the Step-3 ambient map `fineA11AmbientShear` is the identity
(`FinePartition.A11.AmbientShear.fineA11AmbientShear_apply`; Step 3 of §5.5
changes only the `u` basis, recorded separately by `finalPureLeftBasis`), so they acquire no
`v` component.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The index of the `j`-th coordinate of the static `v` block among the static coordinates of
the simultaneous basis (the basis change applying the same matrix to the matched `p` and `q`
bases). -/
def Basis26.Source.vStaticIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (j : Fin (NormalForm.BlockCounts.coreIntersectionCount A)) :
    source.simultaneousStaticIndex A :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))))))

/-! ## The P- and Q-copy residual atoms never land in the `v` block -/

/-- The residual renaming `Eq29.routedResidualAtomEquiv` never sends a P-copy source atom to
the static `v` block. -/
theorem Basis26.routedPrivateSource_ne_staticV
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1
      omega2 : ℕ)
    (p : Basis26.RoutedPrivateSourceIndex gamma gammaBar psi7a d0Right
      delta1 deltaTail omega1 omega2)
    (j : Fin v) :
    Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b psi7a
        d0Right delta1 deltaTail omega1 omega2
        (Basis26.routedPrivateSource p) ≠
      Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inr j)))))))) := by
  rcases p with ((p0 | p0pp) |
      (((deltaOne | deltaTail) | omegaOne) | omegaTwo)) | (gamma | gammaBar) <;>
    simp [Basis26.routedPrivateSource, Eq29.routedResidualAtomEquiv]

/-- The residual renaming `Eq29.routedResidualAtomEquiv` never sends a Q-copy source atom to
the static `v` block. -/
theorem Basis26.routedQSource_ne_staticV
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1
      omega2 : ℕ)
    (q : Basis26.RoutedQSourceIndex w psi7a d0Right
      delta1 deltaTail omega1 omega2)
    (j : Fin v) :
    Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b psi7a
        d0Right delta1 deltaTail omega1 omega2
        (Basis26.routedQSource q) ≠
      Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inr j)))))))) := by
  rcases q with ((q0 | q0pp) |
      (((deltaOne | deltaTail) | omegaOne) | omegaTwo)) | pureRight <;>
    simp [Basis26.routedQSource, Eq29.routedResidualAtomEquiv]

/-! ## The four atom families of the simultaneous basis -/

/-- Every atom on the matched `p` coordinates (the split `Δ₀` block and the four non-`Δ₀` blocks
of Lemma A.3, after the `A₇` change) has zero `v` coordinate. -/
theorem Basis26.Source.simultaneousStaticLiveCoordinateEquiv_single_pHead_v
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (k : source.sharedA2.a7PHeadIndex source.finePartition) (a : F2)
    (j : Fin (NormalForm.BlockCounts.coreIntersectionCount A)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.a7SimultaneousPHeadTargetIndex
              source.finePartition k))) a)
        (Sum.inl (source.vStaticIndex A j)) = 0 := by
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
  have hatom : atom ≠ Sum.inl (source.vStaticIndex A j) := by
    exact Basis26.routedPrivateSource_ne_staticV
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
    (Eq29.staticPqAyzSwap_inl_ne_static atom (source.vStaticIndex A j) hatom))

/-- Every atom on the matched `q` coordinates (the split `Δ₀` block and the four non-`Δ₀` blocks
of Lemma A.3, after the `A₇` change) has zero `v` coordinate. -/
theorem Basis26.Source.simultaneousStaticLiveCoordinateEquiv_single_qHead_v
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (k : source.sharedA2.a7QHeadIndex source.finePartition) (a : F2)
    (j : Fin (NormalForm.BlockCounts.coreIntersectionCount A)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.a7QHeadTargetIndex source.finePartition k))) a)
        (Sum.inl (source.vStaticIndex A j)) = 0 := by
  have hindex :
      Sum.inl (Sum.inl
          (source.sharedA2.a7QHeadTargetIndex source.finePartition k)) =
        source.simultaneousOriginalQIndex A (Sum.inl k) := by
    rcases k with deltaZero | nonDelta <;> rfl
  rw [hindex]
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, Basis26.Source.simultaneousOriginalQIndex]
  have hroute := source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A
    (source.sharedA2.simultaneousResidualQIndex A source.finePartition
      (Sum.inl k))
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
        (source.simultaneousQRoutingEquiv A (Sum.inl k)))
  have hatom : atom ≠ Sum.inl (source.vStaticIndex A j) := by
    exact Basis26.routedQSource_ne_staticV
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
      (source.simultaneousQRoutingEquiv A (Sum.inl k)) j
  exact Finsupp.single_eq_of_ne (Ne.symm
    (Eq29.staticPqAyzSwap_inl_ne_static atom (source.vStaticIndex A j) hatom))

/-- A pure-left atom routes to `Γ` or `Γ̄`, hence has zero `v` coordinate. -/
theorem Basis26.Source.simultaneousStaticLiveCoordinateEquiv_single_pureLeft_v
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A)
    (a : F2) (j : Fin (NormalForm.BlockCounts.coreIntersectionCount A)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (source.simultaneousOriginalPIndex A (Sum.inr u)) a)
        (Sum.inl (source.vStaticIndex A j)) = 0 := by
  obtain ⟨routed, hrouted⟩ :=
    source.simultaneousPRoutingEquiv_apply_pureLeft A u
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single,
    Basis26.Source.simultaneousOriginalPIndex,
    Basis26.Source.simultaneousStaticLiveEquiv_apply_originalResidualIndex,
    Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_p,
    hrouted]
  rcases routed with gamma | gammaBar
  · change
      (Finsupp.single
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr gamma))))) a)
        (Sum.inl (source.vStaticIndex A j)) = 0
    simp [Basis26.Source.vStaticIndex]
  · change
      (Finsupp.single
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr gammaBar)))) a)
        (Sum.inl (source.vStaticIndex A j)) = 0
    simp [Basis26.Source.vStaticIndex]

/-- A pure-right atom routes to the `w` block, hence has zero `v`
coordinate. -/
theorem Basis26.Source.simultaneousStaticLiveCoordinateEquiv_single_pureRight_v
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A)
    (a : F2) (j : Fin (NormalForm.BlockCounts.coreIntersectionCount A)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (source.simultaneousOriginalQIndex A (Sum.inr w)) a)
        (Sum.inl (source.vStaticIndex A j)) = 0 := by
  obtain ⟨routed, hrouted⟩ :=
    source.simultaneousQRoutingEquiv_apply_pureRight A w
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single,
    Basis26.Source.simultaneousOriginalQIndex,
    Basis26.Source.simultaneousStaticLiveEquiv_apply_originalResidualIndex,
    Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_q,
    hrouted]
  change
    (Finsupp.single (Sum.inl (Sum.inl (Sum.inr routed))) a)
      (Sum.inl (source.vStaticIndex A j)) = 0
  simp [Basis26.Source.vStaticIndex]

/-! ## The two kernel blocks -/

/-- A first-three-intersection kernel atom has zero `v` coordinate: it goes to the `rRows`
block. -/
theorem Basis26.Source.fullBasis26_single_firstKernel_v
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (firstKernel : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))
    (a : F2) (j : Fin (NormalForm.BlockCounts.coreIntersectionCount A)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (Sum.inl (Sum.inr firstKernel)) a)
        (Sum.inl (source.vStaticIndex A j)) = 0 := by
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
  simp [staticKernel, Basis26.Source.vStaticIndex]

/-- A fourwise-intersection kernel atom has zero `v` coordinate: it goes to the `g` block. -/
theorem Basis26.Source.fullBasis26_single_fourwiseKernel_v
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (fourwiseKernel : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
    (a : F2) (j : Fin (NormalForm.BlockCounts.coreIntersectionCount A)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (Sum.inr fourwiseKernel) a)
        (Sum.inl (source.vStaticIndex A j)) = 0 := by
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
  simp [staticKernel, Basis26.Source.vStaticIndex]

/-! ## The five ambient-basis atoms of the `M₃` block -/

/-- A P-axis atom has zero `v` coefficient after the complete basis-(26)
transform. -/
theorem Basis26.Source.fullBasis26_single_p_v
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
    (a : F2)
    (j : Fin (NormalForm.BlockCounts.coreIntersectionCount A)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single
            (Sum.inl (Sum.inl (Basis26.FullPIndex A U p))) a))
        (Sum.inl (source.vStaticIndex A j)) = 0 := by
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
      (fun u b =>
        source.simultaneousStaticLiveCoordinateEquiv_single_pureLeft_v A u b j),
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
      rw [Finsupp.embDomain_single]
      rw [Finsupp.add_apply]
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
        source.simultaneousStaticLiveCoordinateEquiv_single_pHead_v A k b j,
        zero_add]
      rw [← FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv]
      exact ih

/-- Every vector supported on the matched `q` coordinates has zero `v` coordinate. -/
theorem Basis26.Source.qHeadCoordinates_v_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (q : source.sharedA2.a7QHeadIndex source.finePartition →₀ F2)
    (j : Fin (NormalForm.BlockCounts.coreIntersectionCount A)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain
          (fun k => Sum.inl (Sum.inl
            (source.sharedA2.a7QHeadTargetIndex source.finePartition k))) q)
        (Sum.inl (source.vStaticIndex A j)) = 0 := by
  induction q using Finsupp.induction with
  | zero => simp
  | single_add k a q hk ha ih =>
      simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add,
        Finsupp.add_apply]
      rw [source.simultaneousStaticLiveCoordinateEquiv_single_qHead_v A k a j,
        ih, zero_add]

/-- A Q-axis atom has zero `v` coefficient after the complete basis-(26)
transform. -/
theorem Basis26.Source.fullBasis26_single_q_v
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
    (j : Fin (NormalForm.BlockCounts.coreIntersectionCount A)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single
            (Sum.inl (Sum.inl (Basis26.FullQIndex A U q))) a))
        (Sum.inl (source.vStaticIndex A j)) = 0 := by
  simp only [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  rw [show Finsupp.single (Basis26.FullQIndex A U q) a =
      Basis26.fullQAxisMap A U (Finsupp.single q a) by
    ext k
    simp [Basis26.fullQAxisMap]]
  rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_qAxis]
  rw [FinePartition.SevenBlockData.a7QFullCoordinateMap,
    LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
  exact source.qHeadCoordinates_v_eq_zero A
    (source.sharedA2.a7QHeadCoordinateEquiv source.finePartition
      (Finsupp.single q a)) j

/-- A pure-left atom has zero `v` coefficient after the complete basis-(26)
transform.  The Step-3 ambient map `fineA11AmbientShear` is the identity, so no `v` component
is introduced. -/
theorem Basis26.Source.fullBasis26_single_pureLeft_v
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
    (a : F2) (j : Fin (NormalForm.BlockCounts.coreIntersectionCount A)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single
            (Sum.inl (Sum.inl
              (FinePartition.FourthRowRank.pureLeftVariableIncl A U u))) a))
        (Sum.inl (source.vStaticIndex A j)) = 0 := by
  simp only [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  rw [show
    Finsupp.single (FinePartition.FourthRowRank.pureLeftVariableIncl A U u) a =
      FinePartition.A11.AmbientShear.pureLeftAxisMap A U
        (Finsupp.single u a) by
    simp [FinePartition.A11.AmbientShear.pureLeftAxisMap]]
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.Step1.step1AmbientShear_apply_pureLeftAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1YAmbientShear_apply_pureLeftAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1ZAmbientShear_apply_pureLeftAxis,
    FinePartition.A11.AmbientShear.pureLeftAxisMap,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.A11.AmbientShear.fineA11AmbientShear_apply]
  have hsim :
      source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
          (Finsupp.single
            (Basis26.PureLeft.a7Index source.sharedA2 source.finePartition u)
            a) =
        Finsupp.single
          (Basis26.PureLeft.simultaneousIndex source.sharedA2
            source.finePartition u) a := by
    rw [← Basis26.PureLeft.a7_single source.sharedA2 source.finePartition u a]
    exact Basis26.PureLeft.simultaneousA7_single source.sharedA2
      source.finePartition u a
  rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply,
    Basis26.PureLeft.matchedA2_single A hnormal hUsup,
    Basis26.PureLeft.a7_single, Finsupp.embDomain_single]
  rw [show
      (Function.Embedding.inl.trans Function.Embedding.inl)
          (Basis26.PureLeft.a7Index source.sharedA2 source.finePartition u) =
        Sum.inl (Sum.inl
          (Basis26.PureLeft.a7Index source.sharedA2
            source.finePartition u)) by rfl,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_single_old, hsim,
    Finsupp.embDomain_single]
  change source.simultaneousStaticLiveCoordinateEquiv A
      (Finsupp.single (source.simultaneousOriginalPIndex A (Sum.inr u)) a)
      (Sum.inl (source.vStaticIndex A j)) = 0
  exact source.simultaneousStaticLiveCoordinateEquiv_single_pureLeft_v A u a j

/-- A pure-right atom has zero `v` coefficient after the complete basis-(26)
transform. -/
theorem Basis26.Source.fullBasis26_single_pureRight_v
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
    (a : F2) (j : Fin (NormalForm.BlockCounts.coreIntersectionCount A)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single
            (Sum.inl (Sum.inl
              (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable
                A U w))) a))
        (Sum.inl (source.vStaticIndex A j)) = 0 := by
  simp only [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  rw [show
    Finsupp.single
        (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U w) a =
      Basis26.fullPureRightAxisMap A U (Finsupp.single w a) by
    ext k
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
        (Sum.inl (source.vStaticIndex A j)) = 0
  rw [extendFinsuppLinearEquivByTwoKernelBlocks_single_old,
    FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_pureRight,
    Finsupp.embDomain_single]
  change
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (source.simultaneousOriginalQIndex A (Sum.inr w)) a)
        (Sum.inl (source.vStaticIndex A j)) = 0
  exact source.simultaneousStaticLiveCoordinateEquiv_single_pureRight_v A w a j

/-! ## The `M₃` support statement -/

/-- **TR18-006 equation (26):** every vector of the third rowspace has
zero basis-(26) coefficient on the static `v` block.

The `v` analogue of `Basis26.Source.basis26ThirdRowPsi_eq_zero`.  The `v` ambient atom itself is
not in the `M₃` block because `Basis26.isThirdRowVariable` is false on it, and every other atom
of the `M₃` block goes to a different static block. -/
theorem Basis26.Source.basis26ThirdRowV_eq_zero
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
    (x : (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace)
    (j : Fin (NormalForm.BlockCounts.coreIntersectionCount A)) :
    (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr
        (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
        (Sum.inl (source.vStaticIndex A j)) = 0 := by
  rw [source.basis26StaticLiveOriginalAmbientBasis_repr A hnormal hUsup]
  have hxspan :
      (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ∈
        Submodule.span F2
          (NormalForm.ambientBasis A hnormal hPairDis hUsup ''
            (Set.ofPred <| Sum.elim
                (Sum.elim Basis26.isThirdRowVariable (fun _ => True))
                (fun _ => True) :
              Set ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
                  A U ⊕ Fin (Module.finrank F2
                    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
                Fin (Module.finrank F2
                  (NormalForm.Assembly.generatedFactorFourwiseIntersection A))))) :=
    Basis26.thirdRowSpace_le_span_thirdRowBlock
      A hnormal hPairDis hUsup x.property
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hxspan
  · rintro z ⟨k, hk, rfl⟩
    rw [(NormalForm.ambientBasis A hnormal hPairDis hUsup).repr_self]
    rcases k with (k | firstKernel) | fourwiseKernel
    · rcases k with a | ((v | ((p | u) | (q | w))) | (y | z))
      · rw [show
          Finsupp.single (Sum.inl (Sum.inl (Sum.inl a))) 1 =
            Finsupp.embDomain
              (Function.Embedding.inl.trans Function.Embedding.inl)
              (Basis26.fullAAxisMap A U (Finsupp.single a 1)) by
          ext index
          simp [Basis26.fullAAxisMap, Basis26.FullAIndex]]
        exact source.fullBasis26_aAxis_static_eq_zero A hnormal hUsup
          (Finsupp.single a 1) (source.vStaticIndex A j)
      · exact False.elim hk
      · exact source.fullBasis26_single_p_v A hnormal hUsup p 1 j
      · exact source.fullBasis26_single_pureLeft_v A hnormal hUsup u 1 j
      · exact source.fullBasis26_single_q_v A hnormal hUsup q 1 j
      · exact source.fullBasis26_single_pureRight_v A hnormal hUsup w 1 j
      · exact False.elim hk
      · exact False.elim hk
    · simp only [
        FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
        LinearEquiv.trans_apply,
        FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
        FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
        extendFinsuppLinearEquivByTwoKernelBlocks_single_firstKernel]
      exact source.fullBasis26_single_firstKernel_v A firstKernel 1 j
    · simp only [
        FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
        LinearEquiv.trans_apply,
        FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
        FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
        extendFinsuppLinearEquivByTwoKernelBlocks_single_fourwiseKernel]
      exact source.fullBasis26_single_fourwiseKernel_v A fourwiseKernel 1 j
  · simp
  · intro u v _ _ hu hv
    simp [map_add, hu, hv]
  · intro a v _ hv
    simp [map_smul, hv]

end Grassmann.Pseudorandom
