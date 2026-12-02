import Grassmann.Pseudorandom.Basis26.A11PsiSupport
import Grassmann.Pseudorandom.Basis26.FirstRowSupport.K1Support

/-!
# First-row atoms away from Psi7b

Part of the proof, for the basis-(26) construction of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006), that the rows of `M₁` have the
support displayed in (26) (§7). The P (matched `p` pivot), Y and A₁₁-sheared pure-left atoms
spanning the physical first row have zero coordinate on the static Psi7b block, the coordinates
`z_{Ψ₇b}` of the family `A₇b` of §5.5 Step 2, in the simultaneous basis (the coordinates after
the Step 2 change of `p_{Δ₀}` and its repetition on `q_{Δ₀}`). The A₁₁ shear is the Step 3
coordinate change.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- A routed P-copy residual atom never lands in the static Psi7b block. -/
theorem Basis26.routedPrivateSource_ne_staticPsi
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1
      omega2 : ℕ)
    (p : Basis26.RoutedPrivateSourceIndex gamma gammaBar psi7a d0Right
      delta1 deltaTail omega1 omega2)
    (psi : Fin psi7b) :
    Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b psi7a
        d0Right delta1 deltaTail omega1 omega2
        (Basis26.routedPrivateSource p) ≠
      Sum.inl (Sum.inr psi) := by
  rcases p with ((p0 | p0pp) |
      (((deltaOne | deltaTail) | omegaOne) | omegaTwo)) | (gamma | gammaBar) <;>
    simp [Basis26.routedPrivateSource, Eq29.routedResidualAtomEquiv]

/-- Every atom in the matched P head has zero Psi7b coordinate. -/
theorem Basis26.Source.simultaneousStaticLiveCoordinateEquiv_single_pHead_psi
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (j : source.sharedA2.a7PHeadIndex source.finePartition) (a : F2)
    (psi : Fin source.a7KernelCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.a7SimultaneousPHeadTargetIndex
              source.finePartition j))) a)
        (Sum.inl (Sum.inr psi)) = 0 := by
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
  have hatom : atom ≠ Sum.inl (Sum.inr psi) := by
    exact Basis26.routedPrivateSource_ne_staticPsi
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
        (source.sharedA2.a7PHeadSimultaneousPIndex source.finePartition j)) psi
  exact Finsupp.single_eq_of_ne (Ne.symm
    (Eq29.staticPqAyzSwap_inl_ne_static atom (Sum.inr psi) hatom))

/-- An arbitrary matched-P coordinate vector has zero static Psi7b
coordinate. -/
theorem Basis26.Source.a7PFullCoordinateMap_psi_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (p : NormalForm.BlockCount.CoreP A)
    (psi : Fin source.a7KernelCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv A
          source.finePartition
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (source.sharedA2.a7PFullCoordinateMap source.finePartition p)))
        (Sum.inl (Sum.inr psi)) = 0 := by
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
              (Sum.inl (Sum.inr psi)) = 0 := by
        rw [Finsupp.embDomain_single]
        change
          source.simultaneousStaticLiveCoordinateEquiv A
              (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv A
                source.finePartition
                (Finsupp.single (Sum.inl (Sum.inl
                  (source.sharedA2.a7PHeadTargetIndex
                    source.finePartition j))) a))
              (Sum.inl (Sum.inr psi)) = 0
        rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old,
          FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_pHead,
          Finsupp.embDomain_single]
        exact source.simultaneousStaticLiveCoordinateEquiv_single_pHead_psi
          A j a psi
      simp only [Finsupp.add_apply]
      rw [hatom, ih, zero_add]

/-- Every Lemma A.2 Y target is live, hence has zero static Psi7b coordinate. -/
theorem Basis26.Source.simultaneousStaticLiveCoordinateEquiv_single_yTarget_psi
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (j : (((Fin source.sharedA2.n1 ⊕ Fin source.sharedA2.n2) ⊕
        Fin source.sharedA2.n5) ⊕ Fin source.sharedA2.n6)) (a : F2)
    (psi : Fin source.a7KernelCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.a7SimultaneousYTargetIndex
              source.finePartition j))) a)
        (Sum.inl (Sum.inr psi)) = 0 := by
  have hroute :
      source.simultaneousStaticLiveEquiv A
          (Sum.inl (Sum.inl
            (source.sharedA2.a7SimultaneousYTargetIndex
              source.finePartition j))) =
        Sum.inr (eq29ClearedK1Target
          (sigma3 := source.sharedA2.n3) (sigma4 := source.sharedA2.n4)
          (source.a2YK1Index j)) := by
    rcases j with ((y1 | y2) | y5) | y6 <;> rfl
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, hroute]
  simp

/-- A pure-left vector has zero Psi7b readout before the A₁₁ shear. -/
theorem Basis26.Source.a7PsiCoordinate_pureLeftAxis_eq_zero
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
    (psi : Fin source.a7KernelCount) :
    source.a7PsiCoordinate A hnormal hUsup psi
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A U x) = 0 := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add u a x hu ha ih =>
      simp only [map_add]
      rw [ih, add_eq_zero_iff_eq_neg]
      rw [Basis26.Source.a7PsiCoordinate]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Finsupp.lmapDomain_apply]
      rw [FinePartition.A11.AmbientShear.pureLeftAxisMap,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv,
        LinearEquiv.trans_apply,
        Basis26.PureLeft.matchedA2_single A hnormal hUsup]
      rw [Basis26.PureLeft.simultaneousA7_single, Finsupp.mapDomain_single]
      change source.simultaneousStaticLiveCoordinateEquiv A
          (Finsupp.single (source.simultaneousOriginalPIndex A (Sum.inr u)) a)
          (Sum.inl (Sum.inr psi)) = -0
      rw [source.simultaneousStaticLiveCoordinateEquiv_single_pureLeft_psi
        A u a psi]
      simp

/-- The complete A₁₁ shear of a pure-left vector still has zero Psi7b
readout. -/
theorem Basis26.Source.a7PsiCoordinate_ambientShear_pureLeft_eq_zero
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
    (psi : Fin source.a7KernelCount) :
    source.a7PsiCoordinate A hnormal hUsup psi
        (FinePartition.A11.AmbientShear.fineA11AmbientShear A
          source.finePartition
          (FinePartition.A11.AmbientShear.pureLeftAxisMap A U x)) = 0 := by
  -- The Step-3 ambient map is the identity (`fineA11AmbientShear_apply`), so this reduces to
  -- the pure-left axis law itself.
  rw [FinePartition.A11.AmbientShear.fineA11AmbientShear_apply,
    source.a7PsiCoordinate_pureLeftAxis_eq_zero A hnormal hUsup x psi]

end Grassmann.Pseudorandom
