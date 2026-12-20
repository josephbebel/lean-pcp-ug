import Grassmann.Pseudorandom.Basis26.StaticLive
import Grassmann.Pseudorandom.Basis26.FourthRow.CoefficientCoordinates
import Grassmann.Pseudorandom.Basis26.FourthRow.PhysicalCoordinates
import Grassmann.Pseudorandom.Basis26.KernelBlockExtension

/-!
# Fourth-row coordinates in the simultaneous basis

Part of §7 of Khot–Minzer–Safra, "Pseudorandom sets in Grassmann graph have near-perfect
expansion" (ECCC TR18-006), for the factor `λ₄` of equation (29). The coefficient-space
construction of the fourth row uses the same Lemma A.2 lifts, A7 graph (the Step 2 map
`z_{Ψ₇} → p_{Δ₀}` of §5.5) and fine partition (Lemma A.3) as the simultaneous basis (26), the
basis in which the Lemma A.3 change is applied to the matched `p` and `q` variables at once.
This file proves that the live coordinates of basis (26) (those on the Fourier variables
`K₁ … K₄`), restricted to the row space `Basis26.PhysicalRowSpace A 3` of the fourth factor map,
equal the coefficient live map `Basis26.Source.fourthCoefficientLiveMap` composed with the
quotient map `Basis26.FourthRow.physicalToCoefficient` to the form-(18) coefficient submodule
(`Basis26.Source.fourthRowLiveCoordinates_eq_coefficientMap`). So the live map of the fourth
row is a restriction of the coordinate map of basis (26) itself, and not only some map with the
same range.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- For a vector `x` of the fourth row space, the full-variable block of its coordinates in the
ambient basis `NormalForm.ambientBasis` is its form-(18) coefficient vector
`Basis26.FourthRow.physicalToCoefficient x`, taken after the two Section 5.1 quotients. -/
theorem Basis26.FourthRow.physical_fullVariableCoordinates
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
    (x : Basis26.PhysicalRowSpace A 3) :
    ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
        ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
          ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr x.1)).1).1 =
      (Basis26.FourthRow.physicalToCoefficient
        A hnormal hPairDis hUsup x).1 := by
  ext j
  rw [Finsupp.fst_sumFinsuppLEquivProdFinsupp,
    Finsupp.fst_sumFinsuppLEquivProdFinsupp]
  exact Basis26.FourthRow.physical_coefficientCoordinate
    A hnormal hUsup x j

/-- On a live coordinate of basis (26), the two quotient-kernel blocks of an
ambient coordinate vector make no contribution.  Only its full-variable block
passes through the Lemma A.2 / Lemma A.3 / A7 / A11 coordinate change. -/
theorem Basis26.Source.simultaneousLive_ignoresKernelBlocks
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
    (coords :
      (((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) →₀ F2))
    (live : source.simultaneousLiveIndex) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition coords) (Sum.inr live) =
      source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
            (source.sharedA2.fullBasis26CoordinateEquiv
              A hnormal hUsup source.finePartition
              ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
                ((Finsupp.sumFinsuppLEquivProdFinsupp F2 coords).1)).1)))
        (Sum.inr live) := by
  classical
  let Old := NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U
  let FirstKernel := Fin (Module.finrank F2
    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
  let FourwiseKernel := Fin (Module.finrank F2
    (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
  induction coords using Finsupp.induction with
  | zero => simp
  | single_add j a coords hj ha ih =>
      have hatom :
          source.simultaneousStaticLiveCoordinateEquiv A
              (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
                A hnormal hUsup source.finePartition (Finsupp.single j a))
              (Sum.inr live) =
            source.simultaneousStaticLiveCoordinateEquiv A
              (Finsupp.embDomain
                (Function.Embedding.inl.trans Function.Embedding.inl)
                (source.sharedA2.fullA7SimultaneousCoordinateEquiv
                  source.finePartition
                  (source.sharedA2.fullBasis26CoordinateEquiv
                    A hnormal hUsup source.finePartition
                    ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
                      ((Finsupp.sumFinsuppLEquivProdFinsupp F2
                        (Finsupp.single j a)).1)).1)))
              (Sum.inr live) := by
        rcases j with (j | firstKernel) | fourwiseKernel
        · have hproj :
              ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
                ((Finsupp.sumFinsuppLEquivProdFinsupp F2
                  (Finsupp.single (Sum.inl (Sum.inl j)) a :
                    (((Old ⊕ FirstKernel) ⊕ FourwiseKernel) →₀ F2))).1)).1 =
                Finsupp.single j a := by
            ext k
            simp only [Finsupp.fst_sumFinsuppLEquivProdFinsupp,
              Finsupp.single_apply, Sum.inl.injEq]
          rw [hproj]
          simp only [
            FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
            LinearEquiv.trans_apply,
            FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
            extendFinsuppLinearEquivByTwoKernelBlocks_single_old,
            FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
            Basis26.extendByKernelBlocks_apply_fullVariables]
        · have hproj :
              ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
                ((Finsupp.sumFinsuppLEquivProdFinsupp F2
                  (Finsupp.single (Sum.inl (Sum.inr firstKernel)) a :
                    (((Old ⊕ FirstKernel) ⊕ FourwiseKernel) →₀ F2))).1)).1 = 0 := by
            ext k
            simp only [Finsupp.fst_sumFinsuppLEquivProdFinsupp,
              Finsupp.single_apply, Sum.inl.injEq,
              Sum.inr_ne_inl, Sum.inl_ne_inr, ite_false, Finsupp.zero_apply]
          rw [hproj]
          simp only [map_zero, Finsupp.embDomain_zero, Finsupp.zero_apply]
          simp only [
            FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
            LinearEquiv.trans_apply,
            FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
            FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
            extendFinsuppLinearEquivByTwoKernelBlocks_single_firstKernel]
          exact source.simultaneousStaticLiveCoordinateEquiv_single_firstKernel_live
            A firstKernel a live
        · have hproj :
              ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
                ((Finsupp.sumFinsuppLEquivProdFinsupp F2
                  (Finsupp.single (Sum.inr fourwiseKernel) a :
                    (((Old ⊕ FirstKernel) ⊕ FourwiseKernel) →₀ F2))).1)).1 = 0 := by
            ext k
            simp only [Finsupp.fst_sumFinsuppLEquivProdFinsupp,
              Finsupp.single_apply, Sum.inr_ne_inl, Sum.inl_ne_inr,
              ite_false, Finsupp.zero_apply]
          rw [hproj]
          simp only [map_zero, Finsupp.embDomain_zero, Finsupp.zero_apply]
          simp only [
            FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
            LinearEquiv.trans_apply,
            FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
            FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
            extendFinsuppLinearEquivByTwoKernelBlocks_single_fourwiseKernel]
          exact source.simultaneousStaticLiveCoordinateEquiv_single_fourwiseKernel_live
            A fourwiseKernel a live
      simpa only [map_add, Prod.fst_add, Finsupp.embDomain_add,
        Finsupp.add_apply] using congrArg₂ (fun p q : F2 => p + q) hatom ih

/-- The live coordinates of basis (26) as a linear map on the fourth-row form-(18) coefficient
submodule: pass to the simultaneous coordinates through the Lemma A.2, matched-core and A7
coordinate changes, then read the live part. It keeps every `σ` contribution, including those
coming from the static coefficient directions of the fourth row. -/
noncomputable def Basis26.Source.fourthCoefficientLiveMap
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
    NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A hPairDis →ₗ[F2]
      Basis26.FourthRow.LiveSpace source.sharedA2 source.finePartition :=
  (Finsupp.linearEquivFunOnFinite F2 F2
      source.simultaneousLiveIndex).toLinearMap.comp
    ((Finsupp.lcomapDomain (M := F2) Sum.inr Sum.inr_injective).comp
      ((source.simultaneousStaticLiveCoordinateEquiv A).toLinearMap.comp
        ((Finsupp.lmapDomain F2 F2
          (fun j => Sum.inl (Sum.inl j))).comp
            ((source.sharedA2.fullA7SimultaneousCoordinateEquiv
              source.finePartition).toLinearMap.comp
                ((source.sharedA2.fullBasis26CoordinateEquiv
                  A hnormal hUsup source.finePartition).toLinearMap.comp
                    (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                      A hPairDis).subtype)))))

/-- The live coordinate map of basis (26), restricted to the row space of the fourth factor map,
equals `fourthCoefficientLiveMap` composed with the quotient map
`Basis26.FourthRow.physicalToCoefficient`. -/
theorem Basis26.Source.fourthRowLiveCoordinates_eq_coefficientMap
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
    (source.basis26LiveCoordinateMap A hnormal hUsup).domRestrict
        (Basis26.PhysicalRowSpace A 3) =
      (source.fourthCoefficientLiveMap A hnormal hUsup).comp
        (Basis26.FourthRow.physicalToCoefficient A hnormal hPairDis hUsup) := by
  apply LinearMap.ext
  intro x
  funext live
  change
    (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr
        x.1 (Sum.inr live) = _
  rw [source.basis26StaticLiveOriginalAmbientBasis_repr A hnormal hUsup]
  change _ = source.fourthCoefficientLiveMap A hnormal hUsup
    (Basis26.FourthRow.physicalToCoefficient A hnormal hPairDis hUsup x) live
  rw [source.simultaneousLive_ignoresKernelBlocks A hnormal hUsup]
  rw [Basis26.FourthRow.physical_fullVariableCoordinates A hnormal hUsup]
  rw [Finsupp.embDomain_eq_mapDomain]
  change source.fourthCoefficientLiveMap A hnormal hUsup
    (Basis26.FourthRow.physicalToCoefficient
      A hnormal hPairDis hUsup x) live = _
  rfl

end Grassmann.Pseudorandom
