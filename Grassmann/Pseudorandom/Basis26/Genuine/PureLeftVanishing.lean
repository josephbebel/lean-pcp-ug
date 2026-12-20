import Grassmann.Pseudorandom.Basis26.FirstRow.PhysicalReadout
import Grassmann.Pseudorandom.Basis26.FirstRow.PrivateStaticAtoms
import Grassmann.Pseudorandom.Basis26.FirstRow.K1PrivateAtoms

/-!
# Pure-left vanishing for the basis-(26) selected rows

This file is part of the construction of basis (26) in Appendix A of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006).

The basis-(26) atoms used as `M₁`'s selected `Qt`/`K1` rows are `p`-axis and `y`-axis vectors
of the form-(18) ambient (see `Grassmann.Pseudorandom.Basis26.FirstRow.PrivateStaticAtoms`,
`Grassmann.Pseudorandom.Basis26.FirstRow.K1Atoms` and
`Grassmann.Pseudorandom.Basis26.FirstRow.K1PrivateAtoms`). The Gamma/GammaBar readout of the
selected family reads only the pure-left form-(18) block, so all of those atoms read zero there.
This is the "atom vs. GammaBar" corner of the Kronecker law for a selected family made of
basis-(26) atoms.

The generic statement is `Basis26.finalPureLeftAmbientReadout_axisVector_eq_zero`: any embedded
full-variable vector with no pure-left coordinate has zero final Gamma/GammaBar readout. It
generalizes `Basis26.finalPureLeftAmbientReadout_ambientBasis_eq_zero`, the special case of a
single ambient basis vector.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- A form-(18) full-variable vector with no pure-left coordinate has zero
readout in the final physical Gamma/GammaBar basis. -/
theorem Basis26.finalPureLeftAmbientReadout_axisVector_eq_zero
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
    (H : Basis26.FinePartition A hPairDis)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (hx :
      ∀ pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A,
        FinePartition.Step1.step1AmbientShear A H x
          (FinePartition.FourthRowRank.pureLeftVariableIncl A U pl) = 0) :
    Basis26.finalPureLeftAmbientReadout A hnormal hUsup H
        ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl) x)) = 0 := by
  classical
  have hfull :
      (Finsupp.lcomapDomain (R := F2) (M := F2)
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (Function.Embedding.inl.trans Function.Embedding.inl).injective)
          ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr
            ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
              (Finsupp.embDomain
                (Function.Embedding.inl.trans Function.Embedding.inl) x))) = x := by
    rw [LinearEquiv.apply_symm_apply, Finsupp.embDomain_eq_mapDomain,
      Finsupp.leftInverse_lcomapDomain_mapDomain]
  have hpure :
      FinePartition.FourthRowRank.pureLeftProj A U
          (FinePartition.Step1.step1AmbientShear A H
            ((Finsupp.lcomapDomain (R := F2) (M := F2)
              (Function.Embedding.inl.trans Function.Embedding.inl)
              (Function.Embedding.inl.trans Function.Embedding.inl).injective)
                ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr
                  ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
                    (Finsupp.embDomain
                      (Function.Embedding.inl.trans Function.Embedding.inl) x))))) = 0 := by
    rw [hfull]
    ext pl
    change FinePartition.Step1.step1AmbientShear A H x
      (FinePartition.FourthRowRank.pureLeftVariableIncl A U pl) = 0
    exact hx pl
  show Basis26.physicalPureLeftReadout
      (NormalForm.step1PAmbientBasis A hnormal hUsup H) H _ = 0
  unfold Basis26.physicalPureLeftReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [NormalForm.step1PAmbientBasis_repr,
    NormalForm.lcomapDomain_step1FullAmbientCoefficientEquiv, hpure,
    map_zero, map_zero]

/-- The complete original `p` axis has no pure-left form-(18) coordinate. -/
theorem Basis26.fullPAxisMap_pureLeftVariable
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (p : NormalForm.BlockCount.CoreP A)
    (pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    Basis26.fullPAxisMap A U p
        (FinePartition.FourthRowRank.pureLeftVariableIncl A U pl) = 0 := by
  change
    (Finsupp.mapDomain (Basis26.FullPIndex A U) p)
      (FinePartition.FourthRowRank.pureLeftVariableIncl A U pl) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨pIndex, hpIndex⟩
  simp [Basis26.FullPIndex,
    FinePartition.FourthRowRank.pureLeftVariableIncl,
    NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable,
    NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl.eq_def] at hpIndex

/-- The complete original `y` axis has no pure-left form-(18) coordinate. -/
theorem Basis26.fullYAxisMap_pureLeftVariable
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (y : NormalForm.BlockCount.YIndex A →₀ F2)
    (pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    Basis26.fullYAxisMap A U y
        (FinePartition.FourthRowRank.pureLeftVariableIncl A U pl) = 0 := by
  change
    (Finsupp.mapDomain (Basis26.FullYIndex A U) y)
      (FinePartition.FourthRowRank.pureLeftVariableIncl A U pl) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨yIndex, hyIndex⟩
  simp [Basis26.FullYIndex,
    FinePartition.FourthRowRank.pureLeftVariableIncl,
    NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable] at hyIndex

/-- Every Step-1 normalised physical `p`-axis row reads zero in the final Gamma/GammaBar basis.
Here the `p`-axis vector is first pulled back through the inverse of the §5.5 Step-1 shear
`FinePartition.Step1.step1AmbientShear`. -/
theorem Basis26.finalPureLeftAmbientReadout_pAxis_eq_zero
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
    (H : Basis26.FinePartition A hPairDis)
    (p : NormalForm.BlockCount.CoreP A) :
    Basis26.finalPureLeftAmbientReadout A hnormal hUsup H
        ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            ((FinePartition.Step1.step1AmbientShear A H).symm
              (Basis26.fullPAxisMap A U p)))) = 0 := by
  refine Basis26.finalPureLeftAmbientReadout_axisVector_eq_zero A hnormal hUsup H _
    ?_
  intro pl
  rw [LinearEquiv.apply_symm_apply]
  exact Basis26.fullPAxisMap_pureLeftVariable A U p pl

/-- Every physical `y`-axis row reads zero in the final Gamma/GammaBar basis. -/
theorem Basis26.finalPureLeftAmbientReadout_yAxis_eq_zero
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
    (H : Basis26.FinePartition A hPairDis)
    (y : NormalForm.BlockCount.YIndex A →₀ F2) :
    Basis26.finalPureLeftAmbientReadout A hnormal hUsup H
        ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (Basis26.fullYAxisMap A U y))) = 0 := by
  refine Basis26.finalPureLeftAmbientReadout_axisVector_eq_zero A hnormal hUsup H _
    ?_
  intro pl
  rw [FinePartition.Step1.step1AmbientShear_apply_yAxis]
  exact Basis26.fullYAxisMap_pureLeftVariable A U y pl

/-! ### The five basis-(26) selected atoms read zero on GammaBar -/

/-- A private `P`-static atom reads zero in the final Gamma/GammaBar
basis. -/
theorem Basis26.Source.finalPureLeftAmbientReadout_privatePStaticBasis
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
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount
      source.omega1Count source.omega2Count) :
    Basis26.finalPureLeftAmbientReadout A hnormal hUsup source.finePartition
        (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup
          (Sum.inl (source.privatePStaticIndex A slot))) = 0 := by
  rw [← source.privatePStaticBasis_eq_pAxisVector A hnormal hUsup slot]
  exact Basis26.finalPureLeftAmbientReadout_pAxis_eq_zero A hnormal hUsup
    source.finePartition _

/-- A private `K1` atom reads zero in the final Gamma/GammaBar
basis. -/
theorem Basis26.Source.finalPureLeftAmbientReadout_privateK1Basis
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
    (j : ((Fin source.a7Rank ⊕ Fin source.a7ComplementCount) ⊕
      Fin source.delta1Count)) :
    Basis26.finalPureLeftAmbientReadout A hnormal hUsup source.finePartition
        (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup
          (Sum.inr (eq29ClearedK1Target
            (sigma3 := source.sharedA2.n3) (sigma4 := source.sharedA2.n4)
            (source.privateK1Index j)))) = 0 := by
  rw [← source.privateK1Basis_eq_pAxisVector A hnormal hUsup j]
  exact Basis26.finalPureLeftAmbientReadout_pAxis_eq_zero A hnormal hUsup
    source.finePartition _

/-- A `Y`-type `K1` atom reads zero in the final Gamma/GammaBar
basis. -/
theorem Basis26.Source.finalPureLeftAmbientReadout_k1YBasis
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
    (j : (((Fin source.sharedA2.n1 ⊕ Fin source.sharedA2.n2) ⊕
        Fin source.sharedA2.n5) ⊕ Fin source.sharedA2.n6)) :
    Basis26.finalPureLeftAmbientReadout A hnormal hUsup source.finePartition
        (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup
          (Sum.inr (eq29ClearedK1Target
            (sigma3 := source.sharedA2.n3) (sigma4 := source.sharedA2.n4)
            (source.a2YK1Index j)))) = 0 := by
  rw [← source.k1YBasis_eq_step1InverseYAxisVector A hnormal hUsup j]
  let y := source.sharedA2.yCoordinateBasis A hnormal hUsup j
  let pCorrection : NormalForm.BlockCount.CoreP A :=
    FinePartition.Step1.step1YSupportedCorrection source.sharedA2
      source.finePartition
      (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
        (Basis26.fullYAxisMap A U y))
  apply Basis26.finalPureLeftAmbientReadout_axisVector_eq_zero
  intro pl
  rw [LinearEquiv.apply_symm_apply]
  change
    (Basis26.fullYAxisMap A U y -
      Basis26.fullPAxisMap A U pCorrection)
        (FinePartition.FourthRowRank.pureLeftVariableIncl A U pl) = 0
  simp [Basis26.fullYAxisMap_pureLeftVariable,
    Basis26.fullPAxisMap_pureLeftVariable]

/-- The first-three-intersection static atom reads zero in the final
Gamma/GammaBar basis. -/
theorem Basis26.Source.finalPureLeftAmbientReadout_firstKernelStaticBasis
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
    (j : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) :
    Basis26.finalPureLeftAmbientReadout A hnormal hUsup source.finePartition
        (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup
          (Sum.inl (cleanKStaticRRowsIndex
            (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
            (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
            (NormalForm.BlockCounts.coreIntersectionCount A)
            source.deltaTailCount source.omega1Count source.omega2Count
            (FinePartition.FourthRowRank.fourthGamma A hPairDis)
            (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
            (NormalForm.BlockCounts.pureRightCount A) source.a7KernelCount j))) = 0 := by
  rw [← source.firstKernelStaticBasis_eq_ambientBasis A hnormal hUsup j]
  refine Basis26.finalPureLeftAmbientReadout_ambientBasis_eq_zero A hnormal hUsup
    source.finePartition _ ?_ ?_
  · intro pl
    simp
  · intro p
    simp [FinePartition.Step1.corePVariableIncl,
      NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl.eq_def]

/-- The common `v` static atom reads zero in the final Gamma/GammaBar
basis. -/
theorem Basis26.Source.finalPureLeftAmbientReadout_commonVStaticBasis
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
    (vFin : Fin (NormalForm.BlockCounts.coreIntersectionCount A)) :
    Basis26.finalPureLeftAmbientReadout A hnormal hUsup source.finePartition
        (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup
          (Sum.inl (cleanKStaticVIndex
            (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
            (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
            (NormalForm.BlockCounts.coreIntersectionCount A)
            source.deltaTailCount source.omega1Count source.omega2Count
            (FinePartition.FourthRowRank.fourthGamma A hPairDis)
            (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
            (NormalForm.BlockCounts.pureRightCount A) source.a7KernelCount
            vFin))) = 0 := by
  rw [← source.commonVStaticBasis_eq_ambientBasis A hnormal hUsup vFin]
  refine Basis26.finalPureLeftAmbientReadout_ambientBasis_eq_zero A hnormal hUsup
    source.finePartition _ ?_ ?_
  · intro pl
    simp [Basis26.FullVIndex]
  · intro p
    simp [Basis26.FullVIndex, FinePartition.Step1.corePVariableIncl,
      NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl.eq_def]

end Grassmann.Pseudorandom
