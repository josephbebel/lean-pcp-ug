import Grassmann.Pseudorandom.Eq30.FourthRow
import Grassmann.Pseudorandom.Basis26.Private.DeltaReadout
import Grassmann.Pseudorandom.Eq30.Psi.Support

/-!
# Static frequency of the fourth coefficient source

Part of the `M₄` side of equation (30) in §7 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006). The complete fourth (`M₄`)
coefficient source is indexed by `K4 ⊕ Static`. This file shows that two groups of static
coordinates of a physical fourth row (an actual row of `M₄`, `σ` terms included) in the
simultaneous basis (26) factor through this source: the `Psi7b` coordinates (`z_{Ψ₇b}`, the rows
`A₇b` of the §5.5 Step 2 split of `A₇`) and the private-Delta coordinates (`p_{Δ[2:m]}` and
`q_{Δ[2:m]}`) (`fourthSourcePsiReadout_apply`, `fourthSourcePrivateDeltaReadout_apply`). Along
the way it checks that the Step-1 shears (absorption into the `p`, `y`, `z` pivots) and the
Step-3 `A₁₁` shear of §5.5 do not alter the `Psi7b` readout.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The complete `A₁₁` ambient shear preserves every `Psi7b` readout: the Step-3 ambient map of
TR18-006 §5.5 is the identity. -/
theorem Basis26.Source.a7PsiCoordinate_ambientShear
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
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (psi : Fin source.a7KernelCount) :
    source.a7PsiCoordinate A hnormal hUsup psi
        (FinePartition.A11.AmbientShear.fineA11AmbientShear
          A source.finePartition x) =
      source.a7PsiCoordinate A hnormal hUsup psi x := by
  -- The Step-3 ambient map is the identity.
  rw [FinePartition.A11.AmbientShear.fineA11AmbientShear_apply]

/-- Every complete core-P axis vector has zero `Psi7b` readout after the
post-Step-1 basis refinements. -/
theorem Basis26.Source.a7PsiCoordinate_pAxis_eq_zero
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
    (p : NormalForm.BlockCount.CoreP A)
    (psi : Fin source.a7KernelCount) :
    source.a7PsiCoordinate A hnormal hUsup psi
        (Basis26.fullPAxisMap A U p) = 0 := by
  have hp := source.a7PFullCoordinateMap_psi_eq_zero A p psi
  rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables] at hp
  unfold Basis26.Source.a7PsiCoordinate
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply, Finsupp.lapply_apply]
  rw [← Finsupp.embDomain_eq_mapDomain]
  rw [← Basis26.ambientShear_apply_pAxis A source.finePartition p]
  rw [← LinearEquiv.trans_apply]
  change
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv
            source.finePartition
            (source.sharedA2.postStep1Basis26CoordinateEquiv
              A hnormal hUsup source.finePartition
              (Basis26.fullPAxisMap A U p))))
        (Sum.inl (Sum.inr psi)) = 0
  rw [FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv_apply_pAxis]
  exact hp

/-- The Step-1 Y-pivot shear preserves every `Psi7b` readout because its
correction lies on the complete core-P axis. -/
theorem Basis26.Source.a7PsiCoordinate_step1YAmbientShear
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
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (psi : Fin source.a7KernelCount) :
    source.a7PsiCoordinate A hnormal hUsup psi
        (FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
            source.finePartition) x) =
      source.a7PsiCoordinate A hnormal hUsup psi x := by
  let pCorrection : NormalForm.BlockCount.CoreP A :=
    FinePartition.Step1.step1YSupportedCorrection source.sharedA2
      source.finePartition
      (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x)
  change
    source.a7PsiCoordinate A hnormal hUsup psi
        (x + FinePartition.Step1.corePAxisMap A U pCorrection) =
      source.a7PsiCoordinate A hnormal hUsup psi x
  rw [map_add]
  have hp := source.a7PsiCoordinate_pAxis_eq_zero
    A hnormal hUsup pCorrection psi
  change source.a7PsiCoordinate A hnormal hUsup psi
      (FinePartition.Step1.corePAxisMap A U pCorrection) = 0 at hp
  rw [hp, add_zero]

/-- The `Psi7b` readout is blind to TR18-006 §5.5 Step 1's `p` clause: that
clause writes only into the pure-left block, on which the readout vanishes. -/
theorem Basis26.Source.a7PsiCoordinate_step1AmbientShear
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
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (psi : Fin source.a7KernelCount) :
    source.a7PsiCoordinate A hnormal hUsup psi
        (FinePartition.Step1.step1AmbientShear A source.finePartition x) =
      source.a7PsiCoordinate A hnormal hUsup psi x := by
  rw [FinePartition.Step1.step1AmbientShear_apply, map_add,
    source.a7PsiCoordinate_pureLeftAxis_eq_zero A hnormal hUsup _ psi, add_zero]

/-- Every complete core-Q axis vector has zero `Psi7b` readout after the
post-Step-1 basis refinements.  `Q`-copy twin of
`Basis26.Source.a7PsiCoordinate_pAxis_eq_zero`. -/
theorem Basis26.Source.a7PsiCoordinate_qAxis_eq_zero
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
    (q : NormalForm.BlockCount.CoreQ A)
    (psi : Fin source.a7KernelCount) :
    source.a7PsiCoordinate A hnormal hUsup psi
        (Basis26.fullQAxisMap A U q) = 0 := by
  have hq := source.qHeadCoordinates_psi_eq_zero A
    (source.sharedA2.a7QHeadCoordinateEquiv source.finePartition q) psi
  unfold Basis26.Source.a7PsiCoordinate
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply, Finsupp.lapply_apply]
  rw [← Finsupp.embDomain_eq_mapDomain]
  rw [← Basis26.ambientShear_apply_qAxis A source.finePartition q]
  rw [← LinearEquiv.trans_apply]
  change
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv
            source.finePartition
            (source.sharedA2.postStep1Basis26CoordinateEquiv
              A hnormal hUsup source.finePartition
              (Basis26.fullQAxisMap A U q))))
        (Sum.inl (Sum.inr psi)) = 0
  rw [FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv_apply_qAxis,
    FinePartition.SevenBlockData.a7QFullCoordinateMap, LinearMap.comp_apply,
    Finsupp.lmapDomain_apply, Finsupp.embDomain_eq_mapDomain,
    ← Finsupp.mapDomain_comp]
  exact hq

/-- The Step-1 Z-pivot shear preserves every `Psi7b` readout because its
correction lies on the complete core-Q axis. -/
theorem Basis26.Source.a7PsiCoordinate_step1ZAmbientShear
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
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (psi : Fin source.a7KernelCount) :
    source.a7PsiCoordinate A hnormal hUsup psi
        (FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
            source.finePartition) x) =
      source.a7PsiCoordinate A hnormal hUsup psi x := by
  let qCorrection : NormalForm.BlockCount.CoreQ A :=
    FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
      source.finePartition
      (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x)
  change
    source.a7PsiCoordinate A hnormal hUsup psi
        (x + FinePartition.Step1.coreQAxisMap A U qCorrection) =
      source.a7PsiCoordinate A hnormal hUsup psi x
  rw [map_add]
  have hq := source.a7PsiCoordinate_qAxis_eq_zero
    A hnormal hUsup qCorrection psi
  change source.a7PsiCoordinate A hnormal hUsup psi
      (FinePartition.Step1.coreQAxisMap A U qCorrection) = 0 at hq
  rw [hq, add_zero]

/-- Read one `Psi7b` coordinate after restricting to the twice-quotiented
ambient. -/
noncomputable def Basis26.Source.thirdQuotientPsiReadout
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
    (source : Basis26.Source A hPairDis) (psi : Fin source.a7KernelCount) :
    NormalForm.BlockCount.FirstThreeQuotientAmbient A →ₗ[F2] F2 :=
  (source.a7PsiCoordinate A hnormal hUsup psi).comp
    (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr.toLinearMap

/-- On every physical row, the simultaneous basis-(26) `Psi7b` coordinate
factors through the twice-quotiented ambient. -/
theorem Basis26.Source.physicalPsiCoordinate_eq_quotientReadout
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
    (source : Basis26.Source A hPairDis) (row : Fin 4)
    (x : Basis26.PhysicalRowSpace A row) (psi : Fin source.a7KernelCount) :
    (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr x.1
        (Sum.inl (Sum.inr psi)) =
      source.thirdQuotientPsiReadout A hnormal hUsup psi
        (Basis26.toTripleQuotient A row x).1 := by
  rw [source.basis26StaticLiveOriginalAmbientBasis_repr A hnormal hUsup]
  unfold Basis26.Source.thirdQuotientPsiReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← Basis26.physical_fullVariableCoordinates A hnormal hUsup row x]
  rw [← source.a7PsiCoordinate_step1AmbientShear A hnormal hUsup]
  rw [← source.a7PsiCoordinate_step1YAmbientShear A hnormal hUsup]
  rw [← source.a7PsiCoordinate_step1ZAmbientShear A hnormal hUsup]
  rw [← source.a7PsiCoordinate_ambientShear A hnormal hUsup]
  unfold Basis26.Source.a7PsiCoordinate
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply, Finsupp.lapply_apply]
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv]
  simp only [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply]
  simp only [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv]
  generalize horiginalDef : (source.simultaneousStaticLiveEquiv A).symm
    (Sum.inl (Sum.inr psi)) = original
  have horiginal : source.simultaneousStaticLiveEquiv A original =
      Sum.inl (Sum.inr psi) := by
    rw [← horiginalDef]
    exact (source.simultaneousStaticLiveEquiv A).apply_symm_apply _
  rcases original with (j | firstKernel) | fourwiseKernel
  · rw [Basis26.extendByKernelBlocks_apply_oldCoordinate]
    rw [← Finsupp.embDomain_eq_mapDomain]
    rw [show Sum.inl (Sum.inl j) =
      (Function.Embedding.inl.trans Function.Embedding.inl) j by rfl]
    rw [Finsupp.embDomain_apply_self]
    have hprojection :
        ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
          ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
            (extendFinsuppLinearEquivByTwoKernelBlocks
              (source.sharedA2.fullBasis26CoordinateEquiv
                A hnormal hUsup source.finePartition)
              ((NormalForm.ambientBasis
                A hnormal hPairDis hUsup).repr x.1))).1).1 =
          source.sharedA2.fullBasis26CoordinateEquiv
            A hnormal hUsup source.finePartition
            ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
              ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
                ((NormalForm.ambientBasis
                  A hnormal hPairDis hUsup).repr x.1)).1).1 := by
      ext k
      rw [Finsupp.fst_sumFinsuppLEquivProdFinsupp,
        Finsupp.fst_sumFinsuppLEquivProdFinsupp]
      exact Basis26.extendByKernelBlocks_apply_oldCoordinate _ _ k
    rw [hprojection]
    rfl
  · let staticKernel : source.simultaneousStaticIndex A :=
      Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inr firstKernel))))))))
    have hroute :
        source.simultaneousStaticLiveEquiv A (Sum.inl (Sum.inr firstKernel)) =
          Sum.inl staticKernel := by
      rfl
    rw [hroute] at horiginal
    simp [staticKernel] at horiginal
  · let staticKernel : source.simultaneousStaticIndex A :=
      Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inl fourwiseKernel))))))))
    have hroute :
        source.simultaneousStaticLiveEquiv A (Sum.inr fourwiseKernel) =
          Sum.inl staticKernel := by
      rfl
    rw [hroute] at horiginal
    simp [staticKernel] at horiginal

/-- Read one `Psi7b` coordinate from the complete fourth coefficient source. -/
noncomputable def Basis26.Source.fourthSourcePsiReadout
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
    (source : Basis26.Source A hPairDis) (psi : Fin source.a7KernelCount) :
    (Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
        source.finePartition → F2) →ₗ[F2] F2 :=
  (source.thirdQuotientPsiReadout A hnormal hUsup psi).comp
    ((Basis26.TripleQuotientRowSpace A 3).subtype.comp
      ((Basis26.FourthRow.tripleQuotientEquivCoefficient
        A hnormal hPairDis hUsup).symm.toLinearMap.comp
        (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition).equivFun.symm.toLinearMap))

/-- The `Psi7b` readout of the complete fourth source is the corresponding
simultaneous basis-(26) coordinate of the physical fourth row. -/
theorem Basis26.NormalForm.fourthSourcePsiReadout_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (x : Fin idx.1 → F2) (psi : Fin data.source.a7KernelCount) :
    data.source.fourthSourcePsiReadout A hnormal data.hUsup psi
        (data.fourthCoefficientSourceMap hnormal x) =
      (data.paperRows hnormal 3 :
        (Fin idx.1 → F2) →ₗ[F2] (Fin data.paperDimension → F2)) x
          (data.paperSplit.symm (Sum.inl (Sum.inr psi))) := by
  calc
    _ = data.source.thirdQuotientPsiReadout A hnormal data.hUsup psi
          (Basis26.toTripleQuotient A 3 (data.fourthSourceToPhysical x)) := by
      unfold Basis26.Source.fourthSourcePsiReadout
        Basis26.NormalForm.fourthCoefficientSourceMap
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [(Basis26.FourthRow.liveStaticCoefficientBasis data.source.sharedA2
        data.source.finePartition).equivFun.symm_apply_apply]
      unfold Basis26.FourthRow.physicalToCoefficient
      rw [LinearMap.comp_apply]
      exact congrArg
        (fun q : Basis26.TripleQuotientRowSpace A 3 =>
          data.source.thirdQuotientPsiReadout A hnormal data.hUsup psi q.1)
        ((Basis26.FourthRow.tripleQuotientEquivCoefficient A hnormal
          data.hPairDis data.hUsup).symm_apply_apply
            (Basis26.toTripleQuotient A 3 (data.fourthSourceToPhysical x)))
    _ = _ := by
      change data.source.thirdQuotientPsiReadout A hnormal data.hUsup psi
          (Basis26.toTripleQuotient A 3 (data.fourthSourceToPhysical x)) =
        data.paperCoordinateEquiv hnormal (data.fourthSourceToPhysical x).1
          (data.paperSplit.symm (Sum.inl (Sum.inr psi)))
      rw [data.paperCoordinateEquiv_apply_static]
      exact (data.source.physicalPsiCoordinate_eq_quotientReadout
        A hnormal data.hUsup 3 (data.fourthSourceToPhysical x) psi).symm

/-- A private-Delta quotient readout is the ambient readout of its embedded
full-variable coordinates. -/
theorem Basis26.Source.thirdQuotientPrivateDeltaReadout_eq_embedded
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
    (slot : Fin source.deltaTailCount ⊕ Fin source.deltaTailCount)
    (quotient : Basis26.TripleQuotientRowSpace A 3) :
    source.thirdQuotientPrivateDeltaReadout A hnormal hUsup slot quotient.1 =
      source.ambientPrivateDeltaReadout A hnormal hUsup slot
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          ((NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr
            quotient.1)) := by
  unfold Basis26.Source.thirdQuotientPrivateDeltaReadout
    Basis26.Source.ambientPrivateDeltaReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply]
  rw [Finsupp.embDomain_eq_mapDomain]

/-- Read one private-Delta coordinate from a complete fourth coefficient
source. -/
noncomputable def Basis26.Source.fourthSourcePrivateDeltaReadout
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
    (slot : Fin source.deltaTailCount ⊕ Fin source.deltaTailCount) :
    (Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
        source.finePartition → F2) →ₗ[F2] F2 :=
  (source.thirdQuotientPrivateDeltaReadout A hnormal hUsup slot).comp
    ((Basis26.TripleQuotientRowSpace A 3).subtype.comp
      ((Basis26.FourthRow.tripleQuotientEquivCoefficient
        A hnormal hPairDis hUsup).symm.toLinearMap.comp
        (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition).equivFun.symm.toLinearMap))

/-- The private-Delta readout of the complete fourth source agrees with the
corresponding simultaneous basis-(26) coordinate of the physical fourth row. -/
theorem Basis26.NormalForm.fourthSourcePrivateDeltaReadout_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (x : Fin idx.1 → F2)
    (slot : Fin data.source.deltaTailCount ⊕ Fin data.source.deltaTailCount) :
    data.source.fourthSourcePrivateDeltaReadout A hnormal data.hUsup slot
        (data.fourthCoefficientSourceMap hnormal x) =
      (data.paperRows hnormal 3 :
        (Fin idx.1 → F2) →ₗ[F2] (Fin data.paperDimension → F2)) x
          (data.paperSplit.symm
            (Sum.inl (data.source.privateDeltaStaticIndex A slot))) := by
  calc
    _ = data.source.thirdQuotientPrivateDeltaReadout A hnormal data.hUsup slot
          (Basis26.toTripleQuotient A 3 (data.fourthSourceToPhysical x)) := by
      unfold Basis26.Source.fourthSourcePrivateDeltaReadout
        Basis26.NormalForm.fourthCoefficientSourceMap
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [(Basis26.FourthRow.liveStaticCoefficientBasis data.source.sharedA2
        data.source.finePartition).equivFun.symm_apply_apply]
      unfold Basis26.FourthRow.physicalToCoefficient
      rw [LinearMap.comp_apply]
      exact congrArg
        (fun q : Basis26.TripleQuotientRowSpace A 3 =>
          data.source.thirdQuotientPrivateDeltaReadout A hnormal data.hUsup slot q.1)
        ((Basis26.FourthRow.tripleQuotientEquivCoefficient A hnormal
          data.hPairDis data.hUsup).symm_apply_apply
            (Basis26.toTripleQuotient A 3 (data.fourthSourceToPhysical x)))
    _ = _ := by
      change data.source.thirdQuotientPrivateDeltaReadout A hnormal data.hUsup slot
          (Basis26.toTripleQuotient A 3 (data.fourthSourceToPhysical x)) =
        data.paperCoordinateEquiv hnormal (data.fourthSourceToPhysical x).1
          (data.paperSplit.symm
            (Sum.inl (data.source.privateDeltaStaticIndex A slot)))
      rw [data.paperCoordinateEquiv_apply_static]
      change data.source.thirdQuotientPrivateDeltaReadout A hnormal data.hUsup slot
          (Basis26.toTripleQuotient A 3 (data.fourthSourceToPhysical x)) =
        data.source.ambientPrivateDeltaReadout A hnormal data.hUsup slot
          ((NormalForm.ambientBasis A hnormal data.hPairDis data.hUsup).repr
            (data.fourthSourceToPhysical x).1)
      rw [data.source.ambientPrivateDeltaReadout_ignoresKernelBlocks]
      rw [Basis26.physical_fullVariableCoordinates A hnormal data.hUsup 3
        (data.fourthSourceToPhysical x)]
      exact data.source.thirdQuotientPrivateDeltaReadout_eq_embedded
        A hnormal data.hUsup slot
          (Basis26.toTripleQuotient A 3 (data.fourthSourceToPhysical x))

end Grassmann.Pseudorandom
