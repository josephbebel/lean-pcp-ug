import Grassmann.Pseudorandom.Eq30.FourthSource.StaticFrequency
import Grassmann.Pseudorandom.Basis26.Private.DeltaTailReadout

/-!
# Fourth-row private Delta-tail readouts

Part of the `M₄` side of equation (30) in §7 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006). This file computes the private P-
and Q-Delta tail coordinates of the fourth-row coefficient source, i.e. its static `p_{Δ[2:m]}`
and `q_{Δ[2:m]}` coordinates. They are unchanged by the `A₁₁`
ambient shear of §5.5 Step 3 and by the Step-1 `p` clause (the absorption of `u` into the `p`
pivots in §5.5 Step 1), are compatible with the two quotient embeddings, and equal the
corresponding P/Q tail basis coefficients (`fourthSourcePrivateDeltaReadout_pDeltaTail`,
`fourthSourcePrivateDeltaReadout_qDeltaTail`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The fourth-row coefficient equivalence retains the first-three basis representation of its
quotient representative. -/
theorem Basis26.FourthRow.tripleQuotientEquivCoefficient_repr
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
    (coefficient :
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A hPairDis) :
    (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr
        ((Basis26.FourthRow.tripleQuotientEquivCoefficient
          A hnormal hPairDis hUsup).symm coefficient).1 =
      coefficient.1 := by
  obtain ⟨physical, hphysical⟩ :=
    Basis26.FourthRow.physicalToCoefficient_surjective
      A hnormal hPairDis hUsup coefficient
  have hquotient :
      (Basis26.FourthRow.tripleQuotientEquivCoefficient
          A hnormal hPairDis hUsup).symm coefficient =
        Basis26.toTripleQuotient A 3 physical := by
    apply (Basis26.FourthRow.tripleQuotientEquivCoefficient
      A hnormal hPairDis hUsup).injective
    rw [(Basis26.FourthRow.tripleQuotientEquivCoefficient
      A hnormal hPairDis hUsup).apply_symm_apply]
    exact hphysical.symm
  rw [hquotient]
  ext j
  rw [← Basis26.physical_ambientCoordinate
    A hnormal hUsup 3 physical j]
  rw [Basis26.FourthRow.physical_coefficientCoordinate
    A hnormal hUsup physical j]
  rw [hphysical]

/-- The `A₁₁` ambient shear preserves every private Delta readout. -/
theorem Basis26.Source.privateDeltaReadout_ambientShear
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
    (slot : Fin source.deltaTailCount ⊕ Fin source.deltaTailCount) :
    source.privateDeltaReadout A hnormal hUsup slot
        (FinePartition.A11.AmbientShear.fineA11AmbientShear
          A source.finePartition x) =
      source.privateDeltaReadout A hnormal hUsup slot x := by
  -- The Step-3 ambient map is the identity (TR18-006 §5.5 Step 3 changes only the `u` basis and
  -- re-partitions the `A₁₁` rows), so every readout is preserved.
  rw [FinePartition.A11.AmbientShear.fineA11AmbientShear_apply]

/-- **The private-`Δ` readout is blind to TR18-006 §5.5 Step 1's `p` clause.**
That clause writes only into the pure-left block, on which the readout
vanishes (`pureLeftAxis_privateDelta_eq_zero`). -/
theorem Basis26.Source.privateDeltaReadout_step1AmbientShear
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
    (slot : Fin source.deltaTailCount ⊕ Fin source.deltaTailCount) :
    source.privateDeltaReadout A hnormal hUsup slot
        (FinePartition.Step1.step1AmbientShear A source.finePartition x) =
      source.privateDeltaReadout A hnormal hUsup slot x := by
  rw [FinePartition.Step1.step1AmbientShear_apply, map_add,
    source.pureLeftAxis_privateDelta_eq_zero A hnormal hUsup _ slot, add_zero]

/-- Embedding the full-variable coordinates into the original ambient and
applying the complete coordinate change gives the Step-1-`y`-, Step-1-`z`- and
`A₁₁`-sheared readout. -/
theorem Basis26.Source.ambientPrivateDeltaReadout_embedded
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
    (slot : Fin source.deltaTailCount ⊕ Fin source.deltaTailCount) :
    source.ambientPrivateDeltaReadout A hnormal hUsup slot
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl) x) =
      source.privateDeltaReadout A hnormal hUsup slot
        (FinePartition.A11.AmbientShear.fineA11AmbientShear
          A source.finePartition
          (FinePartition.Step1.step1ZAmbientShear A U
            (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
              source.finePartition)
            (FinePartition.Step1.step1YAmbientShear A U
              (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
                source.finePartition)
              (FinePartition.Step1.step1AmbientShear A source.finePartition
                x)))) := by
  let sheared :=
    FinePartition.A11.AmbientShear.fineA11AmbientShear
      A source.finePartition
      (FinePartition.Step1.step1ZAmbientShear A U
        (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
          source.finePartition)
        (FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
            source.finePartition)
          (FinePartition.Step1.step1AmbientShear A source.finePartition x)))
  let y := source.sharedA2.fullA7CoordinateEquiv
    A hnormal hUsup source.finePartition sheared
  have horiginal :
      source.sharedA2.fullBasis26OriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl) x) =
        Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl) y := by
    induction x using Finsupp.induction with
    | zero => simp [y, sheared]
    | single_add j a x hj ha ih =>
        simp only [Finsupp.embDomain_add, map_add]
        rw [ih, Finsupp.embDomain_single]
        rw [show
          (Function.Embedding.inl.trans Function.Embedding.inl) j =
            Sum.inl (Sum.inl j) by rfl]
        rw [FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
        rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
          LinearEquiv.trans_apply]
        rw [FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
          LinearEquiv.trans_apply]
        simp [y, sheared]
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
    | single_add j a y hj ha ih =>
        simp only [Finsupp.embDomain_add, map_add]
        rw [ih, Finsupp.embDomain_single]
        rw [show
          (Function.Embedding.inl.trans Function.Embedding.inl) j =
            Sum.inl (Sum.inl j) by rfl]
        rw [
          FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  unfold Basis26.Source.ambientPrivateDeltaReadout
    Basis26.Source.ambientStaticReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lapply_apply]
  rw [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply, horiginal, hrefine]
  unfold Basis26.Source.privateDeltaReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply, Finsupp.lapply_apply]
  rw [Finsupp.embDomain_eq_mapDomain]

/-- The fourth-row source private P-Delta readout is exactly the corresponding
P-tail basis coefficient after the common Step-1 Y-pivot re-coordination. -/
theorem Basis26.Source.fourthSourcePrivateDeltaReadout_pDeltaTail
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
    (f : Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
      source.finePartition → F2)
    (j : source.finePartition.deltaTail) :
    let coefficient :=
      (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
        source.finePartition).equivFun.symm f
    let step1Coefficient :=
      FinePartition.Step1.step1YAmbientShear A U
        (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
          source.finePartition) coefficient.1
    source.fourthSourcePrivateDeltaReadout A hnormal hUsup
        (Sum.inl (source.deltaTailIndexEquiv j)) f =
      source.finePartition.pBasis.repr
        (NormalForm.BlockCount.corePProj A U step1Coefficient)
        (FinePartition.tailOmegaPIndex source.finePartition (Sum.inl j)) := by
  dsimp
  let coefficient :=
    (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
      source.finePartition).equivFun.symm f
  unfold Basis26.Source.fourthSourcePrivateDeltaReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  change source.thirdQuotientPrivateDeltaReadout A hnormal hUsup
      (Sum.inl (source.deltaTailIndexEquiv j))
      ((Basis26.FourthRow.tripleQuotientEquivCoefficient
        A hnormal hPairDis hUsup).symm coefficient).1 = _
  rw [Basis26.Source.thirdQuotientPrivateDeltaReadout_eq_embedded]
  rw [Basis26.FourthRow.tripleQuotientEquivCoefficient_repr]
  rw [source.ambientPrivateDeltaReadout_embedded A hnormal hUsup]
  rw [source.privateDeltaReadout_ambientShear A hnormal hUsup]
  rw [source.privateDeltaReadout_pDeltaTail A hnormal hUsup]
  rw [Grassmann.Pseudorandom.FinePartition.Step1.corePProj_step1ZAmbientShear,
    Grassmann.Pseudorandom.FinePartition.Step1.corePProj_step1YAmbientShear,
    Grassmann.Pseudorandom.FinePartition.Step1.corePProj_step1YAmbientShear,
    Grassmann.Pseudorandom.FinePartition.Step1.corePProj_step1AmbientShear,
    Grassmann.Pseudorandom.FinePartition.Step1.a2Projection_step1AmbientShear]

/-- The fourth-row source private Q-Delta readout is exactly the corresponding
Q-tail basis coefficient of the physical Fourier coefficient. -/
theorem Basis26.Source.fourthSourcePrivateDeltaReadout_qDeltaTail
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
    (f : Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
      source.finePartition → F2)
    (j : source.finePartition.deltaTail) :
    let coefficient :=
      (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
        source.finePartition).equivFun.symm f
    let step1Coefficient :=
      FinePartition.Step1.step1ZAmbientShear A U
        (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
          source.finePartition)
        (FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
            source.finePartition) coefficient.1)
    source.fourthSourcePrivateDeltaReadout A hnormal hUsup
        (Sum.inr (source.deltaTailIndexEquiv j)) f =
      source.finePartition.qBasis.repr
        (NormalForm.BlockCount.coreQProj A U step1Coefficient)
        (FinePartition.deltaTailQIndex source.finePartition j) := by
  dsimp
  let coefficient :=
    (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
      source.finePartition).equivFun.symm f
  unfold Basis26.Source.fourthSourcePrivateDeltaReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  change source.thirdQuotientPrivateDeltaReadout A hnormal hUsup
      (Sum.inr (source.deltaTailIndexEquiv j))
      ((Basis26.FourthRow.tripleQuotientEquivCoefficient
        A hnormal hPairDis hUsup).symm coefficient).1 = _
  rw [Basis26.Source.thirdQuotientPrivateDeltaReadout_eq_embedded]
  rw [Basis26.FourthRow.tripleQuotientEquivCoefficient_repr]
  rw [source.ambientPrivateDeltaReadout_embedded A hnormal hUsup]
  rw [source.privateDeltaReadout_ambientShear A hnormal hUsup]
  rw [source.privateDeltaReadout_qDeltaTail A hnormal hUsup,
    Grassmann.Pseudorandom.FinePartition.Step1.coreQProj_step1ZAmbientShear,
    Grassmann.Pseudorandom.FinePartition.Step1.coreQProj_step1ZAmbientShear,
    Grassmann.Pseudorandom.FinePartition.Step1.coreQProj_step1YAmbientShear,
    Grassmann.Pseudorandom.FinePartition.Step1.coreQProj_step1YAmbientShear,
    Grassmann.Pseudorandom.FinePartition.Step1.coreQProj_step1AmbientShear,
    Grassmann.Pseudorandom.FinePartition.Step1.a2Projection_step1YAmbientShear,
    Grassmann.Pseudorandom.FinePartition.Step1.a2Projection_step1AmbientShear,
    Grassmann.Pseudorandom.FinePartition.Step1.a2Projection_step1YAmbientShear]

end Grassmann.Pseudorandom
