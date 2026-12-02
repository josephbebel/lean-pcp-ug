import Probability.Average.Basic
import Grassmann.Pseudorandom.Lemma72.Frequency.ConstraintSourceKernel
import Grassmann.Pseudorandom.Lemma72.Kernel.JointBatchCovariance

/-!
# Lemma 7.2 semantic frequency kernel

This file reindexes the four guarded physical-source sums to the four
semantic static-frequency sums at fixed M1 and M3 live targets.  The shared
five-batch character average remains inside the summand, so the subsequent
basis change is genuinely joint rather than a pointwise batch transport.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open scoped BigOperators

universe v

/-- The four-source semantic kernel is the joint static-batch character
kernel summed over the four semantic static frequencies at the prescribed
M1 and M3 live targets. -/
theorem MainTheorem.Eq30.firstThirdSemanticSourceKernel_eq_staticFrequencies
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (firstLive thirdLive : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.firstThirdSemanticSourceKernel
        data hnormal B F firstLive thirdLive =
      ∑ first₁ : data.source.simultaneousStaticIndex A → V,
        ∑ first₂ : data.source.simultaneousStaticIndex A → V,
          ∑ third₁ : data.source.simultaneousStaticIndex A → V,
            ∑ third₂ : data.source.simultaneousStaticIndex A → V,
              fourierCoeff B
                    (CommonAmbient.Factor.commonAmbientFactor F idx
                      (termOneCreprFin data) 0)
                    (dualFrequencyAction
                      (data.form18ToBasis26CoordinateEquiv
                        hnormal).symm.toLinearMap
                      (Sum.elim first₁ firstLive)) *
                  fourierCoeff B
                    (CommonAmbient.Factor.commonAmbientFactor F idx
                      (termOneCreprFin data) 0)
                    (dualFrequencyAction
                      (data.form18ToBasis26CoordinateEquiv
                        hnormal).symm.toLinearMap
                      (Sum.elim first₂ firstLive)) *
                fourierCoeff B
                    (CommonAmbient.Factor.commonAmbientFactor F idx
                      (termOneCreprFin data) 2)
                    (dualFrequencyAction
                      (data.form18ToBasis26CoordinateEquiv
                        hnormal).symm.toLinearMap
                      (Sum.elim third₁ thirdLive)) *
              fourierCoeff B
                    (CommonAmbient.Factor.commonAmbientFactor F idx
                      (termOneCreprFin data) 2)
                    (dualFrequencyAction
                      (data.form18ToBasis26CoordinateEquiv
                        hnormal).symm.toLinearMap
                      (Sum.elim third₂ thirdLive)) *
                Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
                  Probability.avg (fun firstGamma :
                      MainTheorem.Eq30.StaticGammaBar data V =>
                    Probability.avg (fun firstDelta :
                        MainTheorem.Eq30.StaticDelta data V =>
                      hCharacter B first₁
                            (MainTheorem.Eq30.staticAssignmentOfBatches
                              data V outer firstGamma 0 firstDelta 0) *
                        hCharacter B first₂
                          (MainTheorem.Eq30.staticAssignmentOfBatches
                            data V outer firstGamma 0 firstDelta 0))) *
                    Probability.avg (fun thirdGamma :
                        MainTheorem.Eq30.StaticGammaBar data V =>
                      Probability.avg (fun thirdDelta :
                          MainTheorem.Eq30.StaticDelta data V =>
                        hCharacter B third₁
                              (MainTheorem.Eq30.staticAssignmentOfBatches
                                data V outer thirdGamma 0 0 thirdDelta) *
                          hCharacter B third₂
                            (MainTheorem.Eq30.staticAssignmentOfBatches
                              data V outer thirdGamma 0 0 thirdDelta)))) := by
  classical
  unfold MainTheorem.Eq30.firstThirdSemanticSourceKernel
  let firstAmplitude : (Fin idx.1 → V) → ℝ := fun source =>
    fourierCoeff B (theorem213ZoomLevelTable F idx) source *
      if MainTheorem.Eq30.paperRowSourceLiveFrequency data
          (data.paperRows hnormal) 0 source = firstLive then 1 else 0
  let thirdAmplitude : (Fin idx.1 → V) → ℝ := fun source =>
    fourierCoeff B (theorem213ZoomLevelTable F idx) source *
      if MainTheorem.Eq30.paperRowSourceLiveFrequency data
          (data.paperRows hnormal) 2 source = thirdLive then 1 else 0
  let firstStatic :
      (Fin idx.1 → V) → (data.source.simultaneousStaticIndex A → V) :=
    MainTheorem.Eq30.paperRowSourceStaticFrequency data
      (data.paperRows hnormal) 0
  let thirdStatic :
      (Fin idx.1 → V) → (data.source.simultaneousStaticIndex A → V) :=
    MainTheorem.Eq30.paperRowSourceStaticFrequency data
      (data.paperRows hnormal) 2
  let joint :
      (data.source.simultaneousStaticIndex A → V) →
      (data.source.simultaneousStaticIndex A → V) →
      (data.source.simultaneousStaticIndex A → V) →
      (data.source.simultaneousStaticIndex A → V) → ℝ :=
    fun first₁ first₂ third₁ third₂ =>
      Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        Probability.avg (fun firstGamma : MainTheorem.Eq30.StaticGammaBar data V =>
          Probability.avg (fun firstDelta : MainTheorem.Eq30.StaticDelta data V =>
            hCharacter B first₁
                  (MainTheorem.Eq30.staticAssignmentOfBatches
                    data V outer firstGamma 0 firstDelta 0) *
              hCharacter B first₂
                (MainTheorem.Eq30.staticAssignmentOfBatches
                  data V outer firstGamma 0 firstDelta 0))) *
          Probability.avg (fun thirdGamma : MainTheorem.Eq30.StaticGammaBar data V =>
            Probability.avg (fun thirdDelta : MainTheorem.Eq30.StaticDelta data V =>
              hCharacter B third₁
                    (MainTheorem.Eq30.staticAssignmentOfBatches
                      data V outer thirdGamma 0 0 thirdDelta) *
                hCharacter B third₂
                  (MainTheorem.Eq30.staticAssignmentOfBatches
                    data V outer thirdGamma 0 0 thirdDelta))))
  change
    (∑ source1, ∑ source2, ∑ source3, ∑ source4,
      firstAmplitude source1 *
        (firstAmplitude source2 *
          (thirdAmplitude source3 *
            (thirdAmplitude source4 *
              joint (firstStatic source1) (firstStatic source2)
                (thirdStatic source3) (thirdStatic source4))))) = _
  calc
    _ = ∑ source1, ∑ source2, ∑ source3, ∑ source4,
        thirdAmplitude source4 * thirdAmplitude source3 *
          firstAmplitude source2 * firstAmplitude source1 *
            joint (firstStatic source1) (firstStatic source2)
              (thirdStatic source3) (thirdStatic source4) := by
          apply Finset.sum_congr rfl
          intro source1 _
          apply Finset.sum_congr rfl
          intro source2 _
          apply Finset.sum_congr rfl
          intro source3 _
          apply Finset.sum_congr rfl
          intro source4 _
          ring
    _ = ∑ first₁, ∑ first₂, ∑ third₁, ∑ third₂,
        deltaFiberValue thirdAmplitude thirdStatic third₂ *
              deltaFiberValue thirdAmplitude thirdStatic third₁ *
            deltaFiberValue firstAmplitude firstStatic first₂ *
          deltaFiberValue firstAmplitude firstStatic first₁ *
            joint first₁ first₂ third₁ third₂ :=
      (sum_four_deltaFiberValue_reverse_mul
        firstAmplitude firstStatic firstAmplitude firstStatic
        thirdAmplitude thirdStatic thirdAmplitude thirdStatic joint).symm
    _ = _ := by
      dsimp only [firstAmplitude, thirdAmplitude, firstStatic, thirdStatic]
      simp_rw [← MainTheorem.Eq30.form18Coefficient_eq_semanticStaticFiber
        data hnormal B hB F]
      dsimp only [joint]
      apply Finset.sum_congr rfl
      intro first₁ _
      apply Finset.sum_congr rfl
      intro first₂ _
      apply Finset.sum_congr rfl
      intro third₁ _
      apply Finset.sum_congr rfl
      intro third₂ _
      ring

/-- Reindexing each semantic static-frequency sum by the fixed-live dual
coordinate fiber exposes the four genuine raw form-(18) frequencies while
retaining the joint batch character kernel. -/
theorem MainTheorem.Eq30.firstThirdSemanticSourceKernel_eq_frequencyFibers
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (firstLive thirdLive : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.firstThirdSemanticSourceKernel
        data hnormal B F firstLive thirdLive =
      ∑ first₁ :
          MainTheorem.Eq30.SemanticStaticFrequencyFiber
            data hnormal firstLive,
        ∑ first₂ :
            MainTheorem.Eq30.SemanticStaticFrequencyFiber
              data hnormal firstLive,
          ∑ third₁ :
              MainTheorem.Eq30.SemanticStaticFrequencyFiber
                data hnormal thirdLive,
            ∑ third₂ :
                MainTheorem.Eq30.SemanticStaticFrequencyFiber
                  data hnormal thirdLive,
              fourierCoeff B
                    (CommonAmbient.Factor.commonAmbientFactor F idx
                      (termOneCreprFin data) 0)
                    (MainTheorem.Eq30.rawSplitFrequency
                      data first₁.1.1 first₁.1.2) *
                  fourierCoeff B
                    (CommonAmbient.Factor.commonAmbientFactor F idx
                      (termOneCreprFin data) 0)
                    (MainTheorem.Eq30.rawSplitFrequency
                      data first₂.1.1 first₂.1.2) *
                fourierCoeff B
                    (CommonAmbient.Factor.commonAmbientFactor F idx
                      (termOneCreprFin data) 2)
                    (MainTheorem.Eq30.rawSplitFrequency
                      data third₁.1.1 third₁.1.2) *
              fourierCoeff B
                    (CommonAmbient.Factor.commonAmbientFactor F idx
                      (termOneCreprFin data) 2)
                    (MainTheorem.Eq30.rawSplitFrequency
                      data third₂.1.1 third₂.1.2) *
                Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
                  Probability.avg (fun firstGamma :
                      MainTheorem.Eq30.StaticGammaBar data V =>
                    Probability.avg (fun firstDelta :
                        MainTheorem.Eq30.StaticDelta data V =>
                      hCharacter B
                            ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
                              data hnormal).symm first₁).1
                            (MainTheorem.Eq30.staticAssignmentOfBatches
                              data V outer firstGamma 0 firstDelta 0) *
                        hCharacter B
                          ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
                            data hnormal).symm first₂).1
                          (MainTheorem.Eq30.staticAssignmentOfBatches
                            data V outer firstGamma 0 firstDelta 0))) *
                    Probability.avg (fun thirdGamma :
                        MainTheorem.Eq30.StaticGammaBar data V =>
                      Probability.avg (fun thirdDelta :
                          MainTheorem.Eq30.StaticDelta data V =>
                        hCharacter B
                              ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
                                data hnormal).symm third₁).1
                              (MainTheorem.Eq30.staticAssignmentOfBatches
                                data V outer thirdGamma 0 0 thirdDelta) *
                          hCharacter B
                            ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
                              data hnormal).symm third₂).1
                            (MainTheorem.Eq30.staticAssignmentOfBatches
                              data V outer thirdGamma 0 0 thirdDelta)))) := by
  rw [MainTheorem.Eq30.firstThirdSemanticSourceKernel_eq_staticFrequencies
    data hnormal B hB F firstLive thirdLive]
  rw [← Equiv.sum_comp
    (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
      data hnormal firstLive).symm]
  apply Finset.sum_congr rfl
  intro first₁ _
  rw [← Equiv.sum_comp
    (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
      data hnormal firstLive).symm]
  apply Finset.sum_congr rfl
  intro first₂ _
  rw [← Equiv.sum_comp
    (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
      data hnormal thirdLive).symm]
  apply Finset.sum_congr rfl
  intro third₁ _
  rw [← Equiv.sum_comp
    (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
      data hnormal thirdLive).symm]
  apply Finset.sum_congr rfl
  intro third₂ _
  simp only [
    MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv_symm_apply]
  rw [MainTheorem.Eq30.dualFrequencyAction_on_semanticStaticFiber
    data hnormal firstLive first₁]
  rw [MainTheorem.Eq30.dualFrequencyAction_on_semanticStaticFiber
    data hnormal firstLive first₂]
  rw [MainTheorem.Eq30.dualFrequencyAction_on_semanticStaticFiber
    data hnormal thirdLive third₁]
  rw [MainTheorem.Eq30.dualFrequencyAction_on_semanticStaticFiber
    data hnormal thirdLive third₂]

end Grassmann.Pseudorandom
