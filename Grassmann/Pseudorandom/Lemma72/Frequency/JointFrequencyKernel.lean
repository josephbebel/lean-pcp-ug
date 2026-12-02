import Probability.Average.Basic
import Grassmann.Pseudorandom.Lemma72.Frequency.SemanticFrequencyKernel
import Grassmann.Pseudorandom.Lemma72.Kernel.BatchPair

/-!
# Lemma 7.2 joint frequency kernel

This file packages the paper's coupled M1/M3 frequency sum after the four
physical sources and the five static batches have simultaneously been changed
to form-(18) coordinates.  Naming this substantial sum keeps the final
frequency disintegration from repeatedly normalizing its dependent fiber
types.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open scoped BigOperators

universe v

/-- The four raw form-(18) Fourier coefficients at fixed translated M1/M3
live frequencies, weighted by the jointly transported five-batch character
kernel. -/
noncomputable def MainTheorem.Eq30.jointRawFrequencyKernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (firstLive thirdLive : data.source.simultaneousLiveIndex → V) : ℝ :=
  ∑ first₁ :
      MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal firstLive,
    ∑ first₂ :
        MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal firstLive,
      ∑ third₁ :
          MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal thirdLive,
        ∑ third₂ :
            MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal thirdLive,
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
                      (MainTheorem.Eq30.rawSplitFrequency
                          data first₁.1.1 first₁.1.2 +
                        MainTheorem.Eq30.rawSplitFrequency
                          data first₂.1.1 first₂.1.2)
                      (tupleLinearMapAction
                        (data.form18ToBasis26CoordinateEquiv
                          hnormal).toLinearMap
                        (Sum.elim
                          (MainTheorem.Eq30.staticAssignmentOfBatches
                            data V outer firstGamma 0 firstDelta 0) 0)))) *
                Probability.avg (fun thirdGamma :
                    MainTheorem.Eq30.StaticGammaBar data V =>
                  Probability.avg (fun thirdDelta :
                      MainTheorem.Eq30.StaticDelta data V =>
                    hCharacter B
                        (MainTheorem.Eq30.rawSplitFrequency
                            data third₁.1.1 third₁.1.2 +
                          MainTheorem.Eq30.rawSplitFrequency
                            data third₂.1.1 third₂.1.2)
                        (tupleLinearMapAction
                          (data.form18ToBasis26CoordinateEquiv
                            hnormal).toLinearMap
                          (Sum.elim
                            (MainTheorem.Eq30.staticAssignmentOfBatches
                              data V outer thirdGamma 0 0 thirdDelta) 0)))))

/-- The semantic four-source kernel is exactly the jointly transported raw
frequency kernel.  This is the coupled source/frequency change of variables
used in the proof of TR18-006 Lemma 7.2. -/
theorem MainTheorem.Eq30.firstThirdSemanticSourceKernel_eq_jointRawFrequencyKernel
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
      MainTheorem.Eq30.jointRawFrequencyKernel
        data hnormal B F firstLive thirdLive := by
  rw [MainTheorem.Eq30.firstThirdSemanticSourceKernel_eq_frequencyFibers
    data hnormal B hB F]
  unfold MainTheorem.Eq30.jointRawFrequencyKernel
  simp_rw [MainTheorem.Eq30.avg_jointBatchCharacters_eq_raw
    data hnormal B]

/-- The same four-frequency kernel after the private P/Q and GammaBar
assignment averages have been evaluated by character orthogonality. -/
noncomputable def MainTheorem.Eq30.guardedSemanticFrequencyKernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (firstLive thirdLive : data.source.simultaneousLiveIndex → V) : ℝ :=
  ∑ first₁ :
      MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal firstLive,
    ∑ first₂ :
        MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal firstLive,
      ∑ third₁ :
          MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal thirdLive,
        ∑ third₂ :
            MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal thirdLive,
          let firstFrequency₁ :=
            ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
              data hnormal).symm first₁).1
          let firstFrequency₂ :=
            ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
              data hnormal).symm first₂).1
          let thirdFrequency₁ :=
            ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
              data hnormal).symm third₁).1
          let thirdFrequency₂ :=
            ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
              data hnormal).symm third₂).1
          let firstCoefficient₁ :=
            fourierCoeff B
              (CommonAmbient.Factor.commonAmbientFactor F idx
                (termOneCreprFin data) 0)
              (MainTheorem.Eq30.rawSplitFrequency
                data first₁.1.1 first₁.1.2)
          let firstCoefficient₂ :=
            fourierCoeff B
              (CommonAmbient.Factor.commonAmbientFactor F idx
                (termOneCreprFin data) 0)
              (MainTheorem.Eq30.rawSplitFrequency
                data first₂.1.1 first₂.1.2)
          let thirdCoefficient₁ :=
            fourierCoeff B
              (CommonAmbient.Factor.commonAmbientFactor F idx
                (termOneCreprFin data) 2)
              (MainTheorem.Eq30.rawSplitFrequency
                data third₁.1.1 third₁.1.2)
          let thirdCoefficient₂ :=
            fourierCoeff B
              (CommonAmbient.Factor.commonAmbientFactor F idx
                (termOneCreprFin data) 2)
              (MainTheorem.Eq30.rawSplitFrequency
                data third₂.1.1 third₂.1.2)
          Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
            (firstCoefficient₁ * firstCoefficient₂ *
                  MainTheorem.Eq30.staticBatchCharacter data B firstFrequency₁
                    (((((outer, 0), 0), 0), 0)) *
                MainTheorem.Eq30.staticBatchCharacter data B firstFrequency₂
                  (((((outer, 0), 0), 0), 0)) *
              (if MainTheorem.Eq30.staticPDeltaFrequency
                    data firstFrequency₁ =
                  MainTheorem.Eq30.staticPDeltaFrequency
                    data firstFrequency₂ then 1 else 0) *
              (if MainTheorem.Eq30.staticGammaBarFrequency
                    data firstFrequency₁ =
                  MainTheorem.Eq30.staticGammaBarFrequency
                    data firstFrequency₂ then 1 else 0)) *
            (thirdCoefficient₁ * thirdCoefficient₂ *
                  MainTheorem.Eq30.staticBatchCharacter data B thirdFrequency₁
                    (((((outer, 0), 0), 0), 0)) *
                MainTheorem.Eq30.staticBatchCharacter data B thirdFrequency₂
                  (((((outer, 0), 0), 0), 0)) *
              (if MainTheorem.Eq30.staticQDeltaFrequency
                    data thirdFrequency₁ =
                  MainTheorem.Eq30.staticQDeltaFrequency
                    data thirdFrequency₂ then 1 else 0) *
              (if MainTheorem.Eq30.staticGammaBarFrequency
                    data thirdFrequency₁ =
                  MainTheorem.Eq30.staticGammaBarFrequency
                    data thirdFrequency₂ then 1 else 0)))

/-- At four fixed raw frequencies, evaluating the five static-batch averages
produces the private-P, GammaBar, and private-Q guards. -/
theorem MainTheorem.Eq30.rawFrequencySummand_eq_guarded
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
    (firstLive thirdLive : data.source.simultaneousLiveIndex → V)
    (first₁ first₂ :
      MainTheorem.Eq30.SemanticStaticFrequencyFiber
        data hnormal firstLive)
    (third₁ third₂ :
      MainTheorem.Eq30.SemanticStaticFrequencyFiber
        data hnormal thirdLive) :
    let firstFrequency₁ :=
      ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
        data hnormal).symm first₁).1
    let firstFrequency₂ :=
      ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
        data hnormal).symm first₂).1
    let thirdFrequency₁ :=
      ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
        data hnormal).symm third₁).1
    let thirdFrequency₂ :=
      ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
        data hnormal).symm third₂).1
    let firstCoefficient₁ :=
      fourierCoeff B
        (CommonAmbient.Factor.commonAmbientFactor F idx
          (termOneCreprFin data) 0)
        (MainTheorem.Eq30.rawSplitFrequency
          data first₁.1.1 first₁.1.2)
    let firstCoefficient₂ :=
      fourierCoeff B
        (CommonAmbient.Factor.commonAmbientFactor F idx
          (termOneCreprFin data) 0)
        (MainTheorem.Eq30.rawSplitFrequency
          data first₂.1.1 first₂.1.2)
    let thirdCoefficient₁ :=
      fourierCoeff B
        (CommonAmbient.Factor.commonAmbientFactor F idx
          (termOneCreprFin data) 2)
        (MainTheorem.Eq30.rawSplitFrequency
          data third₁.1.1 third₁.1.2)
    let thirdCoefficient₂ :=
      fourierCoeff B
        (CommonAmbient.Factor.commonAmbientFactor F idx
          (termOneCreprFin data) 2)
        (MainTheorem.Eq30.rawSplitFrequency
          data third₂.1.1 third₂.1.2)
    firstCoefficient₁ * firstCoefficient₂ *
          thirdCoefficient₁ * thirdCoefficient₂ *
        Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
          Probability.avg (fun firstGamma :
              MainTheorem.Eq30.StaticGammaBar data V =>
            Probability.avg (fun firstDelta :
                MainTheorem.Eq30.StaticDelta data V =>
              hCharacter B firstFrequency₁
                    (MainTheorem.Eq30.staticAssignmentOfBatches
                      data V outer firstGamma 0 firstDelta 0) *
                hCharacter B firstFrequency₂
                  (MainTheorem.Eq30.staticAssignmentOfBatches
                    data V outer firstGamma 0 firstDelta 0))) *
            Probability.avg (fun thirdGamma :
                MainTheorem.Eq30.StaticGammaBar data V =>
              Probability.avg (fun thirdDelta :
                  MainTheorem.Eq30.StaticDelta data V =>
                hCharacter B thirdFrequency₁
                      (MainTheorem.Eq30.staticAssignmentOfBatches
                        data V outer thirdGamma 0 0 thirdDelta) *
                  hCharacter B thirdFrequency₂
                    (MainTheorem.Eq30.staticAssignmentOfBatches
                      data V outer thirdGamma 0 0 thirdDelta)))) =
      Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        (firstCoefficient₁ * firstCoefficient₂ *
              MainTheorem.Eq30.staticBatchCharacter data B firstFrequency₁
                (((((outer, 0), 0), 0), 0)) *
            MainTheorem.Eq30.staticBatchCharacter data B firstFrequency₂
              (((((outer, 0), 0), 0), 0)) *
          (if MainTheorem.Eq30.staticPDeltaFrequency data firstFrequency₁ =
              MainTheorem.Eq30.staticPDeltaFrequency data firstFrequency₂
            then 1 else 0) *
          (if MainTheorem.Eq30.staticGammaBarFrequency data firstFrequency₁ =
              MainTheorem.Eq30.staticGammaBarFrequency data firstFrequency₂
            then 1 else 0)) *
        (thirdCoefficient₁ * thirdCoefficient₂ *
              MainTheorem.Eq30.staticBatchCharacter data B thirdFrequency₁
                (((((outer, 0), 0), 0), 0)) *
            MainTheorem.Eq30.staticBatchCharacter data B thirdFrequency₂
              (((((outer, 0), 0), 0), 0)) *
          (if MainTheorem.Eq30.staticQDeltaFrequency data thirdFrequency₁ =
              MainTheorem.Eq30.staticQDeltaFrequency data thirdFrequency₂
            then 1 else 0) *
          (if MainTheorem.Eq30.staticGammaBarFrequency data thirdFrequency₁ =
              MainTheorem.Eq30.staticGammaBarFrequency data thirdFrequency₂
            then 1 else 0))) := by
  dsimp only
  symm
  exact MainTheorem.Eq30.weightedGuardedStaticKernel_eq_jointBatchAverage
    data B hB _ _ _ _ _ _ _ _

/-- Evaluating the five independent static-batch averages in the transported
four-frequency kernel produces exactly the semantic private-P, GammaBar, and
private-Q guards. -/
theorem MainTheorem.Eq30.jointRawFrequencyKernel_eq_guarded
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
    MainTheorem.Eq30.jointRawFrequencyKernel
        data hnormal B F firstLive thirdLive =
      MainTheorem.Eq30.guardedSemanticFrequencyKernel
        data hnormal B F firstLive thirdLive := by
  unfold MainTheorem.Eq30.jointRawFrequencyKernel
    MainTheorem.Eq30.guardedSemanticFrequencyKernel
  simp_rw [← MainTheorem.Eq30.avg_jointBatchCharacters_eq_raw
    data hnormal B]
  simp_rw [MainTheorem.Eq30.rawFrequencySummand_eq_guarded
    data hnormal B hB F firstLive thirdLive]

end Grassmann.Pseudorandom
