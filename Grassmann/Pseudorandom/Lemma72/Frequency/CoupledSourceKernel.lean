import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.Pseudorandom.Lemma72.Frequency.ConstraintSourceKernel
import Grassmann.Pseudorandom.Lemma72.Kernel.GuardedPairCharacter

/-!
# Lemma 7.2 coupled source kernel

The live guards and static characters must cross the basis change together.
This file performs that coupling simultaneously for the M1 and M3 source
pairs before any source-frequency sum is reindexed.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open scoped BigOperators

universe v

/-- The semantic four-source kernel is the product of the two guarded
form-(18) pair kernels, averaged over the genuine physical batches. -/
theorem MainTheorem.Eq30.firstThirdSemanticSourceKernel_eq_guardedPairs
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (firstTarget thirdTarget :
      data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.firstThirdSemanticSourceKernel
        data hnormal B F firstTarget thirdTarget =
      ∑ source1 : Fin idx.1 → V, ∑ source2 : Fin idx.1 → V,
        ∑ source3 : Fin idx.1 → V, ∑ source4 : Fin idx.1 → V,
          fourierCoeff B (theorem213ZoomLevelTable F idx) source1 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) source2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) source3 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) source4 *
            Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
              Probability.avg (fun firstGamma :
                  MainTheorem.Eq30.StaticGammaBar data V =>
                Probability.avg (fun firstDelta :
                    MainTheorem.Eq30.StaticDelta data V =>
                  MainTheorem.Eq30.guardedRowPairAverage data hnormal B 0
                    source1 source2 firstTarget
                    (MainTheorem.Eq30.staticAssignmentOfBatches
                      data V outer firstGamma 0 firstDelta 0))) *
              Probability.avg (fun thirdGamma :
                  MainTheorem.Eq30.StaticGammaBar data V =>
                Probability.avg (fun thirdDelta :
                    MainTheorem.Eq30.StaticDelta data V =>
                  MainTheorem.Eq30.guardedRowPairAverage data hnormal B 2
                    source3 source4 thirdTarget
                    (MainTheorem.Eq30.staticAssignmentOfBatches
                      data V outer thirdGamma 0 0 thirdDelta)))) := by
  classical
  unfold MainTheorem.Eq30.firstThirdSemanticSourceKernel
  apply Finset.sum_congr rfl
  intro source1 _
  apply Finset.sum_congr rfl
  intro source2 _
  apply Finset.sum_congr rfl
  intro source3 _
  apply Finset.sum_congr rfl
  intro source4 _
  let firstGuard : ℝ :=
    (if MainTheorem.Eq30.paperRowSourceLiveFrequency data
          (data.paperRows hnormal) 0 source1 = firstTarget then 1 else 0) *
      if MainTheorem.Eq30.paperRowSourceLiveFrequency data
          (data.paperRows hnormal) 0 source2 = firstTarget then 1 else 0
  let thirdGuard : ℝ :=
    (if MainTheorem.Eq30.paperRowSourceLiveFrequency data
          (data.paperRows hnormal) 2 source3 = thirdTarget then 1 else 0) *
      if MainTheorem.Eq30.paperRowSourceLiveFrequency data
          (data.paperRows hnormal) 2 source4 = thirdTarget then 1 else 0
  have hfirst (outer : MainTheorem.Eq30.StaticOuter data V) :
      firstGuard *
          Probability.avg (fun firstGamma :
              MainTheorem.Eq30.StaticGammaBar data V =>
            Probability.avg (fun firstDelta :
                MainTheorem.Eq30.StaticDelta data V =>
              hCharacter B
                  (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                    (data.paperRows hnormal) 0 source1)
                  (MainTheorem.Eq30.staticAssignmentOfBatches
                    data V outer firstGamma 0 firstDelta 0) *
                hCharacter B
                  (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                    (data.paperRows hnormal) 0 source2)
                  (MainTheorem.Eq30.staticAssignmentOfBatches
                    data V outer firstGamma 0 firstDelta 0))) =
        Probability.avg (fun firstGamma :
            MainTheorem.Eq30.StaticGammaBar data V =>
          Probability.avg (fun firstDelta :
              MainTheorem.Eq30.StaticDelta data V =>
            MainTheorem.Eq30.guardedRowPairAverage data hnormal B 0
              source1 source2 firstTarget
              (MainTheorem.Eq30.staticAssignmentOfBatches
                data V outer firstGamma 0 firstDelta 0))) := by
    rw [← Probability.avg_mul_left]
    apply congrArg Probability.avg
    funext firstGamma
    rw [← Probability.avg_mul_left]
    apply congrArg Probability.avg
    funext firstDelta
    exact MainTheorem.Eq30.semanticLiveGuards_mul_staticPairCharacter
      data hnormal B hB 0 source1 source2 firstTarget
        (MainTheorem.Eq30.staticAssignmentOfBatches
          data V outer firstGamma 0 firstDelta 0)
  have hthird (outer : MainTheorem.Eq30.StaticOuter data V) :
      thirdGuard *
          Probability.avg (fun thirdGamma :
              MainTheorem.Eq30.StaticGammaBar data V =>
            Probability.avg (fun thirdDelta :
                MainTheorem.Eq30.StaticDelta data V =>
              hCharacter B
                  (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                    (data.paperRows hnormal) 2 source3)
                  (MainTheorem.Eq30.staticAssignmentOfBatches
                    data V outer thirdGamma 0 0 thirdDelta) *
                hCharacter B
                  (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                    (data.paperRows hnormal) 2 source4)
                  (MainTheorem.Eq30.staticAssignmentOfBatches
                    data V outer thirdGamma 0 0 thirdDelta))) =
        Probability.avg (fun thirdGamma :
            MainTheorem.Eq30.StaticGammaBar data V =>
          Probability.avg (fun thirdDelta :
              MainTheorem.Eq30.StaticDelta data V =>
            MainTheorem.Eq30.guardedRowPairAverage data hnormal B 2
              source3 source4 thirdTarget
              (MainTheorem.Eq30.staticAssignmentOfBatches
                data V outer thirdGamma 0 0 thirdDelta))) := by
    rw [← Probability.avg_mul_left]
    apply congrArg Probability.avg
    funext thirdGamma
    rw [← Probability.avg_mul_left]
    apply congrArg Probability.avg
    funext thirdDelta
    exact MainTheorem.Eq30.semanticLiveGuards_mul_staticPairCharacter
      data hnormal B hB 2 source3 source4 thirdTarget
        (MainTheorem.Eq30.staticAssignmentOfBatches
          data V outer thirdGamma 0 0 thirdDelta)
  have hpair :
      firstGuard * thirdGuard *
          Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
            Probability.avg (fun firstGamma :
                MainTheorem.Eq30.StaticGammaBar data V =>
              Probability.avg (fun firstDelta :
                  MainTheorem.Eq30.StaticDelta data V =>
                hCharacter B
                    (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                      (data.paperRows hnormal) 0 source1)
                    (MainTheorem.Eq30.staticAssignmentOfBatches
                      data V outer firstGamma 0 firstDelta 0) *
                  hCharacter B
                    (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                      (data.paperRows hnormal) 0 source2)
                    (MainTheorem.Eq30.staticAssignmentOfBatches
                      data V outer firstGamma 0 firstDelta 0))) *
            Probability.avg (fun thirdGamma :
                MainTheorem.Eq30.StaticGammaBar data V =>
              Probability.avg (fun thirdDelta :
                  MainTheorem.Eq30.StaticDelta data V =>
                hCharacter B
                    (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                      (data.paperRows hnormal) 2 source3)
                    (MainTheorem.Eq30.staticAssignmentOfBatches
                      data V outer thirdGamma 0 0 thirdDelta) *
                  hCharacter B
                    (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                      (data.paperRows hnormal) 2 source4)
                    (MainTheorem.Eq30.staticAssignmentOfBatches
                      data V outer thirdGamma 0 0 thirdDelta)))) =
        Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
          Probability.avg (fun firstGamma :
              MainTheorem.Eq30.StaticGammaBar data V =>
            Probability.avg (fun firstDelta :
                MainTheorem.Eq30.StaticDelta data V =>
              MainTheorem.Eq30.guardedRowPairAverage data hnormal B 0
                source1 source2 firstTarget
                (MainTheorem.Eq30.staticAssignmentOfBatches
                  data V outer firstGamma 0 firstDelta 0))) *
          Probability.avg (fun thirdGamma :
              MainTheorem.Eq30.StaticGammaBar data V =>
            Probability.avg (fun thirdDelta :
                MainTheorem.Eq30.StaticDelta data V =>
              MainTheorem.Eq30.guardedRowPairAverage data hnormal B 2
                source3 source4 thirdTarget
                (MainTheorem.Eq30.staticAssignmentOfBatches
                  data V outer thirdGamma 0 0 thirdDelta)))) := by
    rw [← Probability.avg_mul_left]
    apply congrArg Probability.avg
    funext outer
    calc
      _ = (firstGuard *
            Probability.avg (fun firstGamma :
                MainTheorem.Eq30.StaticGammaBar data V =>
              Probability.avg (fun firstDelta :
                  MainTheorem.Eq30.StaticDelta data V =>
                hCharacter B
                    (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                      (data.paperRows hnormal) 0 source1)
                    (MainTheorem.Eq30.staticAssignmentOfBatches
                      data V outer firstGamma 0 firstDelta 0) *
                  hCharacter B
                    (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                      (data.paperRows hnormal) 0 source2)
                    (MainTheorem.Eq30.staticAssignmentOfBatches
                      data V outer firstGamma 0 firstDelta 0)))) *
          (thirdGuard *
            Probability.avg (fun thirdGamma :
                MainTheorem.Eq30.StaticGammaBar data V =>
              Probability.avg (fun thirdDelta :
                  MainTheorem.Eq30.StaticDelta data V =>
                hCharacter B
                    (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                      (data.paperRows hnormal) 2 source3)
                    (MainTheorem.Eq30.staticAssignmentOfBatches
                      data V outer thirdGamma 0 0 thirdDelta) *
                  hCharacter B
                    (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                      (data.paperRows hnormal) 2 source4)
                    (MainTheorem.Eq30.staticAssignmentOfBatches
                      data V outer thirdGamma 0 0 thirdDelta)))) := by ring
      _ = _ := by rw [hfirst outer, hthird outer]
  dsimp only [firstGuard, thirdGuard] at hpair
  ring_nf at hpair ⊢
  rw [hpair]
  ring

end Grassmann.Pseudorandom
