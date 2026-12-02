import Grassmann.Pseudorandom.Eq30.StaticBatch.Orthogonality

/-!
# The joint static-batch average in Lemma 7.2

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion*. In the product of the first-row and third-row squares, four static
characters remain; they share the outer batch, while the two `GammaBar` batches and the private
`P`/`Q` `Delta` batches are independent. By character orthogonality the four equality guards on
the `Delta` and `GammaBar` frequencies are equivalent to one joint average over the outer batch
and the four private batches, as in the rearrangement of expectations in the paper's proof.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- For orthogonal `B`, the average over the outer batch of the product of the guarded
first-row character pair `first4, first3` (guards: equal `P`-`Delta` and `GammaBar` frequencies)
and the guarded third-row character pair `third2, third1` (guards: equal `Q`-`Delta` and
`GammaBar` frequencies), with scalar weights, equals `weight4 * weight3 * weight2 * weight1`
times the average over the outer batch of the product of two character-pair averages, each over
its own independent `GammaBar` and `Delta` batch. The proof uses
`MainTheorem.Eq30.avg_withoutGamma_pDelta_pair` and
`MainTheorem.Eq30.avg_withoutGamma_qDelta_pair`. -/
theorem MainTheorem.Eq30.weightedGuardedStaticKernel_eq_jointBatchAverage
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (first4 first3 third2 third1 :
      data.source.simultaneousStaticIndex A → V)
    (weight4 weight3 weight2 weight1 : ℝ) :
    Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
      (weight4 * weight3 *
            MainTheorem.Eq30.staticBatchCharacter data B first4
              (((((outer, 0), 0), 0), 0)) *
          MainTheorem.Eq30.staticBatchCharacter data B first3
            (((((outer, 0), 0), 0), 0)) *
        (if MainTheorem.Eq30.staticPDeltaFrequency data first4 =
            MainTheorem.Eq30.staticPDeltaFrequency data first3
          then 1 else 0) *
        (if MainTheorem.Eq30.staticGammaBarFrequency data first4 =
            MainTheorem.Eq30.staticGammaBarFrequency data first3
          then 1 else 0)) *
      (weight2 * weight1 *
            MainTheorem.Eq30.staticBatchCharacter data B third2
              (((((outer, 0), 0), 0), 0)) *
          MainTheorem.Eq30.staticBatchCharacter data B third1
            (((((outer, 0), 0), 0), 0)) *
        (if MainTheorem.Eq30.staticQDeltaFrequency data third2 =
            MainTheorem.Eq30.staticQDeltaFrequency data third1
          then 1 else 0) *
        (if MainTheorem.Eq30.staticGammaBarFrequency data third2 =
            MainTheorem.Eq30.staticGammaBarFrequency data third1
          then 1 else 0))) =
      weight4 * weight3 * weight2 * weight1 *
        Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        Probability.avg (fun firstGamma : MainTheorem.Eq30.StaticGammaBar data V =>
          Probability.avg (fun firstDelta : MainTheorem.Eq30.StaticDelta data V =>
            hCharacter B first4
                  (MainTheorem.Eq30.staticAssignmentOfBatches data V
                    outer firstGamma 0 firstDelta 0) *
                hCharacter B first3
                  (MainTheorem.Eq30.staticAssignmentOfBatches data V
                    outer firstGamma 0 firstDelta 0))) *
          Probability.avg (fun thirdGamma :
              MainTheorem.Eq30.StaticGammaBar data V =>
            Probability.avg (fun thirdDelta : MainTheorem.Eq30.StaticDelta data V =>
              hCharacter B third2
                  (MainTheorem.Eq30.staticAssignmentOfBatches data V
                    outer thirdGamma 0 0 thirdDelta) *
              hCharacter B third1
                  (MainTheorem.Eq30.staticAssignmentOfBatches data V
                    outer thirdGamma 0 0 thirdDelta)))) := by
  have hfirst (outer : MainTheorem.Eq30.StaticOuter data V) :
      Probability.avg (fun gamma : MainTheorem.Eq30.StaticGammaBar data V =>
        Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
          hCharacter B first4
                (MainTheorem.Eq30.staticAssignmentOfBatches data V
                  outer gamma 0 delta 0) *
              hCharacter B first3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V
                  outer gamma 0 delta 0))) =
        MainTheorem.Eq30.staticBatchCharacter data B first4
              (((((outer, 0), 0), 0), 0)) *
            MainTheorem.Eq30.staticBatchCharacter data B first3
              (((((outer, 0), 0), 0), 0)) *
          (if MainTheorem.Eq30.staticPDeltaFrequency data first4 =
              MainTheorem.Eq30.staticPDeltaFrequency data first3
            then 1 else 0) *
          (if MainTheorem.Eq30.staticGammaBarFrequency data first4 =
              MainTheorem.Eq30.staticGammaBarFrequency data first3
            then 1 else 0) := by
    rw [Probability.avg_avg_comm]
    simp_rw [show ∀ delta : MainTheorem.Eq30.StaticDelta data V,
        Probability.avg (fun gamma : MainTheorem.Eq30.StaticGammaBar data V =>
          hCharacter B first4
                (MainTheorem.Eq30.staticAssignmentOfBatches data V
                  outer gamma 0 delta 0) *
              hCharacter B first3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V
                  outer gamma 0 delta 0)) =
          MainTheorem.Eq30.staticBatchCharacterWithoutGamma
                data B first4 outer 0 delta 0 *
              MainTheorem.Eq30.staticBatchCharacterWithoutGamma
                data B first3 outer 0 delta 0 *
            (if MainTheorem.Eq30.staticGammaBarFrequency data first4 =
                MainTheorem.Eq30.staticGammaBarFrequency data first3
              then 1 else 0) by
        intro delta
        simpa using
          MainTheorem.Eq30.avg_staticAssignment_pair_gammaBar
            data B hB 1 1 first4 first3 outer 0 delta 0]
    simpa using MainTheorem.Eq30.avg_withoutGamma_pDelta_pair
      data B hB 1
        (if MainTheorem.Eq30.staticGammaBarFrequency data first4 =
            MainTheorem.Eq30.staticGammaBarFrequency data first3
          then 1 else 0)
      first4 first3 outer
  have hthird (outer : MainTheorem.Eq30.StaticOuter data V) :
      Probability.avg (fun gamma : MainTheorem.Eq30.StaticGammaBar data V =>
        Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
          hCharacter B third2
                (MainTheorem.Eq30.staticAssignmentOfBatches data V
                  outer gamma 0 0 delta) *
              hCharacter B third1
                (MainTheorem.Eq30.staticAssignmentOfBatches data V
                  outer gamma 0 0 delta))) =
        MainTheorem.Eq30.staticBatchCharacter data B third2
              (((((outer, 0), 0), 0), 0)) *
            MainTheorem.Eq30.staticBatchCharacter data B third1
              (((((outer, 0), 0), 0), 0)) *
          (if MainTheorem.Eq30.staticQDeltaFrequency data third2 =
              MainTheorem.Eq30.staticQDeltaFrequency data third1
            then 1 else 0) *
          (if MainTheorem.Eq30.staticGammaBarFrequency data third2 =
              MainTheorem.Eq30.staticGammaBarFrequency data third1
            then 1 else 0) := by
    rw [Probability.avg_avg_comm]
    simp_rw [show ∀ delta : MainTheorem.Eq30.StaticDelta data V,
        Probability.avg (fun gamma : MainTheorem.Eq30.StaticGammaBar data V =>
          hCharacter B third2
                (MainTheorem.Eq30.staticAssignmentOfBatches data V
                  outer gamma 0 0 delta) *
              hCharacter B third1
                (MainTheorem.Eq30.staticAssignmentOfBatches data V
                  outer gamma 0 0 delta)) =
          MainTheorem.Eq30.staticBatchCharacterWithoutGamma
                data B third2 outer 0 0 delta *
              MainTheorem.Eq30.staticBatchCharacterWithoutGamma
                data B third1 outer 0 0 delta *
            (if MainTheorem.Eq30.staticGammaBarFrequency data third2 =
                MainTheorem.Eq30.staticGammaBarFrequency data third1
              then 1 else 0) by
        intro delta
        simpa using
          MainTheorem.Eq30.avg_staticAssignment_pair_gammaBar
            data B hB 1 1 third2 third1 outer 0 0 delta]
    simpa using MainTheorem.Eq30.avg_withoutGamma_qDelta_pair
      data B hB 1
        (if MainTheorem.Eq30.staticGammaBarFrequency data third2 =
            MainTheorem.Eq30.staticGammaBarFrequency data third1
          then 1 else 0)
      third2 third1 outer
  simp_rw [hfirst, hthird]
  rw [← Probability.avg_mul_left]
  apply congrArg Probability.avg
  funext outer
  ring

end Grassmann.Pseudorandom
