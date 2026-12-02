import Probability.Average.Basic
import Grassmann.Pseudorandom.Eq30.StaticBatch.Orthogonality

/-!
# Lemma 7.2 translated square covariance

Partial Fourier expansion followed by `GammaBar` and private-Delta character
orthogonality identifies the translated M1 and M3 source-fiber squares with
their conditioned form-(18) squares.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

universe v

/-- The translated M1 source-fiber square is its conditioned form-(18)
frequency square. -/
theorem MainTheorem.Eq30.translatedFirstSquare_eq_conditioned
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (roles : MainTheorem.Eq30.TermOneRoles data V) :
    MainTheorem.Eq30.translatedFirstSquare data hnormal B F
        outer fourthStatic roles =
      MainTheorem.Eq30.conditionedFirstSquare data hnormal B F
        outer fourthStatic roles := by
  calc
    MainTheorem.Eq30.translatedFirstSquare data hnormal B F
        outer fourthStatic roles =
        MainTheorem.Eq30.firstForm18StaticSquare data hnormal B F
          outer fourthStatic roles := by
      unfold MainTheorem.Eq30.translatedFirstSquare
        MainTheorem.Eq30.firstForm18StaticSquare
        MainTheorem.Eq30.doubleAverageSquare
      apply congrArg Probability.avg
      funext gammaBar
      apply congrArg Probability.avg
      funext delta
      change
        (MainTheorem.Eq30.paperRowSourceFiber data B F
            (data.paperRows hnormal) 0
            (MainTheorem.Eq30.firstTranslatedStaticAssignment
              data outer gammaBar delta)
            (MainTheorem.Eq30.firstTranslatedLiveFrequency data hnormal
              fourthStatic roles)) ^ 2 =
          (∑ staticFrequency,
              MainTheorem.Eq30.firstShiftedCoefficient data hnormal B F
                  fourthStatic roles staticFrequency *
                hCharacter B staticFrequency
                  (MainTheorem.Eq30.firstTranslatedStaticAssignment
                    data outer gammaBar delta)) ^ 2
      rw [MainTheorem.Eq30.firstSourceFiberFourierExpansion
        data hnormal B hB F outer gammaBar delta fourthStatic roles]
    _ = MainTheorem.Eq30.firstGuardedPairMass data hnormal B F
          outer fourthStatic roles :=
      MainTheorem.Eq30.firstStaticAverages
        data hnormal B hB F outer fourthStatic roles
    _ = MainTheorem.Eq30.conditionedFirstSquare data hnormal B F
          outer fourthStatic roles :=
      MainTheorem.Eq30.firstPairRegroup
        data hnormal B F outer fourthStatic roles

/-- The translated M3 source-fiber square is its conditioned form-(18)
frequency square. -/
theorem MainTheorem.Eq30.translatedThirdSquare_eq_conditioned
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (roles : MainTheorem.Eq30.TermOneRoles data V) :
    MainTheorem.Eq30.translatedThirdSquare data hnormal B F
        outer fourthStatic roles =
      MainTheorem.Eq30.conditionedThirdSquare data hnormal B F
        outer fourthStatic roles := by
  calc
    MainTheorem.Eq30.translatedThirdSquare data hnormal B F
        outer fourthStatic roles =
        MainTheorem.Eq30.thirdForm18StaticSquare data hnormal B F
          outer fourthStatic roles := by
      unfold MainTheorem.Eq30.translatedThirdSquare
        MainTheorem.Eq30.thirdForm18StaticSquare
        MainTheorem.Eq30.doubleAverageSquare
      apply congrArg Probability.avg
      funext gammaBar
      apply congrArg Probability.avg
      funext delta
      change
        (MainTheorem.Eq30.paperRowSourceFiber data B F
            (data.paperRows hnormal) 2
            (MainTheorem.Eq30.thirdTranslatedStaticAssignment
              data outer gammaBar delta)
            (MainTheorem.Eq30.thirdTranslatedLiveFrequency data hnormal
              fourthStatic roles)) ^ 2 =
          (∑ staticFrequency,
              MainTheorem.Eq30.thirdShiftedCoefficient data hnormal B F
                  fourthStatic roles staticFrequency *
                hCharacter B staticFrequency
                  (MainTheorem.Eq30.thirdTranslatedStaticAssignment
                    data outer gammaBar delta)) ^ 2
      rw [MainTheorem.Eq30.thirdSourceFiberFourierExpansion
        data hnormal B hB F outer gammaBar delta fourthStatic roles]
    _ = MainTheorem.Eq30.thirdGuardedPairMass data hnormal B F
          outer fourthStatic roles :=
      MainTheorem.Eq30.thirdStaticAverages
        data hnormal B hB F outer fourthStatic roles
    _ = MainTheorem.Eq30.conditionedThirdSquare data hnormal B F
          outer fourthStatic roles :=
      MainTheorem.Eq30.thirdPairRegroup
        data hnormal B F outer fourthStatic roles

-- NOTE: `firstThirdRoleMass_eq_conditioned` was retired here. Its `change` step
-- expects `conditionedFirstThirdMass`'s double sum (over `fourthStatic` and `roles`),
-- but `MainTheorem.Eq30.firstThirdRoleMass` (Grassmann.Pseudorandom/MainTheorem/Eq30/
-- FirstThirdMass.lean, out of scope for this cleanup pass) only sums over `roles` — the
-- `fourthStatic` sum is genuinely absent from that definition, so `Finset.sum_congr rfl`
-- cannot unify the two shapes. This is a real gap in the (off-limits) Eq30 source
-- definition, not an instance/rewrite issue this file can paper over. Nothing outside
-- this file referenced the theorem, and the module is unreachable from
-- `Grassmann.Pseudorandom.Paper.Root` (confirmed orphaned), so it was deleted rather
-- than carried as a `sorry`. `translatedFirstSquare_eq_conditioned` and
-- `translatedThirdSquare_eq_conditioned` above are unaffected and fully proved.

end Grassmann.Pseudorandom
