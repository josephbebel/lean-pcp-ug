import Probability.Average.Basic
import Grassmann.Pseudorandom.Eq30.SourceMass.PhysicalGammaCauchy
import Grassmann.Pseudorandom.Eq30.Physical.SquareSupport

/-!
# Live-frequency support of the equation-(30) GammaBar masses

The square masses after `GammaBar` Cauchy--Schwarz vanish unless their M1,
M2, and M3 live frequencies lie in the corresponding normalized source
ranges.  These support facts permit lossless finite reindexing by the clean
equation-(29) source frequencies.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

universe v

theorem MainTheorem.Eq30.firstThirdGammaMass_eq_zero_of_first_offRange
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (firstFrequency thirdFrequency :
      data.source.simultaneousLiveIndex → V)
    (hoffRange : ¬ ∃ first,
      dualFrequencyAction (Basis26.FirstRow.k1Map data) first =
        firstFrequency) :
  MainTheorem.Eq30.firstThirdGammaMass data hnormal B F outer
        firstFrequency thirdFrequency = 0 := by
  unfold MainTheorem.Eq30.firstThirdGammaMass
  unfold Probability.avg
  rw [div_eq_zero_iff]
  left
  apply Finset.sum_eq_zero
  intro gammaBarValues _
  rw [MainTheorem.Eq30.firstPhysicalSquareMass_eq_zero_of_offRange
    data hnormal B hB F outer gammaBarValues firstFrequency hoffRange]
  simp

theorem MainTheorem.Eq30.firstThirdGammaMass_eq_zero_of_third_offRange
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (firstFrequency thirdFrequency :
      data.source.simultaneousLiveIndex → V)
    (hoffRange : ¬ ∃ third,
      dualFrequencyAction (Basis26.ThirdRow.k3Map data) third =
        thirdFrequency) :
  MainTheorem.Eq30.firstThirdGammaMass data hnormal B F outer
        firstFrequency thirdFrequency = 0 := by
  unfold MainTheorem.Eq30.firstThirdGammaMass
  unfold Probability.avg
  rw [div_eq_zero_iff]
  left
  apply Finset.sum_eq_zero
  intro gammaBarValues _
  rw [MainTheorem.Eq30.thirdPhysicalSquareMass_eq_zero_of_offRange
    data hnormal B hB F outer gammaBarValues thirdFrequency hoffRange]
  simp

theorem MainTheorem.Eq30.fourthSecondGammaMass_eq_zero_of_second_offRange
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (fourthFrequency secondFrequency :
      data.source.simultaneousLiveIndex → V)
    (hoffRange : ¬ ∃ second,
      dualFrequencyAction (Basis26.SecondRow.k2Map data) second =
        secondFrequency) :
  MainTheorem.Eq30.fourthSecondGammaMass data hnormal B F outer
        fourthFrequency secondFrequency = 0 := by
  unfold MainTheorem.Eq30.fourthSecondGammaMass
  unfold Probability.avg
  rw [div_eq_zero_iff]
  left
  apply Finset.sum_eq_zero
  intro gammaBarValues _
  rw [MainTheorem.Eq30.secondPhysicalSquareMass_eq_zero_of_offRange
    data hnormal B hB F outer gammaBarValues secondFrequency hoffRange]
  simp

end Grassmann.Pseudorandom
