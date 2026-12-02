import Probability.Average.Basic
import Grassmann.Pseudorandom.Eq30.Delta.PhysicalDiagonal
import Grassmann.Pseudorandom.Eq30.Delta.PhysicalMass

/-!
# Eliminate the determined fourth frequency after private-Delta
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

universe v

/-- At fixed outer data and three live frequencies, the zero-sum indicator
selects exactly their characteristic-two sum as the fourth frequency. -/
theorem MainTheorem.Eq30.sum_postDeltaDiagonalTerm_eq_threeFrequencyTerm
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (firstFrequency secondFrequency thirdFrequency :
      data.source.simultaneousLiveIndex → V) :
    (∑ fourthFrequency : data.source.simultaneousLiveIndex → V,
      MainTheorem.Eq30.postDeltaDiagonalTerm data hnormal B F outer
        gammaBarValues firstFrequency secondFrequency thirdFrequency
          fourthFrequency) =
      MainTheorem.Eq30.postDeltaThreeFrequencyTerm data hnormal B F outer
        gammaBarValues firstFrequency secondFrequency thirdFrequency := by
  classical
  let Frequency := data.source.simultaneousLiveIndex → V
  let firstCoefficient := fun frequency : Frequency =>
    Real.sqrt (MainTheorem.Eq30.firstPhysicalSquareMass
      data hnormal B F outer gammaBarValues frequency)
  let secondCoefficient := fun frequency : Frequency =>
    Real.sqrt (MainTheorem.Eq30.secondPhysicalSquareMass
      data hnormal B F outer gammaBarValues frequency)
  let thirdCoefficient := fun frequency : Frequency =>
    Real.sqrt (MainTheorem.Eq30.thirdPhysicalSquareMass
      data hnormal B F outer gammaBarValues frequency)
  let fourthCoefficient := fun frequency : Frequency =>
    Real.sqrt (MainTheorem.Eq30.fourthPhysicalSquareMass
      data hnormal B F outer gammaBarValues frequency)
  unfold MainTheorem.Eq30.postDeltaDiagonalTerm
    MainTheorem.Eq30.postDeltaThreeFrequencyTerm
  change
    (∑ fourthFrequency : Frequency,
      firstCoefficient firstFrequency *
        secondCoefficient secondFrequency *
        thirdCoefficient thirdFrequency *
        fourthCoefficient fourthFrequency *
        if ∀ live,
            firstFrequency live + secondFrequency live +
              thirdFrequency live + fourthFrequency live = 0
          then 1 else 0) =
      firstCoefficient firstFrequency *
        secondCoefficient secondFrequency *
        thirdCoefficient thirdFrequency *
        fourthCoefficient
          (firstFrequency + secondFrequency + thirdFrequency)
  have hsupport (fourthFrequency : Frequency) :
      (∀ live,
        firstFrequency live + secondFrequency live +
          thirdFrequency live + fourthFrequency live = 0) ↔
        fourthFrequency =
          firstFrequency + secondFrequency + thirdFrequency := by
    constructor
    · intro hzero
      funext live
      apply (add_eq_zero_iff_eq_of_f2
        (fourthFrequency live)
        (firstFrequency live + secondFrequency live +
          thirdFrequency live)).mp
      rw [show fourthFrequency live +
            (firstFrequency live + secondFrequency live +
              thirdFrequency live) =
          firstFrequency live + secondFrequency live +
            thirdFrequency live + fourthFrequency live by abel]
      exact hzero live
    · intro hfourth live
      have hzero := (add_eq_zero_iff_eq_of_f2
        (fourthFrequency live)
        (firstFrequency live + secondFrequency live +
          thirdFrequency live)).mpr (congrFun hfourth live)
      rw [show firstFrequency live + secondFrequency live +
            thirdFrequency live + fourthFrequency live =
          fourthFrequency live +
            (firstFrequency live + secondFrequency live +
              thirdFrequency live) by abel]
      exact hzero
  simp_rw [hsupport]
  rw [Finset.sum_eq_single
    (firstFrequency + secondFrequency + thirdFrequency)]
  · simp
  · intro fourthFrequency _ hne
    simp [hne]
  · simp

/-- The explicit zero-sum indicator determines the fourth frequency uniquely.
Thus the support-preserving four-frequency mass is exactly the existing
three-frequency presentation; no support or multiplicity is discarded. -/
theorem MainTheorem.Eq30.postDeltaDiagonalMass_eq_threeFrequencyMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.postDeltaDiagonalMass data hnormal B F =
      MainTheorem.Eq30.postDeltaThreeFrequencyMass data hnormal B F := by
  classical
  unfold MainTheorem.Eq30.postDeltaDiagonalMass
    MainTheorem.Eq30.postDeltaThreeFrequencyMass
  apply congrArg Probability.avg
  funext outer
  apply congrArg Probability.avg
  funext gammaBarValues
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro thirdFrequency _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro secondFrequency _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro firstFrequency _
  exact MainTheorem.Eq30.sum_postDeltaDiagonalTerm_eq_threeFrequencyTerm
    data hnormal B F outer gammaBarValues firstFrequency secondFrequency
      thirdFrequency

end Grassmann.Pseudorandom
