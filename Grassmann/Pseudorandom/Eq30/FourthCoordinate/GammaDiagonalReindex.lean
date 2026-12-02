import Probability.Average.Basic
import Grassmann.Pseudorandom.Eq30.FourthCoordinate.GammaMassSupport
import Grassmann.Pseudorandom.Eq30.Physical.KernelMasses
import Grassmann.Pseudorandom.Eq30.SourceMass.PhysicalGammaDiagonal

/-!
# Lossless clean-source reindex after GammaBar Cauchy--Schwarz

The zero-sum fourth live frequency is first eliminated exactly.  The remaining
three live-frequency sums are then reindexed by the injective normalized K1,
K2, and K3 maps, using the square-mass support theorems rather than inserting
unrestricted source multiplicities.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open scoped BigOperators

universe v

/-- In characteristic two, the fourth member of a zero-sum quadruple is the
sum of the first three. -/
theorem sum_fourth_zero_constraint
    {Frequency : Type*} [Fintype Frequency] [DecidableEq Frequency]
    [AddCommGroup Frequency] [Module F2 Frequency]
    (weight : Frequency → ℝ) (first second third : Frequency) :
    (∑ fourth, weight fourth *
      if first + second + third + fourth = 0 then 1 else 0) =
      weight (first + second + third) := by
  have hconstraint (fourth : Frequency) :
      first + second + third + fourth = 0 ↔
        fourth = first + second + third := by
    simpa [add_comm, add_left_comm, add_assoc] using
      (fourFrequencyZero_iff_fourth_eq_second_add_target
        fourth third second first)
  simp_rw [hconstraint]
  simp

/-- The support-preserving post-`GammaBar` mass on normalized K1/K2/K3
source frequencies.  The M4 live frequency remains their determined sum. -/
noncomputable def MainTheorem.Eq30.cleanGammaMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ :=
  Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
    ∑ third : MainTheorem.Eq30.ThirdCleanFrequency data V,
      ∑ second : MainTheorem.Eq30.SecondCleanFrequency data V,
        ∑ first : MainTheorem.Eq30.FirstCleanFrequency data V,
          let firstFrequency :=
            dualFrequencyAction (Basis26.FirstRow.k1Map data) first
          let secondFrequency :=
            dualFrequencyAction (Basis26.SecondRow.k2Map data) second
          let thirdFrequency :=
            dualFrequencyAction
              (Basis26.ThirdRow.k3Map data) third
          Real.sqrt (MainTheorem.Eq30.firstThirdGammaMass
              data hnormal B F outer firstFrequency thirdFrequency) *
            Real.sqrt (MainTheorem.Eq30.fourthSecondGammaMass
              data hnormal B F outer
                (firstFrequency + secondFrequency + thirdFrequency)
                secondFrequency))

/-- The support-preserving four-frequency mass reindexes exactly to the
normalized K1/K2/K3 source frequencies. -/
theorem MainTheorem.Eq30.gammaDiagonalMass_eq_cleanGammaMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.gammaDiagonalMass data hnormal B F =
      MainTheorem.Eq30.cleanGammaMass data hnormal B F := by
  classical
  unfold MainTheorem.Eq30.gammaDiagonalMass
    MainTheorem.Eq30.cleanGammaMass
  apply congrArg Probability.avg
  funext outer
  let firstMap :=
    dualFrequencyAction (Basis26.FirstRow.k1Map data) (V := V)
  let secondMap :=
    dualFrequencyAction (Basis26.SecondRow.k2Map data) (V := V)
  let thirdMap :=
    dualFrequencyAction (Basis26.ThirdRow.k3Map data) (V := V)
  calc
    (∑ fourthFrequency : data.source.simultaneousLiveIndex → V,
        ∑ thirdFrequency : data.source.simultaneousLiveIndex → V,
          ∑ secondFrequency : data.source.simultaneousLiveIndex → V,
            ∑ firstFrequency : data.source.simultaneousLiveIndex → V,
              Real.sqrt (MainTheorem.Eq30.firstThirdGammaMass
                  data hnormal B F outer firstFrequency thirdFrequency) *
                Real.sqrt (MainTheorem.Eq30.fourthSecondGammaMass
                  data hnormal B F outer fourthFrequency secondFrequency) *
                if ∀ live,
                    firstFrequency live + secondFrequency live +
                      thirdFrequency live + fourthFrequency live = 0
                  then 1 else 0) =
      ∑ thirdFrequency : data.source.simultaneousLiveIndex → V,
        ∑ secondFrequency : data.source.simultaneousLiveIndex → V,
          ∑ firstFrequency : data.source.simultaneousLiveIndex → V,
            Real.sqrt (MainTheorem.Eq30.firstThirdGammaMass
                data hnormal B F outer firstFrequency thirdFrequency) *
              Real.sqrt (MainTheorem.Eq30.fourthSecondGammaMass
                data hnormal B F outer
                  (firstFrequency + secondFrequency + thirdFrequency)
                  secondFrequency) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro thirdFrequency _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro secondFrequency _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro firstFrequency _
      have hconstraint (fourthFrequency :
          data.source.simultaneousLiveIndex → V) :
          (∀ live,
              firstFrequency live + secondFrequency live +
                thirdFrequency live + fourthFrequency live = 0) ↔
            firstFrequency + secondFrequency + thirdFrequency +
                fourthFrequency = 0 := by
        constructor
        · intro h
          funext live
          exact h live
        · intro h live
          exact congrFun h live
      simp_rw [hconstraint]
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      rw [sum_fourth_zero_constraint
        (fun fourthFrequency =>
          Real.sqrt (MainTheorem.Eq30.fourthSecondGammaMass
            data hnormal B F outer fourthFrequency secondFrequency))
        firstFrequency secondFrequency thirdFrequency]
    _ = ∑ thirdFrequency : data.source.simultaneousLiveIndex → V,
        ∑ secondFrequency : data.source.simultaneousLiveIndex → V,
          ∑ first : MainTheorem.Eq30.FirstCleanFrequency data V,
            Real.sqrt (MainTheorem.Eq30.firstThirdGammaMass
                data hnormal B F outer (firstMap first) thirdFrequency) *
              Real.sqrt (MainTheorem.Eq30.fourthSecondGammaMass
                data hnormal B F outer
                  (firstMap first + secondFrequency + thirdFrequency)
                  secondFrequency) := by
      apply Finset.sum_congr rfl
      intro thirdFrequency _
      apply Finset.sum_congr rfl
      intro secondFrequency _
      apply MainTheorem.Eq30.sum_eq_sum_comp_of_injective_of_support
        firstMap (MainTheorem.Eq30.firstCleanFrequency_injective data)
      intro firstFrequency hnonzero
      by_contra hoffRange
      rw [MainTheorem.Eq30.firstThirdGammaMass_eq_zero_of_first_offRange
        data hnormal B hB F outer firstFrequency thirdFrequency hoffRange]
        at hnonzero
      simp at hnonzero
    _ = ∑ thirdFrequency : data.source.simultaneousLiveIndex → V,
        ∑ second : MainTheorem.Eq30.SecondCleanFrequency data V,
          ∑ first : MainTheorem.Eq30.FirstCleanFrequency data V,
            Real.sqrt (MainTheorem.Eq30.firstThirdGammaMass
                data hnormal B F outer (firstMap first) thirdFrequency) *
              Real.sqrt (MainTheorem.Eq30.fourthSecondGammaMass
                data hnormal B F outer
                  (firstMap first + secondMap second + thirdFrequency)
                  (secondMap second)) := by
      apply Finset.sum_congr rfl
      intro thirdFrequency _
      apply MainTheorem.Eq30.sum_eq_sum_comp_of_injective_of_support
        secondMap (MainTheorem.Eq30.secondCleanFrequency_injective data)
      intro secondFrequency hnonzero
      by_contra hoffRange
      have hzero (first : MainTheorem.Eq30.FirstCleanFrequency data V) :
          MainTheorem.Eq30.fourthSecondGammaMass data hnormal B F outer
              (firstMap first + secondFrequency + thirdFrequency)
              secondFrequency = 0 :=
        MainTheorem.Eq30.fourthSecondGammaMass_eq_zero_of_second_offRange
          data hnormal B hB F outer
            (firstMap first + secondFrequency + thirdFrequency)
            secondFrequency hoffRange
      simp_rw [hzero] at hnonzero
      simp at hnonzero
    _ = ∑ third : MainTheorem.Eq30.ThirdCleanFrequency data V,
        ∑ second : MainTheorem.Eq30.SecondCleanFrequency data V,
          ∑ first : MainTheorem.Eq30.FirstCleanFrequency data V,
            Real.sqrt (MainTheorem.Eq30.firstThirdGammaMass
                data hnormal B F outer (firstMap first) (thirdMap third)) *
              Real.sqrt (MainTheorem.Eq30.fourthSecondGammaMass
                data hnormal B F outer
                  (firstMap first + secondMap second + thirdMap third)
                  (secondMap second)) := by
      apply MainTheorem.Eq30.sum_eq_sum_comp_of_injective_of_support
        thirdMap
        (MainTheorem.Eq30.thirdCleanFrequency_injective data hnormal)
      intro thirdFrequency hnonzero
      by_contra hoffRange
      have hzero (first : MainTheorem.Eq30.FirstCleanFrequency data V) :
          MainTheorem.Eq30.firstThirdGammaMass data hnormal B F outer
              (firstMap first) thirdFrequency = 0 :=
        MainTheorem.Eq30.firstThirdGammaMass_eq_zero_of_third_offRange
          data hnormal B hB F outer (firstMap first) thirdFrequency hoffRange
      simp_rw [hzero] at hnonzero
      simp at hnonzero
    _ = _ := rfl

end Grassmann.Pseudorandom
