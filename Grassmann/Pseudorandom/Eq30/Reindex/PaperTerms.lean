import Probability.Average.Basic
import Grassmann.Pseudorandom.Eq30.SourceMass.PhysicalGammaCauchy
import Grassmann.Pseudorandom.Average.Bookkeeping

/-!
# The two square masses in equation (30)

The final Cauchy--Schwarz step in TR18-006, equation (30), pairs the physical
M1/M3 square mass against the physical M4/M2 square mass over the three clean
live frequencies and the remaining outer randomness.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open scoped BigOperators

universe v

/-- The M1/M3 physical frequency mass obtained by pairing the two squares
before separating their `GammaBar` expectations. -/
noncomputable def MainTheorem.Eq30.physicalFirstThirdFrequencyMass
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
      ∑ _second : MainTheorem.Eq30.SecondCleanFrequency data V,
        ∑ first : MainTheorem.Eq30.FirstCleanFrequency data V,
          MainTheorem.Eq30.firstThirdGammaMass data hnormal B F outer
            (dualFrequencyAction (Basis26.FirstRow.k1Map data) first)
            (dualFrequencyAction
              (Basis26.ThirdRow.k3Map data) third))

/-- The M4/M2 physical frequency mass obtained by pairing the two squares
over `GammaBar`. -/
noncomputable def MainTheorem.Eq30.physicalFourthSecondFrequencyMass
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
          let frequency1 :=
            dualFrequencyAction (Basis26.FirstRow.k1Map data) first
          let frequency2 :=
            dualFrequencyAction (Basis26.SecondRow.k2Map data) second
          let frequency3 :=
            dualFrequencyAction (Basis26.ThirdRow.k3Map data) third
          MainTheorem.Eq30.fourthSecondGammaMass data hnormal B F outer
            (frequency1 + frequency2 + frequency3) frequency2)

/-- A mixed outer/frequency Cauchy--Schwarz bound for the physical
same-`GammaBar` pair masses. This is an intermediate analytic bound, not the
definition of the two separately averaged terms in equation (30). -/
theorem MainTheorem.Eq30.gammaFrequencySum_le_physicalPairMasses
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
      ∑ third : MainTheorem.Eq30.ThirdCleanFrequency data V,
        ∑ second : MainTheorem.Eq30.SecondCleanFrequency data V,
          ∑ first : MainTheorem.Eq30.FirstCleanFrequency data V,
            let frequency1 :=
              dualFrequencyAction (Basis26.FirstRow.k1Map data) first
            let frequency2 :=
              dualFrequencyAction (Basis26.SecondRow.k2Map data) second
            let frequency3 :=
              dualFrequencyAction (Basis26.ThirdRow.k3Map data) third
            Real.sqrt (MainTheorem.Eq30.firstThirdGammaMass
                data hnormal B F outer frequency1 frequency3) *
              Real.sqrt (MainTheorem.Eq30.fourthSecondGammaMass
                data hnormal B F outer
                  (frequency1 + frequency2 + frequency3) frequency2)) ≤
      Real.sqrt (MainTheorem.Eq30.physicalFirstThirdFrequencyMass
          data hnormal B F) *
        Real.sqrt (MainTheorem.Eq30.physicalFourthSecondFrequencyMass
          data hnormal B F) := by
  classical
  let Frequency :=
    (MainTheorem.Eq30.ThirdCleanFrequency data V ×
      MainTheorem.Eq30.SecondCleanFrequency data V) ×
        MainTheorem.Eq30.FirstCleanFrequency data V
  let firstMass :=
    fun outer : MainTheorem.Eq30.StaticOuter data V =>
      fun frequency : Frequency =>
        MainTheorem.Eq30.firstThirdGammaMass data hnormal B F outer
          (dualFrequencyAction
            (Basis26.FirstRow.k1Map data) frequency.2)
          (dualFrequencyAction
            (Basis26.ThirdRow.k3Map data) frequency.1.1)
  let secondMass :=
    fun outer : MainTheorem.Eq30.StaticOuter data V =>
      fun frequency : Frequency =>
        let frequency1 :=
          dualFrequencyAction (Basis26.FirstRow.k1Map data) frequency.2
        let frequency2 :=
          dualFrequencyAction (Basis26.SecondRow.k2Map data) frequency.1.2
        let frequency3 :=
          dualFrequencyAction
            (Basis26.ThirdRow.k3Map data) frequency.1.1
        MainTheorem.Eq30.fourthSecondGammaMass data hnormal B F outer
          (frequency1 + frequency2 + frequency3) frequency2
  have hfirst (outer) (frequency : Frequency) :
      0 ≤ firstMass outer frequency := by
    unfold firstMass MainTheorem.Eq30.firstThirdGammaMass
    apply Probability.avg_nonneg
    intro gammaBarValues
    apply mul_nonneg
    · unfold MainTheorem.Eq30.firstPhysicalSquareMass
      exact Probability.avg_nonneg fun _ => sq_nonneg _
    · unfold MainTheorem.Eq30.thirdPhysicalSquareMass
      exact Probability.avg_nonneg fun _ => sq_nonneg _
  have hsecond (outer) (frequency : Frequency) :
      0 ≤ secondMass outer frequency := by
    unfold secondMass MainTheorem.Eq30.fourthSecondGammaMass
    apply Probability.avg_nonneg
    intro gammaBarValues
    apply mul_nonneg
    · unfold MainTheorem.Eq30.fourthPhysicalSquareMass
      exact Probability.avg_nonneg fun _ => Probability.avg_nonneg fun _ => sq_nonneg _
    · unfold MainTheorem.Eq30.secondPhysicalSquareMass
      exact Probability.avg_nonneg fun _ => Probability.avg_nonneg fun _ => sq_nonneg _
  have hcauchy :=
    avg_sum_abs_mul_le_sqrt_avg_sum_sq_mul_sqrt_avg_sum_sq
      (fun outer frequency => Real.sqrt (firstMass outer frequency))
      (fun outer frequency => Real.sqrt (secondMass outer frequency))
  rw [show
      Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        ∑ third : MainTheorem.Eq30.ThirdCleanFrequency data V,
          ∑ second : MainTheorem.Eq30.SecondCleanFrequency data V,
            ∑ first : MainTheorem.Eq30.FirstCleanFrequency data V,
              let frequency1 :=
                dualFrequencyAction (Basis26.FirstRow.k1Map data) first
              let frequency2 :=
                dualFrequencyAction (Basis26.SecondRow.k2Map data) second
              let frequency3 :=
                dualFrequencyAction
                  (Basis26.ThirdRow.k3Map data) third
              Real.sqrt (MainTheorem.Eq30.firstThirdGammaMass
                  data hnormal B F outer frequency1 frequency3) *
                Real.sqrt (MainTheorem.Eq30.fourthSecondGammaMass
                  data hnormal B F outer
                    (frequency1 + frequency2 + frequency3) frequency2)) =
        Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
          ∑ frequency : Frequency,
            |Real.sqrt (firstMass outer frequency) *
              Real.sqrt (secondMass outer frequency)|) by
      apply congrArg Probability.avg
      funext outer
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro third _
      apply Finset.sum_congr rfl
      intro second _
      apply Finset.sum_congr rfl
      intro first _
      rw [abs_of_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      ]
  calc
    Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        ∑ frequency : Frequency,
          |Real.sqrt (firstMass outer frequency) *
            Real.sqrt (secondMass outer frequency)|) ≤
        Real.sqrt (Probability.avg (fun outer =>
          ∑ frequency : Frequency,
            Real.sqrt (firstMass outer frequency) ^ 2)) *
          Real.sqrt (Probability.avg (fun outer =>
            ∑ frequency : Frequency,
              Real.sqrt (secondMass outer frequency) ^ 2)) := hcauchy
    _ = Real.sqrt (MainTheorem.Eq30.physicalFirstThirdFrequencyMass
          data hnormal B F) *
        Real.sqrt (MainTheorem.Eq30.physicalFourthSecondFrequencyMass
          data hnormal B F) := by
      apply congrArg₂ (· * ·)
      · apply congrArg Real.sqrt
        apply congrArg Probability.avg
        funext outer
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro third _
        apply Finset.sum_congr rfl
        intro second _
        apply Finset.sum_congr rfl
        intro first _
        rw [Real.sq_sqrt (hfirst outer ((third, second), first))]
      · apply congrArg Real.sqrt
        apply congrArg Probability.avg
        funext outer
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro third _
        apply Finset.sum_congr rfl
        intro second _
        apply Finset.sum_congr rfl
        intro first _
        rw [Real.sq_sqrt (hsecond outer ((third, second), first))]

end Grassmann.Pseudorandom
