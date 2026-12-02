import Probability.Average.Basic
import Grassmann.Pseudorandom.Eq30.Reindex.PaperTerms

/-!
# Support-preserving final Cauchy--Schwarz in equation (30)

The final Cauchy--Schwarz retains the support of the M4/M2 square mass in the
M1/M3 factor.  This is essential: dropping that support makes the first factor
independent of a free K2 frequency and introduces a spurious multiplicity.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

universe v

/-- The physical M1/M3 mass restricted to triples on which the paired M4/M2
mass is nonzero.  The next paper step reindexes precisely this support by the
eleven frequency blocks in equation (29). -/
noncomputable def MainTheorem.Eq30.supportedFirstThirdFrequencyMass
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
          let secondMass :=
            MainTheorem.Eq30.fourthSecondGammaMass data hnormal B F outer
              (frequency1 + frequency2 + frequency3) frequency2
          if secondMass = 0 then 0
          else MainTheorem.Eq30.firstThirdGammaMass
            data hnormal B F outer frequency1 frequency3)

/-- Equation (30)'s final Cauchy--Schwarz, with the M4/M2 support retained in
the first square mass. -/
theorem MainTheorem.Eq30.gammaFrequencySum_le_supportedPairMasses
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
              dualFrequencyAction
                (Basis26.ThirdRow.k3Map data) third
            Real.sqrt (MainTheorem.Eq30.firstThirdGammaMass
                data hnormal B F outer frequency1 frequency3) *
              Real.sqrt (MainTheorem.Eq30.fourthSecondGammaMass
                data hnormal B F outer
                  (frequency1 + frequency2 + frequency3) frequency2)) ≤
      Real.sqrt (MainTheorem.Eq30.supportedFirstThirdFrequencyMass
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
  let supportedFirst := fun outer frequency =>
    if secondMass outer frequency = 0 then 0 else firstMass outer frequency
  have hfirst (outer) (frequency : Frequency) :
      0 ≤ firstMass outer frequency := by
    unfold firstMass MainTheorem.Eq30.firstThirdGammaMass
    exact Probability.avg_nonneg fun _ => mul_nonneg
      (Probability.avg_nonneg fun _ => sq_nonneg _)
      (Probability.avg_nonneg fun _ => sq_nonneg _)
  have hsecond (outer) (frequency : Frequency) :
      0 ≤ secondMass outer frequency := by
    unfold secondMass MainTheorem.Eq30.fourthSecondGammaMass
    exact Probability.avg_nonneg fun _ => mul_nonneg
      (Probability.avg_nonneg fun _ => Probability.avg_nonneg fun _ => sq_nonneg _)
      (Probability.avg_nonneg fun _ => Probability.avg_nonneg fun _ => sq_nonneg _)
  have hsupported (outer) (frequency : Frequency) :
      0 ≤ supportedFirst outer frequency := by
    unfold supportedFirst
    split_ifs
    · exact le_rfl
    · exact hfirst outer frequency
  have hproduct (outer) (frequency : Frequency) :
      Real.sqrt (firstMass outer frequency) *
          Real.sqrt (secondMass outer frequency) =
        Real.sqrt (supportedFirst outer frequency) *
          Real.sqrt (secondMass outer frequency) := by
    by_cases hzero : secondMass outer frequency = 0
    · simp [supportedFirst, hzero]
    · simp [supportedFirst, hzero]
  have hcauchy :=
    avg_sum_abs_mul_le_sqrt_avg_sum_sq_mul_sqrt_avg_sum_sq
      (fun outer frequency => Real.sqrt (supportedFirst outer frequency))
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
            |Real.sqrt (supportedFirst outer frequency) *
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
      rw [← hproduct outer ((third, second), first)]
      exact (abs_of_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).symm]
  apply hcauchy.trans_eq
  apply congrArg₂ (fun first second : ℝ => Real.sqrt first * Real.sqrt second)
  · unfold MainTheorem.Eq30.supportedFirstThirdFrequencyMass
    apply congrArg Probability.avg
    funext outer
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro third _
    apply Finset.sum_congr rfl
    intro second _
    apply Finset.sum_congr rfl
    intro first _
    rw [Real.sq_sqrt (hsupported outer ((third, second), first))]
  · unfold MainTheorem.Eq30.physicalFourthSecondFrequencyMass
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
