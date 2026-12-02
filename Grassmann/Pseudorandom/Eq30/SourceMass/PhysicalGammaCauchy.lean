import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.Pseudorandom.Eq30.FourthSquare.PhysicalSquarePairs
import Grassmann.Pseudorandom.Eq30.Delta.PhysicalMass
import Probability.Average.SquareRootCauchy

/-!
# Physical GammaBar Cauchy--Schwarz

After the private-Delta square masses have formed, equation (30) pairs the
physical M1/M3 masses against the physical M4/M2 masses over `GammaBar`.
No row coefficient is expanded in this analytic step.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

universe v

/-- The `GammaBar` Cauchy--Schwarz step in the order used in equation (30).

The first and third square masses vary with `GammaBar`.  The summed
fourth/second convolution may also have a translated presentation at each
assignment, but only its total mass is needed; once that total is identified
with a fixed nonnegative value, it factors out and Cauchy--Schwarz separates
the first and third averages. -/
theorem MainTheorem.Eq30.avg_sqrt_pair_mul_convolution_le
    {Gamma Frequency : Type*}
    [Fintype Gamma] [Nonempty Gamma] [Fintype Frequency]
    (first third : Gamma → ℝ)
    (weight : Gamma → Frequency → ℝ)
    (fixedWeight : Frequency → ℝ)
    (hfirst : ∀ gamma, 0 ≤ first gamma)
    (hthird : ∀ gamma, 0 ≤ third gamma)
    (hsum : ∀ gamma, ∑ frequency, weight gamma frequency =
      ∑ frequency, fixedWeight frequency)
    (hfixed : 0 ≤ ∑ frequency, fixedWeight frequency) :
    Probability.avg (fun gamma =>
        Real.sqrt (first gamma) * Real.sqrt (third gamma) *
          ∑ frequency, weight gamma frequency) ≤
      Real.sqrt (Probability.avg first) * Real.sqrt (Probability.avg third) *
        ∑ frequency, fixedWeight frequency := by
  let total := ∑ frequency, fixedWeight frequency
  have hcauchy := Probability.avg_sqrt_mul_sqrt_le_sqrt_avgs
    first third hfirst hthird
  calc
    Probability.avg (fun gamma =>
        Real.sqrt (first gamma) * Real.sqrt (third gamma) *
          ∑ frequency, weight gamma frequency) =
        Probability.avg (fun gamma =>
          total * (Real.sqrt (first gamma) * Real.sqrt (third gamma))) := by
      apply congrArg Probability.avg
      funext gamma
      rw [hsum gamma]
      ring
    _ = total * Probability.avg (fun gamma =>
        Real.sqrt (first gamma) * Real.sqrt (third gamma)) :=
      Probability.avg_mul_left _ _
    _ ≤ total *
        (Real.sqrt (Probability.avg first) * Real.sqrt (Probability.avg third)) :=
      mul_le_mul_of_nonneg_left hcauchy hfixed
    _ = Real.sqrt (Probability.avg first) * Real.sqrt (Probability.avg third) *
        ∑ frequency, fixedWeight frequency := by
      unfold total
      ring

/-- The physical M1/M3 square product averaged over `GammaBar`, at fixed
outer assignment and fixed physical live frequencies. -/
noncomputable def MainTheorem.Eq30.firstThirdGammaMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (firstFrequency thirdFrequency :
      data.source.simultaneousLiveIndex → V) : ℝ :=
  Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
    MainTheorem.Eq30.firstPhysicalSquareMass data hnormal B F outer
        gammaBarValues firstFrequency *
      MainTheorem.Eq30.thirdPhysicalSquareMass data hnormal B F outer
        gammaBarValues thirdFrequency)

/-- The physical M4/M2 square product averaged over `GammaBar`, at fixed
outer assignment and fixed physical live frequencies. -/
noncomputable def MainTheorem.Eq30.fourthSecondGammaMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (fourthFrequency secondFrequency :
      data.source.simultaneousLiveIndex → V) : ℝ :=
  Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
    MainTheorem.Eq30.fourthPhysicalSquareMass data hnormal B F outer
        gammaBarValues fourthFrequency *
      MainTheorem.Eq30.secondPhysicalSquareMass data hnormal B F outer
        gammaBarValues secondFrequency)

/-- The `GammaBar` average of one physical post-Delta frequency term is
bounded by the geometric mean of its M1/M3 and M4/M2 square products. -/
theorem MainTheorem.Eq30.avg_postDeltaThreeFrequencyTerm_le_gammaMasses
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (frequency1 frequency2 frequency3 :
      data.source.simultaneousLiveIndex → V) :
    Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
      MainTheorem.Eq30.postDeltaThreeFrequencyTerm data hnormal B F outer
        gammaBarValues frequency1 frequency2 frequency3) ≤
      Real.sqrt (MainTheorem.Eq30.firstThirdGammaMass
          data hnormal B F outer frequency1 frequency3) *
        Real.sqrt (MainTheorem.Eq30.fourthSecondGammaMass
          data hnormal B F outer
            (frequency1 + frequency2 + frequency3) frequency2) := by
  let firstMass :=
    fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
      MainTheorem.Eq30.firstPhysicalSquareMass data hnormal B F outer
          gammaBarValues frequency1 *
        MainTheorem.Eq30.thirdPhysicalSquareMass data hnormal B F outer
          gammaBarValues frequency3
  let secondMass :=
    fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
      MainTheorem.Eq30.fourthPhysicalSquareMass data hnormal B F outer
          gammaBarValues (frequency1 + frequency2 + frequency3) *
        MainTheorem.Eq30.secondPhysicalSquareMass data hnormal B F outer
          gammaBarValues frequency2
  have hM1 (gammaBarValues) :
      0 ≤ MainTheorem.Eq30.firstPhysicalSquareMass data hnormal B F outer
        gammaBarValues frequency1 := by
    unfold MainTheorem.Eq30.firstPhysicalSquareMass
    exact Probability.avg_nonneg fun _ => sq_nonneg _
  have hM2 (gammaBarValues) :
      0 ≤ MainTheorem.Eq30.secondPhysicalSquareMass data hnormal B F outer
        gammaBarValues frequency2 := by
    unfold MainTheorem.Eq30.secondPhysicalSquareMass
    exact Probability.avg_nonneg fun _ => Probability.avg_nonneg fun _ => sq_nonneg _
  have hM3 (gammaBarValues) :
      0 ≤ MainTheorem.Eq30.thirdPhysicalSquareMass data hnormal B F outer
        gammaBarValues frequency3 := by
    unfold MainTheorem.Eq30.thirdPhysicalSquareMass
    exact Probability.avg_nonneg fun _ => sq_nonneg _
  have hM4 (gammaBarValues) :
      0 ≤ MainTheorem.Eq30.fourthPhysicalSquareMass data hnormal B F outer
        gammaBarValues (frequency1 + frequency2 + frequency3) := by
    unfold MainTheorem.Eq30.fourthPhysicalSquareMass
    exact Probability.avg_nonneg fun _ => Probability.avg_nonneg fun _ => sq_nonneg _
  have hfirst (gammaBarValues) : 0 ≤ firstMass gammaBarValues := by
    exact mul_nonneg (hM1 gammaBarValues) (hM3 gammaBarValues)
  have hsecond (gammaBarValues) : 0 ≤ secondMass gammaBarValues := by
    exact mul_nonneg (hM4 gammaBarValues) (hM2 gammaBarValues)
  have hreorder (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V) :
      MainTheorem.Eq30.postDeltaThreeFrequencyTerm data hnormal B F outer
          gammaBarValues frequency1 frequency2 frequency3 =
        Real.sqrt (firstMass gammaBarValues) *
          Real.sqrt (secondMass gammaBarValues) := by
    unfold MainTheorem.Eq30.postDeltaThreeFrequencyTerm firstMass secondMass
    rw [Real.sqrt_mul (hM1 gammaBarValues)]
    rw [Real.sqrt_mul (hM4 gammaBarValues)]
    ring
  simp_rw [hreorder]
  exact Probability.avg_sqrt_mul_sqrt_le_sqrt_avgs
    firstMass secondMass hfirst hsecond

/-- After clean-frequency restriction, finite Fubini applies the physical
`GammaBar` Cauchy--Schwarz inequality to every K1/K2/K3 triple. -/
theorem MainTheorem.Eq30.postDeltaThreeFrequencyMass_le_gammaFrequencySum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.postDeltaThreeFrequencyMass data hnormal B F ≤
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
                    (frequency1 + frequency2 + frequency3) frequency2)) := by
  rw [MainTheorem.Eq30.postDeltaThreeFrequencyMass_eq_clean
    data hnormal B hB F]
  apply Probability.avg_le_avg
  intro outer
  unfold MainTheorem.Eq30.cleanPostDeltaFrequencySum
  rw [Probability.avg_sum_comm]
  apply Finset.sum_le_sum
  intro third _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_le_sum
  intro second _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_le_sum
  intro first _
  exact MainTheorem.Eq30.avg_postDeltaThreeFrequencyTerm_le_gammaMasses
    data hnormal B F outer
      (dualFrequencyAction (Basis26.FirstRow.k1Map data) first)
      (dualFrequencyAction (Basis26.SecondRow.k2Map data) second)
      (dualFrequencyAction (Basis26.ThirdRow.k3Map data) third)

end Grassmann.Pseudorandom
