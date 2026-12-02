import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.Pseudorandom.Eq30.Delta.PhysicalDiagonal
import Grassmann.Pseudorandom.Eq30.SourceMass.PhysicalGammaCauchy

/-!
# Support-preserving GammaBar Cauchy--Schwarz

This is the `GammaBar` step of TR18-006 equation (30) before the determined
fourth live frequency is eliminated.  Keeping the four-frequency zero-sum
condition explicit prevents the free-frequency multiplicity introduced by
the obsolete unrestricted final Cauchy--Schwarz route.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

universe v

/-- At fixed physical live frequencies, `GammaBar` Cauchy--Schwarz pairs the
M1/M3 square masses against the M4/M2 square masses while retaining the
four-frequency zero-sum condition. -/
theorem MainTheorem.Eq30.avg_postDeltaDiagonalTerm_le_gammaMasses
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (firstFrequency secondFrequency thirdFrequency fourthFrequency :
      data.source.simultaneousLiveIndex → V) :
    Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
        MainTheorem.Eq30.postDeltaDiagonalTerm data hnormal B F outer
          gammaBarValues firstFrequency secondFrequency thirdFrequency
          fourthFrequency) ≤
      Real.sqrt (MainTheorem.Eq30.firstThirdGammaMass
          data hnormal B F outer firstFrequency thirdFrequency) *
        Real.sqrt (MainTheorem.Eq30.fourthSecondGammaMass
          data hnormal B F outer fourthFrequency secondFrequency) *
        if ∀ live,
            firstFrequency live + secondFrequency live +
              thirdFrequency live + fourthFrequency live = 0 then 1 else 0 := by
  let support :=
    ∀ live,
      firstFrequency live + secondFrequency live +
        thirdFrequency live + fourthFrequency live = 0
  by_cases hs : support
  · rw [ite_eq_left hs]
    simp only [mul_one]
    let firstMass :=
      fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
        MainTheorem.Eq30.firstPhysicalSquareMass data hnormal B F outer
            gammaBarValues firstFrequency *
          MainTheorem.Eq30.thirdPhysicalSquareMass data hnormal B F outer
            gammaBarValues thirdFrequency
    let secondMass :=
      fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
        MainTheorem.Eq30.fourthPhysicalSquareMass data hnormal B F outer
            gammaBarValues fourthFrequency *
          MainTheorem.Eq30.secondPhysicalSquareMass data hnormal B F outer
            gammaBarValues secondFrequency
    have hM1 (gammaBarValues) :
        0 ≤ MainTheorem.Eq30.firstPhysicalSquareMass data hnormal B F outer
          gammaBarValues firstFrequency := by
      unfold MainTheorem.Eq30.firstPhysicalSquareMass
      exact Probability.avg_nonneg fun _ => sq_nonneg _
    have hM2 (gammaBarValues) :
        0 ≤ MainTheorem.Eq30.secondPhysicalSquareMass data hnormal B F outer
          gammaBarValues secondFrequency := by
      unfold MainTheorem.Eq30.secondPhysicalSquareMass
      exact Probability.avg_nonneg fun _ => Probability.avg_nonneg fun _ => sq_nonneg _
    have hM3 (gammaBarValues) :
        0 ≤ MainTheorem.Eq30.thirdPhysicalSquareMass data hnormal B F outer
          gammaBarValues thirdFrequency := by
      unfold MainTheorem.Eq30.thirdPhysicalSquareMass
      exact Probability.avg_nonneg fun _ => sq_nonneg _
    have hM4 (gammaBarValues) :
        0 ≤ MainTheorem.Eq30.fourthPhysicalSquareMass data hnormal B F outer
          gammaBarValues fourthFrequency := by
      unfold MainTheorem.Eq30.fourthPhysicalSquareMass
      exact Probability.avg_nonneg fun _ => Probability.avg_nonneg fun _ => sq_nonneg _
    have hfirst (gammaBarValues) : 0 ≤ firstMass gammaBarValues :=
      mul_nonneg (hM1 gammaBarValues) (hM3 gammaBarValues)
    have hsecond (gammaBarValues) : 0 ≤ secondMass gammaBarValues :=
      mul_nonneg (hM4 gammaBarValues) (hM2 gammaBarValues)
    have hreorder (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V) :
        MainTheorem.Eq30.postDeltaDiagonalTerm data hnormal B F outer
            gammaBarValues firstFrequency secondFrequency thirdFrequency
            fourthFrequency =
          Real.sqrt (firstMass gammaBarValues) *
            Real.sqrt (secondMass gammaBarValues) := by
      unfold MainTheorem.Eq30.postDeltaDiagonalTerm firstMass secondMass
      rw [ite_eq_left hs]
      rw [Real.sqrt_mul (hM1 gammaBarValues)]
      rw [Real.sqrt_mul (hM4 gammaBarValues)]
      ring
    simp_rw [hreorder]
    exact Probability.avg_sqrt_mul_sqrt_le_sqrt_avgs
      firstMass secondMass hfirst hsecond
  · rw [ite_eq_right hs]
    simp only [mul_zero]
    have hterm (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V) :
        MainTheorem.Eq30.postDeltaDiagonalTerm data hnormal B F outer
            gammaBarValues firstFrequency secondFrequency thirdFrequency
            fourthFrequency = 0 := by
      unfold MainTheorem.Eq30.postDeltaDiagonalTerm
      rw [ite_eq_right hs]
      ring
    rw [show
      (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
        MainTheorem.Eq30.postDeltaDiagonalTerm data hnormal B F outer
          gammaBarValues firstFrequency secondFrequency thirdFrequency
          fourthFrequency) = fun _ => 0 by
        funext gammaBarValues
        exact hterm gammaBarValues]
    rw [Probability.avg_const]

/-- The support-preserving four-frequency mass after `GammaBar`
Cauchy--Schwarz. -/
noncomputable def MainTheorem.Eq30.gammaDiagonalMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ :=
  Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
    ∑ fourthFrequency : data.source.simultaneousLiveIndex → V,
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
                then 1 else 0)

/-- Finite Fubini lifts the support-preserving `GammaBar` inequality through
the complete post-Delta mass. -/
theorem MainTheorem.Eq30.postDeltaDiagonalMass_le_gammaDiagonalMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.postDeltaDiagonalMass data hnormal B F ≤
      MainTheorem.Eq30.gammaDiagonalMass data hnormal B F := by
  unfold MainTheorem.Eq30.postDeltaDiagonalMass
    MainTheorem.Eq30.gammaDiagonalMass
  apply Probability.avg_le_avg
  intro outer
  rw [Probability.avg_sum_comm]
  apply Finset.sum_le_sum
  intro fourthFrequency _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_le_sum
  intro thirdFrequency _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_le_sum
  intro secondFrequency _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_le_sum
  intro firstFrequency _
  exact MainTheorem.Eq30.avg_postDeltaDiagonalTerm_le_gammaMasses
    data hnormal B F outer firstFrequency secondFrequency thirdFrequency
      fourthFrequency

end Grassmann.Pseudorandom
