import Probability.Average.Basic
import Grassmann.Pseudorandom.Eq30.LiveSupport.CompleteLiveTargetMass
import Grassmann.Pseudorandom.Fourier.Product

/-!
# Parseval identity for the signed first/third live mass

The M1/M3 convolution is kept signed until it is squared.  Fourier Parseval
then identifies its target square mass with the physical row-product square
at the same fixed outer assignment.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open NormalForm.Generated
open scoped BigOperators

universe v

namespace MainTheorem.Eq30

section

variable {l : ℕ} {idx : Fin (l + 1)}
variable {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- The physical first/third row-product square at one fixed outer assignment. -/
noncomputable def outerFirstThirdPairSquare
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) : ℝ := by
  classical
  letI := construction.form18Fintype
  exact Probability.avg (fun live =>
    (completeOuterRowFactor construction hnormal F 0 outer live *
      completeOuterRowFactor construction hnormal F 2 outer live) ^ 2)

/-- Squaring the signed M1/M3 target convolution and summing its target is
exactly Parseval for the product of the completed first and third rows. -/
theorem firstThirdLiveSquareMass_eq_outerPairSquare
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) :
    firstThirdLiveSquareMass construction hnormal B F outer =
      outerFirstThirdPairSquare construction hnormal F outer := by
  classical
  letI := construction.form18Fintype
  let firstFactor := completeOuterRowFactor construction hnormal F 0 outer
  let thirdFactor := completeOuterRowFactor construction hnormal F 2 outer
  let firstCoefficient := fourierCoeff B firstFactor
  let thirdCoefficient := fourierCoeff B thirdFactor
  unfold outerFirstThirdPairSquare
  have hcondition (first third target :
      CompleteForm18Index A construction.removedBlock construction.complement → V) :
      first + third = target ↔ first = third + target := by
    constructor
    · intro h
      funext coordinate
      have hcoordinate := congrFun h coordinate
      simp only [Pi.add_apply] at hcoordinate ⊢
      calc
        first coordinate = first coordinate + 0 := by rw [add_zero]
        _ = first coordinate + (third coordinate + third coordinate) := by
          rw [add_self_eq_zero_of_f2]
        _ = third coordinate +
            (first coordinate + third coordinate) := by abel
        _ = third coordinate + target coordinate := by rw [hcoordinate]
    · intro h
      funext coordinate
      have hcoordinate := congrFun h coordinate
      simp only [Pi.add_apply] at hcoordinate ⊢
      calc
        first coordinate + third coordinate =
            (third coordinate + target coordinate) + third coordinate := by
          rw [hcoordinate]
        _ = target coordinate +
            (third coordinate + third coordinate) := by abel
        _ = target coordinate := by rw [add_self_eq_zero_of_f2, add_zero]
  have hamplitude (target :
      CompleteForm18Index A construction.removedBlock construction.complement → V) :
      construction.firstThirdLiveAmplitude hnormal B F outer target =
        ∑ third, thirdCoefficient third * firstCoefficient (third + target) := by
    unfold CompleteBasis26.firstThirdLiveAmplitude
    simp_rw [hcondition]
    change
      (∑ first, ∑ third,
        thirdCoefficient third * firstCoefficient first *
          (if first = third + target then 1 else 0)) = _
    calc
      _ = ∑ first, ∑ third,
          firstCoefficient first * thirdCoefficient third *
            (if first = third + target then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro first _
        apply Finset.sum_congr rfl
        intro third _
        ring
      _ = _ := sum_pair_mul_indicator_eq_convolution
        firstCoefficient thirdCoefficient target
  unfold firstThirdLiveSquareMass
  simp_rw [hamplitude]
  calc
    (∑ target, (∑ third,
        thirdCoefficient third * firstCoefficient (third + target)) ^ 2) =
        ∑ target, (∑ third,
          fourierCoeff B thirdFactor third *
            fourierCoeff B firstFactor (target + third)) ^ 2 := by
      simp only [firstCoefficient, thirdCoefficient, add_comm]
    _ = Probability.avg (fun live => (thirdFactor live * firstFactor live) ^ 2) :=
      (avg_mul_sq_eq_sum_convolution_sq B hB thirdFactor firstFactor).symm
    _ = Probability.avg (fun live =>
        (completeOuterRowFactor construction hnormal F 0 outer live *
          completeOuterRowFactor construction hnormal F 2 outer live) ^ 2) := by
      apply congrArg Probability.avg
      funext live
      dsimp only [firstFactor, thirdFactor]
      ring

/-- Averaging the signed M1/M3 square mass over the outer coordinates restores
the full physical first/third common-ambient pair-square mass. -/
theorem avg_firstThirdLiveSquareMass_eq_pairSquareMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) :
    Probability.avg (fun outer : HVertex construction.OuterIndex V =>
        firstThirdLiveSquareMass construction hnormal B F outer) =
      MainTheorem.Boundary.commonAmbientPairSqMass F idx
        (construction.physicalEquation26Rows hnormal) 0 2 := by
  classical
  letI := construction.form18Fintype
  simp_rw [firstThirdLiveSquareMass_eq_outerPairSquare
    construction hnormal B hB F]
  unfold outerFirstThirdPairSquare
  let split := construction.ambientIndexEquiv.symm.trans construction.outerLiveEquiv
  let pairIntegrand :
      HVertex
        (construction.OuterIndex ⊕
          CompleteForm18Index A construction.removedBlock construction.complement) V → ℝ :=
    fun assignment =>
      (CommonAmbient.Factor.commonAmbientFactor F idx
            (construction.physicalEquation26Rows hnormal) 0
            (fun coordinate => assignment (split coordinate)) *
        CommonAmbient.Factor.commonAmbientFactor F idx
            (construction.physicalEquation26Rows hnormal) 2
            (fun coordinate => assignment (split coordinate))) ^ 2
  have hfull :
      MainTheorem.Boundary.commonAmbientPairSqMass F idx
          (construction.physicalEquation26Rows hnormal) 0 2 =
        Probability.avg pairIntegrand := by
    unfold MainTheorem.Boundary.commonAmbientPairSqMass
    rw [← avg_comp_equiv
      (Equiv.arrowCongr split (Equiv.refl V)) pairIntegrand]
    apply Probability.avg_eq_of_const
    intro assignment
    simp [pairIntegrand, split, Equiv.arrowCongr_apply]
  calc
    Probability.avg (fun outer : HVertex construction.OuterIndex V =>
        Probability.avg (fun live =>
          (completeOuterRowFactor construction hnormal F 0 outer live *
            completeOuterRowFactor construction hnormal F 2 outer live) ^ 2)) =
        Probability.avg pairIntegrand := by
      rw [Fourier.NormalForm.avg_sumElim_eq_avg_avg (G := pairIntegrand)]
      apply congrArg Probability.avg
      funext outer
      apply congrArg Probability.avg
      funext live
      rfl
    _ = _ := hfull.symm

/-- The complete equation-(30) correlation is bounded by the signed Term1
mass and the physical fourth/second pair mass.  This is the paper-facing
Cauchy--Schwarz boundary after the complete Section 5 construction. -/
theorem completeCorrelation_abs_le_firstMass_pairL2
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F) :
    |completeCorrelation construction F| ≤
      Real.sqrt
          (Probability.avg (fun outer : HVertex construction.OuterIndex V =>
            firstThirdLiveSquareMass construction hnormal B F outer)) *
        Real.sqrt
          (MainTheorem.Boundary.commonAmbientPairSqMass F idx
            (construction.physicalEquation26Rows hnormal) 3 1) := by
  rw [completeCorrelation_eq_physicalRows construction hnormal F hBasis]
  have hpair := MainTheorem.Boundary.commonAmbientCorrelation_abs_le_pairL2
    F idx (construction.physicalEquation26Rows hnormal)
  rw [← avg_firstThirdLiveSquareMass_eq_pairSquareMass
    construction hnormal B hB F] at hpair
  exact hpair

end

end MainTheorem.Eq30

end Grassmann.Pseudorandom
