import Probability.Average.Basic
import Grassmann.Pseudorandom.Eq30.Diagonal.PaperSource
import Grassmann.Pseudorandom.Section7.FrequencyGrouping

/-!
# Equation (30) in signed live-target form

At a fixed simultaneous static assignment, the live Fourier diagonal is
regrouped by the common target of the first and third rows.  The fourth-row
kernel remains summed inside its Fourier coefficient at this boundary.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open scoped BigOperators

universe v

/-- The signed first/third Fourier convolution at one live target. -/
noncomputable def MainTheorem.Eq30.paperFirstThirdTargetAmplitude
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (target : data.source.simultaneousLiveIndex → V) : ℝ :=
  ∑ third, ∑ first,
    fourierCoeff B
          (MainTheorem.Eq30.paperSplitRowFactor data F rows 0 static) first *
      fourierCoeff B
          (MainTheorem.Eq30.paperSplitRowFactor data F rows 2 static) third *
        (if third + first = target then 1 else 0)

/-- The signed fourth/second Fourier convolution translated by one live
target. -/
noncomputable def MainTheorem.Eq30.paperFourthSecondTargetAmplitude
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (target : data.source.simultaneousLiveIndex → V) : ℝ :=
  ∑ fourth, ∑ second,
    fourierCoeff B
          (MainTheorem.Eq30.paperSplitRowFactor data F rows 3 static) fourth *
      fourierCoeff B
          (MainTheorem.Eq30.paperSplitRowFactor data F rows 1 static) second *
        (if fourth = second + target then 1 else 0)

/-- At fixed simultaneous static coordinates, equation (30) is the signed
inner product of the first/third and translated fourth/second target
convolutions. -/
theorem MainTheorem.Eq30.paperFixedStaticLiveAverage_eq_targetInnerProduct
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V) :
    MainTheorem.Eq30.paperFixedStaticLiveAverage data F rows static =
      ∑ target,
        MainTheorem.Eq30.paperFirstThirdTargetAmplitude
            data B F rows static target *
          MainTheorem.Eq30.paperFourthSecondTargetAmplitude
            data B F rows static target := by
  classical
  unfold MainTheorem.Eq30.paperFixedStaticLiveAverage
  rw [MainTheorem.Eq30.fixedStaticLiveAvg_eq_fourierDiagonal
    data B hB F rows static]
  let Frequency := data.source.simultaneousLiveIndex → V
  let coefficient (row : Fin 4) : Frequency → ℝ := fun frequency =>
    fourierCoeff B
      (MainTheorem.Eq30.paperSplitRowFactor data F rows row static) frequency
  have hzero (fourth third second first : Frequency) :
      (∀ live, first live + second live + third live + fourth live = 0) ↔
        fourth + first + second + third = 0 := by
    constructor
    · intro h
      funext live
      change fourth live + first live + second live + third live = 0
      rw [show fourth live + first live + second live + third live =
          first live + second live + third live + fourth live by abel]
      exact h live
    · intro h live
      have hlive := congrFun h live
      change fourth live + first live + second live + third live = 0 at hlive
      rw [show first live + second live + third live + fourth live =
          fourth live + first live + second live + third live by abel]
      exact hlive
  simp_rw [hzero]
  unfold MainTheorem.Eq30.paperFirstThirdTargetAmplitude
    MainTheorem.Eq30.paperFourthSecondTargetAmplitude
  change
    (∑ fourth : Frequency, ∑ third : Frequency, ∑ second : Frequency,
      ∑ first : Frequency,
        coefficient 0 first * coefficient 1 second * coefficient 2 third *
          coefficient 3 fourth *
            (if fourth + first + second + third = 0 then 1 else 0)) = _
  calc
    _ = ∑ fourth : Frequency, ∑ third : Frequency, ∑ second : Frequency,
        ∑ first : Frequency,
          coefficient 3 fourth * coefficient 0 first * coefficient 1 second *
            coefficient 2 third *
              (if fourth + first + second + third = 0 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro fourth _
      apply Finset.sum_congr rfl
      intro third _
      apply Finset.sum_congr rfl
      intro second _
      apply Finset.sum_congr rfl
      intro first _
      ring
    _ = _ := fourFrequencyDiagonal_eq_targetInnerProduct
      (coefficient 3) (coefficient 2) (coefficient 1) (coefficient 0)
      id id id id

/-- Averaging the signed first/third target square over the simultaneous
static coordinates is exactly the physical first/third pair-square mass. -/
theorem MainTheorem.Eq30.avg_paperFirstThirdTargetAmplitude_sq_eq_pairSqMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
    Probability.avg
        (fun static : HVertex (data.source.simultaneousStaticIndex A) V =>
          ∑ target : data.source.simultaneousLiveIndex → V,
            MainTheorem.Eq30.paperFirstThirdTargetAmplitude
                data B F rows static target ^ 2) =
      MainTheorem.Boundary.commonAmbientPairSqMass F idx rows 0 2 := by
  classical
  let Static := data.source.simultaneousStaticIndex A
  let Live := data.source.simultaneousLiveIndex
  have hfixed (static : HVertex Static V) :
      (∑ target : Live → V,
          MainTheorem.Eq30.paperFirstThirdTargetAmplitude
              data B F rows static target ^ 2) =
        Probability.avg (fun live : HVertex Live V =>
          (MainTheorem.Eq30.paperSplitRowFactor data F rows 0 static live *
            MainTheorem.Eq30.paperSplitRowFactor data F rows 2 static live) ^ 2) := by
    let firstFactor := MainTheorem.Eq30.paperSplitRowFactor data F rows 0 static
    let thirdFactor := MainTheorem.Eq30.paperSplitRowFactor data F rows 2 static
    let firstCoefficient := fourierCoeff B firstFactor
    let thirdCoefficient := fourierCoeff B thirdFactor
    have hcondition (third first target : Live → V) :
        third + first = target ↔ first = third + target := by
      constructor
      · intro h
        funext coordinate
        have hcoordinate := congrFun h coordinate
        simp only [Pi.add_apply] at hcoordinate ⊢
        calc
          first coordinate = first coordinate + 0 := by rw [add_zero]
          _ = first coordinate + (third coordinate + third coordinate) := by
            rw [add_self_eq_zero_of_f2]
          _ = third coordinate + (third coordinate + first coordinate) := by abel
          _ = third coordinate + target coordinate := by rw [hcoordinate]
      · intro h
        funext coordinate
        have hcoordinate := congrFun h coordinate
        simp only [Pi.add_apply] at hcoordinate ⊢
        calc
          third coordinate + first coordinate =
              third coordinate + (third coordinate + target coordinate) := by
            rw [hcoordinate]
          _ = target coordinate := by
            rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
    have hamplitude (target : Live → V) :
        MainTheorem.Eq30.paperFirstThirdTargetAmplitude
            data B F rows static target =
          ∑ third, thirdCoefficient third * firstCoefficient (third + target) := by
      unfold MainTheorem.Eq30.paperFirstThirdTargetAmplitude
      simp_rw [hcondition]
      change
        (∑ third, ∑ first,
          firstCoefficient first * thirdCoefficient third *
            (if first = third + target then 1 else 0)) = _
      calc
        _ = ∑ first, ∑ third,
            firstCoefficient first * thirdCoefficient third *
              (if first = third + target then 1 else 0) := by
          rw [Finset.sum_comm]
        _ = _ := sum_pair_mul_indicator_eq_convolution
          firstCoefficient thirdCoefficient target
    simp_rw [hamplitude]
    calc
      (∑ target : Live → V,
          (∑ third,
            thirdCoefficient third * firstCoefficient (third + target)) ^ 2) =
          ∑ target : Live → V,
            (∑ third,
              fourierCoeff B thirdFactor third *
                fourierCoeff B firstFactor (target + third)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro target _
        apply congrArg (fun value : ℝ => value ^ 2)
        apply Finset.sum_congr rfl
        intro third _
        dsimp only [firstCoefficient, thirdCoefficient]
        rw [add_comm third target]
      _ = Probability.avg (fun live => (thirdFactor live * firstFactor live) ^ 2) :=
        (avg_mul_sq_eq_sum_convolution_sq B hB thirdFactor firstFactor).symm
      _ = Probability.avg (fun live => (firstFactor live * thirdFactor live) ^ 2) := by
        apply Probability.avg_eq_of_const
        intro live
        ring
  let pairIntegrand : HVertex (Static ⊕ Live) V → ℝ := fun assignment =>
    (CommonAmbient.Factor.commonAmbientFactor F idx rows 0
          (fun coordinate => assignment (data.paperSplit coordinate)) *
      CommonAmbient.Factor.commonAmbientFactor F idx rows 2
          (fun coordinate => assignment (data.paperSplit coordinate))) ^ 2
  have hfull :
      MainTheorem.Boundary.commonAmbientPairSqMass F idx rows 0 2 =
        Probability.avg pairIntegrand := by
    unfold MainTheorem.Boundary.commonAmbientPairSqMass
    rw [← avg_comp_equiv
      (Equiv.arrowCongr data.paperSplit (Equiv.refl V)) pairIntegrand]
    apply Probability.avg_eq_of_const
    intro assignment
    simp [pairIntegrand, Equiv.arrowCongr_apply]
  calc
    _ = Probability.avg (fun static : HVertex Static V =>
        Probability.avg (fun live : HVertex Live V =>
          (MainTheorem.Eq30.paperSplitRowFactor data F rows 0 static live *
            MainTheorem.Eq30.paperSplitRowFactor data F rows 2 static live) ^ 2)) := by
      apply Probability.avg_eq_of_const
      intro static
      exact hfixed static
    _ = Probability.avg pairIntegrand := by
      rw [Fourier.NormalForm.avg_sumElim_eq_avg_avg (G := pairIntegrand)]
      apply congrArg Probability.avg
      funext static
      apply congrArg Probability.avg
      funext live
      rfl
    _ = _ := hfull.symm

end Grassmann.Pseudorandom
