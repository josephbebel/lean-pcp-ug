import Invariance.Mossel.Multilinear.InactiveInfluence
import Invariance.Mossel.TensorPrefix.ProductExpansion

/-!
# Coefficients of head-coordinate averages

This file identifies the head-coordinate conditional average `tensorPrefixHeadAverage` with the
projection of the coefficient model onto the coefficients not involving coordinate `0`. It
follows that head averaging does not increase any low-degree influence and makes the head
coordinate's low-degree influence zero, as needed in the averaging argument for Mossel's
Proposition 1.15.
-/

namespace Invariance.Mossel


open Mossel.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {m n : ℕ}

/-- Conditional expectation over the head coordinate of a nonempty product: the head
coordinate is averaged under `P0` and the tail is kept. -/
def tensorPrefixHeadAverage
    (P0 : FiniteProbabilityMass Ω)
    (f : NonemptyTensorPowerType Ω (n + 1) → ℝ) :
    NonemptyTensorPowerType Ω (n + 1) → ℝ :=
  fun z => P0.avg fun x0 : Ω => f (x0, z.2)

theorem tensorPrefixCoeff_tail_headAverage
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (f : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (atail : NonemptyTensorPowerType (Fin (m + 1)) n) :
    tensorPrefixCoeff (fun i : ℕ => Eseq (i + 1)) n
        (fun xtail : NonemptyTensorPowerType Ω n =>
          (Pseq 0).avg fun x0 : Ω => f (x0, xtail)) atail
      =
    (Pseq 0).avg fun x0 : Ω =>
      tensorPrefixCoeff (fun i : ℕ => Eseq (i + 1)) n
        (fun xtail : NonemptyTensorPowerType Ω n => f (x0, xtail)) atail := by
  let Ptail : ℕ → FiniteProbabilityMass Ω := fun i : ℕ => Pseq (i + 1)
  let Etail : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Ptail i) m :=
    fun i : ℕ => Eseq (i + 1)
  let tailMass := tensorPrefixMass Ptail n
  let tailBasis : NonemptyTensorPowerType Ω n → ℝ :=
    fun xtail =>
      FiniteOrthonormalEnsemble.tensorPrefixBasis Ptail
        (sequenceEnsemble Etail) n atail xtail
  change
    tailMass.avg
        (fun xtail : NonemptyTensorPowerType Ω n =>
          ((Pseq 0).avg fun x0 : Ω => f (x0, xtail)) * tailBasis xtail)
      =
    (Pseq 0).avg fun x0 : Ω =>
      tailMass.avg
        (fun xtail : NonemptyTensorPowerType Ω n =>
          f (x0, xtail) * tailBasis xtail)
  unfold Probability.FiniteProbabilityMass.avg
  calc
    (∑ xtail : NonemptyTensorPowerType Ω n,
        tailMass.weight xtail *
          ((∑ x0 : Ω, (Pseq 0).weight x0 * f (x0, xtail)) *
            tailBasis xtail))
        =
      ∑ xtail : NonemptyTensorPowerType Ω n, ∑ x0 : Ω,
        tailMass.weight xtail *
          ((Pseq 0).weight x0 * f (x0, xtail) * tailBasis xtail) := by
        refine Finset.sum_congr rfl ?_
        intro xtail _hxtail
        calc
          tailMass.weight xtail *
              ((∑ x0 : Ω, (Pseq 0).weight x0 * f (x0, xtail)) *
                tailBasis xtail)
              =
            (∑ x0 : Ω, (Pseq 0).weight x0 * f (x0, xtail)) *
              (tailMass.weight xtail * tailBasis xtail) := by
              ring
          _ =
            ∑ x0 : Ω,
              ((Pseq 0).weight x0 * f (x0, xtail)) *
                (tailMass.weight xtail * tailBasis xtail) := by
              rw [Finset.sum_mul]
          _ =
            ∑ x0 : Ω,
              tailMass.weight xtail *
                ((Pseq 0).weight x0 * f (x0, xtail) * tailBasis xtail) := by
              refine Finset.sum_congr rfl ?_
              intro x0 _hx0
              ring
    _ =
      ∑ x0 : Ω, ∑ xtail : NonemptyTensorPowerType Ω n,
        (Pseq 0).weight x0 *
          (tailMass.weight xtail * (f (x0, xtail) * tailBasis xtail)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro x0 _hx0
        refine Finset.sum_congr rfl ?_
        intro xtail _hxtail
        ring
    _ =
      ∑ x0 : Ω,
        (Pseq 0).weight x0 *
          ∑ xtail : NonemptyTensorPowerType Ω n,
            tailMass.weight xtail * (f (x0, xtail) * tailBasis xtail) := by
        refine Finset.sum_congr rfl ?_
        intro x0 _hx0
        rw [Finset.mul_sum]

/--
The coefficients of a head-coordinate average are the coefficients of `f` whose head basis
index is `0` (the constant basis function); the other coefficients vanish.
-/
theorem tensorPrefixCoeff_headAverage
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (f : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (a : NonemptyTensorPowerType (Fin (m + 1)) (n + 1)) :
    tensorPrefixCoeff Eseq (n + 1)
        (tensorPrefixHeadAverage (Pseq 0) f) a =
      if a.1 = 0 then tensorPrefixCoeff Eseq (n + 1) f a else 0 := by
  rw [tensorPrefixCoeff_succ_eq_headCoeff]
  by_cases ha0 : a.1 = 0
  · rw [ite_eq_left ha0]
    rw [tensorPrefixCoeff_succ_eq_headCoeff]
    simp [tensorPrefixHeadAverage]
    rw [tensorPrefixCoeff_tail_headAverage Eseq f a.2]
    rw [ha0]
    simp [FiniteOrthonormalEnsemble.basis_zero,
      Probability.FiniteProbabilityMass.avg_const]
  · rw [ite_eq_right ha0]
    let c : ℝ :=
      tensorPrefixCoeff (fun i : ℕ => Eseq (i + 1)) n
        (fun xtail : NonemptyTensorPowerType Ω n =>
          (Pseq 0).avg fun x0 : Ω => f (x0, xtail)) a.2
    calc
      (Pseq 0).avg
          (fun x0 : Ω =>
            tensorPrefixCoeff (fun i : ℕ => Eseq (i + 1)) n
                (fun xtail : NonemptyTensorPowerType Ω n =>
                  tensorPrefixHeadAverage (Pseq 0) f (x0, xtail)) a.2 *
              (Eseq 0).ensemble.basis a.1 x0)
          =
        (Pseq 0).avg (fun x0 : Ω => c * (Eseq 0).ensemble.basis a.1 x0) := by
          refine congrArg ((Pseq 0).avg) ?_
          funext x0
          simp [c, tensorPrefixHeadAverage]
      _ = c * (Pseq 0).avg ((Eseq 0).ensemble.basis a.1) := by
          rw [FiniteProbabilityMass.avg_const_mul_left]
      _ = 0 := by
          rw [(Eseq 0).ensemble.avg_basis a.1]
          simp [ha0]

/--
The prefix coefficient model of the head-coordinate average is the coordinate-inactive part of
the original coefficient model at coordinate `0`.
-/
theorem prefixCoefficientModel_tensorPrefixHeadAverage
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (f : NonemptyTensorPowerType Ω (n + 1) → ℝ) :
    prefixCoefficientModel Eseq (n + 1)
        (tensorPrefixHeadAverage (Pseq 0) f)
      =
    (prefixCoefficientModel Eseq (n + 1) f).coordinateInactivePart 0 := by
  apply MultilinearCoefficientModel.ext_coeff
  intro σ
  let e := nonemptyTensorPowerFinEquiv (Fin (m + 1)) (n + 1)
  let a := e.symm σ
  have hcoeff :=
    tensorPrefixCoeff_headAverage Eseq f a
  change
    tensorPrefixCoeff Eseq (n + 1)
        (tensorPrefixHeadAverage (Pseq 0) f) a =
      (if σ 0 = 0 then
        tensorPrefixCoeff Eseq (n + 1) f a else 0)
  have hhead : σ 0 = a.1 := by
    have hea : e a = σ := by
      simp [a, e]
    calc
      σ 0 = e a 0 := by rw [hea]
      _ = a.1 := by simp [e]
  rw [hcoeff]
  by_cases ha0 : a.1 = 0
  · simp [ha0, hhead]
  · simp [ha0, hhead]

/--
Head-coordinate averaging cannot increase any low-degree influence of the
prefix coefficient model.
-/
theorem prefixCoefficientModel_tensorPrefixHeadAverage_lowDegreeInfluence_le
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (f : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (i : Fin (n + 1 + 1)) (d : ℕ) :
    (prefixCoefficientModel Eseq (n + 1)
        (tensorPrefixHeadAverage (Pseq 0) f)).lowDegreeInfluence d i
      ≤
    (prefixCoefficientModel Eseq (n + 1) f).lowDegreeInfluence d i := by
  rw [prefixCoefficientModel_tensorPrefixHeadAverage]
  exact
    MultilinearCoefficientModel.coordinateInactivePart_lowDegreeInfluence_le
      (prefixCoefficientModel Eseq (n + 1) f) 0 i d

/--
Head-coordinate averaging kills the head coordinate's low-degree influence.
-/
theorem prefixCoefficientModel_tensorPrefixHeadAverage_lowDegreeInfluence_zero
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (f : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (d : ℕ) :
    (prefixCoefficientModel Eseq (n + 1)
        (tensorPrefixHeadAverage (Pseq 0) f)).lowDegreeInfluence d 0
      = 0 := by
  rw [prefixCoefficientModel_tensorPrefixHeadAverage]
  exact
    MultilinearCoefficientModel.coordinateInactivePart_lowDegreeInfluence_self
      (prefixCoefficientModel Eseq (n + 1) f) 0 d

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
