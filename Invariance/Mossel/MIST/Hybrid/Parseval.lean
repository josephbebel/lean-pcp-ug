import Invariance.Mossel.MIST.Hybrid.SourceCubic
import Invariance.Mossel.MIST.Hybrid.Integrability
import Invariance.Mossel.TensorPrefix.Permutation

/-!
# Mixed Parseval for ordered finite/Gaussian hybrids

This file proves the exact `L^2` identities for the ordered mixed scalar hybrid in the proof of
Mossel's Theorem 6.3 (Majority Is Stablest, MIST). At hybrid time `t`, coordinates before `t` are
Gaussian Hermite coordinates and the remaining coordinates are finite orthonormal source
coordinates. The corresponding mixed monomial basis is orthonormal, so the second moment of the
ordered active block equals its coefficient influence. This turns an `L^3`-`L^2` hypercontractive
bound for the active block into a bound by the low-degree influence.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace MultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

/-- Keep the finite tail of an ordered mixed multi-index and zero the Gaussian head. -/
def orderedMixedScalarFiniteTailIndex
    (t : ℕ) (σ : MultiIndex (n + 1) m) :
    MultiIndex (n + 1) m :=
  fun j : Fin (n + 1) => if (j : ℕ) < t then 0 else σ j

/-- The ordered mixed scalar monomial indexed by `σ` at hybrid time `t`. -/
def orderedMixedScalarMonomial
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (t : ℕ)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n)
    (σ : MultiIndex (n + 1) m) : ℝ :=
  ∏ j : Fin (n + 1),
    orderedMixedScalarBasisValue probSeq E t z x j (σ j)

theorem orderedMixedScalarEval_eq_sum_orderedMixedScalarMonomial
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (t : ℕ)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n) :
    Q.orderedMixedScalarEval probSeq E t z x =
      ∑ σ : MultiIndex (n + 1) m,
        Q.coeff σ * orderedMixedScalarMonomial probSeq E t z x σ := by
  rfl

theorem orderedMixedScalarFiniteTailFactor_eq_tensorPrefixBasis
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (t : ℕ) (x : NonemptyTensorPowerType Ω n)
    (σ : MultiIndex (n + 1) m) :
    orderedMixedScalarFiniteTailFactor probSeq E t x σ =
      FiniteOrthonormalEnsemble.tensorPrefixBasis probSeq E n
        ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n).symm
          (orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ)) x := by
  classical
  rw [FiniteOrthonormalEnsemble.tensorPrefixBasis_eq_finprod probSeq E]
  unfold orderedMixedScalarFiniteTailFactor orderedMixedScalarFiniteTailIndex
  refine Finset.prod_congr rfl ?_
  intro j _hj
  rw [Equiv.apply_symm_apply]
  by_cases hj : (j : ℕ) < t
  · simp [hj, congrFun (E j).basis_zero
      ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) j)]
  · simp [hj]

theorem avg_orderedMixedScalarFiniteTailFactor_mul
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (t : ℕ)
    (σ τ : MultiIndex (n + 1) m) :
    (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          orderedMixedScalarFiniteTailFactor probSeq E t x σ *
            orderedMixedScalarFiniteTailFactor probSeq E t x τ)
      =
    if orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ =
        orderedMixedScalarFiniteTailIndex (n := n) (m := m) t τ then
      1
    else
      0 := by
  classical
  let e := FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n
  let a := e.symm (orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ)
  let b := e.symm (orderedMixedScalarFiniteTailIndex (n := n) (m := m) t τ)
  have horth :=
    FiniteOrthonormalEnsemble.avg_tensorPrefixBasis_mul_tensorPrefixBasis
      probSeq E n a b
  have hσ :
      (fun x : NonemptyTensorPowerType Ω n =>
        orderedMixedScalarFiniteTailFactor probSeq E t x σ) =
        fun x : NonemptyTensorPowerType Ω n =>
          FiniteOrthonormalEnsemble.tensorPrefixBasis probSeq E n a x := by
    funext x
    rw [orderedMixedScalarFiniteTailFactor_eq_tensorPrefixBasis]
  have hτ :
      (fun x : NonemptyTensorPowerType Ω n =>
        orderedMixedScalarFiniteTailFactor probSeq E t x τ) =
        fun x : NonemptyTensorPowerType Ω n =>
          FiniteOrthonormalEnsemble.tensorPrefixBasis probSeq E n b x := by
    funext x
    rw [orderedMixedScalarFiniteTailFactor_eq_tensorPrefixBasis]
  calc
    (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          orderedMixedScalarFiniteTailFactor probSeq E t x σ *
            orderedMixedScalarFiniteTailFactor probSeq E t x τ)
        =
      (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          FiniteOrthonormalEnsemble.tensorPrefixBasis probSeq E n a x *
            FiniteOrthonormalEnsemble.tensorPrefixBasis probSeq E n b x) := by
        refine congrArg (FiniteProbabilityMass.avg _) ?_
        funext x
        rw [congrFun hσ x, congrFun hτ x]
    _ = if orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ =
          orderedMixedScalarFiniteTailIndex (n := n) (m := m) t τ then
        1
      else
        0 := by
        simpa [a, b, e] using horth

theorem orderedMixedScalar_head_tail_eq_iff
    (t : ℕ) (σ τ : MultiIndex (n + 1) m) :
    orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ =
          orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t τ ∧
        orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ =
          orderedMixedScalarFiniteTailIndex (n := n) (m := m) t τ
      ↔
    σ = τ := by
  constructor
  · rintro ⟨hhead, htail⟩
    ext j
    by_cases hj : (j : ℕ) < t
    · have h := congrFun hhead j
      have hval := congrArg Fin.val h
      simpa [orderedMixedScalarGaussianHeadIndex, hj] using hval
    · have h := congrFun htail j
      have hval := congrArg Fin.val h
      simpa [orderedMixedScalarFiniteTailIndex, hj] using hval
  · intro h
    subst τ
    exact ⟨rfl, rfl⟩

theorem orderedMixedScalar_head_tail_indicator_mul
    (t : ℕ) (σ τ : MultiIndex (n + 1) m) :
    (if orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ =
          orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t τ then
        (1 : ℝ)
      else
        0) *
      (if orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ =
          orderedMixedScalarFiniteTailIndex (n := n) (m := m) t τ then
        (1 : ℝ)
      else
        0)
      =
    if σ = τ then (1 : ℝ) else 0 := by
  classical
  by_cases hστ : σ = τ
  · subst τ
    simp
  · have hnot :
      ¬ (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ =
            orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t τ ∧
          orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ =
            orderedMixedScalarFiniteTailIndex (n := n) (m := m) t τ) := by
      intro hboth
      exact hστ ((orderedMixedScalar_head_tail_eq_iff (n := n) (m := m) t σ τ).mp hboth)
    by_cases hhead :
        orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ =
          orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t τ
    · have htail :
        orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ ≠
          orderedMixedScalarFiniteTailIndex (n := n) (m := m) t τ := by
        intro htail
        exact hnot ⟨hhead, htail⟩
      simp [hστ, hhead, htail]
    · simp [hστ, hhead]

theorem gaussianMean_avg_orderedMixedScalarMonomial_mul
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (t : ℕ)
    (σ τ : MultiIndex (n + 1) m) :
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
            (fun x : NonemptyTensorPowerType Ω n =>
              orderedMixedScalarMonomial probSeq E t z x σ *
                orderedMixedScalarMonomial probSeq E t z x τ))
      =
    if σ = τ then 1 else 0 := by
  classical
  let PB := FiniteProbabilityMass.tensorPrefixMass probSeq n
  let C : ℝ :=
    PB.avg
      (fun x : NonemptyTensorPowerType Ω n =>
        orderedMixedScalarFiniteTailFactor probSeq E t x σ *
          orderedMixedScalarFiniteTailFactor probSeq E t x τ)
  have hpoint :
      (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
        PB.avg
          (fun x : NonemptyTensorPowerType Ω n =>
            orderedMixedScalarMonomial probSeq E t z x σ *
              orderedMixedScalarMonomial probSeq E t z x τ))
        =
      fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
        (gaussianMonomialEval
            (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ) z *
          gaussianMonomialEval
            (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t τ) z) * C := by
    funext z
    unfold C PB
    have hrewrite :
        PB.avg
          (fun x : NonemptyTensorPowerType Ω n =>
            orderedMixedScalarMonomial probSeq E t z x σ *
              orderedMixedScalarMonomial probSeq E t z x τ)
          =
        PB.avg
          (fun x : NonemptyTensorPowerType Ω n =>
            (gaussianMonomialEval
                (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ) z *
              gaussianMonomialEval
                (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t τ) z) *
              (orderedMixedScalarFiniteTailFactor probSeq E t x σ *
                orderedMixedScalarFiniteTailFactor probSeq E t x τ)) := by
      refine congrArg (FiniteProbabilityMass.avg PB) ?_
      funext x
      unfold orderedMixedScalarMonomial
      rw [← gaussianMonomialEval_headIndex_mul_finiteTailFactor
          probSeq E t z x σ,
        ← gaussianMonomialEval_headIndex_mul_finiteTailFactor
          probSeq E t z x τ]
      ring
    rw [hrewrite]
    rw [FiniteProbabilityMass.avg_const_mul_left]
  rw [hpoint]
  unfold gaussianMean
  rw [MeasureTheory.integral_mul_const]
  rw [← gaussianMean]
  rw [MultilinearCoefficientModel.gaussianMean_gaussianMonomialEval_mul_gaussianMonomialEval]
  unfold C PB
  rw [avg_orderedMixedScalarFiniteTailFactor_mul probSeq E t σ τ]
  simpa [mul_assoc] using
    orderedMixedScalar_head_tail_indicator_mul (n := n) (m := m) t σ τ

theorem integrable_avg_orderedMixedScalarMonomial_mul
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (t : ℕ)
    (σ τ : MultiIndex (n + 1) m) :
    Integrable
      (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
        (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
          (fun x : NonemptyTensorPowerType Ω n =>
            orderedMixedScalarMonomial probSeq E t z x σ *
              orderedMixedScalarMonomial probSeq E t z x τ))
      (gaussianPi (gaussianCoeffTargetDim (n + 1) m)) := by
  classical
  let PB := FiniteProbabilityMass.tensorPrefixMass probSeq n
  let C : ℝ :=
    PB.avg
      (fun x : NonemptyTensorPowerType Ω n =>
        orderedMixedScalarFiniteTailFactor probSeq E t x σ *
          orderedMixedScalarFiniteTailFactor probSeq E t x τ)
  have hpoint :
      (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
        PB.avg
          (fun x : NonemptyTensorPowerType Ω n =>
            orderedMixedScalarMonomial probSeq E t z x σ *
              orderedMixedScalarMonomial probSeq E t z x τ))
        =
      fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
        (gaussianMonomialEval
            (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ) z *
          gaussianMonomialEval
            (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t τ) z) * C := by
    funext z
    unfold C PB
    have hrewrite :
        PB.avg
          (fun x : NonemptyTensorPowerType Ω n =>
            orderedMixedScalarMonomial probSeq E t z x σ *
              orderedMixedScalarMonomial probSeq E t z x τ)
          =
        PB.avg
          (fun x : NonemptyTensorPowerType Ω n =>
            (gaussianMonomialEval
                (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ) z *
              gaussianMonomialEval
                (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t τ) z) *
              (orderedMixedScalarFiniteTailFactor probSeq E t x σ *
                orderedMixedScalarFiniteTailFactor probSeq E t x τ)) := by
      refine congrArg (FiniteProbabilityMass.avg PB) ?_
      funext x
      unfold orderedMixedScalarMonomial
      rw [← gaussianMonomialEval_headIndex_mul_finiteTailFactor
          probSeq E t z x σ,
        ← gaussianMonomialEval_headIndex_mul_finiteTailFactor
          probSeq E t z x τ]
      ring
    rw [hrewrite]
    rw [FiniteProbabilityMass.avg_const_mul_left]
  rw [hpoint]
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    (integrable_gaussianMonomialEval_mul_gaussianMonomialEval
      (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ)
      (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t τ)).const_mul C

theorem gaussianMean_avg_orderedMixedScalarEval_mul_orderedMixedScalarEval
    (Q R : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (t : ℕ) :
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
            (fun x : NonemptyTensorPowerType Ω n =>
              Q.orderedMixedScalarEval probSeq E t z x *
                R.orderedMixedScalarEval probSeq E t z x))
      =
    ∑ σ : MultiIndex (n + 1) m, Q.coeff σ * R.coeff σ := by
  classical
  let D := gaussianCoeffTargetDim (n + 1) m
  let PB := FiniteProbabilityMass.tensorPrefixMass probSeq n
  have h_expand :
      (fun z : Fin D → ℝ =>
        PB.avg
          (fun x : NonemptyTensorPowerType Ω n =>
            Q.orderedMixedScalarEval probSeq E t z x *
              R.orderedMixedScalarEval probSeq E t z x))
        =
      fun z : Fin D → ℝ =>
        ∑ σ : MultiIndex (n + 1) m,
          ∑ τ : MultiIndex (n + 1) m,
            (Q.coeff σ * R.coeff τ) *
              PB.avg
                (fun x : NonemptyTensorPowerType Ω n =>
                  orderedMixedScalarMonomial probSeq E t z x σ *
                    orderedMixedScalarMonomial probSeq E t z x τ) := by
    funext z
    unfold PB
    rw [show
        (fun x : NonemptyTensorPowerType Ω n =>
          Q.orderedMixedScalarEval probSeq E t z x *
            R.orderedMixedScalarEval probSeq E t z x)
          =
        fun x : NonemptyTensorPowerType Ω n =>
          ∑ σ : MultiIndex (n + 1) m,
            ∑ τ : MultiIndex (n + 1) m,
              (Q.coeff σ * R.coeff τ) *
                (orderedMixedScalarMonomial probSeq E t z x σ *
                  orderedMixedScalarMonomial probSeq E t z x τ) by
      funext x
      rw [Q.orderedMixedScalarEval_eq_sum_orderedMixedScalarMonomial probSeq E t z x,
        R.orderedMixedScalarEval_eq_sum_orderedMixedScalarMonomial probSeq E t z x]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl ?_
      intro σ _hσ
      refine Finset.sum_congr rfl ?_
      intro τ _hτ
      ring]
    rw [FiniteProbabilityMass.avg_finset_sum_indexed]
    refine Finset.sum_congr rfl ?_
    intro σ _hσ
    rw [FiniteProbabilityMass.avg_finset_sum_indexed]
    refine Finset.sum_congr rfl ?_
    intro τ _hτ
    rw [FiniteProbabilityMass.avg_const_mul_left]
  rw [h_expand]
  unfold gaussianMean
  rw [MeasureTheory.integral_finsetSum
    (s := (Finset.univ : Finset (MultiIndex (n + 1) m)))
    (f := fun σ z =>
      ∑ τ : MultiIndex (n + 1) m,
        (Q.coeff σ * R.coeff τ) *
          PB.avg
            (fun x : NonemptyTensorPowerType Ω n =>
              orderedMixedScalarMonomial probSeq E t z x σ *
                orderedMixedScalarMonomial probSeq E t z x τ))]
  · refine Finset.sum_congr rfl ?_
    intro σ _hσ
    rw [MeasureTheory.integral_finsetSum
      (s := (Finset.univ : Finset (MultiIndex (n + 1) m)))
      (f := fun τ z =>
        (Q.coeff σ * R.coeff τ) *
          PB.avg
            (fun x : NonemptyTensorPowerType Ω n =>
              orderedMixedScalarMonomial probSeq E t z x σ *
                orderedMixedScalarMonomial probSeq E t z x τ))]
    · calc
        (∑ τ : MultiIndex (n + 1) m,
            ∫ (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ),
              (Q.coeff σ * R.coeff τ) *
                PB.avg
                  (fun x : NonemptyTensorPowerType Ω n =>
                    orderedMixedScalarMonomial probSeq E t z x σ *
                      orderedMixedScalarMonomial probSeq E t z x τ) ∂
                gaussianPi (gaussianCoeffTargetDim (n + 1) m))
            =
          ∑ τ : MultiIndex (n + 1) m,
            (Q.coeff σ * R.coeff τ) * (if σ = τ then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl ?_
            intro τ _hτ
            rw [MeasureTheory.integral_const_mul]
            change Q.coeff σ * R.coeff τ *
                gaussianMean (gaussianCoeffTargetDim (n + 1) m)
                  (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
                    PB.avg
                      (fun x : NonemptyTensorPowerType Ω n =>
                        orderedMixedScalarMonomial probSeq E t z x σ *
                          orderedMixedScalarMonomial probSeq E t z x τ))
              =
                Q.coeff σ * R.coeff τ * (if σ = τ then (1 : ℝ) else 0)
            rw [gaussianMean_avg_orderedMixedScalarMonomial_mul probSeq E t σ τ]
        _ = Q.coeff σ * R.coeff σ := by
            simp
    · intro τ _hτ
      exact
        (integrable_avg_orderedMixedScalarMonomial_mul probSeq E t σ τ).const_mul
          (Q.coeff σ * R.coeff τ)
  · intro σ _hσ
    refine integrable_finsetSum
      (s := (Finset.univ : Finset (MultiIndex (n + 1) m)))
      (f := fun τ z =>
        (Q.coeff σ * R.coeff τ) *
          PB.avg
            (fun x : NonemptyTensorPowerType Ω n =>
              orderedMixedScalarMonomial probSeq E t z x σ *
                orderedMixedScalarMonomial probSeq E t z x τ)) ?_
    intro τ _hτ
    exact
      (integrable_avg_orderedMixedScalarMonomial_mul probSeq E t σ τ).const_mul
        (Q.coeff σ * R.coeff τ)

theorem orderedMixedScalarSecondMoment_eq_secondMomentCoeff
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (t : ℕ) :
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
            (fun x : NonemptyTensorPowerType Ω n =>
              (Q.orderedMixedScalarEval probSeq E t z x) ^ (2 : ℕ)))
      =
    Q.secondMomentCoeff := by
  calc
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
            (fun x : NonemptyTensorPowerType Ω n =>
              (Q.orderedMixedScalarEval probSeq E t z x) ^ (2 : ℕ)))
        =
      gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
            (fun x : NonemptyTensorPowerType Ω n =>
              Q.orderedMixedScalarEval probSeq E t z x *
                Q.orderedMixedScalarEval probSeq E t z x)) := by
        refine congrArg (gaussianMean (gaussianCoeffTargetDim (n + 1) m)) ?_
        funext z
        refine congrArg (FiniteProbabilityMass.avg _) ?_
        funext x
        ring
    _ = ∑ σ : MultiIndex (n + 1) m, Q.coeff σ * Q.coeff σ :=
        Q.gaussianMean_avg_orderedMixedScalarEval_mul_orderedMixedScalarEval Q
          probSeq E t
    _ = Q.secondMomentCoeff := by
        simp [secondMomentCoeff, coeffSq, pow_two]

theorem orderedMixedScalarActiveSecondMoment_eq_influence
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1)) :
    Q.orderedMixedScalarActiveSecondMoment probSeq E i = Q.influence i := by
  unfold orderedMixedScalarActiveSecondMoment
  rw [(Q.coordinateActivePart i).orderedMixedScalarSecondMoment_eq_secondMomentCoeff
    probSeq E (i : ℕ)]
  exact secondMomentCoeff_coordinateActivePart_eq_influence Q i

theorem orderedMixedScalarActiveSecondMoment_nonneg
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1)) :
    0 ≤ Q.orderedMixedScalarActiveSecondMoment probSeq E i := by
  rw [Q.orderedMixedScalarActiveSecondMoment_eq_influence probSeq E i]
  exact Q.influence_nonneg i

theorem orderedMixedScalarActiveSecondMoment_lowDegreePart_eq_lowDegreeInfluence
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (d : ℕ) (i : Fin (n + 1)) :
    (Q.lowDegreePart d).orderedMixedScalarActiveSecondMoment probSeq E i =
      Q.lowDegreeInfluence d i := by
  rw [(Q.lowDegreePart d).orderedMixedScalarActiveSecondMoment_eq_influence
    probSeq E i]
  exact Q.influence_lowDegreePart_eq d i

/--
For `Q` of degree at most `d`, the third moment of the ordered active block at coordinate `i` is at
most `propBddCjAlphaFactor α d * Inf_i^{≤ d}(Q)^{3/2}`.

The mixed Parseval identity (second moment = influence) is proved here; the remaining hypothesis
`hmixedL3L2` is the mixed-product hypercontractive `L^3`-`L^2` estimate for the active block.
-/
theorem orderedMixedScalarActiveMoment3_le_propBddCjAlphaFactor_of_supportedDegreeLE
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1)) (α : ℝ) {d : ℕ}
    (hsupp : Q.supportedDegreeLE d)
    (hmixedL3L2 :
      Q.orderedMixedScalarActiveMoment3 probSeq E i
        ≤ propBddCjAlphaFactor α d *
          (Q.orderedMixedScalarActiveSecondMoment probSeq E i) ^ (3 / 2 : ℝ)) :
    Q.orderedMixedScalarActiveMoment3 probSeq E i
      ≤
    propBddCjAlphaFactor α d *
      (Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i)) := by
  refine Q.orderedMixedScalarActiveMoment3_le_propBddCjAlphaFactor_lowDegreeInfluence
    probSeq E i α d hmixedL3L2 ?_ ?_
  · exact Q.orderedMixedScalarActiveSecondMoment_nonneg probSeq E i
  · rw [Q.orderedMixedScalarActiveSecondMoment_eq_influence probSeq E i]
    rw [Q.influence_eq_lowDegreeInfluence_of_supportedDegreeLE hsupp i]

/--
Source-cubic form of
`orderedMixedScalarActiveMoment3_le_propBddCjAlphaFactor_of_supportedDegreeLE`.
-/
theorem mixedFiniteGaussianSourceCubic_orderedMixedScalarStep_le_propBddCjAlphaFactor_of_supportedDegreeLE
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1)) (α : ℝ) {d : ℕ}
    (hsupp : Q.supportedDegreeLE d)
    (hmixedL3L2 :
      Q.orderedMixedScalarActiveMoment3 probSeq E i
        ≤ propBddCjAlphaFactor α d *
          (Q.orderedMixedScalarActiveSecondMoment probSeq E i) ^ (3 / 2 : ℝ)) :
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          FiniteProbabilityMass.mixedFiniteGaussianSourceCubic
            (FiniteProbabilityMass.tensorPrefixMass probSeq n)
            (probSeq i) (E i)
            (Q.orderedMixedScalarStepCoeff probSeq E i) z)
      ≤
    propBddCjAlphaFactor α d *
      (Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i)) := by
  rw [Q.mixedFiniteGaussianSourceCubic_orderedMixedScalarStep_eq_activeMoment3
    probSeq E i]
  exact Q.orderedMixedScalarActiveMoment3_le_propBddCjAlphaFactor_of_supportedDegreeLE
    probSeq E i α hsupp hmixedL3L2

/--
The bound of `orderedMixedScalarActiveMoment3_le_propBddCjAlphaFactor_of_supportedDegreeLE` for the
low-degree part `Q^{≤ d}` of an arbitrary `Q`, stated with the low-degree influence of `Q`. This
is the form used after replacing `Q` by `Q^{≤ d}`.
-/
theorem orderedMixedScalarActiveMoment3_lowDegreePart_le_propBddCjAlphaFactor
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1)) (α : ℝ) (d : ℕ)
    (hmixedL3L2 :
      (Q.lowDegreePart d).orderedMixedScalarActiveMoment3 probSeq E i
        ≤ propBddCjAlphaFactor α d *
          ((Q.lowDegreePart d).orderedMixedScalarActiveSecondMoment probSeq E i) ^
            (3 / 2 : ℝ)) :
    (Q.lowDegreePart d).orderedMixedScalarActiveMoment3 probSeq E i
      ≤
    propBddCjAlphaFactor α d *
      (Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i)) := by
  have hbase :=
    (Q.lowDegreePart d).orderedMixedScalarActiveMoment3_le_propBddCjAlphaFactor_of_supportedDegreeLE
      probSeq E i α (Q.lowDegreePart_supportedDegreeLE d) hmixedL3L2
  rwa [Q.lowDegreeInfluence_lowDegreePart_eq d i] at hbase

/-- The source-cubic form of
`orderedMixedScalarActiveMoment3_lowDegreePart_le_propBddCjAlphaFactor`. -/
theorem mixedFiniteGaussianSourceCubic_orderedMixedScalarStep_lowDegreePart_le_propBddCjAlphaFactor
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1)) (α : ℝ) (d : ℕ)
    (hmixedL3L2 :
      (Q.lowDegreePart d).orderedMixedScalarActiveMoment3 probSeq E i
        ≤ propBddCjAlphaFactor α d *
          ((Q.lowDegreePart d).orderedMixedScalarActiveSecondMoment probSeq E i) ^
            (3 / 2 : ℝ)) :
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          FiniteProbabilityMass.mixedFiniteGaussianSourceCubic
            (FiniteProbabilityMass.tensorPrefixMass probSeq n)
            (probSeq i) (E i)
            ((Q.lowDegreePart d).orderedMixedScalarStepCoeff probSeq E i) z)
      ≤
    propBddCjAlphaFactor α d *
      (Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i)) := by
  rw [(Q.lowDegreePart d).mixedFiniteGaussianSourceCubic_orderedMixedScalarStep_eq_activeMoment3
    probSeq E i]
  exact Q.orderedMixedScalarActiveMoment3_lowDegreePart_le_propBddCjAlphaFactor
    probSeq E i α d hmixedL3L2

end MultilinearCoefficientModel

end

end Invariance.Mossel
