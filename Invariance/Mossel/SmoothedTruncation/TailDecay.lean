import Invariance.Mossel.SmoothedTruncation.Endpoint

/-!
# Exponentially decaying high-degree tails

In Mossel's Theorem 4.2 the high-degree variance of the smoothed polynomial decays
exponentially: `Var_{>d}(Q) ≤ e^{-2γd}`. This file converts that bound into explicit error terms
for the coefficient-level two-mass invariance estimates of
`Invariance.Mossel.SmoothedTruncation.Endpoint`: the `ζ = trunc` estimate holds with error
`η + 4k e^{-γd}` and the `χ = truncProd` estimate with error `η + 2k e^{-γd}`, where `η` is the
error for the degree-`≤ d` parts.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {m n k : ℕ}

theorem sqrt_highDegreeVariance_le_exp_of_le_exp_sq
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    {γ : ℝ} (d : ℕ)
    (htail : Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ)) :
    Real.sqrt (Q.highDegreeVariance d) ≤ Real.exp (-γ * d) := by
  have he_nonneg : 0 ≤ Real.exp (-γ * d) := (Real.exp_pos _).le
  calc
    Real.sqrt (Q.highDegreeVariance d)
        ≤ Real.sqrt ((Real.exp (-γ * d)) ^ (2 : ℕ)) :=
          Real.sqrt_le_sqrt htail
    _ = Real.exp (-γ * d) := by
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg he_nonneg]

theorem highDegreeVariance_le_exp_of_le_exp_sq
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    {γ : ℝ} (hγ : 0 ≤ γ) (d : ℕ)
    (htail : Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ)) :
    Q.highDegreeVariance d ≤ Real.exp (-γ * d) := by
  let e := Real.exp (-γ * d)
  have he_nonneg : 0 ≤ e := (Real.exp_pos _).le
  have he_le_one : e ≤ 1 := by
    have hnonpos : -γ * (d : ℝ) ≤ 0 := by
      have hd_nonneg : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
      have hmul_nonneg : 0 ≤ γ * (d : ℝ) := mul_nonneg hγ hd_nonneg
      nlinarith
    have h := Real.exp_le_exp.mpr hnonpos
    simpa [e] using h
  have he_sq_le : e ^ (2 : ℕ) ≤ e := by
    nlinarith
  exact htail.trans he_sq_le

theorem sqrt_highDegreeVariance_add_highDegreeVariance_le_two_exp
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    {γ : ℝ} (hγ : 0 ≤ γ) (d : ℕ)
    (htail : Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ)) :
    Real.sqrt (Q.highDegreeVariance d) + Q.highDegreeVariance d
      ≤ 2 * Real.exp (-γ * d) := by
  have hsqrt := Q.sqrt_highDegreeVariance_le_exp_of_le_exp_sq d htail
  have hvar := Q.highDegreeVariance_le_exp_of_le_exp_sq hγ d htail
  nlinarith

variable {ΩR ΩS : Type*} [Fintype ΩR] [Fintype ΩS]

/--
Mossel's Theorem 4.2 for `ζ = trunc` with an exponentially decaying tail. Let `Q` be a
`k`-vector of multilinear polynomials, evaluated on two product ensembles `ER`, `ES` with values
in `[0,1]`. Suppose `Var_{>d}(Q) ≤ e^{-2γd}` with `γ ≥ 0`, the degree-`≤ d` parts have
coordinate second moments at most `1`, and their `trunc` expectations differ by at most `η`. Then
the `trunc` expectations of the full evaluations differ by at most `η + 4k e^{-γd}`.
-/
theorem abs_avg_trunc_tensorPrefixEval_twoMass_le_low_error_add_expTail
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (PR : ℕ → FiniteProbabilityMass ΩR)
    (PS : ℕ → FiniteProbabilityMass ΩS)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (d : ℕ) {η γ : ℝ}
    (hγ : 0 ≤ γ)
    (htail : Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ))
    (hRmem : ∀ x : NonemptyTensorPowerType ΩR n, ∀ j : Fin k,
      0 ≤ Q.tensorPrefixEval PR ER x j ∧ Q.tensorPrefixEval PR ER x j ≤ 1)
    (hSmem : ∀ x : NonemptyTensorPowerType ΩS n, ∀ j : Fin k,
      0 ≤ Q.tensorPrefixEval PS ES x j ∧ Q.tensorPrefixEval PS ES x j ≤ 1)
    (hlow :
      |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
          (fun x : NonemptyTensorPowerType ΩR n =>
            trunc (Q.lowDegreeTensorPrefixEval PR ER d x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS n).avg
          (fun x : NonemptyTensorPowerType ΩS n =>
            trunc (Q.lowDegreeTensorPrefixEval PS ES d x))| ≤ η)
    (hlowR : ∀ j : Fin k,
      (FiniteProbabilityMass.tensorPrefixMass PR n).secondMoment
          (fun x : NonemptyTensorPowerType ΩR n =>
            Q.lowDegreeTensorPrefixEval PR ER d x j)
        ≤ 1)
    (hlowS : ∀ j : Fin k,
      (FiniteProbabilityMass.tensorPrefixMass PS n).secondMoment
          (fun x : NonemptyTensorPowerType ΩS n =>
            Q.lowDegreeTensorPrefixEval PS ES d x j)
        ≤ 1) :
    |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
        (fun x : NonemptyTensorPowerType ΩR n =>
          trunc (Q.tensorPrefixEval PR ER x)) -
      (FiniteProbabilityMass.tensorPrefixMass PS n).avg
        (fun x : NonemptyTensorPowerType ΩS n =>
          trunc (Q.tensorPrefixEval PS ES x))|
      ≤ η + 4 * (k : ℝ) * Real.exp (-γ * d) := by
  have hbase :=
    Q.abs_avg_trunc_tensorPrefixEval_twoMass_le_low_error_add_highDegreeVariance
      PR PS ER ES d hRmem hSmem hlow hlowR hlowS
  have htail_budget :=
    Q.sqrt_highDegreeVariance_add_highDegreeVariance_le_two_exp hγ d htail
  have hk_nonneg : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  calc
    |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
        (fun x : NonemptyTensorPowerType ΩR n =>
          trunc (Q.tensorPrefixEval PR ER x)) -
      (FiniteProbabilityMass.tensorPrefixMass PS n).avg
        (fun x : NonemptyTensorPowerType ΩS n =>
          trunc (Q.tensorPrefixEval PS ES x))|
        ≤ η +
          (k : ℝ) * (Real.sqrt (Q.highDegreeVariance d) + Q.highDegreeVariance d) +
          (k : ℝ) * (Real.sqrt (Q.highDegreeVariance d) + Q.highDegreeVariance d) := hbase
    _ ≤ η + 4 * (k : ℝ) * Real.exp (-γ * d) := by
          nlinarith [mul_le_mul_of_nonneg_left htail_budget hk_nonneg]

/--
Mossel's Theorem 4.2 for `χ = truncProd` with an exponentially decaying tail: if
`Var_{>d}(Q) ≤ e^{-2γd}` and the degree-`≤ d` parts have `truncProd` expectations within `η`, the
full evaluations have `truncProd` expectations within `η + 2k e^{-γd}`.
-/
theorem abs_avg_truncProd_tensorPrefixEval_twoMass_le_low_error_add_expTail
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (PR : ℕ → FiniteProbabilityMass ΩR)
    (PS : ℕ → FiniteProbabilityMass ΩS)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (d : ℕ) {η γ : ℝ}
    (htail : Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ))
    (hlow :
      |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
          (fun x : NonemptyTensorPowerType ΩR n =>
            truncProd (Q.lowDegreeTensorPrefixEval PR ER d x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS n).avg
          (fun x : NonemptyTensorPowerType ΩS n =>
            truncProd (Q.lowDegreeTensorPrefixEval PS ES d x))| ≤ η) :
    |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
        (fun x : NonemptyTensorPowerType ΩR n =>
          truncProd (Q.tensorPrefixEval PR ER x)) -
      (FiniteProbabilityMass.tensorPrefixMass PS n).avg
        (fun x : NonemptyTensorPowerType ΩS n =>
          truncProd (Q.tensorPrefixEval PS ES x))|
      ≤ η + 2 * (k : ℝ) * Real.exp (-γ * d) := by
  have hbase :=
    Q.abs_avg_truncProd_tensorPrefixEval_twoMass_le_low_error_add_highDegreeVariance
      PR PS ER ES d hlow
  have hsqrt := Q.sqrt_highDegreeVariance_le_exp_of_le_exp_sq d htail
  have hk_nonneg : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  calc
    |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
        (fun x : NonemptyTensorPowerType ΩR n =>
          truncProd (Q.tensorPrefixEval PR ER x)) -
      (FiniteProbabilityMass.tensorPrefixMass PS n).avg
        (fun x : NonemptyTensorPowerType ΩS n =>
          truncProd (Q.tensorPrefixEval PS ES x))|
        ≤ η + (k : ℝ) * Real.sqrt (Q.highDegreeVariance d) +
          (k : ℝ) * Real.sqrt (Q.highDegreeVariance d) := hbase
    _ ≤ η + 2 * (k : ℝ) * Real.exp (-γ * d) := by
          nlinarith [mul_le_mul_of_nonneg_left hsqrt hk_nonneg]

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
