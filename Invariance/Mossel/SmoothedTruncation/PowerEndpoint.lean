import Invariance.Mossel.SmoothedTruncation.TailDecay

/-!
# Power-law bounds for Mossel's smoothed truncation theorem

This file proves the coefficient-model form of the conclusion of Theorem 4.2 of Mossel,
*Gaussian bounds for noise correlation of functions*, for `ζ = trunc` and `χ = truncProd`.
Given `A > 1` and `K ≥ log A + 1`, there are `c, C > 0` such that, with
`d = smoothedTruncationPowerDegree c K τ`, an invariance estimate `L A^d τ^β` for the
degree-`≤ d` part and a high-degree variance at most `e^{-2γd}` give
`C τ^{cγ/K}` for the full polynomial. The high-degree tail and the choice of `d` are handled here;
the low-degree estimate is a hypothesis.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

/--
Scalar power-law optimization: for `A > 1`, `K ≥ log A + 1` and `M ≥ 0` there are `c, C > 0`
such that `A^d τ^{1/3} + M e^{-γd} ≤ C τ^{cγ/K}` for all `0 < γ < 1` and `0 < τ < 1/2`, where
`d = smoothedTruncationPowerDegree c K τ`.
-/
theorem smoothedTruncationRawErrorWithTailCoeff_le_powerLaw
    {A K M : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K) (hM : 0 ≤ M) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ γ τ : ℝ,
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree c K τ
        A ^ d * τ ^ (1 / 3 : ℝ) + M * Real.exp (-γ * d)
          ≤ C * τ ^ (c * γ / K) := by
  have hlogA : 0 < Real.log A := Real.log_pos hA
  have hKpos : 0 < K := by
    linarith
  rcases exp_neg_gamma_smoothedTruncationPowerDegree_le
      (K := K) (c := (1 / 6 : ℝ)) hKpos (by norm_num) with
    ⟨Ctail, hCtail, htail⟩
  refine ⟨1 / 6, A + M * Ctail, by norm_num, ?_, ?_⟩
  · have hApos : 0 < A := lt_trans zero_lt_one hA
    have hMC_nonneg : 0 ≤ M * Ctail := mul_nonneg hM hCtail.le
    linarith
  · intro γ τ hγ0 hγ1 hτ0 hτ1 d
    have hlow :
        A ^ d * τ ^ (1 / 3 : ℝ)
          ≤ A * τ ^ ((1 / 6 : ℝ) * γ / K) := by
      simpa [d] using
        lowDegreeError_smoothedTruncationPowerDegree_le
          (A := A) (K := K) hA hK γ τ hγ0 hγ1 hτ0 hτ1
    have htail' :
        Real.exp (-γ * d)
          ≤ Ctail * τ ^ ((1 / 6 : ℝ) * γ / K) := by
      simpa [d] using htail γ τ hγ0 hγ1 hτ0 hτ1
    have htailM :
        M * Real.exp (-γ * d)
          ≤ M * (Ctail * τ ^ ((1 / 6 : ℝ) * γ / K)) :=
      mul_le_mul_of_nonneg_left htail' hM
    have hpow_nonneg : 0 ≤ τ ^ ((1 / 6 : ℝ) * γ / K) := by
      positivity
    nlinarith

namespace VectorMultilinearCoefficientModel

variable {ΩR ΩS : Type*} [Fintype ΩR] [Fintype ΩS]
variable {m n k : ℕ}

/--
Power-law bound for `ζ = trunc` with a general low-degree exponent `β > 0`. For `A > 1` and
`K ≥ log A + 1` there are `c, C > 0` such that, for `0 < γ < 1`, `0 < τ < 1/2` and
`d = smoothedTruncationPowerDegree c K τ`: if both evaluations of `Q` take values in `[0,1]^k`,
the averages of `ζ` of the degree-`≤ d` parts differ by at most `A^d τ^β`, the low-degree parts
have componentwise second moment at most `1`, and the high-degree variance is at most
`e^{-2γd}`, then the averages of `ζ(Q)` differ by at most `C τ^{cγ/K}`.
-/
theorem abs_avg_trunc_tensorPrefixEval_twoMass_le_powerLaw_of_lowExponent
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (PR : ℕ → FiniteProbabilityMass ΩR)
    (PS : ℕ → FiniteProbabilityMass ΩS)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {A K β : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K)
    (hβ : 0 < β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ γ τ : ℝ,
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree c K τ
        (∀ x : NonemptyTensorPowerType ΩR n, ∀ j : Fin k,
          0 ≤ Q.tensorPrefixEval PR ER x j ∧ Q.tensorPrefixEval PR ER x j ≤ 1) →
        (∀ x : NonemptyTensorPowerType ΩS n, ∀ j : Fin k,
          0 ≤ Q.tensorPrefixEval PS ES x j ∧ Q.tensorPrefixEval PS ES x j ≤ 1) →
        |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
            (fun x : NonemptyTensorPowerType ΩR n =>
              trunc (Q.lowDegreeTensorPrefixEval PR ER d x)) -
          (FiniteProbabilityMass.tensorPrefixMass PS n).avg
            (fun x : NonemptyTensorPowerType ΩS n =>
              trunc (Q.lowDegreeTensorPrefixEval PS ES d x))|
          ≤ A ^ d * τ ^ β →
        (∀ j : Fin k,
          (FiniteProbabilityMass.tensorPrefixMass PR n).secondMoment
              (fun x : NonemptyTensorPowerType ΩR n =>
                Q.lowDegreeTensorPrefixEval PR ER d x j)
            ≤ 1) →
        (∀ j : Fin k,
          (FiniteProbabilityMass.tensorPrefixMass PS n).secondMoment
              (fun x : NonemptyTensorPowerType ΩS n =>
                Q.lowDegreeTensorPrefixEval PS ES d x j)
            ≤ 1) →
        Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) →
        |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
            (fun x : NonemptyTensorPowerType ΩR n =>
              trunc (Q.tensorPrefixEval PR ER x)) -
          (FiniteProbabilityMass.tensorPrefixMass PS n).avg
            (fun x : NonemptyTensorPowerType ΩS n =>
              trunc (Q.tensorPrefixEval PS ES x))|
          ≤ C * τ ^ (c * γ / K) := by
  rcases smoothedTruncationRawErrorWithExponentTailCoeff_le_powerLaw
      (A := A) (K := K) (M := 4 * (k : ℝ)) (β := β) hA hK
      (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) hβ with
    ⟨c, C, hc, hC, hpower⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro γ τ hγ0 hγ1 hτ0 hτ1 d hRmem hSmem hlow hlowR hlowS htail
  have hend :=
    Q.abs_avg_trunc_tensorPrefixEval_twoMass_le_low_error_add_expTail
      PR PS ER ES d hγ0.le htail hRmem hSmem hlow hlowR hlowS
  exact hend.trans (by
    simpa [d, mul_assoc] using hpower γ τ hγ0 hγ1 hτ0 hτ1)

/--
`abs_avg_trunc_tensorPrefixEval_twoMass_le_powerLaw_of_lowExponent` with a constant `L ≥ 0` in
the low-degree hypothesis, which reads `L A^d τ^β`. This is the form produced by a smooth
approximation and the invariance principle, where `L = 2C₀ + C₁`.
-/
theorem abs_avg_trunc_tensorPrefixEval_twoMass_le_powerLaw_of_lowCoeff
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (PR : ℕ → FiniteProbabilityMass ΩR)
    (PS : ℕ → FiniteProbabilityMass ΩS)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {A K L β : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K)
    (hL : 0 ≤ L) (hβ : 0 < β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ γ τ : ℝ,
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree c K τ
        (∀ x : NonemptyTensorPowerType ΩR n, ∀ j : Fin k,
          0 ≤ Q.tensorPrefixEval PR ER x j ∧ Q.tensorPrefixEval PR ER x j ≤ 1) →
        (∀ x : NonemptyTensorPowerType ΩS n, ∀ j : Fin k,
          0 ≤ Q.tensorPrefixEval PS ES x j ∧ Q.tensorPrefixEval PS ES x j ≤ 1) →
        |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
            (fun x : NonemptyTensorPowerType ΩR n =>
              trunc (Q.lowDegreeTensorPrefixEval PR ER d x)) -
          (FiniteProbabilityMass.tensorPrefixMass PS n).avg
            (fun x : NonemptyTensorPowerType ΩS n =>
              trunc (Q.lowDegreeTensorPrefixEval PS ES d x))|
          ≤ L * (A ^ d * τ ^ β) →
        (∀ j : Fin k,
          (FiniteProbabilityMass.tensorPrefixMass PR n).secondMoment
              (fun x : NonemptyTensorPowerType ΩR n =>
                Q.lowDegreeTensorPrefixEval PR ER d x j)
            ≤ 1) →
        (∀ j : Fin k,
          (FiniteProbabilityMass.tensorPrefixMass PS n).secondMoment
              (fun x : NonemptyTensorPowerType ΩS n =>
                Q.lowDegreeTensorPrefixEval PS ES d x j)
            ≤ 1) →
        Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) →
        |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
            (fun x : NonemptyTensorPowerType ΩR n =>
              trunc (Q.tensorPrefixEval PR ER x)) -
          (FiniteProbabilityMass.tensorPrefixMass PS n).avg
            (fun x : NonemptyTensorPowerType ΩS n =>
              trunc (Q.tensorPrefixEval PS ES x))|
          ≤ C * τ ^ (c * γ / K) := by
  rcases smoothedTruncationRawErrorWithCoeffsExponentTailCoeff_le_powerLaw
      (A := A) (K := K) (L := L) (M := 4 * (k : ℝ)) (β := β) hA hK hL
      (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) hβ with
    ⟨c, C, hc, hC, hpower⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro γ τ hγ0 hγ1 hτ0 hτ1 d hRmem hSmem hlow hlowR hlowS htail
  have hend :=
    Q.abs_avg_trunc_tensorPrefixEval_twoMass_le_low_error_add_expTail
      PR PS ER ES d hγ0.le htail hRmem hSmem hlow hlowR hlowS
  exact hend.trans (by
    simpa [d, mul_assoc] using hpower γ τ hγ0 hγ1 hτ0 hτ1)

/--
Power-law bound for `ζ = trunc` in Mossel's Theorem 4.2, with low-degree hypothesis
`A^d τ^{1/3}`.
-/
theorem abs_avg_trunc_tensorPrefixEval_twoMass_le_powerLaw
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (PR : ℕ → FiniteProbabilityMass ΩR)
    (PS : ℕ → FiniteProbabilityMass ΩS)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {A K : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ γ τ : ℝ,
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree c K τ
        (∀ x : NonemptyTensorPowerType ΩR n, ∀ j : Fin k,
          0 ≤ Q.tensorPrefixEval PR ER x j ∧ Q.tensorPrefixEval PR ER x j ≤ 1) →
        (∀ x : NonemptyTensorPowerType ΩS n, ∀ j : Fin k,
          0 ≤ Q.tensorPrefixEval PS ES x j ∧ Q.tensorPrefixEval PS ES x j ≤ 1) →
        |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
            (fun x : NonemptyTensorPowerType ΩR n =>
              trunc (Q.lowDegreeTensorPrefixEval PR ER d x)) -
          (FiniteProbabilityMass.tensorPrefixMass PS n).avg
            (fun x : NonemptyTensorPowerType ΩS n =>
              trunc (Q.lowDegreeTensorPrefixEval PS ES d x))|
          ≤ A ^ d * τ ^ (1 / 3 : ℝ) →
        (∀ j : Fin k,
          (FiniteProbabilityMass.tensorPrefixMass PR n).secondMoment
              (fun x : NonemptyTensorPowerType ΩR n =>
                Q.lowDegreeTensorPrefixEval PR ER d x j)
            ≤ 1) →
        (∀ j : Fin k,
          (FiniteProbabilityMass.tensorPrefixMass PS n).secondMoment
              (fun x : NonemptyTensorPowerType ΩS n =>
                Q.lowDegreeTensorPrefixEval PS ES d x j)
            ≤ 1) →
        Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) →
        |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
            (fun x : NonemptyTensorPowerType ΩR n =>
              trunc (Q.tensorPrefixEval PR ER x)) -
          (FiniteProbabilityMass.tensorPrefixMass PS n).avg
            (fun x : NonemptyTensorPowerType ΩS n =>
              trunc (Q.tensorPrefixEval PS ES x))|
          ≤ C * τ ^ (c * γ / K) := by
  rcases smoothedTruncationRawErrorWithTailCoeff_le_powerLaw
      (A := A) (K := K) (M := 4 * (k : ℝ)) hA hK
      (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) with
    ⟨c, C, hc, hC, hpower⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro γ τ hγ0 hγ1 hτ0 hτ1 d hRmem hSmem hlow hlowR hlowS htail
  have hend :=
    Q.abs_avg_trunc_tensorPrefixEval_twoMass_le_low_error_add_expTail
      PR PS ER ES d hγ0.le htail hRmem hSmem hlow hlowR hlowS
  exact hend.trans (by
    simpa [d, mul_assoc] using hpower γ τ hγ0 hγ1 hτ0 hτ1)

/--
Power-law bound for `χ = truncProd` with a general low-degree exponent `β > 0`. For `A > 1` and
`K ≥ log A + 1` there are `c, C > 0` such that, for `0 < γ < 1`, `0 < τ < 1/2` and
`d = smoothedTruncationPowerDegree c K τ`: if the averages of `χ` of the degree-`≤ d` parts
differ by at most `A^d τ^β` and the high-degree variance is at most `e^{-2γd}`, then the averages
of `χ(Q)` differ by at most `C τ^{cγ/K}`.

The smooth approximation of `χ` has derivative growth `λ^{-2}`, which gives `β = 1/6`.
-/
theorem abs_avg_truncProd_tensorPrefixEval_twoMass_le_powerLaw_of_lowExponent
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (PR : ℕ → FiniteProbabilityMass ΩR)
    (PS : ℕ → FiniteProbabilityMass ΩS)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {A K β : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K)
    (hβ : 0 < β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ γ τ : ℝ,
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree c K τ
        |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
            (fun x : NonemptyTensorPowerType ΩR n =>
              truncProd (Q.lowDegreeTensorPrefixEval PR ER d x)) -
          (FiniteProbabilityMass.tensorPrefixMass PS n).avg
            (fun x : NonemptyTensorPowerType ΩS n =>
              truncProd (Q.lowDegreeTensorPrefixEval PS ES d x))|
          ≤ A ^ d * τ ^ β →
        Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) →
        |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
            (fun x : NonemptyTensorPowerType ΩR n =>
              truncProd (Q.tensorPrefixEval PR ER x)) -
          (FiniteProbabilityMass.tensorPrefixMass PS n).avg
            (fun x : NonemptyTensorPowerType ΩS n =>
              truncProd (Q.tensorPrefixEval PS ES x))|
          ≤ C * τ ^ (c * γ / K) := by
  rcases smoothedTruncationRawErrorWithExponentTailCoeff_le_powerLaw
      (A := A) (K := K) (M := 2 * (k : ℝ)) (β := β) hA hK
      (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) hβ with
    ⟨c, C, hc, hC, hpower⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro γ τ hγ0 hγ1 hτ0 hτ1 d hlow htail
  have hend :=
    Q.abs_avg_truncProd_tensorPrefixEval_twoMass_le_low_error_add_expTail
      PR PS ER ES d htail hlow
  exact hend.trans (by
    simpa [d, mul_assoc] using hpower γ τ hγ0 hγ1 hτ0 hτ1)

/--
`abs_avg_truncProd_tensorPrefixEval_twoMass_le_powerLaw_of_lowExponent` with a constant `L ≥ 0`
in the low-degree hypothesis, which reads `L A^d τ^β`.
-/
theorem abs_avg_truncProd_tensorPrefixEval_twoMass_le_powerLaw_of_lowCoeff
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (PR : ℕ → FiniteProbabilityMass ΩR)
    (PS : ℕ → FiniteProbabilityMass ΩS)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {A K L β : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K)
    (hL : 0 ≤ L) (hβ : 0 < β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ γ τ : ℝ,
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree c K τ
        |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
            (fun x : NonemptyTensorPowerType ΩR n =>
              truncProd (Q.lowDegreeTensorPrefixEval PR ER d x)) -
          (FiniteProbabilityMass.tensorPrefixMass PS n).avg
            (fun x : NonemptyTensorPowerType ΩS n =>
              truncProd (Q.lowDegreeTensorPrefixEval PS ES d x))|
          ≤ L * (A ^ d * τ ^ β) →
        Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) →
        |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
            (fun x : NonemptyTensorPowerType ΩR n =>
              truncProd (Q.tensorPrefixEval PR ER x)) -
          (FiniteProbabilityMass.tensorPrefixMass PS n).avg
            (fun x : NonemptyTensorPowerType ΩS n =>
              truncProd (Q.tensorPrefixEval PS ES x))|
          ≤ C * τ ^ (c * γ / K) := by
  rcases smoothedTruncationRawErrorWithCoeffsExponentTailCoeff_le_powerLaw
      (A := A) (K := K) (L := L) (M := 2 * (k : ℝ)) (β := β) hA hK hL
      (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) hβ with
    ⟨c, C, hc, hC, hpower⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro γ τ hγ0 hγ1 hτ0 hτ1 d hlow htail
  have hend :=
    Q.abs_avg_truncProd_tensorPrefixEval_twoMass_le_low_error_add_expTail
      PR PS ER ES d htail hlow
  exact hend.trans (by
    simpa [d, mul_assoc] using hpower γ τ hγ0 hγ1 hτ0 hτ1)

/--
Power-law bound for `χ = truncProd` in Mossel's Theorem 4.2, with low-degree hypothesis
`A^d τ^{1/3}`.
-/
theorem abs_avg_truncProd_tensorPrefixEval_twoMass_le_powerLaw
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (PR : ℕ → FiniteProbabilityMass ΩR)
    (PS : ℕ → FiniteProbabilityMass ΩS)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {A K : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ γ τ : ℝ,
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree c K τ
        |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
            (fun x : NonemptyTensorPowerType ΩR n =>
              truncProd (Q.lowDegreeTensorPrefixEval PR ER d x)) -
          (FiniteProbabilityMass.tensorPrefixMass PS n).avg
            (fun x : NonemptyTensorPowerType ΩS n =>
              truncProd (Q.lowDegreeTensorPrefixEval PS ES d x))|
          ≤ A ^ d * τ ^ (1 / 3 : ℝ) →
        Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) →
        |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
            (fun x : NonemptyTensorPowerType ΩR n =>
              truncProd (Q.tensorPrefixEval PR ER x)) -
          (FiniteProbabilityMass.tensorPrefixMass PS n).avg
            (fun x : NonemptyTensorPowerType ΩS n =>
              truncProd (Q.tensorPrefixEval PS ES x))|
          ≤ C * τ ^ (c * γ / K) := by
  rcases smoothedTruncationRawErrorWithTailCoeff_le_powerLaw
      (A := A) (K := K) (M := 2 * (k : ℝ)) hA hK
      (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) with
    ⟨c, C, hc, hC, hpower⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro γ τ hγ0 hγ1 hτ0 hτ1 d hlow htail
  have hend :=
    Q.abs_avg_truncProd_tensorPrefixEval_twoMass_le_low_error_add_expTail
      PR PS ER ES d htail hlow
  exact hend.trans (by
    simpa [d, mul_assoc] using hpower γ τ hγ0 hγ1 hτ0 hτ1)

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
