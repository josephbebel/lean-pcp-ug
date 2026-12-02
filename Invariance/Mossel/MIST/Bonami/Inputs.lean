import Invariance.Mossel.Smoothing.Bonami
import Invariance.Mossel.MIST.CompleteSource.Smoothed

/-!
# Bonami-smoothed complete-source inputs for MIST

This file proves the coefficient-side fields of
`CompleteFiniteOrthonormalEnsemble.SmoothedEndpointInputs` for the finite Bonami smoothing used
in the proof of the Majority is Stablest theorem (MIST, Theorem 6.3 of Mossel, *Gaussian bounds
for noise correlation of functions*). After a complete-source function is smoothed by the
tensor-prefix Bonami operator, its complete-source coefficient model is exactly the formal
coefficient noise `Q.noise η`. The low-influence, low-variance, and high-degree tail fields
therefore follow from the coefficient estimates for `Q.noise η`.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ} (Q : VectorMultilinearCoefficientModel n m k)

theorem lowDegreeVariance_le_variance (d : ℕ) :
    Q.lowDegreeVariance d ≤ Q.variance := by
  have hsplit := Q.variance_eq_lowDegreeVariance_add_highDegreeVariance d
  have htail := Q.highDegreeVariance_nonneg d
  linarith

end VectorMultilinearCoefficientModel

theorem one_sub_pow_two_mul_le_exp_neg_mul_sq
    {γ : ℝ} (hγ1 : γ ≤ 1) (d : ℕ) :
    (1 - γ) ^ (2 * d) ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) := by
  have hbase_nonneg : 0 ≤ 1 - γ := by linarith
  have hbase : 1 - γ ≤ Real.exp (-γ) := Real.one_sub_le_exp_neg γ
  have hpow :
      (1 - γ) ^ (2 * d) ≤ (Real.exp (-γ)) ^ (2 * d) :=
    pow_le_pow_left₀ hbase_nonneg hbase (2 * d)
  have hrewrite :
      (Real.exp (-γ)) ^ (2 * d) =
        (Real.exp (-γ * d)) ^ (2 : ℕ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    norm_num [Nat.cast_mul]
    ring
  exact hpow.trans hrewrite.le

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω]
variable {m n k : ℕ}

/--
Bonami smoothing commutes with the complement pair `(f, 1 - g)` used for the lower bound in
Theorem 6.3 of Mossel's paper.
-/
theorem sourceBonamiSmoothVector_complementPairVector
    (PR : ℕ → FiniteProbabilityMass Ω)
    (n : ℕ) (η : ℝ)
    (f g : NonemptyTensorPowerType Ω n → ℝ) :
    sourceBonamiSmoothVector PR n η (complementPairVector f g) =
      complementPairVector
        (fun x : NonemptyTensorPowerType Ω n =>
          sourceBonamiSmoothVector PR n η (pairVector f g) x 0)
        (fun x : NonemptyTensorPowerType Ω n =>
          sourceBonamiSmoothVector PR n η (pairVector f g) x 1) := by
  funext x j
  fin_cases j
  · simp [sourceBonamiSmoothVector, pairVector, complementPairVector]
  · have h :=
      congrFun
        (FiniteProbabilityMass.tensorPrefixOp_bonamiNoiseOperator_one_sub
          η n PR g) x
    simpa [sourceBonamiSmoothVector, pairVector, complementPairVector] using h

/--
Coefficient-side smoothed-theorem inputs for the Bonami-smoothed complete-source function in the
proof of Theorem 6.3 of Mossel's paper.

The target replacement range and the scalar comparison `η^(2d) ≤ exp(-γ d)^2` remain hypotheses:
they are the target-side (Borell) and parameter facts of the proof. The low-influence,
low-variance, and high-degree coefficient-tail fields are proved here from the original model and
the Bonami-noise identity.
-/
theorem smoothedEndpointInputs_sourceBonamiSmoothVector
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (F : NonemptyTensorPowerType Ω (n + 1) → Fin k → ℝ)
    {K c τ γ η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (htarget :
      ∀ x : NonemptyTensorPowerType Ω (n + 1), ∀ j : Fin k,
        0 ≤
            (sourceVectorModel ER (n + 1)
                (sourceBonamiSmoothVector PR (n + 1) η F)).tensorPrefixEval
              PS ES x j ∧
          (sourceVectorModel ER (n + 1)
              (sourceBonamiSmoothVector PR (n + 1) η F)).tensorPrefixEval
            PS ES x j ≤ 1)
    (hsmall :
      ∀ i : Fin ((n + 1) + 1),
        (sourceVectorModel ER (n + 1) F).lowDegreeInfluence
            (smoothedTruncationPowerDegree c K τ) i
          ≤ τ)
    (hvar :
      (sourceVectorModel ER (n + 1) F).variance ≤ 1)
    (htailScale :
      η ^ (2 * smoothedTruncationPowerDegree c K τ) ≤
        (Real.exp (-γ * smoothedTruncationPowerDegree c K τ)) ^ (2 : ℕ)) :
    SmoothedEndpointInputs PR PS ER ES
      (sourceBonamiSmoothVector PR (n + 1) η F) K c τ γ := by
  let d := smoothedTruncationPowerDegree c K τ
  let Q := sourceVectorModel ER (n + 1) F
  have hmodel :
      sourceVectorModel ER (n + 1) (sourceBonamiSmoothVector PR (n + 1) η F) =
        Q.noise η := by
    simpa [Q, sourceVectorModel] using
      vectorPrefixCoefficientModel_sourceBonamiSmoothVector
        PR ER (n + 1) η F
  refine
    ⟨htarget, ?_, ?_, ?_⟩
  · intro i
    have hle :
        (Q.noise η).lowDegreeInfluence d i ≤ Q.lowDegreeInfluence d i :=
      Q.lowDegreeInfluence_noise_le hη0 hη1 d i
    have hsmall_i : Q.lowDegreeInfluence d i ≤ τ := hsmall i
    simpa [d, Q, hmodel] using hle.trans hsmall_i
  · have hle_var :
        (Q.noise η).lowDegreeVariance d ≤ (Q.noise η).variance :=
      (Q.noise η).lowDegreeVariance_le_variance d
    have hnoise_var : (Q.noise η).variance ≤ Q.variance :=
      Q.variance_noise_le hη0 hη1
    have hfinal : (Q.noise η).lowDegreeVariance d ≤ 1 :=
      hle_var.trans (hnoise_var.trans hvar)
    simpa [d, Q, hmodel] using hfinal
  · have htail :
        (Q.noise η).highDegreeVariance d ≤ η ^ (2 * d) * Q.variance :=
      Q.highDegreeVariance_noise_le_pow_mul_variance hη0 hη1 d
    have hpow_nonneg : 0 ≤ η ^ (2 * d) := pow_nonneg hη0 _
    have htail_unit : η ^ (2 * d) * Q.variance ≤ η ^ (2 * d) := by
      calc
        η ^ (2 * d) * Q.variance
            ≤ η ^ (2 * d) * 1 :=
              mul_le_mul_of_nonneg_left hvar hpow_nonneg
        _ = η ^ (2 * d) := by ring
    have hfinal :
        (Q.noise η).highDegreeVariance d ≤
          (Real.exp (-γ * d)) ^ (2 : ℕ) :=
      htail.trans (htail_unit.trans (by simpa [d] using htailScale))
    simpa [d, Q, hmodel] using hfinal

/--
The case `η = 1 - γ` of `smoothedEndpointInputs_sourceBonamiSmoothVector`. The exponential tail
comparison is proved from `1 - γ ≤ exp(-γ)`.
-/
theorem smoothedEndpointInputs_sourceBonamiSmoothVector_oneSub
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (F : NonemptyTensorPowerType Ω (n + 1) → Fin k → ℝ)
    {K c τ γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (htarget :
      ∀ x : NonemptyTensorPowerType Ω (n + 1), ∀ j : Fin k,
        0 ≤
            (sourceVectorModel ER (n + 1)
                (sourceBonamiSmoothVector PR (n + 1) (1 - γ) F)).tensorPrefixEval
              PS ES x j ∧
          (sourceVectorModel ER (n + 1)
              (sourceBonamiSmoothVector PR (n + 1) (1 - γ) F)).tensorPrefixEval
            PS ES x j ≤ 1)
    (hsmall :
      ∀ i : Fin ((n + 1) + 1),
        (sourceVectorModel ER (n + 1) F).lowDegreeInfluence
            (smoothedTruncationPowerDegree c K τ) i
          ≤ τ)
    (hvar :
      (sourceVectorModel ER (n + 1) F).variance ≤ 1) :
    SmoothedEndpointInputs PR PS ER ES
      (sourceBonamiSmoothVector PR (n + 1) (1 - γ) F) K c τ γ := by
  refine
    smoothedEndpointInputs_sourceBonamiSmoothVector
      PR PS ER ES F (hη0 := ?_) (hη1 := ?_)
      htarget hsmall hvar ?_
  · linarith
  · linarith
  · exact one_sub_pow_two_mul_le_exp_neg_mul_sq hγ1
      (smoothedTruncationPowerDegree c K τ)

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
