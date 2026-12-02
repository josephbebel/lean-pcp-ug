import Invariance.Mossel.MIST.Bonami.Inputs
import Invariance.Mossel.MIST.VectorInputs

/-!
# High-degree tail of the smoothed two-coordinate model

This file bounds the high-degree variance of the two-coordinate coefficient model of the
smoothed pair `(T_{1-γ} f, T_{1-γ} g)` used in the proof of Theorem 6.3 of Mossel, "Gaussian
bounds for noise correlation of functions" (a Majority Is Stablest type bound, abbreviated MIST
in module names): for `[0,1]`-valued `f, g` the variance above degree `d` is at most
`(e^(-γ d))²`.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

/--
For `0 ≤ γ ≤ 1` and `[0,1]`-valued `f, g`, the high-degree variance of
`mistPaperSmoothedTwoCoordModel` above degree `d` is at most `(e^(-γ d))²`. Each coordinate
contributes at most `(1 - γ)^(2d) · (1/4)`, and `(1 - γ)^(2d) ≤ e^(-2γd)`. This is the
high-degree tail hypothesis used after the smoothing step.
-/
theorem twoCoord_smoothedPairSourceModels_highDegreeVariance_le_exp_of_mem_Icc
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hfg : PairFunctionsMemIccLeftRight f g)
    (d : ℕ) :
    (mistPaperSmoothedTwoCoordModel PXY EX EY γ f g).highDegreeVariance d
      ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) := by
  let η : ℝ := 1 - γ
  let QL := pairLeftSourceModel EX N f
  let QR := pairRightSourceModel EY N g
  have hη0 : 0 ≤ η := by
    dsimp [η]
    linarith
  have hη1 : η ≤ 1 := by
    dsimp [η]
    linarith
  have hleft_model :
      pairLeftSourceModel EX N
          (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f)
        =
      QL.noise η := by
    simpa [QL, η, pairLeftSourceModel] using
      prefixCoefficientModel_pairBonamiSmoothed_eq_noise
        EX N γ f
  have hright_model :
      pairRightSourceModel EY N
          (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g)
        =
      QR.noise η := by
    simpa [QR, η, pairRightSourceModel, pairBonamiSmoothedRight,
      pairBonamiSmoothedLeft] using
      prefixCoefficientModel_pairBonamiSmoothed_eq_noise
        EY N γ g
  have hleft_var : QL.variance ≤ 1 / 4 := by
    simpa [QL, pairLeftSourceModel] using
      prefixCoefficientModel_variance_le_quarter_of_mem_Icc EX N f hfg.1
  have hright_var : QR.variance ≤ 1 / 4 := by
    simpa [QR, pairRightSourceModel] using
      prefixCoefficientModel_variance_le_quarter_of_mem_Icc EY N g hfg.2
  have hleft_tail :
      (pairLeftSourceModel EX N
          (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f)).highDegreeVariance d
        ≤ η ^ (2 * d) * QL.variance := by
    rw [hleft_model]
    exact QL.highDegreeVariance_noise_le_pow_mul_variance hη0 hη1 d
  have hright_tail :
      (pairRightSourceModel EY N
          (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g)).highDegreeVariance d
        ≤ η ^ (2 * d) * QR.variance := by
    rw [hright_model]
    exact QR.highDegreeVariance_noise_le_pow_mul_variance hη0 hη1 d
  have hpow_nonneg : 0 ≤ η ^ (2 * d) := pow_nonneg hη0 _
  have hsum_tail :
      (mistPaperSmoothedTwoCoordModel PXY EX EY γ f g).highDegreeVariance d
        ≤ η ^ (2 * d) * (1 / 2) := by
    rw [mistPaperSmoothedTwoCoordModel]
    rw [VectorMultilinearCoefficientModel.twoCoord_highDegreeVariance_eq]
    calc
      (pairLeftSourceModel EX N
            (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f)).highDegreeVariance d +
          (pairRightSourceModel EY N
            (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g)).highDegreeVariance d
          ≤ η ^ (2 * d) * QL.variance + η ^ (2 * d) * QR.variance :=
          add_le_add hleft_tail hright_tail
      _ = η ^ (2 * d) * (QL.variance + QR.variance) := by
          ring
      _ ≤ η ^ (2 * d) * (1 / 2) := by
          exact mul_le_mul_of_nonneg_left (by linarith) hpow_nonneg
  have hhalf : η ^ (2 * d) * (1 / 2) ≤ η ^ (2 * d) := by
    nlinarith
  have hexp : η ^ (2 * d) ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) := by
    simpa [η] using one_sub_pow_two_mul_le_exp_neg_mul_sq hγ1 d
  exact hsum_tail.trans (hhalf.trans hexp)

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
