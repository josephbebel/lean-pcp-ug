import Invariance.Mossel.MIST.Target.ScalarVector
import Invariance.Mossel.MIST.SmoothZeta.Marginal

/-!
# Scalar hybrid certificates for the smooth-`ζ_λ` step of Majority Is Stablest

This file belongs to the formalization of Theorem 6.3 of Mossel, "Gaussian bounds for noise
correlation of functions" (a Majority Is Stablest type bound, abbreviated MIST in Lean names).
The additive split of the two-coordinate smooth `ζ_λ` mean (`ζ_λ` is `UniqueGames.mooExplicitZeta`,
a smoothing of `t ↦ dist(t, [0, 1])²`) reduces the last step of that proof to separate left and
right scalar finite-to-Gaussian replacements.

## Main definitions and results

* `MultilinearCoefficientModel.ScalarSmoothZetaHybridCertificate`: a sequence of hybrid
  expectations from a finite low-degree source to its Gaussian counterpart, with each
  one-coordinate step bounded by `gaussianScalarZetaStepInfluenceBudget`.
* `scalarLowDegreeFiniteSmoothZetaMean_le_six_lam_sq_add_highDegreeVariance`: for a `[0, 1]`-valued
  function, the `ζ_λ` mean of its low-degree part is at most `6 λ²` plus the high-degree variance.
* `mistPaperDiagonalGaussianLowDegreeVectorZetaPowerTransfer_of_scalarLowSourceHybridAvailability`
  and `MistPaperMarginalLowDegreeSmoothZetaReplacementScaled.of_scalarHybridAvailability`: scalar
  hybrid certificates for the left and right marginals give the low-degree Gaussian `ζ` power
  bound, respectively the marginal replacement estimate.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace MultilinearCoefficientModel

variable {n m : ℕ}

/--
The mean, under the finite tensor-prefix source distribution, of `ζ_λ` applied to the degree-`≤ d`
part of the coefficient model `Q`.
-/
def scalarLowDegreeFiniteSmoothZetaMean
    {Ω : Type*} [Fintype Ω]
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (d : ℕ) (lam : ℝ) : ℝ :=
  (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
    (fun x : NonemptyTensorPowerType Ω n =>
      UniqueGames.mooExplicitZeta lam
        ((Q.lowDegreePart d).tensorPrefixEval probSeq E x))

/--
Finite source low-degree scalar `ζ_λ` tail bound.

If the full tensor-prefix evaluation lies in `[0,1]`, then its low-degree part
can leave `[0,1]` only by the high-degree tail.  The explicit zeta
approximation therefore charges the low-degree source by the high-degree
variance plus the smoothing error `6 λ²`.
-/
theorem scalarLowDegreeFiniteSmoothZetaMean_le_six_lam_sq_add_highDegreeVariance
    {Ω : Type*} [Fintype Ω]
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (d : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hmem : ∀ x : NonemptyTensorPowerType Ω n,
      0 ≤ Q.tensorPrefixEval probSeq E x ∧
        Q.tensorPrefixEval probSeq E x ≤ 1) :
    Q.scalarLowDegreeFiniteSmoothZetaMean probSeq E d lam
      ≤ 6 * lam ^ (2 : ℕ) + Q.highDegreeVariance d := by
  let μ := FiniteProbabilityMass.tensorPrefixMass probSeq n
  let low : NonemptyTensorPowerType Ω n → ℝ :=
    (Q.lowDegreePart d).tensorPrefixEval probSeq E
  let high : NonemptyTensorPowerType Ω n → ℝ :=
    (Q.highDegreePart d).tensorPrefixEval probSeq E
  have hpoint : ∀ x : NonemptyTensorPowerType Ω n,
      UniqueGames.mooExplicitZeta lam (low x)
        ≤ 6 * lam ^ (2 : ℕ) + high x ^ (2 : ℕ) := by
    intro x
    have hsplit :
        Q.tensorPrefixEval probSeq E x = low x + high x := by
      simpa [low, high] using
        Q.tensorPrefixEval_eq_lowDegreePart_add_highDegreePart probSeq E d x
    have hdist :
        Gaussian.distToUnitInterval (low x) ≤ |high x| := by
      have hdist_full :=
        UniqueGames.distToUnitInterval_le_abs_sub_of_mem_unitInterval
          (x := low x) (y := Q.tensorPrefixEval probSeq E x)
          (hmem x).1 (hmem x).2
      have hsub :
          low x - Q.tensorPrefixEval probSeq E x = -high x := by
        rw [hsplit]
        ring
      simpa [hsub] using hdist_full
    have hdist_sq :
        (Gaussian.distToUnitInterval (low x)) ^ (2 : ℕ) ≤ high x ^ (2 : ℕ) := by
      nlinarith [Gaussian.distToUnitInterval_nonneg (low x),
        abs_nonneg (high x), hdist, sq_abs (high x)]
    have hzeta_abs :=
      UniqueGames.abs_mooExplicitZeta_sub_distToUnitInterval_sq_le_six_lambda_sq
        (lam := lam) (x := low x) hlam
    have hzeta_le :
        UniqueGames.mooExplicitZeta lam (low x)
          ≤ (Gaussian.distToUnitInterval (low x)) ^ (2 : ℕ) +
            6 * lam ^ (2 : ℕ) := by
      have hupper := (abs_le.mp hzeta_abs).2
      linarith
    linarith
  have havg :
      μ.avg (fun x : NonemptyTensorPowerType Ω n =>
          UniqueGames.mooExplicitZeta lam (low x))
        ≤
      μ.avg (fun x : NonemptyTensorPowerType Ω n =>
          6 * lam ^ (2 : ℕ) + high x ^ (2 : ℕ)) :=
    μ.avg_le_of_pointwise hpoint
  calc
    Q.scalarLowDegreeFiniteSmoothZetaMean probSeq E d lam
        =
      μ.avg (fun x : NonemptyTensorPowerType Ω n =>
          UniqueGames.mooExplicitZeta lam (low x)) := by
        rfl
    _ ≤
      μ.avg (fun x : NonemptyTensorPowerType Ω n =>
          6 * lam ^ (2 : ℕ) + high x ^ (2 : ℕ)) := havg
    _ =
      6 * lam ^ (2 : ℕ) + μ.secondMoment high := by
        rw [FiniteProbabilityMass.avg_add]
        rw [FiniteProbabilityMass.avg_const]
        rfl
    _ =
      6 * lam ^ (2 : ℕ) + Q.highDegreeVariance d := by
        rw [show μ.secondMoment high = Q.highDegreeVariance d by
          simpa [μ, high] using
            Q.secondMoment_tensorPrefixEval_highDegreePart_eq_highDegreeVariance
              probSeq E d]

/--
A hybrid chain from a finite low-degree source to the Gaussian low-degree target for the scalar
smooth `ζ_λ` mean: a sequence `E` with `E 0 = sourceLow`, `E n = target`, and each step
`|E (i + 1) - E i|` bounded by `Q.gaussianScalarZetaStepInfluenceBudget α lam d i`.

`sourceLow` and `target` are the endpoint expectations of the low-degree hybrid. The comparison
of `sourceLow` with the original finite source is a high-degree tail estimate and is made
separately.
-/
structure ScalarSmoothZetaHybridCertificate
    (Q : MultilinearCoefficientModel n m)
    (sourceLow target α lam : ℝ) (d : ℕ) where
  E : ℕ → ℝ
  sourceLow_eq : E 0 = sourceLow
  target_eq : E n = target
  step : ∀ i : Fin n,
    |E ((i : ℕ) + 1) - E (i : ℕ)|
      ≤ Q.gaussianScalarZetaStepInfluenceBudget α lam d i

namespace ScalarSmoothZetaHybridCertificate

variable {Q : MultilinearCoefficientModel n m}
variable {sourceLow target α τ lam : ℝ} {d : ℕ}

/--
If every low-degree influence of `Q` is at most `τ` and its low-degree variance is at most `1`,
the endpoints of a scalar hybrid certificate satisfy
`|target - sourceLow| ≤ A^d · λ⁻¹ · √τ` with `A = gaussianBlockZetaCjAbsorbBase α 1`.
-/
theorem abs_target_sub_source_le_absorbBase_pow
    (H : ScalarSmoothZetaHybridCertificate Q sourceLow target α lam d)
    (hlam : 0 < lam)
    (hsmall : ∀ i : Fin n, Q.lowDegreeInfluence d i ≤ τ)
    (hvar : Q.lowDegreeVariance d ≤ 1) :
    |target - sourceLow| ≤
      gaussianBlockZetaCjAbsorbBase α 1 ^ d *
        ((1 / lam) * Real.sqrt τ) := by
  calc
    |target - sourceLow|
        =
      |H.E n - H.E 0| := by
        rw [H.target_eq, H.sourceLow_eq]
    _ ≤
      gaussianBlockZetaCjAbsorbBase α 1 ^ d *
        ((1 / lam) * Real.sqrt τ) :=
        Q.abs_gaussianScalarZetaHybridEndpoints_le_absorbBase_pow
          H.E hlam d H.step hsmall hvar

end ScalarSmoothZetaHybridCertificate

end MultilinearCoefficientModel

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

/-- The finite left-marginal mean of `ζ_λ` applied to the degree-`≤ d` part of the
Bonami-smoothed `f`, expanded in the SVD-changed left ensembles. -/
def mistPaperLeftLowDegreeSourceScalarSmoothZetaMean
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N : ℕ) (γ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (d : ℕ) (lam : ℝ) : ℝ :=
  (pairLeftSourceModel (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
      (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f))
    |>.scalarLowDegreeFiniteSmoothZetaMean
        (paperLeftMarginalSeq PXY)
        (sequenceEnsemble (pairSVDLeftChangedEnsembleSeq PXY EX EY))
        d lam

/-- The finite right-marginal mean of `ζ_λ` applied to the degree-`≤ d` part of the
Bonami-smoothed `g`, expanded in the SVD-changed right ensembles. -/
def mistPaperRightLowDegreeSourceScalarSmoothZetaMean
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N : ℕ) (γ : ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (d : ℕ) (lam : ℝ) : ℝ :=
  (pairRightSourceModel (pairSVDRightChangedEnsembleSeq PXY EX EY) N
      (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g))
    |>.scalarLowDegreeFiniteSmoothZetaMean
        (paperRightMarginalSeq PXY)
        (sequenceEnsemble (pairSVDRightChangedEnsembleSeq PXY EX EY))
        d lam

/--
The left SVD-changed Bonami-smoothed scalar source has exponentially decaying
high-degree variance.
-/
theorem mistPaperLeftSVDChangedSmoothedModel_highDegreeVariance_le_exp_sq_of_mem_Icc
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
    (pairLeftSourceModel (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
        (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f)).highDegreeVariance d
      ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) := by
  let η : ℝ := 1 - γ
  let Q :=
    pairLeftSourceModel (pairSVDLeftChangedEnsembleSeq PXY EX EY) N f
  have hη0 : 0 ≤ η := by
    dsimp [η]
    linarith
  have hη1 : η ≤ 1 := by
    dsimp [η]
    linarith
  have hmodel :
      pairLeftSourceModel (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
          (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f)
        =
      Q.noise η := by
    rw [show paperLeftMarginalSeq PXY =
      (fun i : ℕ => marginalLeft (PXY i)) by rfl]
    simpa [Q, η, pairLeftSourceModel] using
      prefixCoefficientModel_pairBonamiSmoothed_eq_noise
        (pairSVDLeftChangedEnsembleSeq PXY EX EY) N γ f
  have hvar_orig : Q.variance ≤ 1 / 4 := by
    simpa [Q, pairLeftSourceModel] using
      prefixCoefficientModel_variance_le_quarter_of_mem_Icc
        (pairSVDLeftChangedEnsembleSeq PXY EX EY) N f hfg.1
  have htail :
      (Q.noise η).highDegreeVariance d ≤ η ^ (2 * d) * Q.variance :=
    Q.highDegreeVariance_noise_le_pow_mul_variance hη0 hη1 d
  have htail_quarter :
      (Q.noise η).highDegreeVariance d ≤ η ^ (2 * d) * (1 / 4) := by
    exact htail.trans
      (mul_le_mul_of_nonneg_left hvar_orig (pow_nonneg hη0 _))
  have hquarter_le_one :
      η ^ (2 * d) * (1 / 4) ≤ η ^ (2 * d) := by
    nlinarith [pow_nonneg hη0 (2 * d)]
  have hexp : η ^ (2 * d) ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) := by
    simpa [η] using one_sub_pow_two_mul_le_exp_neg_mul_sq hγ1 d
  rw [hmodel]
  exact htail_quarter.trans (hquarter_le_one.trans hexp)

/--
The right SVD-changed Bonami-smoothed scalar source has exponentially decaying
high-degree variance.
-/
theorem mistPaperRightSVDChangedSmoothedModel_highDegreeVariance_le_exp_sq_of_mem_Icc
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
    (pairRightSourceModel (pairSVDRightChangedEnsembleSeq PXY EX EY) N
        (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g)).highDegreeVariance d
      ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) := by
  let η : ℝ := 1 - γ
  let Q :=
    pairRightSourceModel (pairSVDRightChangedEnsembleSeq PXY EX EY) N g
  have hη0 : 0 ≤ η := by
    dsimp [η]
    linarith
  have hη1 : η ≤ 1 := by
    dsimp [η]
    linarith
  have hmodel :
      pairRightSourceModel (pairSVDRightChangedEnsembleSeq PXY EX EY) N
          (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g)
        =
      Q.noise η := by
    rw [show paperRightMarginalSeq PXY =
      (fun i : ℕ => marginalRight (PXY i)) by rfl]
    simpa [Q, η, pairRightSourceModel, pairBonamiSmoothedRight,
      pairBonamiSmoothedLeft] using
      prefixCoefficientModel_pairBonamiSmoothed_eq_noise
        (pairSVDRightChangedEnsembleSeq PXY EX EY) N γ g
  have hvar_orig : Q.variance ≤ 1 / 4 := by
    simpa [Q, pairRightSourceModel] using
      prefixCoefficientModel_variance_le_quarter_of_mem_Icc
        (pairSVDRightChangedEnsembleSeq PXY EX EY) N g hfg.2
  have htail :
      (Q.noise η).highDegreeVariance d ≤ η ^ (2 * d) * Q.variance :=
    Q.highDegreeVariance_noise_le_pow_mul_variance hη0 hη1 d
  have htail_quarter :
      (Q.noise η).highDegreeVariance d ≤ η ^ (2 * d) * (1 / 4) := by
    exact htail.trans
      (mul_le_mul_of_nonneg_left hvar_orig (pow_nonneg hη0 _))
  have hquarter_le_one :
      η ^ (2 * d) * (1 / 4) ≤ η ^ (2 * d) := by
    nlinarith [pow_nonneg hη0 (2 * d)]
  have hexp : η ^ (2 * d) ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) := by
    simpa [η] using one_sub_pow_two_mul_le_exp_neg_mul_sq hγ1 d
  rw [hmodel]
  exact htail_quarter.trans (hquarter_le_one.trans hexp)

/--
For `0 ≤ γ ≤ 1` and `[0, 1]`-valued `f, g`, the left finite low-degree source `ζ_λ` mean is at most
`6 λ² + (exp (-γ d))²`: the smoothing error plus the Bonami high-degree tail.
-/
theorem mistPaperLeftLowDegreeSourceScalarSmoothZetaMean_le_six_lam_sq_add_expTail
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
    (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    mistPaperLeftLowDegreeSourceScalarSmoothZetaMean PXY EX EY N γ f d lam
      ≤ 6 * lam ^ (2 : ℕ) + (Real.exp (-γ * d)) ^ (2 : ℕ) := by
  let EXsvd := pairSVDLeftChangedEnsembleSeq PXY EX EY
  let smF := pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f
  let Q := pairLeftSourceModel EXsvd N smF
  have hη0 : 0 ≤ 1 - γ := by linarith
  have hη1 : 1 - γ ≤ 1 := by linarith
  have hsm_mem :
      ∀ x : NonemptyTensorPowerType X N, 0 ≤ smF x ∧ smF x ≤ 1 := by
    intro x
    simpa [smF, pairBonamiSmoothedLeft] using
      FiniteProbabilityMass.tensorPrefixOp_bonamiNoiseOperator_mem_Icc
        hη0 hη1 N (paperLeftMarginalSeq PXY) f hfg.1 x
  have heval :
      Q.tensorPrefixEval (paperLeftMarginalSeq PXY) (sequenceEnsemble EXsvd)
        = smF := by
    change
      Q.tensorPrefixEval (fun i : ℕ => marginalLeft (PXY i))
          (sequenceEnsemble EXsvd) = smF
    simpa [Q, EXsvd, pairLeftSourceModel] using
      tensorPrefixEval_prefixCoefficientModel EXsvd N smF
  have hmem :
      ∀ x : NonemptyTensorPowerType X N,
        0 ≤ Q.tensorPrefixEval (paperLeftMarginalSeq PXY)
            (sequenceEnsemble EXsvd) x ∧
          Q.tensorPrefixEval (paperLeftMarginalSeq PXY)
            (sequenceEnsemble EXsvd) x ≤ 1 := by
    intro x
    rw [heval]
    exact hsm_mem x
  have hbase :
      Q.scalarLowDegreeFiniteSmoothZetaMean
          (paperLeftMarginalSeq PXY) (sequenceEnsemble EXsvd) d lam
        ≤ 6 * lam ^ (2 : ℕ) + Q.highDegreeVariance d :=
    Q.scalarLowDegreeFiniteSmoothZetaMean_le_six_lam_sq_add_highDegreeVariance
      (paperLeftMarginalSeq PXY) (sequenceEnsemble EXsvd) d hlam hmem
  have htail :
      Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) := by
    simpa [Q, EXsvd, smF] using
      mistPaperLeftSVDChangedSmoothedModel_highDegreeVariance_le_exp_sq_of_mem_Icc
        PXY EX EY hγ0 hγ1 f g hfg d
  simpa [mistPaperLeftLowDegreeSourceScalarSmoothZetaMean, Q, EXsvd, smF]
    using hbase.trans (add_le_add_right htail (6 * lam ^ (2 : ℕ)))

/--
For `0 ≤ γ ≤ 1` and `[0, 1]`-valued `f, g`, the right finite low-degree source `ζ_λ` mean is at
most `6 λ² + (exp (-γ d))²`: the smoothing error plus the Bonami high-degree tail.
-/
theorem mistPaperRightLowDegreeSourceScalarSmoothZetaMean_le_six_lam_sq_add_expTail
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
    (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    mistPaperRightLowDegreeSourceScalarSmoothZetaMean PXY EX EY N γ g d lam
      ≤ 6 * lam ^ (2 : ℕ) + (Real.exp (-γ * d)) ^ (2 : ℕ) := by
  let EYsvd := pairSVDRightChangedEnsembleSeq PXY EX EY
  let smG := pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g
  let Q := pairRightSourceModel EYsvd N smG
  have hη0 : 0 ≤ 1 - γ := by linarith
  have hη1 : 1 - γ ≤ 1 := by linarith
  have hsm_mem :
      ∀ y : NonemptyTensorPowerType Y N, 0 ≤ smG y ∧ smG y ≤ 1 := by
    intro y
    simpa [smG, pairBonamiSmoothedRight, pairBonamiSmoothedLeft] using
      FiniteProbabilityMass.tensorPrefixOp_bonamiNoiseOperator_mem_Icc
        hη0 hη1 N (paperRightMarginalSeq PXY) g hfg.2 y
  have heval :
      Q.tensorPrefixEval (paperRightMarginalSeq PXY) (sequenceEnsemble EYsvd)
        = smG := by
    change
      Q.tensorPrefixEval (fun i : ℕ => marginalRight (PXY i))
          (sequenceEnsemble EYsvd) = smG
    simpa [Q, EYsvd, pairRightSourceModel] using
      tensorPrefixEval_prefixCoefficientModel EYsvd N smG
  have hmem :
      ∀ y : NonemptyTensorPowerType Y N,
        0 ≤ Q.tensorPrefixEval (paperRightMarginalSeq PXY)
            (sequenceEnsemble EYsvd) y ∧
          Q.tensorPrefixEval (paperRightMarginalSeq PXY)
            (sequenceEnsemble EYsvd) y ≤ 1 := by
    intro y
    rw [heval]
    exact hsm_mem y
  have hbase :
      Q.scalarLowDegreeFiniteSmoothZetaMean
          (paperRightMarginalSeq PXY) (sequenceEnsemble EYsvd) d lam
        ≤ 6 * lam ^ (2 : ℕ) + Q.highDegreeVariance d :=
    Q.scalarLowDegreeFiniteSmoothZetaMean_le_six_lam_sq_add_highDegreeVariance
      (paperRightMarginalSeq PXY) (sequenceEnsemble EYsvd) d hlam hmem
  have htail :
      Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) := by
    simpa [Q, EYsvd, smG] using
      mistPaperRightSVDChangedSmoothedModel_highDegreeVariance_le_exp_sq_of_mem_Icc
        PXY EX EY hγ0 hγ1 f g hfg d
  simpa [mistPaperRightLowDegreeSourceScalarSmoothZetaMean, Q, EYsvd, smG]
    using hbase.trans (add_le_add_right htail (6 * lam ^ (2 : ℕ)))

/--
The hypothesis that scalar hybrid certificates exist whose finite endpoint is the low-degree finite
source: for every `0 < γ < 1`, `B ≥ 1`, `0 < τ < 1/2`, `[0, 1]`-valued pair `f, g` with
low-degree influences at most `τ`, and `λ > 0`, there are left and right
`ScalarSmoothZetaHybridCertificate`s from `mistPaper{Left,Right}LowDegreeSourceScalarSmoothZetaMean`
to the corresponding Gaussian low-degree means, at degree
`d = smoothedTruncationPowerDegree (1/6) (B log(1/α)) τ`.

Compared with `MistPaperMarginalScalarHybridAvailability`, the source endpoint is then controlled
by the Bonami high-degree tail theorems above instead of by an additional source-comparison
clause.
-/
def MistPaperMarginalScalarLowSourceHybridAvailability
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N : ℕ) (α : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 →
    ∀ B : ℝ, 1 ≤ B →
      ∀ τ : ℝ, 0 < τ → τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree
          (1 / 6) (B * Real.log (1 / α)) τ
        ∀ (f : NonemptyTensorPowerType X N → ℝ)
          (g : NonemptyTensorPowerType Y N → ℝ),
          PairFunctionsMemIccLeftRight f g →
          MistPaperLowDegreeInfluence PXY EX EY N α τ f g →
          ∀ lam : ℝ, 0 < lam →
            Nonempty (
              MultilinearCoefficientModel.ScalarSmoothZetaHybridCertificate
                (pairLeftSourceModel (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
                  (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f))
                (mistPaperLeftLowDegreeSourceScalarSmoothZetaMean
                  PXY EX EY N γ f d lam)
                (mistPaperLeftLowDegreeGaussianSmoothZetaMean
                  PXY EX EY N γ f d lam)
                α lam d ×
              MultilinearCoefficientModel.ScalarSmoothZetaHybridCertificate
                (pairRightSourceModel (pairSVDRightChangedEnsembleSeq PXY EX EY) N
                  (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g))
                (mistPaperRightLowDegreeSourceScalarSmoothZetaMean
                  PXY EX EY N γ g d lam)
                (mistPaperRightLowDegreeGaussianSmoothZetaMean
                  PXY EX EY N γ g d lam)
                α lam d)

/--
For `0 < α ≤ 1/2`, `MistPaperMarginalScalarLowSourceHybridAvailability` implies the low-degree
vector Gaussian `ζ` power bound `MistPaperDiagonalGaussianLowDegreeVectorZetaPowerTransfer`; the
finite-source `6 λ²` error and the Bonami tail are bounded explicitly in the proof.
-/
theorem mistPaperDiagonalGaussianLowDegreeVectorZetaPowerTransfer_of_scalarLowSourceHybridAvailability
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α : ℝ}
    (hα0 : 0 < α)
    (hαhalf : α ≤ 1 / 2)
    (hhybrid :
      MistPaperMarginalScalarLowSourceHybridAvailability PXY EX EY N α) :
    MistPaperDiagonalGaussianLowDegreeVectorZetaPowerTransfer
      PXY EX EY N α := by
  intro γ hγ0 hγ1
  let A : ℝ := gaussianBlockZetaCjAbsorbBase α 1
  let K : ℝ := Real.log (1 / α)
  let B : ℝ := max 1 ((Real.log A + 1) / K)
  have hKpos : 0 < K := by
    dsimp [K]
    have hαlt1 : α < 1 := by linarith
    exact Real.log_pos (one_lt_one_div hα0 hαlt1)
  have hB1 : 1 ≤ B := by
    dsimp [B]
    exact le_max_left _ _
  have hBpos : 0 < B := by linarith
  have hA : 1 < A := by
    dsimp [A]
    exact one_lt_gaussianBlockZetaCjAbsorbBase α 1
  have hKbound : Real.log A + 1 ≤ B * K := by
    have hratio : (Real.log A + 1) / K ≤ B := by
      dsimp [B]
      exact le_max_right _ _
    rw [div_le_iff₀ hKpos] at hratio
    simpa [mul_comm] using hratio
  rcases
      VectorMultilinearCoefficientModel.exists_gaussianZetaMean_le_powerLaw_of_gaussianSmoothZetaMean_bound_with_lambda_sq_expTail_oneSix
        (n := N + 1) (m := m) (k := 2)
        (A := A) (K := B * K) (C₀ := 12) (C₁ := 2) (M := 2)
        hA hKbound (by norm_num) (by norm_num) (by norm_num) with
    ⟨C, hC, hpower⟩
  refine ⟨(1 / 6) / B, C, by positivity, hC, ?_⟩
  intro τ hτ0 hτhalf
  dsimp
  intro f g hfg hInf
  let dScaled := smoothedTruncationPowerDegree
    (1 / 6) (B * Real.log (1 / α)) τ
  let dPaper := smoothedTruncationPowerDegree
    ((1 / 6) / B) K τ
  have hd : dScaled = dPaper := by
    exact smoothedTruncationPowerDegree_oneSix_mul_eq
      (B := B) (K := K) (τ := τ) hBpos
  let QL :=
    pairLeftSourceModel (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
      (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f)
  let QR :=
    pairRightSourceModel (pairSVDRightChangedEnsembleSeq PXY EX EY) N
      (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g)
  let Q :=
    mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g
  have hγ0le : 0 ≤ γ := hγ0.le
  have hγ1le : γ ≤ 1 := le_of_lt hγ1
  have hleft_small : ∀ i : Fin (N + 1), QL.lowDegreeInfluence dScaled i ≤ τ := by
    intro i
    simpa [QL, dScaled] using
      mistPaperLeftSVDChangedSmoothedModel_scaledOneSix_lowDegreeInfluence_le_of_mistPaper
        PXY EX EY hB1 hα0 hαhalf hτ0 hτhalf hγ0le hγ1le
        f g hInf i
  have hright_small : ∀ i : Fin (N + 1), QR.lowDegreeInfluence dScaled i ≤ τ := by
    intro i
    simpa [QR, dScaled] using
      mistPaperRightSVDChangedSmoothedModel_scaledOneSix_lowDegreeInfluence_le_of_mistPaper
        PXY EX EY hB1 hα0 hαhalf hτ0 hτhalf hγ0le hγ1le
        f g hInf i
  have hleft_var : QL.lowDegreeVariance dScaled ≤ 1 := by
    have hquarter :
        QL.lowDegreeVariance dScaled ≤ 1 / 4 := by
      simpa [QL, dScaled] using
        mistPaperLeftSVDChangedSmoothedModel_lowDegreeVariance_le_quarter_of_mem_Icc
          PXY EX EY hγ0le hγ1le f g hfg dScaled
    linarith
  have hright_var : QR.lowDegreeVariance dScaled ≤ 1 := by
    have hquarter :
        QR.lowDegreeVariance dScaled ≤ 1 / 4 := by
      simpa [QR, dScaled] using
        mistPaperRightSVDChangedSmoothedModel_lowDegreeVariance_le_quarter_of_mem_Icc
          PXY EX EY hγ0le hγ1le f g hfg dScaled
    linarith
  have hsmoothQ :
      ∀ lam : ℝ, 0 < lam →
        (Q.lowDegreePart dScaled).gaussianSmoothZetaMean lam
          ≤ 12 * lam ^ (2 : ℕ) +
            2 * A ^ dScaled * ((1 / lam) * Real.sqrt τ) +
            2 * Real.exp (-γ * dScaled) := by
    intro lam hlam
    rcases hhybrid γ hγ0 hγ1 B hB1 τ hτ0 hτhalf
        f g hfg hInf lam hlam with
      ⟨⟨Hleft, Hright⟩⟩
    let leftSource :=
      mistPaperLeftLowDegreeSourceScalarSmoothZetaMean
        PXY EX EY N γ f dScaled lam
    let rightSource :=
      mistPaperRightLowDegreeSourceScalarSmoothZetaMean
        PXY EX EY N γ g dScaled lam
    let leftTarget :=
      mistPaperLeftLowDegreeGaussianSmoothZetaMean
        PXY EX EY N γ f dScaled lam
    let rightTarget :=
      mistPaperRightLowDegreeGaussianSmoothZetaMean
        PXY EX EY N γ g dScaled lam
    let budget : ℝ := A ^ dScaled * ((1 / lam) * Real.sqrt τ)
    have hleft_hyb_abs : |leftTarget - leftSource| ≤ budget := by
      simpa [leftTarget, leftSource, budget, A, QL, dScaled] using
        Hleft.abs_target_sub_source_le_absorbBase_pow
          hlam hleft_small hleft_var
    have hright_hyb_abs : |rightTarget - rightSource| ≤ budget := by
      simpa [rightTarget, rightSource, budget, A, QR, dScaled] using
        Hright.abs_target_sub_source_le_absorbBase_pow
          hlam hright_small hright_var
    have hleft_hyb : leftTarget ≤ leftSource + budget := by
      have hle : leftTarget - leftSource ≤ |leftTarget - leftSource| :=
        le_abs_self _
      linarith
    have hright_hyb : rightTarget ≤ rightSource + budget := by
      have hle : rightTarget - rightSource ≤ |rightTarget - rightSource| :=
        le_abs_self _
      linarith
    have hleft_source :
        leftSource ≤
          6 * lam ^ (2 : ℕ) + (Real.exp (-γ * dScaled)) ^ (2 : ℕ) := by
      simpa [leftSource, dScaled] using
        mistPaperLeftLowDegreeSourceScalarSmoothZetaMean_le_six_lam_sq_add_expTail
          PXY EX EY hγ0le hγ1le f g hfg dScaled hlam
    have hright_source :
        rightSource ≤
          6 * lam ^ (2 : ℕ) + (Real.exp (-γ * dScaled)) ^ (2 : ℕ) := by
      simpa [rightSource, dScaled] using
        mistPaperRightLowDegreeSourceScalarSmoothZetaMean_le_six_lam_sq_add_expTail
          PXY EX EY hγ0le hγ1le f g hfg dScaled hlam
    have hexp_sq :
        (Real.exp (-γ * dScaled)) ^ (2 : ℕ)
          ≤ Real.exp (-γ * dScaled) := by
      have hd_nonneg : (0 : ℝ) ≤ dScaled := by
        exact_mod_cast Nat.zero_le dScaled
      have hneg : -γ * (dScaled : ℝ) ≤ 0 := by
        nlinarith
      have hexp_le_one : Real.exp (-γ * dScaled) ≤ 1 := by
        simpa using Real.exp_le_exp.mpr hneg
      nlinarith [Real.exp_pos (-γ * dScaled)]
    have htarget_split :
        (Q.lowDegreePart dScaled).gaussianSmoothZetaMean lam =
          leftTarget + rightTarget := by
      simpa [Q, leftTarget, rightTarget, dScaled] using
        mistPaperSVDChangedLowDegreeGaussianSmoothZetaMean_eq_scalar_sum
          PXY EX EY γ f g dScaled hlam
    calc
      (Q.lowDegreePart dScaled).gaussianSmoothZetaMean lam
          = leftTarget + rightTarget := htarget_split
      _ ≤ (leftSource + budget) + (rightSource + budget) := by
          linarith
      _ ≤
          (6 * lam ^ (2 : ℕ) + (Real.exp (-γ * dScaled)) ^ (2 : ℕ) + budget) +
          (6 * lam ^ (2 : ℕ) + (Real.exp (-γ * dScaled)) ^ (2 : ℕ) + budget) := by
          linarith
      _ ≤ 12 * lam ^ (2 : ℕ) + 2 * budget +
          2 * Real.exp (-γ * dScaled) := by
          nlinarith
      _ = 12 * lam ^ (2 : ℕ) +
          2 * A ^ dScaled * ((1 / lam) * Real.sqrt τ) +
          2 * Real.exp (-γ * dScaled) := by
          dsimp [budget]
          ring
  have hpower_scaled :=
    hpower Q γ τ hγ0 hγ1 hτ0 hτhalf hsmoothQ
  have hexp :
      (1 / 6 : ℝ) * γ / (B * K) =
        ((1 / 6 : ℝ) / B) * γ / K :=
    oneSix_div_mul_exponent_eq
      (B := B) (K := K) (γ := γ) hBpos
  change
    (Q.lowDegreePart dPaper).gaussianZetaMean
      ≤ C * τ ^ (((1 / 6 : ℝ) / B) * γ / K)
  rw [← hd, ← hexp]
  simpa [Q, dScaled, K, VectorMultilinearCoefficientModel.gaussianZetaMean]
    using hpower_scaled

/--
The hypothesis that scalar hybrid certificates exist for the left and right marginals, together
with low-degree source endpoints close to the finite source means: for every `0 < γ < 1`,
`B ≥ 1`, `0 < τ < 1/2`, `[0, 1]`-valued pair `f, g` with low-degree influences at most `τ`, and
`λ > 0`, there are values `leftSourceLow`, `rightSourceLow` within `A^d λ⁻¹ √τ` of the finite
source `ζ_λ` means, and `ScalarSmoothZetaHybridCertificate`s from them to the Gaussian
low-degree means.
-/
def MistPaperMarginalScalarHybridAvailability
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N : ℕ) (α : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 →
    ∀ B : ℝ, 1 ≤ B →
      ∀ τ : ℝ, 0 < τ → τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree
          (1 / 6) (B * Real.log (1 / α)) τ
        ∀ (f : NonemptyTensorPowerType X N → ℝ)
          (g : NonemptyTensorPowerType Y N → ℝ),
          PairFunctionsMemIccLeftRight f g →
          MistPaperLowDegreeInfluence PXY EX EY N α τ f g →
          ∀ lam : ℝ, 0 < lam →
            ∃ leftSourceLow : ℝ,
            ∃ rightSourceLow : ℝ,
            |leftSourceLow - mistPaperLeftSourceScalarSmoothZetaMean
                PXY N γ f lam|
              ≤ gaussianBlockZetaCjAbsorbBase α 1 ^ d *
                ((1 / lam) * Real.sqrt τ) ∧
            |rightSourceLow - mistPaperRightSourceScalarSmoothZetaMean
                PXY N γ g lam|
              ≤ gaussianBlockZetaCjAbsorbBase α 1 ^ d *
                ((1 / lam) * Real.sqrt τ) ∧
            Nonempty (
              MultilinearCoefficientModel.ScalarSmoothZetaHybridCertificate
                (pairLeftSourceModel (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
                  (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f))
                leftSourceLow
                (mistPaperLeftLowDegreeGaussianSmoothZetaMean
                  PXY EX EY N γ f d lam)
                α lam d ×
              MultilinearCoefficientModel.ScalarSmoothZetaHybridCertificate
                (pairRightSourceModel (pairSVDRightChangedEnsembleSeq PXY EX EY) N
                  (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g))
                rightSourceLow
                (mistPaperRightLowDegreeGaussianSmoothZetaMean
                  PXY EX EY N γ g d lam)
                α lam d)

/--
For `0 < α ≤ 1/2`, `MistPaperMarginalScalarHybridAvailability` implies the marginal low-degree
smooth-`ζ_λ` replacement estimate `MistPaperMarginalLowDegreeSmoothZetaReplacementScaled`.
-/
theorem MistPaperMarginalLowDegreeSmoothZetaReplacementScaled.of_scalarHybridAvailability
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α : ℝ}
    (hα0 : 0 < α)
    (hαhalf : α ≤ 1 / 2)
    (hhybrid :
      MistPaperMarginalScalarHybridAvailability PXY EX EY N α) :
    MistPaperMarginalLowDegreeSmoothZetaReplacementScaled
      PXY EX EY N α := by
  intro γ hγ0 hγ1
  let A : ℝ := gaussianBlockZetaCjAbsorbBase α 1
  let K : ℝ := Real.log (1 / α)
  let B : ℝ := max 1 ((Real.log A + 1) / K)
  have hKpos : 0 < K := by
    dsimp [K]
    have hαlt1 : α < 1 := by linarith
    exact Real.log_pos (one_lt_one_div hα0 hαlt1)
  have hB1 : 1 ≤ B := by
    dsimp [B]
    exact le_max_left _ _
  have hA : 1 < A := by
    dsimp [A]
    exact one_lt_gaussianBlockZetaCjAbsorbBase α 1
  have hKbound : Real.log A + 1 ≤ B * K := by
    have hratio : (Real.log A + 1) / K ≤ B := by
      dsimp [B]
      exact le_max_right _ _
    rw [div_le_iff₀ hKpos] at hratio
    simpa [mul_comm] using hratio
  refine ⟨B, A, 2, hB1, hA, hKbound, by norm_num, ?_⟩
  intro τ hτ0 hτhalf
  dsimp
  intro f g hfg hInf lam hlam
  let d := smoothedTruncationPowerDegree
    (1 / 6) (B * Real.log (1 / α)) τ
  let QL :=
    pairLeftSourceModel (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
      (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f)
  let QR :=
    pairRightSourceModel (pairSVDRightChangedEnsembleSeq PXY EX EY) N
      (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g)
  rcases hhybrid γ hγ0 hγ1 B hB1 τ hτ0 hτhalf f g hfg hInf lam hlam with
    ⟨leftSourceLow, rightSourceLow, hleftSource, hrightSource,
      ⟨⟨Hleft, Hright⟩⟩⟩
  have hγ0le : 0 ≤ γ := hγ0.le
  have hγ1le : γ ≤ 1 := le_of_lt hγ1
  have hleft_small : ∀ i : Fin (N + 1), QL.lowDegreeInfluence d i ≤ τ := by
    intro i
    simpa [QL, d] using
      mistPaperLeftSVDChangedSmoothedModel_scaledOneSix_lowDegreeInfluence_le_of_mistPaper
        PXY EX EY hB1 hα0 hαhalf hτ0 hτhalf hγ0le hγ1le
        f g hInf i
  have hright_small : ∀ i : Fin (N + 1), QR.lowDegreeInfluence d i ≤ τ := by
    intro i
    simpa [QR, d] using
      mistPaperRightSVDChangedSmoothedModel_scaledOneSix_lowDegreeInfluence_le_of_mistPaper
        PXY EX EY hB1 hα0 hαhalf hτ0 hτhalf hγ0le hγ1le
        f g hInf i
  have hleft_var : QL.lowDegreeVariance d ≤ 1 := by
    have hquarter :
        QL.lowDegreeVariance d ≤ 1 / 4 := by
      simpa [QL, d] using
        mistPaperLeftSVDChangedSmoothedModel_lowDegreeVariance_le_quarter_of_mem_Icc
          PXY EX EY hγ0le hγ1le f g hfg d
    linarith
  have hright_var : QR.lowDegreeVariance d ≤ 1 := by
    have hquarter :
        QR.lowDegreeVariance d ≤ 1 / 4 := by
      simpa [QR, d] using
        mistPaperRightSVDChangedSmoothedModel_lowDegreeVariance_le_quarter_of_mem_Icc
          PXY EX EY hγ0le hγ1le f g hfg d
    linarith
  have hleft_bound :
      |mistPaperLeftLowDegreeGaussianSmoothZetaMean PXY EX EY N γ f d lam -
        mistPaperLeftSourceScalarSmoothZetaMean PXY N γ f lam|
        ≤ 2 * (A ^ d * ((1 / lam) * Real.sqrt τ)) := by
    let budget : ℝ := A ^ d * ((1 / lam) * Real.sqrt τ)
    have hhyb :
        |mistPaperLeftLowDegreeGaussianSmoothZetaMean PXY EX EY N γ f d lam -
          leftSourceLow| ≤ budget := by
      simpa [A, QL, d, budget] using
        Hleft.abs_target_sub_source_le_absorbBase_pow
          hlam hleft_small hleft_var
    have hsrc :
        |leftSourceLow - mistPaperLeftSourceScalarSmoothZetaMean PXY N γ f lam|
          ≤ budget := by
      simpa [A, d, budget] using hleftSource
    have htriangle :
        |mistPaperLeftLowDegreeGaussianSmoothZetaMean PXY EX EY N γ f d lam -
          mistPaperLeftSourceScalarSmoothZetaMean PXY N γ f lam|
          ≤ |mistPaperLeftLowDegreeGaussianSmoothZetaMean PXY EX EY N γ f d lam -
              leftSourceLow| +
            |leftSourceLow - mistPaperLeftSourceScalarSmoothZetaMean PXY N γ f lam| := by
      have h :=
        abs_add_le
          (mistPaperLeftLowDegreeGaussianSmoothZetaMean PXY EX EY N γ f d lam -
            leftSourceLow)
          (leftSourceLow - mistPaperLeftSourceScalarSmoothZetaMean PXY N γ f lam)
      have hsum :
          (mistPaperLeftLowDegreeGaussianSmoothZetaMean PXY EX EY N γ f d lam -
              leftSourceLow) +
            (leftSourceLow - mistPaperLeftSourceScalarSmoothZetaMean PXY N γ f lam)
            =
          mistPaperLeftLowDegreeGaussianSmoothZetaMean PXY EX EY N γ f d lam -
            mistPaperLeftSourceScalarSmoothZetaMean PXY N γ f lam := by
        ring
      rw [hsum] at h
      exact h
    linarith
  have hright_bound :
      |mistPaperRightLowDegreeGaussianSmoothZetaMean PXY EX EY N γ g d lam -
        mistPaperRightSourceScalarSmoothZetaMean PXY N γ g lam|
        ≤ 2 * (A ^ d * ((1 / lam) * Real.sqrt τ)) := by
    let budget : ℝ := A ^ d * ((1 / lam) * Real.sqrt τ)
    have hhyb :
        |mistPaperRightLowDegreeGaussianSmoothZetaMean PXY EX EY N γ g d lam -
          rightSourceLow| ≤ budget := by
      simpa [A, QR, d, budget] using
        Hright.abs_target_sub_source_le_absorbBase_pow
          hlam hright_small hright_var
    have hsrc :
        |rightSourceLow - mistPaperRightSourceScalarSmoothZetaMean PXY N γ g lam|
          ≤ budget := by
      simpa [A, d, budget] using hrightSource
    have htriangle :
        |mistPaperRightLowDegreeGaussianSmoothZetaMean PXY EX EY N γ g d lam -
          mistPaperRightSourceScalarSmoothZetaMean PXY N γ g lam|
          ≤ |mistPaperRightLowDegreeGaussianSmoothZetaMean PXY EX EY N γ g d lam -
              rightSourceLow| +
            |rightSourceLow - mistPaperRightSourceScalarSmoothZetaMean PXY N γ g lam| := by
      have h :=
        abs_add_le
          (mistPaperRightLowDegreeGaussianSmoothZetaMean PXY EX EY N γ g d lam -
            rightSourceLow)
          (rightSourceLow - mistPaperRightSourceScalarSmoothZetaMean PXY N γ g lam)
      have hsum :
          (mistPaperRightLowDegreeGaussianSmoothZetaMean PXY EX EY N γ g d lam -
              rightSourceLow) +
            (rightSourceLow - mistPaperRightSourceScalarSmoothZetaMean PXY N γ g lam)
            =
          mistPaperRightLowDegreeGaussianSmoothZetaMean PXY EX EY N γ g d lam -
            mistPaperRightSourceScalarSmoothZetaMean PXY N γ g lam := by
        ring
      rw [hsum] at h
      exact h
    linarith
  exact ⟨by simpa [d, mul_assoc] using hleft_bound,
    by simpa [d, mul_assoc] using hright_bound⟩

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
