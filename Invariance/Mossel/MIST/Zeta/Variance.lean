import Invariance.Mossel.MIST.Diagonal.Monomial
import Invariance.Mossel.MIST.Rectangular.CoefficientTarget
import Invariance.Mossel.MIST.Pair.DiagonalTensorization

/-!
# Gaussian `ζ` bounds from coefficient variances

This file bounds the Gaussian truncation error `E[(F - clamp01 F)²]` of the Gaussian replacements
of the smoothed functions in the proof of Theorem 6.3 of Mossel, "Gaussian bounds for noise
correlation of functions" (a Majority Is Stablest type bound, abbreviated MIST in module names).
The ingredients are Parseval for multilinear polynomials in Gaussian variables (monomials are
orthonormal), the inequality `(x - clamp01 x)² ≤ (x - c)²` for `c ∈ [0,1]` applied with `c` the
mean, and the decay `Var(T_ρ F) ≤ ρ² Var(F)` of the noise operator on nonconstant coefficients.
For `[0,1]`-valued `f, g`, the sum of the two truncation errors of the Gaussian replacements of
`T_{1-γ} f` and `T_{1-γ} g` is at most `(1 - γ)² (Var f + Var g) ≤ (1 - γ)²/2`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

theorem sq_sub_clamp01_le_sq_sub_of_mem_Icc
    {x c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (x - clamp01 x) ^ (2 : ℕ) ≤ (x - c) ^ (2 : ℕ) := by
  by_cases hx0 : x < 0
  · have hclamp : clamp01 x = 0 := by
      unfold clamp01
      rw [max_eq_right (le_of_lt hx0), min_eq_left]
      norm_num
    rw [hclamp]
    nlinarith
  · have hx0' : 0 ≤ x := le_of_not_gt hx0
    by_cases hx1 : x ≤ 1
    · have hclamp : clamp01 x = x := clamp01_of_mem_Icc hx0' hx1
      rw [hclamp]
      simpa using sq_nonneg (x - c)
    · have hx1' : 1 < x := lt_of_not_ge hx1
      have hclamp : clamp01 x = 1 := by
        unfold clamp01
        rw [max_eq_left hx0', min_eq_right (le_of_lt hx1')]
      rw [hclamp]
      nlinarith

namespace MultilinearCoefficientModel

variable {n m : ℕ} (Q : MultilinearCoefficientModel n m)

theorem gaussianMean_gaussianMonomialEval_mul_gaussianMonomialEval
    (σ τ : MultiIndex n m) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          gaussianMonomialEval σ x * gaussianMonomialEval τ x)
      =
    if σ = τ then 1 else 0 := by
  classical
  let S := gaussianMultiIndexSupport σ
  let T := gaussianMultiIndexSupport τ
  have hpoint :
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          gaussianMonomialEval σ x * gaussianMonomialEval τ x)
        =
      fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        (∏ r ∈ S, x r) * (∏ r ∈ T, x r) := by
    funext x
    rw [gaussianMonomialEval_eq_supportProd σ x,
      gaussianMonomialEval_eq_supportProd τ x]
  calc
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          gaussianMonomialEval σ x * gaussianMonomialEval τ x)
        =
      gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          (∏ r ∈ S, x r) * (∏ r ∈ T, x r)) := by
        rw [hpoint]
    _ = if S = T then 1 else 0 := by
        simpa [S, T] using
          Gaussian.Multilinear.gaussianMean_monomial_mul_monomial
            (n := gaussianCoeffTargetDim n m) S T
    _ = if σ = τ then 1 else 0 := by
        by_cases hστ : σ = τ
        · subst τ
          simp [S, T]
        · have hST : S ≠ T := by
            intro hsupport
            exact hστ ((gaussianMultiIndexSupport_eq_iff σ τ).mp hsupport)
          simp [hστ, hST]

/--
Parseval for Gaussian replacements: the Gaussian mean of the product of the Gaussian evaluations
of two scalar coefficient models is the inner product of their coefficient vectors.
-/
theorem gaussianMean_gaussianTargetEval_mul_gaussianTargetEval
    (R : MultilinearCoefficientModel n m) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          Q.gaussianTargetEval x * R.gaussianTargetEval x)
      =
    ∑ σ : MultiIndex n m, Q.coeff σ * R.coeff σ := by
  classical
  let s : Finset (MultiIndex n m) := Finset.univ
  have h_expand :
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          Q.gaussianTargetEval x * R.gaussianTargetEval x)
        =
      fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        ∑ σ ∈ s, ∑ τ ∈ s,
          (Q.coeff σ * R.coeff τ) *
            (gaussianMonomialEval σ x * gaussianMonomialEval τ x) := by
    funext x
    unfold gaussianTargetEval
    simp [s]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl ?_
    intro σ _hσ
    refine Finset.sum_congr rfl ?_
    intro τ _hτ
    ring
  calc
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          Q.gaussianTargetEval x * R.gaussianTargetEval x)
        =
      gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          ∑ σ ∈ s, ∑ τ ∈ s,
            (Q.coeff σ * R.coeff τ) *
              (gaussianMonomialEval σ x * gaussianMonomialEval τ x)) := by
        rw [h_expand]
    _ =
      ∑ σ ∈ s, ∑ τ ∈ s,
        gaussianMean (gaussianCoeffTargetDim n m)
          (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
            (Q.coeff σ * R.coeff τ) *
              (gaussianMonomialEval σ x * gaussianMonomialEval τ x)) := by
        unfold gaussianMean
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl ?_
          intro σ _hσ
          rw [integral_finsetSum]
          intro τ _hτ
          exact
            (integrable_gaussianMonomialEval_mul_gaussianMonomialEval
              (n := n) (m := m) σ τ).const_mul (Q.coeff σ * R.coeff τ)
        · intro σ _hσ
          refine integrable_finsetSum (s := s) ?_
          intro τ _hτ
          exact
            (integrable_gaussianMonomialEval_mul_gaussianMonomialEval
              (n := n) (m := m) σ τ).const_mul (Q.coeff σ * R.coeff τ)
    _ =
      ∑ σ ∈ s, ∑ τ ∈ s,
        (Q.coeff σ * R.coeff τ) * if σ = τ then 1 else 0 := by
        refine Finset.sum_congr rfl ?_
        intro σ _hσ
        refine Finset.sum_congr rfl ?_
        intro τ _hτ
        rw [gaussianMean]
        rw [integral_const_mul]
        rw [← gaussianMean]
        rw [gaussianMean_gaussianMonomialEval_mul_gaussianMonomialEval σ τ]
    _ = ∑ σ : MultiIndex n m, Q.coeff σ * R.coeff σ := by
        simp [s]

theorem gaussianMean_gaussianTargetEval_sq_eq_secondMomentCoeff :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          (Q.gaussianTargetEval x) ^ (2 : ℕ))
      =
    Q.secondMomentCoeff := by
  calc
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          (Q.gaussianTargetEval x) ^ (2 : ℕ))
        =
      gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          Q.gaussianTargetEval x * Q.gaussianTargetEval x) := by
        simp [pow_two]
    _ = ∑ σ : MultiIndex n m, Q.coeff σ * Q.coeff σ :=
        Q.gaussianMean_gaussianTargetEval_mul_gaussianTargetEval Q
    _ = Q.secondMomentCoeff := by
        simp [secondMomentCoeff, coeffSq, pow_two]

theorem integrable_gaussianTargetEval_centered_sq :
    Integrable
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        (Q.gaussianTargetEval x - Q.meanCoeff) ^ (2 : ℕ))
      (gaussianPi (gaussianCoeffTargetDim n m)) := by
  have hfun :
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          (Q.gaussianTargetEval x - Q.meanCoeff) ^ (2 : ℕ))
        =
      fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        (Q.gaussianTargetEval x) ^ (2 : ℕ) -
          (2 * Q.meanCoeff) * Q.gaussianTargetEval x +
          Q.meanCoeff ^ (2 : ℕ) := by
    funext x
    ring
  rw [hfun]
  exact
    (Q.integrable_gaussianTargetEval_sq.sub
        (Q.integrable_gaussianTargetEval.const_mul (2 * Q.meanCoeff))).add
      (integrable_const (Q.meanCoeff ^ (2 : ℕ)))

theorem gaussianMean_gaussianTargetEval_centered_sq_eq_variance :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          (Q.gaussianTargetEval x - Q.meanCoeff) ^ (2 : ℕ))
      =
    Q.variance := by
  have hfun :
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          (Q.gaussianTargetEval x - Q.meanCoeff) ^ (2 : ℕ))
        =
      fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        (Q.gaussianTargetEval x) ^ (2 : ℕ) -
          (2 * Q.meanCoeff) * Q.gaussianTargetEval x +
          Q.meanCoeff ^ (2 : ℕ) := by
    funext x
    ring
  unfold gaussianMean
  rw [hfun]
  rw [integral_add]
  · rw [integral_sub]
    · rw [integral_const_mul]
      have hsq := Q.gaussianMean_gaussianTargetEval_sq_eq_secondMomentCoeff
      have hmean := Q.gaussianMean_gaussianTargetEval_eq_meanCoeff
      unfold gaussianMean at hsq hmean
      rw [hsq, hmean]
      rw [integral_const]
      · rw [Q.secondMomentCoeff_eq_meanCoeff_sq_add_variance]
        simp
        ring
    · exact Q.integrable_gaussianTargetEval_sq
    · exact Q.integrable_gaussianTargetEval.const_mul (2 * Q.meanCoeff)
  · exact
      Q.integrable_gaussianTargetEval_sq.sub
        (Q.integrable_gaussianTargetEval.const_mul (2 * Q.meanCoeff))
  · exact integrable_const (Q.meanCoeff ^ (2 : ℕ))

/-- If the mean coefficient of `Q` lies in `[0,1]`, the Gaussian truncation error of `Q` is at
most its variance. -/
theorem gaussianClampSecondError_gaussianTargetEval_le_variance_of_meanCoeff_mem_Icc
    (hmean0 : 0 ≤ Q.meanCoeff) (hmean1 : Q.meanCoeff ≤ 1) :
    gaussianClampSecondError (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ => Q.gaussianTargetEval x)
      ≤
    Q.variance := by
  have hmono :
      gaussianMean (gaussianCoeffTargetDim n m)
          (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
            (Q.gaussianTargetEval x - clamp01 (Q.gaussianTargetEval x)) ^ (2 : ℕ))
        ≤
      gaussianMean (gaussianCoeffTargetDim n m)
          (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
            (Q.gaussianTargetEval x - Q.meanCoeff) ^ (2 : ℕ)) := by
    unfold gaussianMean
    exact integral_mono
      Q.integrable_gaussianTargetEval_clampError_sq
      Q.integrable_gaussianTargetEval_centered_sq
      (fun x => sq_sub_clamp01_le_sq_sub_of_mem_Icc hmean0 hmean1)
  unfold gaussianClampSecondError
  exact hmono.trans_eq Q.gaussianMean_gaussianTargetEval_centered_sq_eq_variance

theorem coeffSq_noise_le_sq_mul_coeffSq_of_ne_zero
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {σ : MultiIndex n m} (hσ : σ ≠ zeroMultiIndex n m) :
    (Q.noise ρ).coeffSq σ ≤ ρ ^ (2 : ℕ) * Q.coeffSq σ := by
  have hdeg_pos : 0 < Q.degree σ :=
    (Q.degree_pos_iff_ne_zeroMultiIndex σ).mpr hσ
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdeg_pos)
  have hpow_le : ρ ^ Q.degree σ ≤ ρ := by
    rw [hd, pow_succ]
    exact mul_le_of_le_one_left hρ0 (pow_le_one₀ hρ0 hρ1)
  have hpow_nonneg : 0 ≤ ρ ^ Q.degree σ := pow_nonneg hρ0 _
  have hpow_sq_le : (ρ ^ Q.degree σ) ^ (2 : ℕ) ≤ ρ ^ (2 : ℕ) := by
    nlinarith
  have hcoeff_nonneg : 0 ≤ Q.coeffSq σ := Q.coeffSq_nonneg σ
  unfold coeffSq noise
  calc
    (ρ ^ Q.degree σ * Q.coeff σ) ^ (2 : ℕ)
        = (ρ ^ Q.degree σ) ^ (2 : ℕ) * Q.coeff σ ^ (2 : ℕ) := by
          ring
    _ ≤ ρ ^ (2 : ℕ) * Q.coeff σ ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_right hpow_sq_le hcoeff_nonneg

/-- For `0 ≤ ρ ≤ 1`, the noise operator satisfies `Var(T_ρ Q) ≤ ρ² Var(Q)`. -/
theorem variance_noise_le_sq_mul_variance
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (Q.noise ρ).variance ≤ ρ ^ (2 : ℕ) * Q.variance := by
  classical
  calc
    (Q.noise ρ).variance
        ≤
      ∑ σ : MultiIndex n m,
        ρ ^ (2 : ℕ) *
          (if σ = zeroMultiIndex n m then 0 else Q.coeffSq σ) := by
        unfold variance
        refine Finset.sum_le_sum ?_
        intro σ _hσ
        by_cases hzero : σ = zeroMultiIndex n m
        · simp [hzero]
        · simp [hzero, Q.coeffSq_noise_le_sq_mul_coeffSq_of_ne_zero hρ0 hρ1 hzero]
    _ = ρ ^ (2 : ℕ) * Q.variance := by
        unfold variance
        rw [Finset.mul_sum]

end MultilinearCoefficientModel

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω]
variable {m N : ℕ}

theorem gaussianClampSecondError_gaussianCoefficientScalarTarget_le_variance_of_mem_Icc
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (f : NonemptyTensorPowerType Ω N → ℝ)
    (hf : ∀ x : NonemptyTensorPowerType Ω N, 0 ≤ f x ∧ f x ≤ 1) :
    gaussianClampSecondError (gaussianCoeffTargetDim (N + 1) m)
        (gaussianCoefficientScalarTarget Eseq N f)
      ≤
    (prefixCoefficientModel Eseq N f).variance := by
  let Q := prefixCoefficientModel Eseq N f
  have hmean :
      (FiniteProbabilityMass.tensorPrefixMass Pseq N).avg f = Q.meanCoeff := by
    let Esource := sequenceEnsemble Eseq
    have hcoeff :
        (FiniteProbabilityMass.tensorPrefixMass Pseq N).avg
            (Q.tensorPrefixEval Pseq Esource)
          =
        Q.meanCoeff :=
      Q.avg_tensorPrefixEval_eq_meanCoeff Pseq Esource
    have heval :
        Q.tensorPrefixEval Pseq Esource = f := by
      simpa [Q, Esource] using
        tensorPrefixEval_prefixCoefficientModel Eseq N f
    rw [← heval]
    exact hcoeff
  have havg :
      0 ≤ (FiniteProbabilityMass.tensorPrefixMass Pseq N).avg f ∧
        (FiniteProbabilityMass.tensorPrefixMass Pseq N).avg f ≤ 1 :=
    FiniteProbabilityMass.avg_mem_Icc
      (FiniteProbabilityMass.tensorPrefixMass Pseq N) f hf
  have hmean0 : 0 ≤ Q.meanCoeff := by
    rw [← hmean]
    exact havg.1
  have hmean1 : Q.meanCoeff ≤ 1 := by
    rw [← hmean]
    exact havg.2
  simpa [gaussianCoefficientScalarTarget, Q] using
    Q.gaussianClampSecondError_gaussianTargetEval_le_variance_of_meanCoeff_mem_Icc
      hmean0 hmean1

/-- The coefficient model of the Bonami-smoothed function `T_{1-γ} f` is the noise operator
`T_{1-γ}` applied to the coefficient model of `f`. -/
theorem prefixCoefficientModel_pairBonamiSmoothed_eq_noise
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (N : ℕ) (γ : ℝ)
    (f : NonemptyTensorPowerType Ω N → ℝ) :
    prefixCoefficientModel Eseq N
        (pairBonamiSmoothedLeft Pseq N γ f)
      =
    (prefixCoefficientModel Eseq N f).noise (1 - γ) := by
  let Q := prefixCoefficientModel Eseq N f
  have hsm_eval :
      pairBonamiSmoothedLeft Pseq N γ f =
        ((Q.noise (1 - γ)).tensorPrefixEval Pseq (sequenceEnsemble Eseq)) := by
    simpa [Q, pairBonamiSmoothedLeft] using
      tensorPrefixOp_bonamiNoiseOperator_prefixCoefficientModel
        Pseq Eseq N (1 - γ) f
  rw [hsm_eval]
  simpa [Q] using
    prefixCoefficientModel_tensorPrefixEval_eq Pseq Eseq N (Q.noise (1 - γ))

theorem gaussianClampSecondError_smoothedGaussianCoefficientScalarTarget_le
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (N : ℕ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (f : NonemptyTensorPowerType Ω N → ℝ)
    (hf : ∀ x : NonemptyTensorPowerType Ω N, 0 ≤ f x ∧ f x ≤ 1) :
    gaussianClampSecondError (gaussianCoeffTargetDim (N + 1) m)
        (gaussianCoefficientScalarTarget Eseq N
          (pairBonamiSmoothedLeft Pseq N γ f))
      ≤
    (1 - γ) ^ (2 : ℕ) * (prefixCoefficientModel Eseq N f).variance := by
  let smoothedF := pairBonamiSmoothedLeft Pseq N γ f
  have hη0 : 0 ≤ 1 - γ := by linarith
  have hη1 : 1 - γ ≤ 1 := by linarith
  have hsm_mem :
      ∀ x : NonemptyTensorPowerType Ω N, 0 ≤ smoothedF x ∧ smoothedF x ≤ 1 := by
    intro x
    simpa [smoothedF, pairBonamiSmoothedLeft] using
      FiniteProbabilityMass.tensorPrefixOp_bonamiNoiseOperator_mem_Icc
        hη0 hη1 N Pseq f hf x
  have hclamp :=
    gaussianClampSecondError_gaussianCoefficientScalarTarget_le_variance_of_mem_Icc
      Eseq smoothedF hsm_mem
  have hmodel :
      prefixCoefficientModel Eseq N smoothedF =
        (prefixCoefficientModel Eseq N f).noise (1 - γ) := by
    simpa [smoothedF] using
      prefixCoefficientModel_pairBonamiSmoothed_eq_noise
        Eseq N γ f
  have hvar_noise :
      (prefixCoefficientModel Eseq N smoothedF).variance
        ≤
      (1 - γ) ^ (2 : ℕ) * (prefixCoefficientModel Eseq N f).variance := by
    rw [hmodel]
    exact
      (prefixCoefficientModel Eseq N f).variance_noise_le_sq_mul_variance
        hη0 hη1
  exact hclamp.trans hvar_noise

end CompleteFiniteOrthonormalEnsemble

namespace FiniteProbabilityMass

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

/--
For `0 ≤ γ ≤ 1` and `[0,1]`-valued `f, g`, the sum of the Gaussian truncation errors of the
Gaussian replacements of `T_{1-γ} f` and `T_{1-γ} g` is at most
`(1 - γ)² (Var f + Var g)`, where the variances are those of the coefficient models of `f` and
`g`.
-/
theorem rectangularGaussianPairTargetTruncMean_smoothedCoefficientTargets_le_variance
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (N : ℕ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hf : ∀ x : NonemptyTensorPowerType X N, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ y : NonemptyTensorPowerType Y N, 0 ≤ g y ∧ g y ≤ 1) :
    rectangularGaussianPairTargetTruncMean
        (CompleteFiniteOrthonormalEnsemble.gaussianCoefficientScalarTarget EX N
          (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft
            (fun i : ℕ => marginalLeft (PXY i)) N γ f))
        (CompleteFiniteOrthonormalEnsemble.gaussianCoefficientScalarTarget EY N
          (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight
            (fun i : ℕ => marginalRight (PXY i)) N γ g))
      ≤
    (1 - γ) ^ (2 : ℕ) *
      ((CompleteFiniteOrthonormalEnsemble.pairLeftSourceModel EX N f).variance +
        (CompleteFiniteOrthonormalEnsemble.pairRightSourceModel EY N g).variance) := by
  let PX : ℕ → FiniteProbabilityMass X := fun i : ℕ => marginalLeft (PXY i)
  let PY : ℕ → FiniteProbabilityMass Y := fun i : ℕ => marginalRight (PXY i)
  have hF :=
    CompleteFiniteOrthonormalEnsemble.gaussianClampSecondError_smoothedGaussianCoefficientScalarTarget_le
        (Pseq := PX) EX N hγ0 hγ1 f hf
  have hG_left :=
    CompleteFiniteOrthonormalEnsemble.gaussianClampSecondError_smoothedGaussianCoefficientScalarTarget_le
        (Pseq := PY) EY N hγ0 hγ1 g hg
  have hG :
      gaussianClampSecondError (gaussianCoeffTargetDim (N + 1) m)
          (CompleteFiniteOrthonormalEnsemble.gaussianCoefficientScalarTarget EY N
            (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight PY N γ g))
        ≤
      (1 - γ) ^ (2 : ℕ) *
        (CompleteFiniteOrthonormalEnsemble.pairRightSourceModel EY N g).variance := by
    simpa [PY, CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight,
      CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft,
      CompleteFiniteOrthonormalEnsemble.pairRightSourceModel] using hG_left
  unfold rectangularGaussianPairTargetTruncMean
  calc
    gaussianClampSecondError (gaussianCoeffTargetDim (N + 1) m)
          (CompleteFiniteOrthonormalEnsemble.gaussianCoefficientScalarTarget EX N
            (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft
              (fun i : ℕ => marginalLeft (PXY i)) N γ f)) +
        gaussianClampSecondError (gaussianCoeffTargetDim (N + 1) m)
          (CompleteFiniteOrthonormalEnsemble.gaussianCoefficientScalarTarget EY N
            (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight
              (fun i : ℕ => marginalRight (PXY i)) N γ g))
        ≤
      (1 - γ) ^ (2 : ℕ) *
          (CompleteFiniteOrthonormalEnsemble.pairLeftSourceModel EX N f).variance +
        (1 - γ) ^ (2 : ℕ) *
          (CompleteFiniteOrthonormalEnsemble.pairRightSourceModel EY N g).variance := by
        exact add_le_add (by simpa [PX, CompleteFiniteOrthonormalEnsemble.pairLeftSourceModel]
          using hF) hG
    _ =
      (1 - γ) ^ (2 : ℕ) *
        ((CompleteFiniteOrthonormalEnsemble.pairLeftSourceModel EX N f).variance +
          (CompleteFiniteOrthonormalEnsemble.pairRightSourceModel EY N g).variance) := by
        ring

/--
For `0 ≤ γ ≤ 1` and `[0,1]`-valued `f, g`, the bound of
`rectangularGaussianPairTargetTruncMean_smoothedCoefficientTargets_le_variance` is at most
`(1 - γ)²/2`, since each coefficient variance is at most `1/4`.
-/
theorem rectangularGaussianPairTargetTruncMean_smoothedCoefficientTargets_le_half
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (N : ℕ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hf : ∀ x : NonemptyTensorPowerType X N, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ y : NonemptyTensorPowerType Y N, 0 ≤ g y ∧ g y ≤ 1) :
    rectangularGaussianPairTargetTruncMean
        (CompleteFiniteOrthonormalEnsemble.gaussianCoefficientScalarTarget EX N
          (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft
            (fun i : ℕ => marginalLeft (PXY i)) N γ f))
        (CompleteFiniteOrthonormalEnsemble.gaussianCoefficientScalarTarget EY N
          (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight
            (fun i : ℕ => marginalRight (PXY i)) N γ g))
      ≤
    (1 - γ) ^ (2 : ℕ) / 2 := by
  have htrunc :=
    rectangularGaussianPairTargetTruncMean_smoothedCoefficientTargets_le_variance
      PXY EX EY N hγ0 hγ1 f g hf hg
  have hvarF :
      (CompleteFiniteOrthonormalEnsemble.pairLeftSourceModel EX N f).variance
        ≤ 1 / 4 := by
    simpa [CompleteFiniteOrthonormalEnsemble.pairLeftSourceModel] using
      CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel_variance_le_quarter_of_mem_Icc
          EX N f hf
  have hvarG :
      (CompleteFiniteOrthonormalEnsemble.pairRightSourceModel EY N g).variance
        ≤ 1 / 4 := by
    simpa [CompleteFiniteOrthonormalEnsemble.pairRightSourceModel] using
      CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel_variance_le_quarter_of_mem_Icc
          EY N g hg
  have hsq_nonneg : 0 ≤ (1 - γ) ^ (2 : ℕ) := sq_nonneg (1 - γ)
  have hvars :
      (CompleteFiniteOrthonormalEnsemble.pairLeftSourceModel EX N f).variance +
        (CompleteFiniteOrthonormalEnsemble.pairRightSourceModel EY N g).variance
      ≤ 1 / 2 := by
    linarith
  calc
    rectangularGaussianPairTargetTruncMean
        (CompleteFiniteOrthonormalEnsemble.gaussianCoefficientScalarTarget EX N
          (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft
            (fun i : ℕ => marginalLeft (PXY i)) N γ f))
        (CompleteFiniteOrthonormalEnsemble.gaussianCoefficientScalarTarget EY N
          (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight
            (fun i : ℕ => marginalRight (PXY i)) N γ g))
        ≤
      (1 - γ) ^ (2 : ℕ) *
        ((CompleteFiniteOrthonormalEnsemble.pairLeftSourceModel EX N f).variance +
          (CompleteFiniteOrthonormalEnsemble.pairRightSourceModel EY N g).variance) :=
        htrunc
    _ ≤ (1 - γ) ^ (2 : ℕ) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hvars hsq_nonneg
    _ = (1 - γ) ^ (2 : ℕ) / 2 := by
        ring

end FiniteProbabilityMass

end

end Invariance.Mossel
