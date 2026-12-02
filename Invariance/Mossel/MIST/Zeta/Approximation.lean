import Invariance.Mossel.MIST.Zeta.Integrability

/-!
# Smooth approximation of `ζ` under Gaussian inputs

This file is the Gaussian counterpart of the smooth approximation of the truncation functional
`ζ` used in the proof of Theorem 4.2 of Mossel, "Gaussian bounds for noise correlation of
functions". For a `k`-dimensional vector multilinear coefficient model `Q` evaluated on a
standard Gaussian input, it defines the Gaussian means of `ζ = trunc` and of its smoothing
`ζ_λ = truncSmoothApprox λ`, and shows that they differ by at most `6 k λ²`, by integrating the
pointwise bound `abs_trunc_sub_truncSmoothApprox_le`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ} (Q : VectorMultilinearCoefficientModel n m k)

/-- The Gaussian mean of Mossel's vector truncation functional `ζ = trunc` (the squared distance
to `[0,1]^k`) applied to `Q` evaluated at a standard Gaussian input. -/
def gaussianZetaMean : ℝ :=
  gaussianMean (gaussianCoeffTargetDim n m)
    (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
      trunc (Q.gaussianTargetEval x))

/-- The Gaussian mean of the smoothed vector truncation `ζ_λ = truncSmoothApprox λ` applied to
`Q` evaluated at a standard Gaussian input. -/
def gaussianSmoothZetaMean (lam : ℝ) : ℝ :=
  gaussianMean (gaussianCoeffTargetDim n m)
    (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
      truncSmoothApprox lam (Q.gaussianTargetEval x))

/--
The truncation `ζ = trunc` of `Q` evaluated at a standard Gaussian input is integrable.
-/
theorem integrable_trunc_gaussianTargetEval :
    Integrable
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        trunc (Q.gaussianTargetEval x))
      (gaussianPi (gaussianCoeffTargetDim n m)) := by
  unfold trunc truncScalar VectorMultilinearCoefficientModel.gaussianTargetEval
  refine integrable_finsetSum
    (s := (Finset.univ : Finset (Fin k))) ?_
  intro j _hj
  exact (Q.coord j).integrable_gaussianTargetEval_clampError_sq

/--
For `λ > 0`, the Gaussian means of `ζ` and of its smoothing `ζ_λ` differ by at most `6 k λ²`.
-/
theorem abs_gaussianZetaMean_sub_gaussianSmoothZetaMean_le
    {lam : ℝ} (hlam : 0 < lam) :
    |Q.gaussianZetaMean - Q.gaussianSmoothZetaMean lam|
      ≤ 6 * (k : ℝ) * lam ^ (2 : ℕ) := by
  let D := gaussianCoeffTargetDim n m
  let μ := gaussianPi D
  let F : (Fin D → ℝ) → ℝ :=
    fun x => trunc (Q.gaussianTargetEval x)
  let G : (Fin D → ℝ) → ℝ :=
    fun x => truncSmoothApprox lam (Q.gaussianTargetEval x)
  have hF : Integrable F μ := by
    simpa [F, μ, D] using Q.integrable_trunc_gaussianTargetEval
  have hG : Integrable G μ := by
    simpa [G, μ, D] using
      Q.integrable_truncSmoothApprox_gaussianTargetEval hlam
  have hdiff : Integrable (fun x : Fin D → ℝ => F x - G x) μ :=
    hF.sub hG
  have hboundInt :
      Integrable (fun _x : Fin D → ℝ => 6 * (k : ℝ) * lam ^ (2 : ℕ)) μ :=
    integrable_const (6 * (k : ℝ) * lam ^ (2 : ℕ))
  have hpoint :
      ∀ x : Fin D → ℝ,
        |F x - G x| ≤ 6 * (k : ℝ) * lam ^ (2 : ℕ) := by
    intro x
    exact abs_trunc_sub_truncSmoothApprox_le (k := k) hlam
      (Q.gaussianTargetEval x)
  have hmean_eq :
      Q.gaussianZetaMean - Q.gaussianSmoothZetaMean lam =
        ∫ x : Fin D → ℝ, F x - G x ∂μ := by
    unfold gaussianZetaMean gaussianSmoothZetaMean gaussianMean
    change
      (∫ x : Fin D → ℝ, F x ∂μ) - (∫ x : Fin D → ℝ, G x ∂μ)
        = ∫ x : Fin D → ℝ, F x - G x ∂μ
    rw [integral_sub hF hG]
  have habs :
      |∫ x : Fin D → ℝ, F x - G x ∂μ|
        ≤ ∫ x : Fin D → ℝ, |F x - G x| ∂μ :=
    MeasureTheory.abs_integral_le_integral_abs
  have hmono :
      (∫ x : Fin D → ℝ, |F x - G x| ∂μ)
        ≤ ∫ _x : Fin D → ℝ, 6 * (k : ℝ) * lam ^ (2 : ℕ) ∂μ :=
    integral_mono hdiff.abs hboundInt hpoint
  calc
    |Q.gaussianZetaMean - Q.gaussianSmoothZetaMean lam|
        = |∫ x : Fin D → ℝ, F x - G x ∂μ| := by
          rw [hmean_eq]
    _ ≤ ∫ x : Fin D → ℝ, |F x - G x| ∂μ := habs
    _ ≤ ∫ _x : Fin D → ℝ, 6 * (k : ℝ) * lam ^ (2 : ℕ) ∂μ := hmono
    _ = 6 * (k : ℝ) * lam ^ (2 : ℕ) := by
          simp [μ, gaussianPi]

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
