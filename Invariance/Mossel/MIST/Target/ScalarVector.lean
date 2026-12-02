import Invariance.Mossel.MIST.Replacement.Telescope
import Invariance.Mossel.MIST.SmoothZeta.Split

/-!
# Scalar Gaussian targets as one-coordinate vector targets

The proof of Theorem 6.3 of Mossel, "Gaussian bounds for noise correlation of functions", splits
the two-coordinate smooth `ζ_λ` mean into scalar left and right marginals, while the replacement
and telescoping lemmas are stated for vector-valued coefficient models. This file views a scalar
coefficient model as a one-coordinate vector model (`oneCoord`), so that the vector Gaussian-block
estimates apply to a scalar marginal; the main result is the scalar telescoping bound
`abs_gaussianScalarZetaHybridEndpoints_le_absorbBase_pow`.
-/

namespace Invariance.Mossel

open scoped BigOperators


noncomputable section

namespace VectorMultilinearCoefficientModel

variable {n m : ℕ}

/-- The scalar coefficient model `Q` viewed as a `Fin 1`-valued vector model. -/
def oneCoord
    (Q : MultilinearCoefficientModel n m) :
    VectorMultilinearCoefficientModel n m 1 where
  coord _ := Q

@[simp] theorem oneCoord_coord
    (Q : MultilinearCoefficientModel n m) (j : Fin 1) :
    (oneCoord Q).coord j = Q := rfl

theorem oneCoord_lowDegreePart
    (Q : MultilinearCoefficientModel n m) (d : ℕ) :
    (oneCoord Q).lowDegreePart d = oneCoord (Q.lowDegreePart d) := by
  apply VectorMultilinearCoefficientModel.ext_coord
  intro j
  rfl

@[simp] theorem oneCoord_gaussianTargetEval
    (Q : MultilinearCoefficientModel n m)
    (z : Fin (gaussianCoeffTargetDim n m) → ℝ) (j : Fin 1) :
    (oneCoord Q).gaussianTargetEval z j = Q.gaussianTargetEval z := by
  rfl

/--
The vector smooth-`ζ_λ` expectation of a one-coordinate vectorization is the
scalar smooth-`ζ_λ` expectation.
-/
theorem oneCoord_gaussianSmoothZetaMean_eq
    (Q : MultilinearCoefficientModel n m) (lam : ℝ) :
    (oneCoord Q).gaussianSmoothZetaMean lam =
      Q.gaussianSmoothZetaMean lam := by
  have hpoint :
      (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          truncSmoothApprox lam ((oneCoord Q).gaussianTargetEval z))
        =
      fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        UniqueGames.mooExplicitZeta lam (Q.gaussianTargetEval z) := by
    funext z
    simp [truncSmoothApprox]
  change
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          truncSmoothApprox lam ((oneCoord Q).gaussianTargetEval z))
      =
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          UniqueGames.mooExplicitZeta lam (Q.gaussianTargetEval z))
  rw [hpoint]

theorem oneCoord_lowDegreeInfluence_eq
    (Q : MultilinearCoefficientModel n m) (d : ℕ) (i : Fin n) :
    (oneCoord Q).lowDegreeInfluence d i = Q.lowDegreeInfluence d i := by
  simp [lowDegreeInfluence, oneCoord]

theorem oneCoord_lowDegreeVariance_eq
    (Q : MultilinearCoefficientModel n m) (d : ℕ) :
    (oneCoord Q).lowDegreeVariance d = Q.lowDegreeVariance d := by
  simp [lowDegreeVariance, oneCoord]

end VectorMultilinearCoefficientModel

namespace MultilinearCoefficientModel

variable {n m : ℕ}

/-- The bound `(40/λ)/6 · 3 · propBddCjAlphaFactor α d · I_i^{3/2}` on one scalar hybrid
replacement step for the smooth `ζ_λ` mean at coordinate `i`, where `I_i` is the degree-`≤ d`
influence of coordinate `i`. It equals `gaussianBlockZetaStepInfluenceBudget` of `oneCoord Q`. -/
def gaussianScalarZetaStepInfluenceBudget
    (Q : MultilinearCoefficientModel n m)
    (α lam : ℝ) (d : ℕ) (i : Fin n) : ℝ :=
  (40 / lam) / 6 *
    (3 * (propBddCjAlphaFactor α d *
      (Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i))))

theorem oneCoord_gaussianBlockZetaStepInfluenceBudget_eq
    (Q : MultilinearCoefficientModel n m)
    (α lam : ℝ) (d : ℕ) (i : Fin n) :
    (VectorMultilinearCoefficientModel.oneCoord Q).gaussianBlockZetaStepInfluenceBudget
        α lam d i =
      Q.gaussianScalarZetaStepInfluenceBudget α lam d i := by
  simp [gaussianScalarZetaStepInfluenceBudget,
    VectorMultilinearCoefficientModel.gaussianBlockZetaStepInfluenceBudget,
    VectorMultilinearCoefficientModel.oneCoord_lowDegreeInfluence_eq]

/--
Telescoping bound for a scalar finite-to-Gaussian smooth-`ζ` hybrid chain `E`: if each step
`|E (i + 1) - E i|` is at most `Q.gaussianScalarZetaStepInfluenceBudget α lam d i`, every
low-degree influence is at most `τ` and the low-degree variance is at most `1`, then
`|E n - E 0| ≤ A^d λ⁻¹ √τ` with `A = gaussianBlockZetaCjAbsorbBase α 1`, independently of `n`.
-/
theorem abs_gaussianScalarZetaHybridEndpoints_le_absorbBase_pow
    (Q : MultilinearCoefficientModel n m)
    (E : ℕ → ℝ) {α τ lam : ℝ} (hlam : 0 < lam) (d : ℕ)
    (hstep : ∀ i : Fin n,
      |E ((i : ℕ) + 1) - E (i : ℕ)|
        ≤ Q.gaussianScalarZetaStepInfluenceBudget α lam d i)
    (hsmall : ∀ i : Fin n, Q.lowDegreeInfluence d i ≤ τ)
    (hvar : Q.lowDegreeVariance d ≤ 1) :
    |E n - E 0| ≤
      gaussianBlockZetaCjAbsorbBase α 1 ^ d *
        ((1 / lam) * Real.sqrt τ) := by
  let V := VectorMultilinearCoefficientModel.oneCoord Q
  have hstepV : ∀ i : Fin n,
      |E ((i : ℕ) + 1) - E (i : ℕ)|
        ≤ V.gaussianBlockZetaStepInfluenceBudget α lam d i := by
    intro i
    rw [show V.gaussianBlockZetaStepInfluenceBudget α lam d i =
      Q.gaussianScalarZetaStepInfluenceBudget α lam d i by
        simpa [V] using
          Q.oneCoord_gaussianBlockZetaStepInfluenceBudget_eq α lam d i]
    exact hstep i
  have hsmallV : ∀ i : Fin n, V.lowDegreeInfluence d i ≤ τ := by
    intro i
    rw [show V.lowDegreeInfluence d i = Q.lowDegreeInfluence d i by
      simpa [V] using
        VectorMultilinearCoefficientModel.oneCoord_lowDegreeInfluence_eq Q d i]
    exact hsmall i
  have hvarV : V.lowDegreeVariance d ≤ 1 := by
    rw [show V.lowDegreeVariance d = Q.lowDegreeVariance d by
      simpa [V] using
        VectorMultilinearCoefficientModel.oneCoord_lowDegreeVariance_eq Q d]
    exact hvar
  simpa [V] using
    V.abs_gaussianBlockZetaHybridEndpoints_le_absorbBase_pow
      E hlam d hstepV hsmallV hvarV

end MultilinearCoefficientModel

end

end Invariance.Mossel
