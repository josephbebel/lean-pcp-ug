import Invariance.Mossel.MIST.Hybrid.MixedFiniteBase
import Invariance.Mossel.MIST.Target.ScalarVector

/-!
# Scalar mixed finite/Gaussian `ζ` steps

The ordered finite-to-Gaussian chain in the proof of Mossel's Theorem 6.3 (Majority Is Stablest,
MIST) has mixed outside fibers: some coordinates have already been replaced by Gaussian
coefficient blocks and the remaining tail is still finite.
`Invariance.Mossel.MIST.Hybrid.MixedFiniteBase` proves the raw one-coordinate Taylor estimate for
such a fiber. This file normalizes that estimate to the scalar step budget used by
`ScalarSmoothZetaHybridCertificate`.
-/

namespace Invariance.Mossel

open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Β Ω : Type*} [Fintype Β] [Fintype Ω]
variable {m n k r : ℕ}

/--
The mixed finite/Gaussian one-coordinate replacement with a cubic budget.

If the averaged finite active cubic budget is at most `B`, the replacement error is at most
`(40 / λ) / 6 * (3 * B)`, the same scalar coefficient as in the Gaussian-block telescope.
-/
theorem abs_mixedFiniteGaussianZetaSource_sub_target_le_cubicBudget
    (PB : FiniteProbabilityMass Β)
    (prob : FiniteProbabilityMass Ω)
    (E : FiniteOrthonormalEnsemble prob m) (i : Fin n)
    {lam : ℝ} (hlam : 0 < lam)
    (base : (Fin r → ℝ) → Β → Fin k → ℝ)
    (coeff : Fin k → (Fin r → ℝ) → Β → Fin (m + 1) → ℝ)
    (hcoeff0 : ∀ (j : Fin k) (y : Fin r → ℝ) (β : Β),
      coeff j y β 0 = 0)
    (hsource_int :
      Integrable
        (fun y : Fin r → ℝ =>
          (PB.prod prob).avg
            (fun z : Β × Ω =>
              truncSmoothApprox lam
                (fun j : Fin k =>
                  base y z.1 j + fiberLinearIncrement E.basis
                    (fun j β => coeff j y β) j z)))
        (gaussianPi r))
    (htarget_int :
      Integrable
        (fun y : Fin r → ℝ =>
          PB.avg
            (fun β : Β =>
              gaussianMean (gaussianCoeffTargetDim n m)
                (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                  truncSmoothApprox lam
                    (fun j : Fin k =>
                      base y β j +
                        basisLinearEval
                          (fun a x => gaussianCoordBasisValue x i a)
                          (coeff j y β) x))))
        (gaussianPi r))
    (hbudget_int :
      Integrable
        (fun y : Fin r → ℝ =>
          (40 / lam) / 6 *
            (mixedFiniteGaussianSourceCubic PB prob E coeff y +
              mixedFiniteGaussianTargetCubic (m := m) PB i coeff y))
        (gaussianPi r))
    (hsourceBudget_int :
      Integrable
        (fun y : Fin r → ℝ =>
          (40 / lam) / 6 *
            (3 * mixedFiniteGaussianSourceCubic PB prob E coeff y))
        (gaussianPi r))
    (htarget_smooth_int : ∀ (y : Fin r → ℝ) (β : Β),
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          truncSmoothApprox lam
            (fun j : Fin k =>
              base y β j +
                basisLinearEval
                  (fun a x => gaussianCoordBasisValue x i a) (coeff j y β) x))
        (gaussianPi (gaussianCoeffTargetDim n m)))
    (htarget_low_int : ∀ (y : Fin r → ℝ) (β : Β),
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          scalarTaylor2Sum (UniqueGames.mooExplicitZeta lam) (base y β)
            (fun j : Fin k =>
              basisLinearEval
                (fun a x => gaussianCoordBasisValue x i a) (coeff j y β) x))
        (gaussianPi (gaussianCoeffTargetDim n m)))
    (htarget_cube_int : ∀ (y : Fin r → ℝ) (β : Β) (j : Fin k),
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |basisLinearEval
            (fun a x => gaussianCoordBasisValue x i a) (coeff j y β) x| ^
              (3 : ℕ))
        (gaussianPi (gaussianCoeffTargetDim n m)))
    {B : ℝ}
    (hcubic :
      gaussianMean r
        (fun y : Fin r → ℝ =>
          mixedFiniteGaussianSourceCubic PB prob E coeff y)
        ≤ B) :
    |mixedFiniteGaussianZetaSource PB prob E lam base coeff -
      mixedFiniteGaussianZetaTarget (m := m) PB i lam base coeff|
      ≤
    (40 / lam) / 6 * (3 * B) := by
  let S : ℝ :=
    gaussianMean r
      (fun y : Fin r → ℝ =>
        mixedFiniteGaussianSourceCubic PB prob E coeff y)
  have hraw :
      |mixedFiniteGaussianZetaSource PB prob E lam base coeff -
        mixedFiniteGaussianZetaTarget (m := m) PB i lam base coeff|
        ≤ (20 / lam) * S := by
    simpa [S] using
      abs_mixedFiniteGaussianZetaSource_sub_target_le_twenty_over_lam_sourceCubic
        PB prob E i hlam base coeff hcoeff0
        hsource_int htarget_int hbudget_int hsourceBudget_int
        htarget_smooth_int htarget_low_int htarget_cube_int
  have hfactor_nonneg : 0 ≤ (40 / lam) / 6 := by
    positivity
  calc
    |mixedFiniteGaussianZetaSource PB prob E lam base coeff -
      mixedFiniteGaussianZetaTarget (m := m) PB i lam base coeff|
        ≤ (20 / lam) * S := hraw
    _ =
      (40 / lam) / 6 * (3 * S) := by
        ring
    _ ≤
      (40 / lam) / 6 * (3 * B) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcubic (by norm_num)) hfactor_nonneg

end FiniteProbabilityMass

namespace MultilinearCoefficientModel

variable {Β Ω : Type*} [Fintype Β] [Fintype Ω]
variable {m n r : ℕ}

/--
The mixed finite/Gaussian scalar replacement bounded by `gaussianScalarZetaStepInfluenceBudget`.

This is the step estimate of the ordered scalar hybrid: once the mixed active cubic is bounded
through the low-degree influence, the replacement error matches the budget field of
`ScalarSmoothZetaHybridCertificate`.
-/
theorem abs_mixedFiniteGaussianZetaSource_sub_target_le_gaussianScalarStepBudget
    (Q : MultilinearCoefficientModel n m)
    (PB : FiniteProbabilityMass Β)
    (prob : FiniteProbabilityMass Ω)
    (E : FiniteOrthonormalEnsemble prob m) (i : Fin n)
    {α lam : ℝ} (d : ℕ) (hlam : 0 < lam)
    (base : (Fin r → ℝ) → Β → Fin 1 → ℝ)
    (coeff : Fin 1 → (Fin r → ℝ) → Β → Fin (m + 1) → ℝ)
    (hcoeff0 : ∀ (j : Fin 1) (y : Fin r → ℝ) (β : Β),
      coeff j y β 0 = 0)
    (hsource_int :
      Integrable
        (fun y : Fin r → ℝ =>
          (PB.prod prob).avg
            (fun z : Β × Ω =>
              truncSmoothApprox lam
                (fun j : Fin 1 =>
                  base y z.1 j + fiberLinearIncrement E.basis
                    (fun j β => coeff j y β) j z)))
        (gaussianPi r))
    (htarget_int :
      Integrable
        (fun y : Fin r → ℝ =>
          PB.avg
            (fun β : Β =>
              gaussianMean (gaussianCoeffTargetDim n m)
                (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                  truncSmoothApprox lam
                    (fun j : Fin 1 =>
                      base y β j +
                        basisLinearEval
                          (fun a x => gaussianCoordBasisValue x i a)
                          (coeff j y β) x))))
        (gaussianPi r))
    (hbudget_int :
      Integrable
        (fun y : Fin r → ℝ =>
          (40 / lam) / 6 *
            (mixedFiniteGaussianSourceCubic PB prob E coeff y +
              mixedFiniteGaussianTargetCubic (m := m) PB i coeff y))
        (gaussianPi r))
    (hsourceBudget_int :
      Integrable
        (fun y : Fin r → ℝ =>
          (40 / lam) / 6 *
            (3 * mixedFiniteGaussianSourceCubic PB prob E coeff y))
        (gaussianPi r))
    (htarget_smooth_int : ∀ (y : Fin r → ℝ) (β : Β),
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          truncSmoothApprox lam
            (fun j : Fin 1 =>
              base y β j +
                basisLinearEval
                  (fun a x => gaussianCoordBasisValue x i a) (coeff j y β) x))
        (gaussianPi (gaussianCoeffTargetDim n m)))
    (htarget_low_int : ∀ (y : Fin r → ℝ) (β : Β),
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          scalarTaylor2Sum (UniqueGames.mooExplicitZeta lam) (base y β)
            (fun j : Fin 1 =>
              basisLinearEval
                (fun a x => gaussianCoordBasisValue x i a) (coeff j y β) x))
        (gaussianPi (gaussianCoeffTargetDim n m)))
    (htarget_cube_int : ∀ (y : Fin r → ℝ) (β : Β) (j : Fin 1),
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |basisLinearEval
            (fun a x => gaussianCoordBasisValue x i a) (coeff j y β) x| ^
              (3 : ℕ))
        (gaussianPi (gaussianCoeffTargetDim n m)))
    (hcubic :
      gaussianMean r
        (fun y : Fin r → ℝ =>
          mixedFiniteGaussianSourceCubic PB prob E coeff y)
        ≤
      propBddCjAlphaFactor α d *
        (Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i))) :
    |mixedFiniteGaussianZetaSource PB prob E lam base coeff -
      mixedFiniteGaussianZetaTarget (m := m) PB i lam base coeff|
      ≤
    Q.gaussianScalarZetaStepInfluenceBudget α lam d i := by
  have hbase :=
    FiniteProbabilityMass.abs_mixedFiniteGaussianZetaSource_sub_target_le_cubicBudget
      PB prob E i hlam base coeff hcoeff0
      hsource_int htarget_int hbudget_int hsourceBudget_int
      htarget_smooth_int htarget_low_int htarget_cube_int hcubic
  simpa [gaussianScalarZetaStepInfluenceBudget] using hbase

end MultilinearCoefficientModel

end

end Invariance.Mossel
