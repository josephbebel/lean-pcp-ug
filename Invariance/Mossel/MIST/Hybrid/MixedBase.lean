import Invariance.Mossel.MIST.Replacement.OneCoordinate
import UniqueGames.LongCodeMOO.Coordinates.Join23

/-!
# Mixed-base finite-to-Gaussian `ζ` replacement for MIST

`Invariance.Mossel.MIST.Replacement.OneCoordinate` proves the one-coordinate finite-to-Gaussian
replacement with a finite outside fiber. In the proof of Mossel's Theorem 6.3 (Majority Is
Stablest, MIST), an ordered hybrid soon has outside fibers containing already-replaced Gaussian
coordinates. This file proves the corresponding one-coordinate statement over an outside Gaussian
base: the active coordinate is compared by the same degree-two Taylor matching argument, and the
pointwise one-coordinate estimate is then averaged over the Gaussian base.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]
variable {m n k r : ℕ}

/-- The point mass on the singleton finite probability space. -/
def unitMass : FiniteProbabilityMass Unit where
  weight _ := 1
  nonneg _ := by norm_num
  total := by simp

@[simp] theorem unitMass_weight (u : Unit) :
    (unitMass : FiniteProbabilityMass Unit).weight u = 1 := rfl

@[simp] theorem unitMass_avg (f : Unit → ℝ) :
    (unitMass : FiniteProbabilityMass Unit).avg f = f () := by
  unfold unitMass Probability.FiniteProbabilityMass.avg
  simp

@[simp] theorem unitMass_prod_avg
    (p : FiniteProbabilityMass Ω) (f : Unit × Ω → ℝ) :
    ((unitMass : FiniteProbabilityMass Unit).prod p).avg f =
      p.avg (fun ω : Ω => f ((), ω)) := by
  rw [FiniteProbabilityMass.prod_avg
    (unitMass : FiniteProbabilityMass Unit) p
    (fun u ω => f (u, ω))]
  simp

/--
One-coordinate finite-to-Gaussian replacement on a single outside fiber.

This is the singleton-fiber form of
`abs_avg_truncSmoothApprox_linearFiber_finite_gaussian_le_diagonal`.  It is the
local statement used before averaging over Gaussian outside coordinates in the
mixed-base theorem below.
-/
theorem abs_avg_truncSmoothApprox_linearFiber_finite_gaussian_le_diagonal_fiber
    {prob : FiniteProbabilityMass Ω}
    (E : FiniteOrthonormalEnsemble prob m) (i : Fin n)
    {lam : ℝ} (hlam : 0 < lam)
    (base : Fin k → ℝ)
    (coeff : Fin k → Fin (m + 1) → ℝ)
    (htarget_smooth_int :
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          truncSmoothApprox lam
            (fun j : Fin k =>
              base j +
                basisLinearEval
                  (fun a x => gaussianCoordBasisValue x i a) (coeff j) x))
        (gaussianPi (gaussianCoeffTargetDim n m)))
    (htarget_low_int :
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          scalarTaylor2Sum (UniqueGames.mooExplicitZeta lam) base
            (fun j : Fin k =>
              basisLinearEval
                (fun a x => gaussianCoordBasisValue x i a) (coeff j) x))
        (gaussianPi (gaussianCoeffTargetDim n m)))
    (htarget_cube_int : ∀ j : Fin k,
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |basisLinearEval
            (fun a x => gaussianCoordBasisValue x i a) (coeff j) x| ^ (3 : ℕ))
        (gaussianPi (gaussianCoeffTargetDim n m))) :
    |prob.avg
        (fun ω : Ω =>
          truncSmoothApprox lam
            (fun j : Fin k =>
              base j + basisLinearEval E.basis (coeff j) ω)) -
      gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          truncSmoothApprox lam
            (fun j : Fin k =>
              base j +
                basisLinearEval
                  (fun a x => gaussianCoordBasisValue x i a) (coeff j) x))|
      ≤
    (40 / lam) / 6 *
      ((∑ j : Fin k,
          prob.avg
            (fun ω : Ω =>
              |basisLinearEval E.basis (coeff j) ω| ^ (3 : ℕ))) +
        (∑ j : Fin k,
          gaussianMean (gaussianCoeffTargetDim n m)
            (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
              |basisLinearEval
                (fun a x => gaussianCoordBasisValue x i a) (coeff j) x| ^
                  (3 : ℕ)))) := by
  let baseUnit : Unit → Fin k → ℝ := fun _ => base
  let coeffUnit : Fin k → Unit → Fin (m + 1) → ℝ :=
    fun j _ => coeff j
  have hmain :=
    abs_avg_truncSmoothApprox_linearFiber_finite_gaussian_le_diagonal
      (PB := (unitMass : FiniteProbabilityMass Unit)) (prob := prob)
      E i hlam baseUnit coeffUnit
      (fun _ => htarget_smooth_int)
      (fun _ => htarget_low_int)
      (fun _ j => htarget_cube_int j)
  simpa [baseUnit, coeffUnit, fiberLinearIncrement] using hmain

/--
One-coordinate finite-to-Gaussian replacement averaged over an outside
Gaussian base.

The coefficient and inactive base may depend on the outside Gaussian variables.
This is the form needed for an ordered finite-to-Gaussian hybrid: once
some coordinates have already been replaced by Gaussian blocks, the next
finite active coordinate is handled by this theorem and the resulting pointwise
Taylor budget is integrated over the Gaussian base.
-/
theorem abs_gaussianMean_avg_truncSmoothApprox_linearFiber_finite_gaussian_le_diagonal
    {prob : FiniteProbabilityMass Ω}
    (E : FiniteOrthonormalEnsemble prob m) (i : Fin n)
    {lam : ℝ} (hlam : 0 < lam)
    (base : (Fin r → ℝ) → Fin k → ℝ)
    (coeff : Fin k → (Fin r → ℝ) → Fin (m + 1) → ℝ)
    (hsource_int :
      Integrable
        (fun y : Fin r → ℝ =>
          prob.avg
            (fun ω : Ω =>
              truncSmoothApprox lam
                (fun j : Fin k =>
                  base y j + basisLinearEval E.basis (coeff j y) ω)))
        (gaussianPi r))
    (htarget_int :
      Integrable
        (fun y : Fin r → ℝ =>
          gaussianMean (gaussianCoeffTargetDim n m)
            (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
              truncSmoothApprox lam
                (fun j : Fin k =>
                  base y j +
                    basisLinearEval
                      (fun a x => gaussianCoordBasisValue x i a)
                      (coeff j y) x)))
        (gaussianPi r))
    (hbudget_int :
      Integrable
        (fun y : Fin r → ℝ =>
          (40 / lam) / 6 *
            ((∑ j : Fin k,
                prob.avg
                  (fun ω : Ω =>
                    |basisLinearEval E.basis (coeff j y) ω| ^ (3 : ℕ))) +
              (∑ j : Fin k,
                gaussianMean (gaussianCoeffTargetDim n m)
                  (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                    |basisLinearEval
                      (fun a x => gaussianCoordBasisValue x i a)
                      (coeff j y) x| ^ (3 : ℕ)))))
        (gaussianPi r))
    (htarget_smooth_int : ∀ y : Fin r → ℝ,
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          truncSmoothApprox lam
            (fun j : Fin k =>
              base y j +
                basisLinearEval
                  (fun a x => gaussianCoordBasisValue x i a) (coeff j y) x))
        (gaussianPi (gaussianCoeffTargetDim n m)))
    (htarget_low_int : ∀ y : Fin r → ℝ,
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          scalarTaylor2Sum (UniqueGames.mooExplicitZeta lam) (base y)
            (fun j : Fin k =>
              basisLinearEval
                (fun a x => gaussianCoordBasisValue x i a) (coeff j y) x))
        (gaussianPi (gaussianCoeffTargetDim n m)))
    (htarget_cube_int : ∀ (y : Fin r → ℝ) (j : Fin k),
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |basisLinearEval
            (fun a x => gaussianCoordBasisValue x i a) (coeff j y) x| ^ (3 : ℕ))
        (gaussianPi (gaussianCoeffTargetDim n m))) :
    |gaussianMean r
        (fun y : Fin r → ℝ =>
          prob.avg
            (fun ω : Ω =>
              truncSmoothApprox lam
                (fun j : Fin k =>
                  base y j + basisLinearEval E.basis (coeff j y) ω))) -
      gaussianMean r
        (fun y : Fin r → ℝ =>
          gaussianMean (gaussianCoeffTargetDim n m)
            (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
              truncSmoothApprox lam
                (fun j : Fin k =>
                  base y j +
                    basisLinearEval
                      (fun a x => gaussianCoordBasisValue x i a)
                      (coeff j y) x)))|
      ≤
    gaussianMean r
      (fun y : Fin r → ℝ =>
        (40 / lam) / 6 *
          ((∑ j : Fin k,
              prob.avg
                (fun ω : Ω =>
                  |basisLinearEval E.basis (coeff j y) ω| ^ (3 : ℕ))) +
            (∑ j : Fin k,
              gaussianMean (gaussianCoeffTargetDim n m)
                (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                  |basisLinearEval
                    (fun a x => gaussianCoordBasisValue x i a)
                    (coeff j y) x| ^ (3 : ℕ))))) := by
  let source : (Fin r → ℝ) → ℝ :=
    fun y =>
      prob.avg
        (fun ω : Ω =>
          truncSmoothApprox lam
            (fun j : Fin k =>
              base y j + basisLinearEval E.basis (coeff j y) ω))
  let target : (Fin r → ℝ) → ℝ :=
    fun y =>
      gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          truncSmoothApprox lam
            (fun j : Fin k =>
              base y j +
                basisLinearEval
                  (fun a x => gaussianCoordBasisValue x i a)
                  (coeff j y) x))
  let budget : (Fin r → ℝ) → ℝ :=
    fun y =>
      (40 / lam) / 6 *
        ((∑ j : Fin k,
            prob.avg
              (fun ω : Ω =>
                |basisLinearEval E.basis (coeff j y) ω| ^ (3 : ℕ))) +
          (∑ j : Fin k,
            gaussianMean (gaussianCoeffTargetDim n m)
              (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                |basisLinearEval
                  (fun a x => gaussianCoordBasisValue x i a)
                  (coeff j y) x| ^ (3 : ℕ))))
  have hpoint : ∀ y : Fin r → ℝ, |source y - target y| ≤ budget y := by
    intro y
    simpa [source, target, budget] using
      abs_avg_truncSmoothApprox_linearFiber_finite_gaussian_le_diagonal_fiber
        (prob := prob) E i hlam (base y) (fun j => coeff j y)
        (htarget_smooth_int y) (htarget_low_int y) (htarget_cube_int y)
  have hdiff_int : Integrable (fun y : Fin r → ℝ => source y - target y)
      (gaussianPi r) := by
    have hsource_int' : Integrable source (gaussianPi r) := by
      simpa [source] using hsource_int
    have htarget_int' : Integrable target (gaussianPi r) := by
      simpa [target] using htarget_int
    exact hsource_int'.sub htarget_int'
  have habs_int : Integrable (fun y : Fin r → ℝ => |source y - target y|)
      (gaussianPi r) := hdiff_int.abs
  have hsource_int' : Integrable source (gaussianPi r) := by
    simpa [source] using hsource_int
  have htarget_int' : Integrable target (gaussianPi r) := by
    simpa [target] using htarget_int
  have hcore :
      |gaussianMean r source - gaussianMean r target| ≤ gaussianMean r budget := by
    calc
      |gaussianMean r source - gaussianMean r target|
          = |gaussianMean r (fun y : Fin r → ℝ => source y - target y)| := by
          change
            |(∫ y : Fin r → ℝ, source y ∂gaussianPi r) -
              (∫ y : Fin r → ℝ, target y ∂gaussianPi r)|
              =
            |∫ y : Fin r → ℝ, source y - target y ∂gaussianPi r|
          rw [integral_sub hsource_int' htarget_int']
      _ ≤ gaussianMean r (fun y : Fin r → ℝ => |source y - target y|) := by
          unfold gaussianMean
          exact MeasureTheory.abs_integral_le_integral_abs
      _ ≤ gaussianMean r budget := by
          exact UniqueGames.gaussianMean_mono_of_integrable
            r habs_int (by simpa [budget] using hbudget_int) hpoint
  simpa [source, target, budget] using hcore

end FiniteProbabilityMass

end

end Invariance.Mossel
