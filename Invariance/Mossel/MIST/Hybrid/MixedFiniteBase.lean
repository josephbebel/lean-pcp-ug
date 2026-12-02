import Invariance.Mossel.MIST.Replacement.OneCoordinate
import Invariance.Mossel.MIST.Replacement.HeadBudget
import UniqueGames.LongCodeMOO.Coordinates.Join23

/-!
# Mixed finite/Gaussian-base `ζ` replacement for MIST

The ordered finite-to-Gaussian hybrid in the proof of Mossel's Theorem 6.3 (Majority Is Stablest,
MIST) has two kinds of outside coordinates at an intermediate step: already-replaced Gaussian
blocks and not-yet-replaced finite blocks.

`Invariance.Mossel.MIST.Hybrid.MixedBase` treats the case of a Gaussian outside base with no
finite part. This file proves the one-coordinate replacement with an arbitrary finite outside
fiber `Β` as well. The proof is the same degree-two Taylor matching step, applied fiberwise over
the outside Gaussian variables and then integrated.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Β Ω : Type*} [Fintype Β] [Fintype Ω]
variable {m n k r : ℕ}

/-- The finite active-coordinate cubic budget at the outside Gaussian point `y`: the sum over
output coordinates `j` of `E|Δ_j|^3`, where `Δ_j` is the active-coordinate linear increment and the
average is over the finite outside fiber `Β` and the active finite coordinate. -/
def mixedFiniteGaussianSourceCubic
    (PB : FiniteProbabilityMass Β)
    (prob : FiniteProbabilityMass Ω)
    (E : FiniteOrthonormalEnsemble prob m)
    (coeff : Fin k → (Fin r → ℝ) → Β → Fin (m + 1) → ℝ)
    (y : Fin r → ℝ) : ℝ :=
  ∑ j : Fin k,
    (PB.prod prob).avg
      (fun z : Β × Ω =>
        |fiberLinearIncrement E.basis (fun j β => coeff j y β) j z| ^
          (3 : ℕ))

/-- The Gaussian active-coordinate cubic budget at the outside Gaussian point `y`: the sum over
output coordinates `j` of the `Β`-average of `E|L_j(x)|^3`, where `L_j` is the active coefficient
vector evaluated on the Gaussian block of coordinate `i`. -/
def mixedFiniteGaussianTargetCubic
    (PB : FiniteProbabilityMass Β)
    (i : Fin n)
    (coeff : Fin k → (Fin r → ℝ) → Β → Fin (m + 1) → ℝ)
    (y : Fin r → ℝ) : ℝ :=
  ∑ j : Fin k,
    PB.avg
      (fun β : Β =>
        gaussianMean (gaussianCoeffTargetDim n m)
          (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
            |basisLinearEval
              (fun a x => gaussianCoordBasisValue x i a)
              (coeff j y β) x| ^ (3 : ℕ)))

/-- The source side of the mixed one-coordinate `ζ` replacement: the smooth truncation
`truncSmoothApprox lam` of `base + Δ`, averaged over the outside Gaussian base, the finite outside
fiber `Β` and the finite active coordinate. -/
def mixedFiniteGaussianZetaSource
    (PB : FiniteProbabilityMass Β)
    (prob : FiniteProbabilityMass Ω)
    (E : FiniteOrthonormalEnsemble prob m)
    (lam : ℝ)
    (base : (Fin r → ℝ) → Β → Fin k → ℝ)
    (coeff : Fin k → (Fin r → ℝ) → Β → Fin (m + 1) → ℝ) : ℝ :=
  gaussianMean r
    (fun y : Fin r → ℝ =>
      (PB.prod prob).avg
        (fun z : Β × Ω =>
          truncSmoothApprox lam
            (fun j : Fin k =>
              base y z.1 j + fiberLinearIncrement E.basis
                (fun j β => coeff j y β) j z)))

/-- The target side of the mixed one-coordinate `ζ` replacement: the same quantity as
`mixedFiniteGaussianZetaSource` with the finite active coordinate replaced by the Gaussian block
of coordinate `i`. -/
def mixedFiniteGaussianZetaTarget
    (PB : FiniteProbabilityMass Β)
    (i : Fin n)
    (lam : ℝ)
    (base : (Fin r → ℝ) → Β → Fin k → ℝ)
    (coeff : Fin k → (Fin r → ℝ) → Β → Fin (m + 1) → ℝ) : ℝ :=
  gaussianMean r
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

/--
For centered active coefficients, the Gaussian active cubic budget is at most twice the finite
active cubic budget, fiberwise over the outside Gaussian base.

This is the mixed finite/Gaussian analogue of the block cubic comparison used for the Gaussian
coefficient targets.
-/
theorem mixedFiniteGaussianTargetCubic_le_two_sourceCubic
    (PB : FiniteProbabilityMass Β)
    (prob : FiniteProbabilityMass Ω)
    (E : FiniteOrthonormalEnsemble prob m)
    (i : Fin n)
    (coeff : Fin k → (Fin r → ℝ) → Β → Fin (m + 1) → ℝ)
    (hcoeff0 : ∀ (j : Fin k) (y : Fin r → ℝ) (β : Β),
      coeff j y β 0 = 0)
    (y : Fin r → ℝ) :
    mixedFiniteGaussianTargetCubic (m := m) PB i coeff y
      ≤
    2 * mixedFiniteGaussianSourceCubic PB prob E coeff y := by
  have hterm :
      ∀ j : Fin k,
        PB.avg
          (fun β : Β =>
            gaussianMean (gaussianCoeffTargetDim n m)
              (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                |basisLinearEval
                  (fun a x => gaussianCoordBasisValue x i a)
                  (coeff j y β) x| ^ (3 : ℕ)))
          ≤
        2 *
          (PB.prod prob).avg
            (fun z : Β × Ω =>
              |fiberLinearIncrement E.basis
                (fun j β => coeff j y β) j z| ^ (3 : ℕ)) := by
    intro j
    have hpoint :
        ∀ β : Β,
          gaussianMean (gaussianCoeffTargetDim n m)
              (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                |basisLinearEval
                  (fun a x => gaussianCoordBasisValue x i a)
                  (coeff j y β) x| ^ (3 : ℕ))
            ≤
          2 *
            prob.avg
              (fun ω : Ω =>
                |basisLinearEval E.basis (coeff j y β) ω| ^ (3 : ℕ)) := by
      intro β
      let c : Fin (m + 1) → ℝ := coeff j y β
      let A : Ω → ℝ := fun ω : Ω => basisLinearEval E.basis c ω
      have hgauss :=
        GaussianCoordinateReplacement.gaussianMean_abs_basisLinearEval_gaussianCoordBasis_pow_three_le_two_mul_secondMoment_rpow
          i c (by simpa [c] using hcoeff0 j y β)
      have hsecond :
          gaussianMean (gaussianCoeffTargetDim n m)
              (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                (basisLinearEval
                  (fun a x => gaussianCoordBasisValue x i a) c x) ^
                  (2 : ℕ))
            =
          prob.secondMoment A := by
        have hgauss_sq :=
          GaussianCoordinateReplacement.gaussianMean_basisLinearEval_sq_gaussianCoordBasis_eq_sum_sq
            i c
        have hfinite_sq : prob.secondMoment A = ∑ a : Fin (m + 1), c a ^ (2 : ℕ) := by
          dsimp [A]
          exact E.secondMoment_linearEval c
        exact hgauss_sq.trans hfinite_sq.symm
      have hfinite_l2_l3 :
          (prob.secondMoment A) ^ (3 / 2 : ℝ) ≤ prob.thirdAbsMoment A :=
        Invariance.Mossel.FiniteProbabilityMass.secondMoment_rpow_three_halves_le_thirdAbsMoment
          prob A
      calc
        gaussianMean (gaussianCoeffTargetDim n m)
            (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
              |basisLinearEval
                (fun a x => gaussianCoordBasisValue x i a) (coeff j y β) x| ^
                (3 : ℕ))
            ≤
          2 *
            (gaussianMean (gaussianCoeffTargetDim n m)
              (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                (basisLinearEval
                  (fun a x => gaussianCoordBasisValue x i a) c x) ^
                  (2 : ℕ))) ^ (3 / 2 : ℝ) := by
            simpa [c] using hgauss
        _ = 2 * (prob.secondMoment A) ^ (3 / 2 : ℝ) := by
            rw [hsecond]
        _ ≤ 2 * prob.thirdAbsMoment A := by
            exact mul_le_mul_of_nonneg_left hfinite_l2_l3 (by norm_num)
        _ =
          2 *
            prob.avg
              (fun ω : Ω =>
                |basisLinearEval E.basis (coeff j y β) ω| ^ (3 : ℕ)) := by
            rfl
    have havg :
        PB.avg
          (fun β : Β =>
            gaussianMean (gaussianCoeffTargetDim n m)
              (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                |basisLinearEval
                  (fun a x => gaussianCoordBasisValue x i a)
                  (coeff j y β) x| ^ (3 : ℕ)))
          ≤
        PB.avg
          (fun β : Β =>
            2 *
              prob.avg
                (fun ω : Ω =>
                  |basisLinearEval E.basis (coeff j y β) ω| ^ (3 : ℕ))) :=
      PB.avg_le_of_pointwise hpoint
    have hprod :
        PB.avg
          (fun β : Β =>
            prob.avg
              (fun ω : Ω =>
                |basisLinearEval E.basis (coeff j y β) ω| ^ (3 : ℕ)))
          =
        (PB.prod prob).avg
          (fun z : Β × Ω =>
            |fiberLinearIncrement E.basis
              (fun j β => coeff j y β) j z| ^ (3 : ℕ)) := by
      calc
        PB.avg
            (fun β : Β =>
              prob.avg
                (fun ω : Ω =>
                  |basisLinearEval E.basis (coeff j y β) ω| ^ (3 : ℕ)))
            =
          (PB.prod prob).avg
            (fun z : Β × Ω =>
              |basisLinearEval E.basis (coeff j y z.1) z.2| ^ (3 : ℕ)) := by
            exact (FiniteProbabilityMass.prod_avg PB prob
              (fun β ω =>
                |basisLinearEval E.basis (coeff j y β) ω| ^ (3 : ℕ))).symm
        _ =
          (PB.prod prob).avg
            (fun z : Β × Ω =>
              |fiberLinearIncrement E.basis
                (fun j β => coeff j y β) j z| ^ (3 : ℕ)) := by
            rfl
    calc
      PB.avg
          (fun β : Β =>
            gaussianMean (gaussianCoeffTargetDim n m)
              (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                |basisLinearEval
                  (fun a x => gaussianCoordBasisValue x i a)
                  (coeff j y β) x| ^ (3 : ℕ)))
          ≤
        PB.avg
          (fun β : Β =>
            2 *
              prob.avg
                (fun ω : Ω =>
                  |basisLinearEval E.basis (coeff j y β) ω| ^ (3 : ℕ))) := havg
      _ =
        2 *
          (PB.prod prob).avg
            (fun z : Β × Ω =>
              |fiberLinearIncrement E.basis
                (fun j β => coeff j y β) j z| ^ (3 : ℕ)) := by
          rw [FiniteProbabilityMass.avg_const_mul]
          rw [hprod]
  calc
    mixedFiniteGaussianTargetCubic (m := m) PB i coeff y
        ≤
      ∑ j : Fin k,
        2 *
          (PB.prod prob).avg
            (fun z : Β × Ω =>
              |fiberLinearIncrement E.basis
                (fun j β => coeff j y β) j z| ^ (3 : ℕ)) := by
        unfold mixedFiniteGaussianTargetCubic
        exact Finset.sum_le_sum fun j _hj => hterm j
    _ =
      2 * mixedFiniteGaussianSourceCubic PB prob E coeff y := by
        unfold mixedFiniteGaussianSourceCubic
        rw [Finset.mul_sum]

/--
One-coordinate finite-to-Gaussian replacement averaged over both a finite
outside fiber and an outside Gaussian base.

For each frozen Gaussian base point `y`, this is exactly
`abs_avg_truncSmoothApprox_linearFiber_finite_gaussian_le_diagonal` on the
finite outside space `Β`; the final inequality integrates those pointwise
replacement bounds over `gaussianPi r`.
-/
theorem abs_gaussianMean_avg_prod_truncSmoothApprox_linearFiber_finite_gaussian_le_diagonal
    (PB : FiniteProbabilityMass Β)
    {prob : FiniteProbabilityMass Ω}
    (E : FiniteOrthonormalEnsemble prob m) (i : Fin n)
    {lam : ℝ} (hlam : 0 < lam)
    (base : (Fin r → ℝ) → Β → Fin k → ℝ)
    (coeff : Fin k → (Fin r → ℝ) → Β → Fin (m + 1) → ℝ)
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
            ((∑ j : Fin k,
                (PB.prod prob).avg
                  (fun z : Β × Ω =>
                    |fiberLinearIncrement E.basis
                      (fun j β => coeff j y β) j z| ^ (3 : ℕ))) +
              (∑ j : Fin k,
                PB.avg
                  (fun β : Β =>
                    gaussianMean (gaussianCoeffTargetDim n m)
                      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                        |basisLinearEval
                          (fun a x => gaussianCoordBasisValue x i a)
                          (coeff j y β) x| ^ (3 : ℕ))))))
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
        (gaussianPi (gaussianCoeffTargetDim n m))) :
    |gaussianMean r
        (fun y : Fin r → ℝ =>
          (PB.prod prob).avg
            (fun z : Β × Ω =>
              truncSmoothApprox lam
                (fun j : Fin k =>
                  base y z.1 j + fiberLinearIncrement E.basis
                    (fun j β => coeff j y β) j z))) -
      gaussianMean r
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
                          (coeff j y β) x))))|
      ≤
    gaussianMean r
      (fun y : Fin r → ℝ =>
        (40 / lam) / 6 *
          ((∑ j : Fin k,
              (PB.prod prob).avg
                (fun z : Β × Ω =>
                  |fiberLinearIncrement E.basis
                    (fun j β => coeff j y β) j z| ^ (3 : ℕ))) +
            (∑ j : Fin k,
              PB.avg
                (fun β : Β =>
                  gaussianMean (gaussianCoeffTargetDim n m)
                    (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                      |basisLinearEval
                        (fun a x => gaussianCoordBasisValue x i a)
                        (coeff j y β) x| ^ (3 : ℕ)))))) := by
  let source : (Fin r → ℝ) → ℝ :=
    fun y =>
      (PB.prod prob).avg
        (fun z : Β × Ω =>
          truncSmoothApprox lam
            (fun j : Fin k =>
              base y z.1 j + fiberLinearIncrement E.basis
                (fun j β => coeff j y β) j z))
  let target : (Fin r → ℝ) → ℝ :=
    fun y =>
      PB.avg
        (fun β : Β =>
          gaussianMean (gaussianCoeffTargetDim n m)
            (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
              truncSmoothApprox lam
                (fun j : Fin k =>
                  base y β j +
                    basisLinearEval
                      (fun a x => gaussianCoordBasisValue x i a)
                      (coeff j y β) x)))
  let budget : (Fin r → ℝ) → ℝ :=
    fun y =>
      (40 / lam) / 6 *
        ((∑ j : Fin k,
            (PB.prod prob).avg
              (fun z : Β × Ω =>
                |fiberLinearIncrement E.basis
                  (fun j β => coeff j y β) j z| ^ (3 : ℕ))) +
          (∑ j : Fin k,
            PB.avg
              (fun β : Β =>
                gaussianMean (gaussianCoeffTargetDim n m)
                  (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                    |basisLinearEval
                      (fun a x => gaussianCoordBasisValue x i a)
                      (coeff j y β) x| ^ (3 : ℕ)))))
  have hpoint : ∀ y : Fin r → ℝ, |source y - target y| ≤ budget y := by
    intro y
    simpa [source, target, budget] using
      abs_avg_truncSmoothApprox_linearFiber_finite_gaussian_le_diagonal
        (PB := PB) (prob := prob) E i hlam (base y)
        (fun j β => coeff j y β)
        (fun β => htarget_smooth_int y β)
        (fun β => htarget_low_int y β)
        (fun β j => htarget_cube_int y β j)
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

/--
Mixed finite/Gaussian one-coordinate `ζ` endpoint with the Gaussian active
cubic budget eliminated.  For centered active coefficients, the replacement
cost is controlled by the finite active cubic budget alone.
-/
theorem abs_mixedFiniteGaussianZetaSource_sub_target_le_sourceCubic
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
        (gaussianPi (gaussianCoeffTargetDim n m))) :
    |mixedFiniteGaussianZetaSource PB prob E lam base coeff -
      mixedFiniteGaussianZetaTarget (m := m) PB i lam base coeff|
      ≤
    gaussianMean r
      (fun y : Fin r → ℝ =>
        (40 / lam) / 6 *
          (3 * mixedFiniteGaussianSourceCubic PB prob E coeff y)) := by
  have hbudget_int_inline :
      Integrable
        (fun y : Fin r → ℝ =>
          (40 / lam) / 6 *
            ((∑ j : Fin k,
                (PB.prod prob).avg
                  (fun z : Β × Ω =>
                    |fiberLinearIncrement E.basis
                      (fun j β => coeff j y β) j z| ^ (3 : ℕ))) +
              (∑ j : Fin k,
                PB.avg
                  (fun β : Β =>
                    gaussianMean (gaussianCoeffTargetDim n m)
                      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                        |basisLinearEval
                          (fun a x => gaussianCoordBasisValue x i a)
                          (coeff j y β) x| ^ (3 : ℕ))))))
        (gaussianPi r) := by
    simpa [mixedFiniteGaussianSourceCubic, mixedFiniteGaussianTargetCubic]
      using hbudget_int
  have hmain :=
    abs_gaussianMean_avg_prod_truncSmoothApprox_linearFiber_finite_gaussian_le_diagonal
      (PB := PB) (prob := prob) E i hlam base coeff
      hsource_int htarget_int hbudget_int_inline
      htarget_smooth_int htarget_low_int htarget_cube_int
  have hmain' :
      |mixedFiniteGaussianZetaSource PB prob E lam base coeff -
        mixedFiniteGaussianZetaTarget (m := m) PB i lam base coeff|
        ≤
      gaussianMean r
        (fun y : Fin r → ℝ =>
          (40 / lam) / 6 *
            (mixedFiniteGaussianSourceCubic PB prob E coeff y +
              mixedFiniteGaussianTargetCubic (m := m) PB i coeff y)) := by
    simpa [mixedFiniteGaussianZetaSource, mixedFiniteGaussianZetaTarget,
      mixedFiniteGaussianSourceCubic, mixedFiniteGaussianTargetCubic] using hmain
  have hmono :
      gaussianMean r
          (fun y : Fin r → ℝ =>
            (40 / lam) / 6 *
              (mixedFiniteGaussianSourceCubic PB prob E coeff y +
                mixedFiniteGaussianTargetCubic (m := m) PB i coeff y))
        ≤
      gaussianMean r
          (fun y : Fin r → ℝ =>
            (40 / lam) / 6 *
              (3 * mixedFiniteGaussianSourceCubic PB prob E coeff y)) := by
    refine UniqueGames.gaussianMean_mono_of_integrable r hbudget_int hsourceBudget_int ?_
    intro y
    have htarget :=
      mixedFiniteGaussianTargetCubic_le_two_sourceCubic
        (m := m) PB prob E i coeff hcoeff0 y
    have hfactor_nonneg : 0 ≤ (40 / lam) / 6 := by
      positivity
    exact mul_le_mul_of_nonneg_left (by nlinarith) hfactor_nonneg
  exact hmain'.trans hmono

/--
The mixed finite/Gaussian one-coordinate `ζ` replacement with only the finite
cubic budget.  After eliminating the Gaussian active cubic budget, the explicit
Taylor constant is `(20 / λ)` times the averaged finite active cubic budget.
-/
theorem abs_mixedFiniteGaussianZetaSource_sub_target_le_twenty_over_lam_sourceCubic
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
        (gaussianPi (gaussianCoeffTargetDim n m))) :
    |mixedFiniteGaussianZetaSource PB prob E lam base coeff -
      mixedFiniteGaussianZetaTarget (m := m) PB i lam base coeff|
      ≤
    (20 / lam) *
      gaussianMean r
        (fun y : Fin r → ℝ =>
          mixedFiniteGaussianSourceCubic PB prob E coeff y) := by
  have hbase :=
    abs_mixedFiniteGaussianZetaSource_sub_target_le_sourceCubic
      (PB := PB) (prob := prob) E i hlam base coeff hcoeff0
      hsource_int htarget_int hbudget_int hsourceBudget_int
      htarget_smooth_int htarget_low_int htarget_cube_int
  calc
    |mixedFiniteGaussianZetaSource PB prob E lam base coeff -
      mixedFiniteGaussianZetaTarget (m := m) PB i lam base coeff|
        ≤
      gaussianMean r
        (fun y : Fin r → ℝ =>
          (40 / lam) / 6 *
            (3 * mixedFiniteGaussianSourceCubic PB prob E coeff y)) := hbase
    _ =
      (20 / lam) *
        gaussianMean r
          (fun y : Fin r → ℝ =>
            mixedFiniteGaussianSourceCubic PB prob E coeff y) := by
        unfold gaussianMean
        rw [MeasureTheory.integral_const_mul]
        rw [MeasureTheory.integral_const_mul]
        ring

end FiniteProbabilityMass

end

end Invariance.Mossel
