import Invariance.Mossel.CJ.HeadZeta
import Invariance.Mossel.MIST.Replacement.OneCoordinate
import Gaussian.Linear.Integrability

/-!
# Head finite-to-Gaussian zeta replacement for MIST

This file proves the head-coordinate step of the target-side Gaussian version of the Lindeberg
replacement for the smoothed `ζ` function, used in the proof of Theorem 6.3 (Majority is
Stablest, MIST) of Mossel, *Gaussian bounds for noise correlation of functions*. The replacement
coordinate is the tensor-prefix head: the source still samples the finite head law, while the
target samples the corresponding Gaussian coefficient block.

The result concerns one coordinate, the head; the ordered finite-to-Gaussian hybrid is built
from it by moving each coordinate to the head.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {m n k : ℕ}

/--
The head active coefficient has no constant-basis component.  This is the
fiberwise centering fact needed to view the Gaussian active increment as an
ordinary centered linear functional.
-/
theorem tensorPrefixHeadActiveCoeff_zero
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (prob : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (prob t) m)
    (j : Fin k) (xtail : NonemptyTensorPowerType Ω n) :
    Q.tensorPrefixHeadActiveCoeff prob E j xtail 0 = 0 := by
  classical
  unfold tensorPrefixHeadActiveCoeff FiniteOrthonormalEnsemble.tensorPrefixHeadCoeff
  rw [Finset.sum_eq_zero]
  intro atail _hatail
  unfold MultilinearCoefficientModel.tensorCoeff
  have hhead :
      (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
          (Fin (m + 1)) (n + 1) (0, atail)) 0 = 0 := by
    rfl
  simp [MultilinearCoefficientModel.coordinateActivePart, hhead]

/--
The low-degree head active coefficient has no constant-basis component.
-/
theorem tensorPrefixHeadLowDegreeActiveCoeff_zero
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (d : ℕ)
    (prob : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (prob t) m)
    (j : Fin k) (xtail : NonemptyTensorPowerType Ω n) :
    Q.tensorPrefixHeadLowDegreeActiveCoeff d prob E j xtail 0 = 0 := by
  exact (Q.lowDegreePart d).tensorPrefixHeadActiveCoeff_zero prob E j xtail

end VectorMultilinearCoefficientModel

namespace GaussianCoordinateReplacement

variable {m n k : ℕ}

/--
The scalar Taylor low expression for a Gaussian active block is integrable.
This is a finite sum of the linear and quadratic Gaussian basis integrability
facts.
-/
theorem integrable_scalarTaylor2Sum_gaussianCoordBasis
    (i : Fin n)
    (ψ : ℝ → ℝ)
    (base : Fin k → ℝ)
    (coeff : Fin k → Fin (m + 1) → ℝ) :
    Integrable
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        scalarTaylor2Sum ψ base
          (fun j : Fin k =>
            basisLinearEval
              (fun a x => gaussianCoordBasisValue x i a) (coeff j) x))
      (gaussianPi (gaussianCoeffTargetDim n m)) := by
  unfold scalarTaylor2Sum
  refine integrable_finsetSum
    (s := (Finset.univ : Finset (Fin k))) ?_
  intro j _hj
  exact
    integrable_scalarTaylor2Term_linearBasis_gaussianCoordBasis
      (Β := Unit) i ψ (fun _ : Unit => base)
      (fun j (_ : Unit) => coeff j) () j

/--
Cubic integrability for a centered Gaussian one-coordinate basis-linear
increment.
-/
theorem integrable_abs_basisLinearEval_gaussianCoordBasis_pow_three_of_zero
    (i : Fin n) (c : Fin (m + 1) → ℝ) (hc0 : c 0 = 0) :
    Integrable
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        |basisLinearEval (fun a x => gaussianCoordBasisValue x i a) c x| ^ (3 : ℕ))
      (gaussianPi (gaussianCoeffTargetDim n m)) := by
  let v := gaussianCoordBasisLinearCoeff i c
  have hcore :
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |Gaussian.linearFunctional v x| ^ (3 : ℕ))
        (Gaussian.gaussianPi (gaussianCoeffTargetDim n m)) :=
    Gaussian.integrable_abs_linearFunctional_pow_three v
  refine hcore.congr ?_
  filter_upwards with x
  rw [linearFunctional_gaussianCoordBasisLinearCoeff_eq_basisLinearEval i c hc0 x]

theorem measurable_basisLinearEval_gaussianCoordBasis
    (i : Fin n) (c : Fin (m + 1) → ℝ) :
    Measurable
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        basisLinearEval (fun a x => gaussianCoordBasisValue x i a) c x) := by
  unfold basisLinearEval
  exact Finset.measurable_sum
    (s := (Finset.univ : Finset (Fin (m + 1))))
    (f := fun a x => c a * gaussianCoordBasisValue x i a)
    (by
      intro a _ha
      exact measurable_const.mul (measurable_gaussianCoordBasisValue i a))

/--
The explicit `ζ` smoother has quadratic growth on affine Gaussian
one-coordinate linear forms, hence is integrable under the product Gaussian.
-/
theorem integrable_mooExplicitZeta_const_add_basisLinearEval_gaussianCoordBasis
    (i : Fin n) {lam : ℝ} (hlam : 0 < lam)
    (b : ℝ) (c : Fin (m + 1) → ℝ) :
    Integrable
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        UniqueGames.mooExplicitZeta lam
          (b + basisLinearEval (fun a x => gaussianCoordBasisValue x i a) c x))
      (gaussianPi (gaussianCoeffTargetDim n m)) := by
  let L : (Fin (gaussianCoeffTargetDim n m) → ℝ) → ℝ :=
    fun x => basisLinearEval (fun a x => gaussianCoordBasisValue x i a) c x
  let Y : (Fin (gaussianCoeffTargetDim n m) → ℝ) → ℝ :=
    fun x => b + L x
  have hL_meas : Measurable L := by
    simpa [L] using measurable_basisLinearEval_gaussianCoordBasis i c
  have hY_meas : Measurable Y := by
    convert measurable_const.add hL_meas using 1
  have hL_int : Integrable L (gaussianPi (gaussianCoeffTargetDim n m)) := by
    simpa [L] using integrable_basisLinearEval_gaussianCoordBasis i c
  have hL_sq :
      Integrable (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ => (L x) ^ (2 : ℕ))
        (gaussianPi (gaussianCoeffTargetDim n m)) := by
    have hquad :=
      integrable_basisQuadraticEval_gaussianCoordBasis i
        (fun a b => c a * c b)
    refine hquad.congr ?_
    filter_upwards with x
    simp [L, basisLinearEval_sq_eq_basisQuadraticEval]
  have hY_sq :
      Integrable (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ => (Y x) ^ (2 : ℕ))
        (gaussianPi (gaussianCoeffTargetDim n m)) := by
    have hpoly :
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ => (Y x) ^ (2 : ℕ))
          =
        fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          (L x) ^ (2 : ℕ) + (2 * b) * L x + b ^ (2 : ℕ) := by
      funext x
      simp [Y]
      ring
    rw [hpoly]
    exact (hL_sq.add (hL_int.const_mul (2 * b))).add
      (integrable_const (b ^ (2 : ℕ)))
  have hmajor :
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          6 * lam ^ (2 : ℕ) + (2 * (Y x) ^ (2 : ℕ) + 2))
        (gaussianPi (gaussianCoeffTargetDim n m)) :=
    (integrable_const (6 * lam ^ (2 : ℕ))).add
      ((hY_sq.const_mul 2).add (integrable_const 2))
  have hmeas :
      AEStronglyMeasurable
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          UniqueGames.mooExplicitZeta lam (Y x))
        (gaussianPi (gaussianCoeffTargetDim n m)) :=
    ((UniqueGames.measurable_mooExplicitZeta lam).comp hY_meas).aestronglyMeasurable
  refine hmajor.mono' hmeas ?_
  filter_upwards with x
  have hdist :
      (Gaussian.distToUnitInterval (Y x)) ^ (2 : ℕ) =
        (Y x - clamp01 (Y x)) ^ (2 : ℕ) := by
    rw [Gaussian.distToUnitInterval_eq_abs_sub_clamp,
      ← clamp01_eq_ust_clamp01 (Y x), sq_abs]
  have hzeta :=
    UniqueGames.abs_mooExplicitZeta_sub_distToUnitInterval_sq_le_six_lambda_sq
      (lam := lam) (x := Y x) hlam
  have hdist_bound :
      (Gaussian.distToUnitInterval (Y x)) ^ (2 : ℕ)
        ≤ 2 * (Y x) ^ (2 : ℕ) + 2 := by
    rw [hdist]
    exact sq_sub_clamp01_le_two_sq_add_two (Y x)
  have hnonneg_dist : 0 ≤ (Gaussian.distToUnitInterval (Y x)) ^ (2 : ℕ) := by
    positivity
  have hnonneg_rhs : 0 ≤ 6 * lam ^ (2 : ℕ) + (2 * (Y x) ^ (2 : ℕ) + 2) := by
    nlinarith [sq_nonneg lam, sq_nonneg (Y x)]
  calc
    ‖UniqueGames.mooExplicitZeta lam (Y x)‖
        = |UniqueGames.mooExplicitZeta lam (Y x)| := by
          rw [Real.norm_eq_abs]
    _ ≤
      |UniqueGames.mooExplicitZeta lam (Y x) -
          (Gaussian.distToUnitInterval (Y x)) ^ (2 : ℕ)| +
        |(Gaussian.distToUnitInterval (Y x)) ^ (2 : ℕ)| := by
        have h :=
          abs_add_le
            (UniqueGames.mooExplicitZeta lam (Y x) -
              (Gaussian.distToUnitInterval (Y x)) ^ (2 : ℕ))
            ((Gaussian.distToUnitInterval (Y x)) ^ (2 : ℕ))
        simpa [sub_eq_add_neg, add_assoc] using h
    _ ≤ 6 * lam ^ (2 : ℕ) +
        (2 * (Y x) ^ (2 : ℕ) + 2) := by
        have hdist_abs :
            |(Gaussian.distToUnitInterval (Y x)) ^ (2 : ℕ)|
              = (Gaussian.distToUnitInterval (Y x)) ^ (2 : ℕ) :=
          abs_of_nonneg hnonneg_dist
        rw [hdist_abs]
        nlinarith

/--
The full vector explicit zeta smoother is integrable for a vector of affine
Gaussian one-coordinate linear forms.
-/
theorem integrable_truncSmoothApprox_const_add_basisLinearEval_gaussianCoordBasis
    (i : Fin n) {lam : ℝ} (hlam : 0 < lam)
    (base : Fin k → ℝ)
    (coeff : Fin k → Fin (m + 1) → ℝ) :
    Integrable
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        truncSmoothApprox lam
          (fun j : Fin k =>
            base j +
              basisLinearEval (fun a x => gaussianCoordBasisValue x i a) (coeff j) x))
      (gaussianPi (gaussianCoeffTargetDim n m)) := by
  unfold truncSmoothApprox
  refine integrable_finsetSum
    (s := (Finset.univ : Finset (Fin k))) ?_
  intro j _hj
  exact
    integrable_mooExplicitZeta_const_add_basisLinearEval_gaussianCoordBasis
      i hlam (base j) (coeff j)

end GaussianCoordinateReplacement

namespace VectorMultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {m n k : ℕ}

/--
Head-coordinate finite-to-Gaussian replacement for the explicit zeta smoother,
for the low-degree tensor-prefix head split.

The source is the finite tensor-prefix law.  The target keeps the same finite
tail but replaces the head active basis-linear increment by its Gaussian
coefficient block.  The estimate is the diagonal cubic Taylor budget
from the one-coordinate finite-to-Gaussian theorem.
-/
theorem abs_avg_truncSmoothApprox_tensorPrefixLowDegree_head_finite_gaussian_le_diagonal
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (P0 : FiniteProbabilityMass Ω)
    (Ptail : ℕ → FiniteProbabilityMass Ω)
    (E0 : FiniteOrthonormalEnsemble P0 m)
    (Etail : ∀ t : ℕ, FiniteOrthonormalEnsemble (Ptail t) m)
    {lam : ℝ} (hlam : 0 < lam)
    (d : ℕ) :
    let prob := headConsProb P0 Ptail
    let E := headConsEnsemble E0 Etail
    let PB := FiniteProbabilityMass.tensorPrefixMass Ptail n
    |(FiniteProbabilityMass.tensorPrefixMass prob (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          truncSmoothApprox lam ((Q.lowDegreePart d).tensorPrefixEval prob E x)) -
      PB.avg
        (fun xtail : NonemptyTensorPowerType Ω n =>
          gaussianMean (gaussianCoeffTargetDim ((n + 1) + 1) m)
            (fun x : Fin (gaussianCoeffTargetDim ((n + 1) + 1) m) → ℝ =>
              truncSmoothApprox lam
                (fun j : Fin k =>
                  Q.tensorPrefixHeadLowDegreeInactiveValue d prob E j xtail +
                    basisLinearEval
                      (fun a x => gaussianCoordBasisValue x
                        (0 : Fin ((n + 1) + 1)) a)
                      (Q.tensorPrefixHeadLowDegreeActiveCoeff d prob E j xtail) x)))|
      ≤
    (40 / lam) / 6 *
      ((∑ j : Fin k,
          (FiniteProbabilityMass.tensorPrefixMass prob (n + 1)).avg
            (fun x : NonemptyTensorPowerType Ω (n + 1) =>
              |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
                prob E 0 j x| ^ (3 : ℕ))) +
        (∑ j : Fin k,
          PB.avg
            (fun xtail : NonemptyTensorPowerType Ω n =>
              gaussianMean (gaussianCoeffTargetDim ((n + 1) + 1) m)
                (fun x : Fin (gaussianCoeffTargetDim ((n + 1) + 1) m) → ℝ =>
                  |basisLinearEval
                    (fun a x => gaussianCoordBasisValue x
                      (0 : Fin ((n + 1) + 1)) a)
                    (Q.tensorPrefixHeadLowDegreeActiveCoeff d prob E j xtail) x| ^
                      (3 : ℕ))))) := by
  intro prob E PB
  let base : NonemptyTensorPowerType Ω n → Fin k → ℝ :=
    fun xtail j => Q.tensorPrefixHeadLowDegreeInactiveValue d prob E j xtail
  let coeff : Fin k → NonemptyTensorPowerType Ω n → Fin (m + 1) → ℝ :=
    fun j xtail => Q.tensorPrefixHeadLowDegreeActiveCoeff d prob E j xtail
  have hsource_rewrite :
      (FiniteProbabilityMass.tensorPrefixMass prob (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncSmoothApprox lam ((Q.lowDegreePart d).tensorPrefixEval prob E x))
        =
      (PB.prod P0).avg
        (fun z : NonemptyTensorPowerType Ω n × Ω =>
          truncSmoothApprox lam
            (fun j : Fin k =>
              base z.1 j + fiberLinearIncrement E0.basis coeff j z)) := by
    unfold PB
    change
      (P0.prod (FiniteProbabilityMass.tensorPrefixMass Ptail n)).avg
          (fun x : Ω × NonemptyTensorPowerType Ω n =>
            truncSmoothApprox lam ((Q.lowDegreePart d).tensorPrefixEval prob E x))
        =
      ((FiniteProbabilityMass.tensorPrefixMass Ptail n).prod P0).avg
        (fun z : NonemptyTensorPowerType Ω n × Ω =>
          truncSmoothApprox lam
            (fun j : Fin k =>
              base z.1 j + fiberLinearIncrement E0.basis coeff j z))
    calc
      (P0.prod (FiniteProbabilityMass.tensorPrefixMass Ptail n)).avg
          (fun x : Ω × NonemptyTensorPowerType Ω n =>
            truncSmoothApprox lam ((Q.lowDegreePart d).tensorPrefixEval prob E x))
          =
        (FiniteProbabilityMass.tensorPrefixMass Ptail n).avg
          (fun xtail : NonemptyTensorPowerType Ω n =>
            P0.avg
              (fun x0 : Ω =>
                truncSmoothApprox lam
                  ((Q.lowDegreePart d).tensorPrefixEval prob E (x0, xtail)))) := by
          exact FiniteProbabilityMass.prod_avg_swap P0
            (FiniteProbabilityMass.tensorPrefixMass Ptail n)
            (fun x0 xtail =>
              truncSmoothApprox lam
                ((Q.lowDegreePart d).tensorPrefixEval prob E (x0, xtail)))
      _ =
        (FiniteProbabilityMass.tensorPrefixMass Ptail n).avg
          (fun xtail : NonemptyTensorPowerType Ω n =>
            P0.avg
              (fun x0 : Ω =>
                truncSmoothApprox lam
                  (fun j : Fin k =>
                    base xtail j +
                      fiberLinearIncrement E0.basis coeff j (xtail, x0)))) := by
          refine congrArg (FiniteProbabilityMass.avg _) ?_
          funext xtail
          refine congrArg (FiniteProbabilityMass.avg P0) ?_
          funext x0
          refine congrArg (truncSmoothApprox lam) ?_
          funext j
          rw [(Q.lowDegreePart d).tensorPrefixEval_coord_eq_inactive_add_active
            prob E (0 : Fin ((n + 1) + 1)) (x0, xtail) j]
          congr 1
          · exact Q.tensorPrefixCoordinateInactiveValue_lowDegree_head_eq_headInactiveValue
              prob E d j x0 xtail
          · unfold fiberLinearIncrement coeff
            exact Q.tensorPrefixCoordinateActiveIncrement_lowDegree_head_eq_basisLinearEval
              prob E d j x0 xtail
      _ =
        ((FiniteProbabilityMass.tensorPrefixMass Ptail n).prod P0).avg
          (fun z : NonemptyTensorPowerType Ω n × Ω =>
            truncSmoothApprox lam
              (fun j : Fin k =>
                base z.1 j + fiberLinearIncrement E0.basis coeff j z)) := by
          exact (FiniteProbabilityMass.prod_avg
            (FiniteProbabilityMass.tensorPrefixMass Ptail n) P0
            (fun xtail x0 =>
              truncSmoothApprox lam
                (fun j : Fin k =>
                  base xtail j + fiberLinearIncrement E0.basis coeff j (xtail, x0)))).symm
  have htarget_low_int :
      ∀ xtail : NonemptyTensorPowerType Ω n,
        Integrable
          (fun x : Fin (gaussianCoeffTargetDim ((n + 1) + 1) m) → ℝ =>
            scalarTaylor2Sum (UniqueGames.mooExplicitZeta lam) (base xtail)
              (fun j : Fin k =>
                basisLinearEval
                  (fun a x => gaussianCoordBasisValue x (0 : Fin ((n + 1) + 1)) a)
                  (coeff j xtail) x))
          (gaussianPi (gaussianCoeffTargetDim ((n + 1) + 1) m)) := by
    intro xtail
    exact
      GaussianCoordinateReplacement.integrable_scalarTaylor2Sum_gaussianCoordBasis
        (0 : Fin ((n + 1) + 1)) (UniqueGames.mooExplicitZeta lam)
        (base xtail) (fun j => coeff j xtail)
  have htarget_smooth_int :
      ∀ xtail : NonemptyTensorPowerType Ω n,
        Integrable
          (fun x : Fin (gaussianCoeffTargetDim ((n + 1) + 1) m) → ℝ =>
            truncSmoothApprox lam
              (fun j : Fin k =>
                base xtail j +
                  basisLinearEval
                    (fun a x => gaussianCoordBasisValue x (0 : Fin ((n + 1) + 1)) a)
                    (coeff j xtail) x))
          (gaussianPi (gaussianCoeffTargetDim ((n + 1) + 1) m)) := by
    intro xtail
    exact
      GaussianCoordinateReplacement.integrable_truncSmoothApprox_const_add_basisLinearEval_gaussianCoordBasis
        (0 : Fin ((n + 1) + 1)) hlam (base xtail) (fun j => coeff j xtail)
  have htarget_cube_int :
      ∀ (xtail : NonemptyTensorPowerType Ω n) (j : Fin k),
        Integrable
          (fun x : Fin (gaussianCoeffTargetDim ((n + 1) + 1) m) → ℝ =>
            |basisLinearEval
              (fun a x => gaussianCoordBasisValue x (0 : Fin ((n + 1) + 1)) a)
              (coeff j xtail) x| ^ (3 : ℕ))
          (gaussianPi (gaussianCoeffTargetDim ((n + 1) + 1) m)) := by
    intro xtail j
    exact
      GaussianCoordinateReplacement.integrable_abs_basisLinearEval_gaussianCoordBasis_pow_three_of_zero
        (0 : Fin ((n + 1) + 1)) (coeff j xtail)
        (Q.tensorPrefixHeadLowDegreeActiveCoeff_zero d prob E j xtail)
  have hmain :=
    Invariance.Mossel.FiniteProbabilityMass.abs_avg_truncSmoothApprox_linearFiber_finite_gaussian_le_diagonal
      (PB := PB) (prob := P0) E0 (0 : Fin ((n + 1) + 1)) hlam
      base coeff htarget_smooth_int htarget_low_int htarget_cube_int
  have hsource_cubic :
      (∑ j : Fin k,
          (PB.prod P0).avg
            (fun z : NonemptyTensorPowerType Ω n × Ω =>
              |fiberLinearIncrement E0.basis coeff j z| ^ (3 : ℕ)))
        =
      ∑ j : Fin k,
        (FiniteProbabilityMass.tensorPrefixMass prob (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
              prob E 0 j x| ^ (3 : ℕ)) := by
    unfold PB
    refine Finset.sum_congr rfl ?_
    intro j _hj
    change
      ((FiniteProbabilityMass.tensorPrefixMass Ptail n).prod P0).avg
          (fun z : NonemptyTensorPowerType Ω n × Ω =>
            |fiberLinearIncrement E0.basis coeff j z| ^ (3 : ℕ))
        =
      (P0.prod (FiniteProbabilityMass.tensorPrefixMass Ptail n)).avg
        (fun x : Ω × NonemptyTensorPowerType Ω n =>
          |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
            prob E 0 j x| ^ (3 : ℕ))
    calc
      ((FiniteProbabilityMass.tensorPrefixMass Ptail n).prod P0).avg
          (fun z : NonemptyTensorPowerType Ω n × Ω =>
            |fiberLinearIncrement E0.basis coeff j z| ^ (3 : ℕ))
          =
        (FiniteProbabilityMass.tensorPrefixMass Ptail n).avg
          (fun xtail : NonemptyTensorPowerType Ω n =>
            P0.avg
              (fun x0 : Ω =>
                |fiberLinearIncrement E0.basis coeff j (xtail, x0)| ^ (3 : ℕ))) := by
          exact FiniteProbabilityMass.prod_avg
            (FiniteProbabilityMass.tensorPrefixMass Ptail n) P0
            (fun xtail x0 =>
              |fiberLinearIncrement E0.basis coeff j (xtail, x0)| ^ (3 : ℕ))
      _ =
        (FiniteProbabilityMass.tensorPrefixMass Ptail n).avg
          (fun xtail : NonemptyTensorPowerType Ω n =>
            P0.avg
              (fun x0 : Ω =>
                |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
                  prob E 0 j (x0, xtail)| ^ (3 : ℕ))) := by
          refine congrArg (FiniteProbabilityMass.avg _) ?_
          funext xtail
          refine congrArg (FiniteProbabilityMass.avg P0) ?_
          funext x0
          congr 2
          unfold fiberLinearIncrement coeff
          exact
            (Q.tensorPrefixCoordinateActiveIncrement_lowDegree_head_eq_basisLinearEval
              prob E d j x0 xtail).symm
      _ =
        (P0.prod (FiniteProbabilityMass.tensorPrefixMass Ptail n)).avg
          (fun x : Ω × NonemptyTensorPowerType Ω n =>
            |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
              prob E 0 j x| ^ (3 : ℕ)) := by
          exact (FiniteProbabilityMass.prod_avg_swap P0
            (FiniteProbabilityMass.tensorPrefixMass Ptail n)
            (fun x0 xtail =>
              |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement
                prob E 0 j (x0, xtail)| ^ (3 : ℕ))).symm
  rw [hsource_rewrite]
  rw [hsource_cubic] at hmain
  simpa [base, coeff, PB] using hmain

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
