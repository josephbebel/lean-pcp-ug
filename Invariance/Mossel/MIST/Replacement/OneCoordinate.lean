import Invariance.Mossel.MIST.Replacement.ScalarTaylor
import Invariance.Mossel.MIST.Replacement.Coordinate

/-!
# One-coordinate finite-to-Gaussian zeta replacement for MIST

This file proves the one-coordinate replacement step that turns the finite-source invariance
principle (Theorem 4.1 of Mossel, *Gaussian bounds for noise correlation of functions*) into the
Gaussian coefficient-target estimate used in the proof of Theorem 6.3 (Majority is Stablest,
MIST).

The statement keeps the diagonal cubic budgets explicit: the source budget is
bounded by finite hypercontractivity, and the target budget is bounded in
`Invariance.Mossel.MIST.Replacement.CubicBudget`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Β Ω : Type*} [Fintype Β] [Fintype Ω]
variable {m n k : ℕ}

/--
One-coordinate finite-to-Gaussian replacement for the explicit zeta smoother.

The finite active coordinate is evaluated in an orthonormal basis `E`; the
target active coordinate is the corresponding Gaussian coefficient block.  The
degree-`≤ 2` Taylor low terms cancel by finite/Gaussian moment matching, and
the error is bounded by the two diagonal cubic budgets.
-/
theorem abs_avg_truncSmoothApprox_linearFiber_finite_gaussian_le_diagonal
    (PB : FiniteProbabilityMass Β) {prob : FiniteProbabilityMass Ω}
    (E : FiniteOrthonormalEnsemble prob m) (i : Fin n)
    {lam : ℝ} (hlam : 0 < lam)
    (base : Β → Fin k → ℝ)
    (coeff : Fin k → Β → Fin (m + 1) → ℝ)
    (htarget_smooth_int : ∀ β : Β,
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          truncSmoothApprox lam
            (fun j : Fin k =>
              base β j +
                basisLinearEval
                  (fun a x => gaussianCoordBasisValue x i a) (coeff j β) x))
        (gaussianPi (gaussianCoeffTargetDim n m)))
    (htarget_low_int : ∀ β : Β,
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          scalarTaylor2Sum (UniqueGames.mooExplicitZeta lam) (base β)
            (fun j : Fin k =>
              basisLinearEval
                (fun a x => gaussianCoordBasisValue x i a) (coeff j β) x))
        (gaussianPi (gaussianCoeffTargetDim n m)))
    (htarget_cube_int : ∀ (β : Β) (j : Fin k),
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |basisLinearEval
            (fun a x => gaussianCoordBasisValue x i a) (coeff j β) x| ^ (3 : ℕ))
        (gaussianPi (gaussianCoeffTargetDim n m))) :
    |(PB.prod prob).avg
        (fun z : Β × Ω =>
          truncSmoothApprox lam
            (fun j : Fin k =>
              base z.1 j + fiberLinearIncrement E.basis coeff j z)) -
      PB.avg
        (fun β : Β =>
          gaussianMean (gaussianCoeffTargetDim n m)
            (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
              truncSmoothApprox lam
                (fun j : Fin k =>
                  base β j +
                    basisLinearEval
                      (fun a x => gaussianCoordBasisValue x i a) (coeff j β) x)))|
      ≤
    (40 / lam) / 6 *
      ((∑ j : Fin k,
          (PB.prod prob).avg
            (fun z : Β × Ω => |fiberLinearIncrement E.basis coeff j z| ^ (3 : ℕ))) +
        (∑ j : Fin k,
          PB.avg
            (fun β : Β =>
              gaussianMean (gaussianCoeffTargetDim n m)
                (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                  |basisLinearEval
                    (fun a x => gaussianCoordBasisValue x i a) (coeff j β) x| ^
                      (3 : ℕ))))) := by
  let B : ℝ := (40 / lam) / 6
  let sourceSmooth : ℝ :=
    (PB.prod prob).avg
      (fun z : Β × Ω =>
        truncSmoothApprox lam
          (fun j : Fin k =>
            base z.1 j + fiberLinearIncrement E.basis coeff j z))
  let sourceLow : ℝ :=
    (PB.prod prob).avg
      (fun z : Β × Ω =>
        scalarTaylor2Sum (UniqueGames.mooExplicitZeta lam) (base z.1)
          (fun j : Fin k => fiberLinearIncrement E.basis coeff j z))
  let targetSmooth : ℝ :=
    PB.avg
      (fun β : Β =>
        gaussianMean (gaussianCoeffTargetDim n m)
          (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
            truncSmoothApprox lam
              (fun j : Fin k =>
                base β j +
                  basisLinearEval
                    (fun a x => gaussianCoordBasisValue x i a) (coeff j β) x)))
  let targetLow : ℝ :=
    PB.avg
      (fun β : Β =>
        gaussianMean (gaussianCoeffTargetDim n m)
          (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
            scalarTaylor2Sum (UniqueGames.mooExplicitZeta lam) (base β)
              (fun j : Fin k =>
                basisLinearEval
                  (fun a x => gaussianCoordBasisValue x i a) (coeff j β) x)))
  let sourceCubic : ℝ :=
    ∑ j : Fin k,
      (PB.prod prob).avg
        (fun z : Β × Ω => |fiberLinearIncrement E.basis coeff j z| ^ (3 : ℕ))
  let targetCubic : ℝ :=
    ∑ j : Fin k,
      PB.avg
        (fun β : Β =>
          gaussianMean (gaussianCoeffTargetDim n m)
            (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
              |basisLinearEval
                (fun a x => gaussianCoordBasisValue x i a) (coeff j β) x| ^
                  (3 : ℕ)))
  have hlow : sourceLow = targetLow := by
    simpa [sourceLow, targetLow, fiberLinearIncrement] using
      GaussianCoordinateReplacement.avg_prod_scalarTaylor2Sum_linearBasis_eq_avg_gaussianMean
        (n := n) PB E i (UniqueGames.mooExplicitZeta lam) base coeff
  have hsource :
      |sourceSmooth - sourceLow| ≤ B * sourceCubic := by
    rcases UniqueGames.mooExplicitZetaC3Bound lam hlam with ⟨hψ, hM⟩
    simpa [sourceSmooth, sourceLow, sourceCubic, B, fiberLinearIncrement,
      truncSmoothApprox] using
      Invariance.Mossel.FiniteProbabilityMass.abs_avg_smoothSum_add_sub_avg_scalarTaylor_le_diagonal
        (PB.prod prob) hψ hM
        (fun z : Β × Ω => base z.1)
        (fun z : Β × Ω => fun j : Fin k => fiberLinearIncrement E.basis coeff j z)
  have htarget_point : ∀ β : Β,
      |gaussianMean (gaussianCoeffTargetDim n m)
          (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
            truncSmoothApprox lam
              (fun j : Fin k =>
                base β j +
                  basisLinearEval
                    (fun a x => gaussianCoordBasisValue x i a) (coeff j β) x)) -
        gaussianMean (gaussianCoeffTargetDim n m)
          (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
            scalarTaylor2Sum (UniqueGames.mooExplicitZeta lam) (base β)
              (fun j : Fin k =>
                basisLinearEval
                  (fun a x => gaussianCoordBasisValue x i a) (coeff j β) x))|
        ≤
      B * ∑ j : Fin k,
        gaussianMean (gaussianCoeffTargetDim n m)
          (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
            |basisLinearEval
              (fun a x => gaussianCoordBasisValue x i a) (coeff j β) x| ^
                (3 : ℕ)) := by
    intro β
    simpa [B] using
      abs_gaussianMean_truncSmoothApprox_add_sub_gaussianMean_scalarTaylor_le_diagonal
        (N := gaussianCoeffTargetDim n m) hlam
        (fun _x : Fin (gaussianCoeffTargetDim n m) → ℝ => base β)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ => fun j : Fin k =>
          basisLinearEval
            (fun a x => gaussianCoordBasisValue x i a) (coeff j β) x)
        (htarget_smooth_int β) (htarget_low_int β) (htarget_cube_int β)
  have htarget :
      |targetSmooth - targetLow| ≤ B * targetCubic := by
    have hdiff :
        targetSmooth - targetLow =
          PB.avg
            (fun β : Β =>
              gaussianMean (gaussianCoeffTargetDim n m)
                (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                  truncSmoothApprox lam
                    (fun j : Fin k =>
                      base β j +
                        basisLinearEval
                          (fun a x => gaussianCoordBasisValue x i a) (coeff j β) x)) -
              gaussianMean (gaussianCoeffTargetDim n m)
                (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                  scalarTaylor2Sum (UniqueGames.mooExplicitZeta lam) (base β)
                    (fun j : Fin k =>
                      basisLinearEval
                        (fun a x => gaussianCoordBasisValue x i a) (coeff j β) x))) := by
      simp [targetSmooth, targetLow, FiniteProbabilityMass.avg_sub]
    calc
      |targetSmooth - targetLow|
          =
        |PB.avg
            (fun β : Β =>
              gaussianMean (gaussianCoeffTargetDim n m)
                (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                  truncSmoothApprox lam
                    (fun j : Fin k =>
                      base β j +
                        basisLinearEval
                          (fun a x => gaussianCoordBasisValue x i a) (coeff j β) x)) -
              gaussianMean (gaussianCoeffTargetDim n m)
                (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                  scalarTaylor2Sum (UniqueGames.mooExplicitZeta lam) (base β)
                    (fun j : Fin k =>
                      basisLinearEval
                        (fun a x => gaussianCoordBasisValue x i a) (coeff j β) x)))| := by
          rw [hdiff]
      _ ≤
        PB.avg
          (fun β : Β =>
            |gaussianMean (gaussianCoeffTargetDim n m)
                (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                  truncSmoothApprox lam
                    (fun j : Fin k =>
                      base β j +
                        basisLinearEval
                          (fun a x => gaussianCoordBasisValue x i a) (coeff j β) x)) -
              gaussianMean (gaussianCoeffTargetDim n m)
                (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                  scalarTaylor2Sum (UniqueGames.mooExplicitZeta lam) (base β)
                    (fun j : Fin k =>
                      basisLinearEval
                        (fun a x => gaussianCoordBasisValue x i a) (coeff j β) x))|) :=
          Invariance.Mossel.FiniteProbabilityMass.abs_avg_le_avg_abs PB _
      _ ≤
        PB.avg
          (fun β : Β =>
            B * ∑ j : Fin k,
              gaussianMean (gaussianCoeffTargetDim n m)
                (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                  |basisLinearEval
                    (fun a x => gaussianCoordBasisValue x i a) (coeff j β) x| ^
                      (3 : ℕ))) := by
          exact PB.avg_le_of_pointwise htarget_point
      _ =
        B * targetCubic := by
          rw [FiniteProbabilityMass.avg_const_mul]
          congr 1
          simp [targetCubic]
          exact
            Invariance.Mossel.FiniteProbabilityMass.avg_sum PB
              (fun j : Fin k => fun β : Β =>
                gaussianMean (gaussianCoeffTargetDim n m)
                  (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                    |basisLinearEval
                      (fun a x => gaussianCoordBasisValue x i a) (coeff j β) x| ^
                        (3 : ℕ)))
  have htriangle :
      |sourceSmooth - targetSmooth|
        ≤ |sourceSmooth - sourceLow| + |targetSmooth - targetLow| := by
    calc
      |sourceSmooth - targetSmooth|
          = |(sourceSmooth - sourceLow) + (targetLow - targetSmooth)| := by
              rw [hlow]
              ring_nf
      _ ≤ |sourceSmooth - sourceLow| + |targetLow - targetSmooth| := abs_add_le _ _
      _ = |sourceSmooth - sourceLow| + |targetSmooth - targetLow| := by
              rw [abs_sub_comm targetLow targetSmooth]
  calc
    |sourceSmooth - targetSmooth|
        ≤ |sourceSmooth - sourceLow| + |targetSmooth - targetLow| := htriangle
    _ ≤ B * sourceCubic + B * targetCubic := add_le_add hsource htarget
    _ = B * (sourceCubic + targetCubic) := by
        ring

end FiniteProbabilityMass

end

end Invariance.Mossel
