import Invariance.Mossel.MIST.Block.Budget
import Invariance.Mossel.MIST.Block.ZetaLaw

/-!
# One-block finite-to-full-Gaussian zeta comparison

This file combines the one-block finite-to-Gaussian replacement estimate with the Gaussian block
law. The resulting theorem compares the finite-active block source directly with the full
Gaussian coefficient target, which is the form used in the block-by-block hybrid in the proof of
the Majority is Stablest theorem (Theorem 6.3 of Mossel, *Gaussian bounds for noise correlation
of functions*).
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {n m k : ℕ}

/--
One Gaussian coefficient block: replacing a finite active block by the full Gaussian coefficient
target costs only the finite active cubic source budget.

The target side is the full Gaussian smoothed truncation expectation, not the intermediate
active-block target; the two targets agree by
`gaussianBlockGaussianActiveZetaTarget_eq_gaussianTargetZeta`.
-/
theorem abs_gaussianBlockFiniteActiveZetaSource_sub_gaussianTargetZeta_le_finiteActiveCubic
    (Q : VectorMultilinearCoefficientModel n m k)
    (prob : FiniteProbabilityMass Ω)
    (E : FiniteOrthonormalEnsemble prob m)
    (i : Fin n) {lam : ℝ} (hlam : 0 < lam)
    (hsource_int :
      Integrable
        (Q.gaussianBlockFiniteActiveZetaSourceFiber prob E i lam)
        (gaussianPi (gaussianCoeffTargetDim n m)))
    (hbudget_int :
      Integrable
        (Q.gaussianBlockZetaDiagonalBudgetFiber prob E i lam)
        (gaussianPi (gaussianCoeffTargetDim n m)))
    (hfinite_cubic_int :
      Integrable
        (Q.gaussianBlockFiniteActiveCubicFiber prob E i)
        (gaussianPi (gaussianCoeffTargetDim n m))) :
    |Q.gaussianBlockFiniteActiveZetaSource prob E i lam -
      gaussianMean (gaussianCoeffTargetDim n m)
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          truncSmoothApprox lam (Q.gaussianTargetEval z))|
      ≤
    (40 / lam) / 6 *
      (3 * Q.gaussianBlockFiniteActiveCubic prob E i) := by
  have htarget :=
    Q.gaussianBlockGaussianActiveZetaTarget_eq_gaussianTargetZeta i hlam
  rw [← htarget]
  exact
    Q.abs_gaussianBlockFiniteActiveZetaSource_sub_gaussianBlockGaussianActiveZetaTarget_le_finiteActiveCubic
      prob E i hlam hsource_int
      (Q.integrable_gaussianBlockGaussianActiveZetaTargetFiber i hlam)
      hbudget_int hfinite_cubic_int

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
