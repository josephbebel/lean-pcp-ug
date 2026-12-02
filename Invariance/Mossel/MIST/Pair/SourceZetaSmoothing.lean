import Invariance.Mossel.MIST.Bonami.SourceZetaSmoothing
import Invariance.Mossel.MIST.Pair.FinalAssembly

/-!
# Pair-source smooth zeta bounds for MIST

This file specializes the source-side `ζ_λ` smoothing estimate to the left/right pair vectors
used in the proof of Theorem 6.3 (Majority is Stablest, MIST) of Mossel, *Gaussian bounds for
noise correlation of functions*: for `[0,1]`-valued left and right observables, the smooth
approximation of `ζ` has source expectation at most `12 λ^2`.
-/

namespace Invariance.Mossel

open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {X Y : Type*} [Fintype X] [Fintype Y]

/--
For left/right observables valued in `[0,1]`, the lifted two-coordinate pair
source has smooth zeta expectation at most `12 λ^2`.
-/
theorem avg_truncSmoothApprox_pairLiftVector_le_of_mem_Icc
    (p : FiniteProbabilityMass (X × Y))
    {lam : ℝ} (hlam : 0 < lam)
    (f : X → ℝ) (g : Y → ℝ)
    (hf : ∀ x : X, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ y : Y, 0 ≤ g y ∧ g y ≤ 1) :
    p.avg (fun z : X × Y => truncSmoothApprox lam (pairLiftVector f g z))
      ≤ 12 * lam ^ (2 : ℕ) := by
  have h :=
    avg_truncSmoothApprox_le_of_mem_Icc
      p (k := 2) hlam (fun z : X × Y => pairLiftVector f g z) (by
        intro z j
        fin_cases j
        · simpa [pairLiftVector, pairVector, pairLiftLeft] using hf z.1
        · simpa [pairLiftVector, pairVector, pairLiftRight] using hg z.2)
  have hconst : 6 * ((2 : ℕ) : ℝ) * lam ^ (2 : ℕ) = 12 * lam ^ (2 : ℕ) := by
    ring
  nlinarith

/--
The Bonami-smoothed left/right source vector of the proof of Theorem 6.3 has source-side smooth
zeta expectation at most `12 λ^2`.
-/
theorem avg_truncSmoothApprox_pairBonamiSmoothedLiftVector_le
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (PX : ℕ → FiniteProbabilityMass X)
    (PY : ℕ → FiniteProbabilityMass Y)
    (N : ℕ) {γ lam : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hlam : 0 < lam)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hfg : CompleteFiniteOrthonormalEnsemble.PairFunctionsMemIccLeftRight f g) :
    (pairTensorPrefixMass PXY N).avg
        (fun z =>
          truncSmoothApprox lam
            (pairLiftVector
              (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft PX N γ f)
              (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight PY N γ g)
              z))
      ≤ 12 * lam ^ (2 : ℕ) := by
  have hη0 : 0 ≤ 1 - γ := by linarith
  have hη1 : 1 - γ ≤ 1 := by linarith
  have hf :
      ∀ x : NonemptyTensorPowerType X N,
        0 ≤ CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft PX N γ f x ∧
          CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft PX N γ f x ≤ 1 := by
    intro x
    simpa [CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft] using
      tensorPrefixOp_bonamiNoiseOperator_mem_Icc hη0 hη1 N PX f hfg.1 x
  have hg :
      ∀ y : NonemptyTensorPowerType Y N,
        0 ≤ CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight PY N γ g y ∧
          CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight PY N γ g y ≤ 1 := by
    intro y
    simpa [CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight] using
      tensorPrefixOp_bonamiNoiseOperator_mem_Icc hη0 hη1 N PY g hfg.2 y
  exact
    avg_truncSmoothApprox_pairLiftVector_le_of_mem_Icc
      (pairTensorPrefixMass PXY N) hlam
      (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft PX N γ f)
      (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight PY N γ g)
      hf hg

end FiniteProbabilityMass

end

end Invariance.Mossel
