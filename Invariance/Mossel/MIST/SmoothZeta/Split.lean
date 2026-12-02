import Invariance.Mossel.MIST.SmoothZeta.Scaled

/-!
# Additive split of the smooth `ζ_λ` mean into left and right marginals

Part of the proof of Theorem 6.3 of Mossel, "Gaussian bounds for noise correlation of
functions" (MIST, Majority Is Stablest, in Lean names). The explicit smooth `ζ_λ`
(`UniqueGames.mooExplicitZeta`) applied to a pair of values is a sum of one term per coordinate.
Hence the finite pair-source expectation of the smoothed pair splits into its left and right
marginal expectations, and the two-coordinate Gaussian coefficient expectation splits into the two
scalar Gaussian coefficient expectations. These identities reduce the finite-to-Gaussian
replacement to one marginal at a time.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace MultilinearCoefficientModel

variable {n m : ℕ} (Q : MultilinearCoefficientModel n m)

/-- The Gaussian expectation of `ζ_λ` applied to the Gaussian evaluation of the coefficient
model `Q`. -/
def gaussianSmoothZetaMean (lam : ℝ) : ℝ :=
  gaussianMean (gaussianCoeffTargetDim n m)
    (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
      UniqueGames.mooExplicitZeta lam (Q.gaussianTargetEval z))

end MultilinearCoefficientModel

namespace VectorMultilinearCoefficientModel

variable {n m : ℕ}

theorem twoCoord_lowDegreePart
    (Q R : MultilinearCoefficientModel n m) (d : ℕ) :
    (twoCoord Q R).lowDegreePart d =
      twoCoord (Q.lowDegreePart d) (R.lowDegreePart d) := by
  apply VectorMultilinearCoefficientModel.ext_coord
  intro j
  fin_cases j <;> simp [twoCoord, lowDegreePart]

/--
The two-coordinate Gaussian smooth `ζ_λ` mean is the sum of the two scalar
Gaussian smooth `ζ_λ` means.
-/
theorem twoCoord_gaussianSmoothZetaMean_eq
    (Q R : MultilinearCoefficientModel n m)
    {lam : ℝ} (hlam : 0 < lam) :
    (twoCoord Q R).gaussianSmoothZetaMean lam =
      Q.gaussianSmoothZetaMean lam + R.gaussianSmoothZetaMean lam := by
  have hpoint :
      (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          truncSmoothApprox lam ((twoCoord Q R).gaussianTargetEval z))
        =
      fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        UniqueGames.mooExplicitZeta lam (Q.gaussianTargetEval z) +
          UniqueGames.mooExplicitZeta lam (R.gaussianTargetEval z) := by
    funext z
    simp [truncSmoothApprox, VectorMultilinearCoefficientModel.gaussianTargetEval]
  have hQint :
      Integrable
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          UniqueGames.mooExplicitZeta lam (Q.gaussianTargetEval z))
        (gaussianPi (gaussianCoeffTargetDim n m)) :=
    Q.integrable_mooExplicitZeta_gaussianTargetEval hlam
  have hRint :
      Integrable
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          UniqueGames.mooExplicitZeta lam (R.gaussianTargetEval z))
        (gaussianPi (gaussianCoeffTargetDim n m)) :=
    R.integrable_mooExplicitZeta_gaussianTargetEval hlam
  change
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          truncSmoothApprox lam ((twoCoord Q R).gaussianTargetEval z))
      =
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          UniqueGames.mooExplicitZeta lam (Q.gaussianTargetEval z)) +
      gaussianMean (gaussianCoeffTargetDim n m)
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          UniqueGames.mooExplicitZeta lam (R.gaussianTargetEval z))
  rw [hpoint]
  unfold gaussianMean
  exact MeasureTheory.integral_add hQint hRint

end VectorMultilinearCoefficientModel

namespace FiniteProbabilityMass

variable {X Y : Type*}

/--
Pointwise split: the smooth two-coordinate `ζ_λ` of `(f z.1, g z.2)` is
`ζ_λ (f z.1) + ζ_λ (g z.2)`.
-/
theorem truncSmoothApprox_pairLiftVector_eq
    (lam : ℝ) (f : X → ℝ) (g : Y → ℝ) (z : X × Y) :
    truncSmoothApprox lam (pairLiftVector f g z) =
      UniqueGames.mooExplicitZeta lam (f z.1) +
        UniqueGames.mooExplicitZeta lam (g z.2) := by
  simp [truncSmoothApprox, pairLiftVector, pairVector, pairLiftLeft,
    pairLiftRight]

variable [Fintype X] [Fintype Y]

/--
The finite pair-source smooth `ζ_λ` expectation splits over the two marginals.
-/
theorem avg_truncSmoothApprox_pairLiftVector_eq_marginal_sum
    (p : FiniteProbabilityMass (X × Y))
    (lam : ℝ) (f : X → ℝ) (g : Y → ℝ) :
    p.avg (fun z : X × Y => truncSmoothApprox lam (pairLiftVector f g z))
      =
    (marginalLeft p).avg
        (fun x : X => UniqueGames.mooExplicitZeta lam (f x)) +
      (marginalRight p).avg
        (fun y : Y => UniqueGames.mooExplicitZeta lam (g y)) := by
  have hpoint :
      (fun z : X × Y => truncSmoothApprox lam (pairLiftVector f g z))
        =
      fun z : X × Y =>
        UniqueGames.mooExplicitZeta lam (f z.1) +
          UniqueGames.mooExplicitZeta lam (g z.2) := by
    funext z
    exact truncSmoothApprox_pairLiftVector_eq lam f g z
  rw [hpoint]
  rw [FiniteProbabilityMass.avg_add]
  have hleft :
      p.avg (fun z : X × Y => UniqueGames.mooExplicitZeta lam (f z.1))
        =
      (marginalLeft p).avg
        (fun x : X => UniqueGames.mooExplicitZeta lam (f x)) := by
    exact
      avg_pairLiftLeft_eq_marginalLeft_avg p
        (fun x : X => UniqueGames.mooExplicitZeta lam (f x))
  have hright :
      p.avg (fun z : X × Y => UniqueGames.mooExplicitZeta lam (g z.2))
        =
      (marginalRight p).avg
        (fun y : Y => UniqueGames.mooExplicitZeta lam (g y)) := by
    exact
      avg_pairLiftRight_eq_marginalRight_avg p
        (fun y : Y => UniqueGames.mooExplicitZeta lam (g y))
  rw [hleft, hright]

end FiniteProbabilityMass

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

/--
The finite pair-source smooth `ζ_λ` mean of the Bonami-smoothed pair in Theorem 6.3 is the sum of
the left and right tensor-prefix marginal means of `ζ_λ` of the smoothed functions.
-/
theorem mistPaperPairSourceSmoothZetaMean_eq_marginal_sum
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (N : ℕ) (γ lam : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) :
    mistPaperPairSourceSmoothZetaMean PXY N γ f g lam
      =
    (FiniteProbabilityMass.tensorPrefixMass (paperLeftMarginalSeq PXY) N).avg
        (fun x =>
          UniqueGames.mooExplicitZeta lam
            (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f x)) +
      (FiniteProbabilityMass.tensorPrefixMass (paperRightMarginalSeq PXY) N).avg
        (fun y =>
          UniqueGames.mooExplicitZeta lam
            (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g y)) := by
  unfold mistPaperPairSourceSmoothZetaMean
  rw [FiniteProbabilityMass.avg_truncSmoothApprox_pairLiftVector_eq_marginal_sum]
  rw [FiniteProbabilityMass.pairTensorPrefixMass_marginalLeft_avg_eq_tensorPrefixMass]
  rw [FiniteProbabilityMass.pairTensorPrefixMass_marginalRight_avg_eq_tensorPrefixMass]
  rfl

/--
The Gaussian smooth `ζ_λ` mean of the degree-`≤ d` part of the SVD-changed, Bonami-smoothed
two-coordinate model is the sum of the corresponding left and right scalar means.
-/
theorem mistPaperSVDChangedLowDegreeGaussianSmoothZetaMean_eq_marginal_sum
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (γ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    VectorMultilinearCoefficientModel.gaussianSmoothZetaMean
        ((mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g).lowDegreePart d)
        lam
      =
    MultilinearCoefficientModel.gaussianSmoothZetaMean
        ((pairLeftSourceModel (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
          (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f)).lowDegreePart d)
        lam +
      MultilinearCoefficientModel.gaussianSmoothZetaMean
        ((pairRightSourceModel (pairSVDRightChangedEnsembleSeq PXY EX EY) N
          (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g)).lowDegreePart d)
        lam := by
  let Q :=
    pairLeftSourceModel (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
      (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f)
  let R :=
    pairRightSourceModel (pairSVDRightChangedEnsembleSeq PXY EX EY) N
      (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g)
  have hmodel :
      (mistPaperSVDChangedSmoothedTwoCoordModel PXY EX EY γ f g).lowDegreePart d =
        VectorMultilinearCoefficientModel.twoCoord
          (Q.lowDegreePart d) (R.lowDegreePart d) := by
    simp [Q, R, mistPaperSVDChangedSmoothedTwoCoordModel,
      VectorMultilinearCoefficientModel.twoCoord_lowDegreePart]
  rw [hmodel]
  exact
    VectorMultilinearCoefficientModel.twoCoord_gaussianSmoothZetaMean_eq
      (Q.lowDegreePart d) (R.lowDegreePart d) hlam

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
