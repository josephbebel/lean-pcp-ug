import Invariance.Mossel.MIST.Rectangular.ProductTruncation
import Invariance.Mossel.MIST.Rectangular.CoefficientTarget

/-!
# Rectangular Gaussian coefficient product truncation

This specializes the rectangular raw-to-clamped Gaussian postprocessing to the left/right
coefficient-polynomial targets used in the proof of Theorem 6.3 (Majority is Stablest, MIST) of
Mossel, *Gaussian bounds for noise correlation of functions*.
-/

namespace Invariance.Mossel

open MeasureTheory ProbabilityTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

/-- Raw rectangular Gaussian product for the left/right coefficient targets. -/
def rectangularGaussianCoefficientTargetRawProduct
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (joint :
      Measure
        ((Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ) ×
          (Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ)))
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) : ℝ :=
  rectangularGaussianRawTargetProduct joint
    (gaussianCoefficientScalarTarget EX N f)
    (gaussianCoefficientScalarTarget EY N g)

theorem integrable_rectangularGaussianCoefficientScalarTarget_mul
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (joint :
      Measure
        ((Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ) ×
          (Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ)))
    [IsProbabilityMeasure joint]
    (hfst : joint.map Prod.fst =
      gaussianPi (gaussianCoeffTargetDim (N + 1) m))
    (hsnd : joint.map Prod.snd =
      gaussianPi (gaussianCoeffTargetDim (N + 1) m))
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) :
    Integrable
      (fun xy :
          (Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ) ×
            (Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ) =>
        gaussianCoefficientScalarTarget EX N f xy.1 *
          gaussianCoefficientScalarTarget EY N g xy.2)
      joint := by
  let QF := prefixCoefficientModel EX N f
  let QG := prefixCoefficientModel EY N g
  have hF_sq :
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ =>
          (gaussianCoefficientScalarTarget EX N f x) ^ (2 : ℕ))
        (gaussianPi (gaussianCoeffTargetDim (N + 1) m)) := by
    simpa [gaussianCoefficientScalarTarget, QF] using
      QF.integrable_gaussianTargetEval_sq
  have hG_sq :
      Integrable
        (fun y : Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ =>
          (gaussianCoefficientScalarTarget EY N g y) ^ (2 : ℕ))
        (gaussianPi (gaussianCoeffTargetDim (N + 1) m)) := by
    simpa [gaussianCoefficientScalarTarget, QG] using
      QG.integrable_gaussianTargetEval_sq
  exact
    FiniteProbabilityMass.integrable_rectangularTargetProduct_of_marginal_integrable_sq
      joint hfst hsnd
      (gaussianCoefficientScalarTarget EX N f)
      (gaussianCoefficientScalarTarget EY N g)
      (measurable_gaussianCoefficientScalarTarget EX N f)
      (measurable_gaussianCoefficientScalarTarget EY N g)
      hF_sq hG_sq

/--
For the left/right coefficient targets, the rectangular Gaussian `ζ` budget
controls the difference between the raw and clamped rectangular products.
-/
theorem abs_rectangularGaussianCoefficientTargetRawProduct_sub_clamped_le_of_pairTruncMean
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (joint :
      Measure
        ((Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ) ×
          (Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ)))
    [IsProbabilityMeasure joint]
    (hfst : joint.map Prod.fst =
      gaussianPi (gaussianCoeffTargetDim (N + 1) m))
    (hsnd : joint.map Prod.snd =
      gaussianPi (gaussianCoeffTargetDim (N + 1) m))
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    {ζ : ℝ}
    (hζ :
      rectangularGaussianPairTargetTruncMean
          (gaussianCoefficientScalarTarget EX N f)
          (gaussianCoefficientScalarTarget EY N g)
        ≤ ζ) :
    |rectangularGaussianCoefficientTargetRawProduct PXY EX EY joint f g -
        rectangularGaussianClampedTargetProduct joint
          (gaussianCoefficientScalarTarget EX N f)
          (gaussianCoefficientScalarTarget EY N g)|
      ≤ ζ + 2 * Real.sqrt ζ := by
  have H :
      RectangularGaussianTargetPairRegular
        (gaussianCoeffTargetDim (N + 1) m)
        (gaussianCoeffTargetDim (N + 1) m)
        (gaussianCoefficientScalarTarget EX N f)
        (gaussianCoefficientScalarTarget EY N g) := by
    simpa using
      FiniteProbabilityMass.rectangularGaussianCoefficientTargetPairRegular
        PXY EX EY f g
  have hraw :=
    integrable_rectangularGaussianCoefficientScalarTarget_mul
      PXY EX EY joint hfst hsnd f g
  simpa [rectangularGaussianCoefficientTargetRawProduct] using
    FiniteProbabilityMass.abs_rectangularGaussianRawTargetProduct_sub_clamped_le_of_pairTargetTruncMean
      joint hfst hsnd
      (gaussianCoefficientScalarTarget EX N f)
      (gaussianCoefficientScalarTarget EY N g)
      H hraw hζ

/--
If a finite statistic is close to the raw rectangular Gaussian coefficient
product, then it is close to the clamped rectangular Gaussian coefficient
product after paying the `ζ + 2 sqrt ζ` truncation budget.
-/
theorem abs_sub_rectangularGaussianCoefficientClampedTarget_le_of_rawProduct_and_pairTruncMean
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (joint :
      Measure
        ((Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ) ×
          (Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ)))
    [IsProbabilityMeasure joint]
    (hfst : joint.map Prod.fst =
      gaussianPi (gaussianCoeffTargetDim (N + 1) m))
    (hsnd : joint.map Prod.snd =
      gaussianPi (gaussianCoeffTargetDim (N + 1) m))
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    {A η ζ : ℝ}
    (hraw :
      |A - rectangularGaussianCoefficientTargetRawProduct PXY EX EY joint f g|
        ≤ η)
    (hζ :
      rectangularGaussianPairTargetTruncMean
          (gaussianCoefficientScalarTarget EX N f)
          (gaussianCoefficientScalarTarget EY N g)
        ≤ ζ) :
    |A -
        rectangularGaussianClampedTargetProduct joint
          (gaussianCoefficientScalarTarget EX N f)
          (gaussianCoefficientScalarTarget EY N g)|
      ≤ η + (ζ + 2 * Real.sqrt ζ) := by
  have hclamp :=
    abs_rectangularGaussianCoefficientTargetRawProduct_sub_clamped_le_of_pairTruncMean
      PXY EX EY joint hfst hsnd f g hζ
  calc
    |A -
        rectangularGaussianClampedTargetProduct joint
          (gaussianCoefficientScalarTarget EX N f)
          (gaussianCoefficientScalarTarget EY N g)|
        =
      |(A - rectangularGaussianCoefficientTargetRawProduct PXY EX EY joint f g) +
        (rectangularGaussianCoefficientTargetRawProduct PXY EX EY joint f g -
          rectangularGaussianClampedTargetProduct joint
            (gaussianCoefficientScalarTarget EX N f)
            (gaussianCoefficientScalarTarget EY N g))| := by
          congr 1
          ring
    _ ≤
      |A - rectangularGaussianCoefficientTargetRawProduct PXY EX EY joint f g| +
        |rectangularGaussianCoefficientTargetRawProduct PXY EX EY joint f g -
          rectangularGaussianClampedTargetProduct joint
            (gaussianCoefficientScalarTarget EX N f)
            (gaussianCoefficientScalarTarget EY N g)| :=
        abs_add_le _ _
    _ ≤ η + (ζ + 2 * Real.sqrt ζ) := by
      linarith

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
