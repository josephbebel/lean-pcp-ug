import Invariance.Mossel.MIST.Target.Coefficient
import Invariance.Mossel.MIST.Rectangular.TargetBorell
import Invariance.Mossel.MIST.Pair.FinalAssembly
import Invariance.Mossel.MIST.FinitePrefixVariance

/-!
# Rectangular Gaussian coefficient targets for MIST

This file specializes the rectangular Gaussian target transfer to the
coefficient-polynomial targets associated to the left and right complete
orthonormal expansions in the proof of Theorem 6.3 (Majority is Stablest, MIST) of Mossel,
*Gaussian bounds for noise correlation of functions*.

Borell's inequality is not used here. The file shows that
the scalar Gaussian targets are measurable, satisfy the Gaussian `ζ` regularity
conditions (`RectangularGaussianTargetPairRegular`), and have raw Gaussian means exactly equal to
the finite source means of the corresponding left/right product functions.
-/

namespace Invariance.Mossel

open MeasureTheory ProbabilityTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

/--
Scalar Gaussian coefficient target of `f`: the multilinear polynomial with the coefficients of
`f` in the complete finite prefix expansion, evaluated at Gaussian inputs.
-/
def gaussianCoefficientScalarTarget
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ) :
    (Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ) → ℝ :=
  (prefixCoefficientModel Eseq n f).gaussianTargetEval

theorem measurable_gaussianCoefficientScalarTarget
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ) :
    Measurable
      (gaussianCoefficientScalarTarget Eseq n f :
        (Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ) → ℝ) := by
  simpa [gaussianCoefficientScalarTarget] using
    (prefixCoefficientModel Eseq n f).measurable_gaussianTargetEval

theorem gaussianCoefficientScalarTargetRegular
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ) :
    GaussianTargetRegular (gaussianCoeffTargetDim (n + 1) m)
      (gaussianCoefficientScalarTarget Eseq n f) := by
  simpa [gaussianCoefficientScalarTarget] using
    (prefixCoefficientModel Eseq n f).gaussianTargetRegular

/--
Raw Gaussian mean of the scalar coefficient target equals the finite source
mean of the original function.
-/
theorem gaussianMean_gaussianCoefficientScalarTarget_eq_source_avg
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ) :
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (gaussianCoefficientScalarTarget Eseq n f)
      =
    (tensorPrefixMass Pseq n).avg f := by
  let Q := prefixCoefficientModel Eseq n f
  have hgauss :
      gaussianMean (gaussianCoeffTargetDim (n + 1) m)
          (gaussianCoefficientScalarTarget Eseq n f)
        =
      Q.meanCoeff := by
    simpa [gaussianCoefficientScalarTarget, Q] using
      Q.gaussianMean_gaussianTargetEval_eq_meanCoeff
  have hsource :
      (tensorPrefixMass Pseq n).avg f = Q.meanCoeff := by
    let Esource := sequenceEnsemble Eseq
    have hcoeff :
        (tensorPrefixMass Pseq n).avg
            (Q.tensorPrefixEval Pseq Esource)
          =
        Q.meanCoeff :=
      MultilinearCoefficientModel.avg_tensorPrefixEval_eq_meanCoeff
        Q Pseq Esource
    have heval :
        Q.tensorPrefixEval Pseq Esource = f := by
      simpa [Q, Esource] using
        tensorPrefixEval_prefixCoefficientModel Eseq n f
    rw [← heval]
    exact hcoeff
  exact hgauss.trans hsource.symm

end CompleteFiniteOrthonormalEnsemble

namespace FiniteProbabilityMass
open ForMathlib

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

/--
Rectangular regularity for the left/right scalar Gaussian coefficient
targets.
-/
theorem rectangularGaussianCoefficientTargetPairRegular
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) :
    RectangularGaussianTargetPairRegular
      (gaussianCoeffTargetDim (N + 1) m)
      (gaussianCoeffTargetDim (N + 1) m)
      (CompleteFiniteOrthonormalEnsemble.gaussianCoefficientScalarTarget
        EX N f)
      (CompleteFiniteOrthonormalEnsemble.gaussianCoefficientScalarTarget
        EY N g) where
  left :=
    CompleteFiniteOrthonormalEnsemble.gaussianCoefficientScalarTargetRegular
      EX N f
  right :=
    CompleteFiniteOrthonormalEnsemble.gaussianCoefficientScalarTargetRegular
      EY N g

/--
Left/right MIST target transfer specialized to coefficient-polynomial
rectangular Gaussian targets.

The exact raw mean matching for the coefficient targets is discharged here.
The remaining hypotheses are precisely the product `χ` estimates against the
clamped rectangular Gaussian targets and the Gaussian `ζ` truncation estimates
for the upper pair `(f,g)` and lower pair `(f,1-g)`.
-/
theorem pairTwoFunctionTwoSided_of_smoothing_and_rectangularGaussianCoefficientTargetTruncBounds
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    {ρ ε : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    {C : EuclideanFin (gaussianCoeffTargetDim (N + 1) m) →ₗ[ℝ]
        EuclideanFin (gaussianCoeffTargetDim (N + 1) m)}
    (hC : ∀ x : EuclideanFin (gaussianCoeffTargetDim (N + 1) m),
      ‖C x‖ ≤ ρ * ‖x‖)
    (joint :
      Measure
        ((Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ) ×
          (Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ)))
    [IsGaussian joint]
    (hfst : joint.map Prod.fst =
      gaussianPi (gaussianCoeffTargetDim (N + 1) m))
    (hsnd : joint.map Prod.snd =
      gaussianPi (gaussianCoeffTargetDim (N + 1) m))
    (hLR :
      ∀ u v : EuclideanFin (gaussianCoeffTargetDim (N + 1) m),
        covarianceBilinDual joint
            (leftProductDual
              (F := Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ)
              (euclideanLinearFormDual u))
            (rightProductDual
              (E := Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ)
              (euclideanLinearFormDual v)) =
          inner ℝ u (C v))
    (f smoothedF : NonemptyTensorPowerType X N → ℝ)
    (g smoothedG : NonemptyTensorPowerType Y N → ℝ)
    (hsmoothedF :
      ∀ x : NonemptyTensorPowerType X N,
        0 ≤ smoothedF x ∧ smoothedF x ≤ 1)
    (hsmoothedG :
      ∀ y : NonemptyTensorPowerType Y N,
        0 ≤ smoothedG y ∧ smoothedG y ≤ 1)
    (hmeanF :
      (marginalLeft (pairTensorPrefixMass PXY N)).avg smoothedF =
        (marginalLeft (pairTensorPrefixMass PXY N)).avg f)
    (hmeanG :
      (marginalRight (pairTensorPrefixMass PXY N)).avg smoothedG =
        (marginalRight (pairTensorPrefixMass PXY N)).avg g)
    (hsmoothProduct :
      |pairAvg (pairTensorPrefixMass PXY N) f g -
          pairAvg (pairTensorPrefixMass PXY N) smoothedF smoothedG| ≤ ε / 2)
    {ηχUpper ζUpper ηχLower ζLower : ℝ}
    (hbudgetUpper :
      truncReplacementTransferError ηχUpper 0 0 ζUpper ≤ ε / 2)
    (hbudgetLower :
      truncReplacementTransferError ηχLower 0 0 ζLower ≤ ε / 2)
    (hupperProduct :
      |pairAvg (pairTensorPrefixMass PXY N) smoothedF smoothedG -
          rectangularGaussianClampedTargetProduct joint
            (CompleteFiniteOrthonormalEnsemble.gaussianCoefficientScalarTarget
              EX N smoothedF)
            (CompleteFiniteOrthonormalEnsemble.gaussianCoefficientScalarTarget
              EY N smoothedG)| ≤ ηχUpper)
    (hupperTrunc :
      rectangularGaussianPairTargetTruncMean
          (CompleteFiniteOrthonormalEnsemble.gaussianCoefficientScalarTarget
            EX N smoothedF)
          (CompleteFiniteOrthonormalEnsemble.gaussianCoefficientScalarTarget
            EY N smoothedG)
        ≤ ζUpper)
    (hlowerProduct :
      |(pairTensorPrefixMass PXY N).avg
          (fun z =>
            smoothedF z.1 * (1 - smoothedG z.2)) -
          rectangularGaussianClampedTargetProduct joint
            (CompleteFiniteOrthonormalEnsemble.gaussianCoefficientScalarTarget
              EX N smoothedF)
            (CompleteFiniteOrthonormalEnsemble.gaussianCoefficientScalarTarget
              EY N (fun y : NonemptyTensorPowerType Y N => 1 - smoothedG y))|
        ≤ ηχLower)
    (hlowerTrunc :
      rectangularGaussianPairTargetTruncMean
          (CompleteFiniteOrthonormalEnsemble.gaussianCoefficientScalarTarget
            EX N smoothedF)
          (CompleteFiniteOrthonormalEnsemble.gaussianCoefficientScalarTarget
            EY N (fun y : NonemptyTensorPowerType Y N => 1 - smoothedG y))
        ≤ ζLower) :
    stabThrMin₂ ρ
        ((marginalLeft (pairTensorPrefixMass PXY N)).avg f)
        ((marginalRight (pairTensorPrefixMass PXY N)).avg g) - ε
      ≤ pairAvg (pairTensorPrefixMass PXY N) f g ∧
    pairAvg (pairTensorPrefixMass PXY N) f g
      ≤
        stabThrMax₂ ρ
          ((marginalLeft (pairTensorPrefixMass PXY N)).avg f)
          ((marginalRight (pairTensorPrefixMass PXY N)).avg g) + ε := by
  let p := pairTensorPrefixMass PXY N
  let F : NonemptyTensorPowerType X N × NonemptyTensorPowerType Y N → ℝ :=
    pairLiftLeft (Y := NonemptyTensorPowerType Y N) f
  let G : NonemptyTensorPowerType X N × NonemptyTensorPowerType Y N → ℝ :=
    pairLiftRight (X := NonemptyTensorPowerType X N) g
  let Fs : NonemptyTensorPowerType X N × NonemptyTensorPowerType Y N → ℝ :=
    pairLiftLeft (Y := NonemptyTensorPowerType Y N) smoothedF
  let Gs : NonemptyTensorPowerType X N × NonemptyTensorPowerType Y N → ℝ :=
    pairLiftRight (X := NonemptyTensorPowerType X N) smoothedG
  let targetF :=
    CompleteFiniteOrthonormalEnsemble.gaussianCoefficientScalarTarget
      EX N smoothedF
  let targetG :=
    CompleteFiniteOrthonormalEnsemble.gaussianCoefficientScalarTarget
      EY N smoothedG
  let targetCompG :=
    CompleteFiniteOrthonormalEnsemble.gaussianCoefficientScalarTarget
      EY N (fun y : NonemptyTensorPowerType Y N => 1 - smoothedG y)
  have hmeanF_lift : p.avg Fs = p.avg F := by
    simpa [p, F, Fs, avg_pairLiftLeft_eq_marginalLeft_avg] using hmeanF
  have hmeanG_lift : p.avg Gs = p.avg G := by
    simpa [p, G, Gs, avg_pairLiftRight_eq_marginalRight_avg] using hmeanG
  have hsourceF_mean :
      p.avg Fs =
        (tensorPrefixMass (fun i : ℕ => marginalLeft (PXY i)) N).avg
          smoothedF := by
    simpa [p, Fs, avg_pairLiftLeft_eq_marginalLeft_avg] using
      pairTensorPrefixMass_marginalLeft_avg_eq_tensorPrefixMass
        PXY N smoothedF
  have hsourceG_mean :
      p.avg Gs =
        (tensorPrefixMass (fun i : ℕ => marginalRight (PXY i)) N).avg
          smoothedG := by
    simpa [p, Gs, avg_pairLiftRight_eq_marginalRight_avg] using
      pairTensorPrefixMass_marginalRight_avg_eq_tensorPrefixMass
        PXY N smoothedG
  have hsourceCompG_mean :
      p.avg (fun z => 1 - Gs z) =
        (tensorPrefixMass (fun i : ℕ => marginalRight (PXY i)) N).avg
          (fun y : NonemptyTensorPowerType Y N => 1 - smoothedG y) := by
    have hlift :
        (fun z : NonemptyTensorPowerType X N × NonemptyTensorPowerType Y N =>
            1 - Gs z)
          =
        pairLiftRight (X := NonemptyTensorPowerType X N)
          (fun y : NonemptyTensorPowerType Y N => 1 - smoothedG y) := by
      rfl
    rw [hlift]
    simpa [p, avg_pairLiftRight_eq_marginalRight_avg] using
      pairTensorPrefixMass_marginalRight_avg_eq_tensorPrefixMass
        PXY N (fun y : NonemptyTensorPowerType Y N => 1 - smoothedG y)
  have htargetF_mean :
      gaussianMean (gaussianCoeffTargetDim (N + 1) m) targetF =
        (tensorPrefixMass (fun i : ℕ => marginalLeft (PXY i)) N).avg
          smoothedF := by
    simpa [targetF] using
      CompleteFiniteOrthonormalEnsemble.gaussianMean_gaussianCoefficientScalarTarget_eq_source_avg
        EX N smoothedF
  have htargetG_mean :
      gaussianMean (gaussianCoeffTargetDim (N + 1) m) targetG =
        (tensorPrefixMass (fun i : ℕ => marginalRight (PXY i)) N).avg
          smoothedG := by
    simpa [targetG] using
      CompleteFiniteOrthonormalEnsemble.gaussianMean_gaussianCoefficientScalarTarget_eq_source_avg
        EY N smoothedG
  have htargetCompG_mean :
      gaussianMean (gaussianCoeffTargetDim (N + 1) m) targetCompG =
        (tensorPrefixMass (fun i : ℕ => marginalRight (PXY i)) N).avg
          (fun y : NonemptyTensorPowerType Y N => 1 - smoothedG y) := by
    simpa [targetCompG] using
      CompleteFiniteOrthonormalEnsemble.gaussianMean_gaussianCoefficientScalarTarget_eq_source_avg
        EY N (fun y : NonemptyTensorPowerType Y N => 1 - smoothedG y)
  have hmeanTargetF :
      |p.avg Fs - gaussianMean (gaussianCoeffTargetDim (N + 1) m) targetF|
        ≤ 0 := by
    rw [hsourceF_mean, htargetF_mean]
    simp
  have hmeanTargetG :
      |p.avg Gs - gaussianMean (gaussianCoeffTargetDim (N + 1) m) targetG|
        ≤ 0 := by
    rw [hsourceG_mean, htargetG_mean]
    simp
  have hmeanTargetCompG :
      |p.avg (fun z => 1 - Gs z) -
          gaussianMean (gaussianCoeffTargetDim (N + 1) m) targetCompG|
        ≤ 0 := by
    rw [hsourceCompG_mean, htargetCompG_mean]
    simp
  have hregularUpper :
      RectangularGaussianTargetPairRegular
        (gaussianCoeffTargetDim (N + 1) m)
        (gaussianCoeffTargetDim (N + 1) m)
        targetF targetG := by
    simpa [targetF, targetG] using
      rectangularGaussianCoefficientTargetPairRegular
        PXY EX EY smoothedF smoothedG
  have hregularLower :
      RectangularGaussianTargetPairRegular
        (gaussianCoeffTargetDim (N + 1) m)
        (gaussianCoeffTargetDim (N + 1) m)
        targetF targetCompG := by
    simpa [targetF, targetCompG] using
      rectangularGaussianCoefficientTargetPairRegular
        PXY EX EY smoothedF
          (fun y : NonemptyTensorPowerType Y N => 1 - smoothedG y)
  have hsmoothProduct_lift :
      |p.avg (fun z => F z * G z) -
          p.avg (fun z => Fs z * Gs z)| ≤ ε / 2 := by
    simpa [p, F, G, Fs, Gs, pairAvg, pairLiftLeft, pairLiftRight]
      using hsmoothProduct
  have hupperProduct_lift :
      |p.avg (fun z => Fs z * Gs z) -
          rectangularGaussianClampedTargetProduct joint targetF targetG|
        ≤ ηχUpper := by
    simpa [p, Fs, Gs, targetF, targetG, pairAvg, pairLiftLeft, pairLiftRight]
      using hupperProduct
  have hlowerProduct_lift :
      |p.avg (fun z => Fs z * (1 - Gs z)) -
          rectangularGaussianClampedTargetProduct joint targetF targetCompG|
        ≤ ηχLower := by
    simpa [p, Fs, Gs, targetF, targetCompG, pairLiftLeft, pairLiftRight]
      using hlowerProduct
  have hres :=
    twoFunctionTwoSided_of_smoothing_and_rectangularGaussianTargetTruncBounds
      (p := p) hρ (le_refl _) (le_refl _) hC joint hfst hsnd hLR
      F G Fs Gs targetF targetF targetG targetCompG
      (fun z => hsmoothedF z.1) (fun z => hsmoothedG z.2)
      hmeanF_lift hmeanG_lift hregularUpper hregularLower
      hsmoothProduct_lift hbudgetUpper hbudgetLower
      hupperProduct_lift
      (by simpa [targetF, targetG] using hupperTrunc)
      hmeanTargetF hmeanTargetG
      hlowerProduct_lift
      (by simpa [targetF, targetCompG] using hlowerTrunc)
      hmeanTargetF hmeanTargetCompG
  constructor
  · simpa [p, F, G, pairAvg, pairLiftLeft, pairLiftRight,
      avg_pairLiftLeft_eq_marginalLeft_avg,
      avg_pairLiftRight_eq_marginalRight_avg] using hres.1
  · simpa [p, F, G, pairAvg, pairLiftLeft, pairLiftRight,
      avg_pairLiftLeft_eq_marginalLeft_avg,
      avg_pairLiftRight_eq_marginalRight_avg] using hres.2

end FiniteProbabilityMass

end

end Invariance.Mossel
