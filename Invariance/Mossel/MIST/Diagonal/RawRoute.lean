import Invariance.Mossel.MIST.Pair.GaussianUpperRawRoute
import Invariance.Mossel.MIST.Diagonal.Joint

/-!
# Theorem 6.3 via a diagonal Gaussian coefficient joint

This file proves a form of the two-sided bound behind Theorem 6.3 of Mossel, *Gaussian bounds for
noise correlation of functions* (the "Majority is Stablest" type bound, MIST), for two-function
correlated product spaces. In each coordinate the left and right complete bases are changed by
the finite singular value decomposition (SVD) of the centered correlation operator, which makes
the correlation diagonal with weights `pairSVDWeightSeq`. The Gaussian coefficient targets are
then coupled by the diagonal Gaussian product joint with these weights, under which the product
of the Bonami-smoothed functions has exactly the same mean as on the source side. So the upper
`χ` (raw product) estimate holds with error zero, and the only remaining target-side hypothesis
is the Gaussian `ζ` truncation estimate.
-/

namespace Invariance.Mossel

open MeasureTheory ProbabilityTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble
open ForMathlib

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

/-- The left complete ensembles after the basis change given by the finite SVD in each
coordinate. -/
def pairSVDLeftChangedEnsembleSeq
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m) :
    ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m :=
  fun i : ℕ =>
    (EX i).changeBasis (centeredPairSVDLeftMatrix (PXY i) (EX i) (EY i))

/-- The right complete ensembles after the basis change given by the finite SVD in each
coordinate. -/
def pairSVDRightChangedEnsembleSeq
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m) :
    ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m :=
  fun i : ℕ =>
    (EY i).changeBasis (centeredPairSVDRightMatrix (PXY i) (EX i) (EY i))

/-- The singular values (diagonal correlation weights) of the finite SVD in each coordinate; the
weight at index `0` is `1`, for the constant basis vector. -/
def pairSVDWeightSeq
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m) :
    ℕ → Fin (m + 1) → ℝ :=
  fun i : ℕ => centeredPairSVDWeight (PXY i) (EX i) (EY i)

/--
Two-sided bound of Theorem 6.3 for a correlated pair of product spaces with maximal correlation
at most `ρ ∈ (0,1)` in each coordinate. For `[0,1]`-valued `f` and `g` and `ε > 0` there is
`γ ∈ (0,1)` such that, for every `ζ` with `truncReplacementTransferError (ζ + 2√ζ) 0 0 ζ ≤ ε / 2`,
if the Gaussian truncation mean of the coefficient targets of the `γ`-Bonami-smoothed functions
in the SVD-changed bases is at most `ζ`, then
`StabThrMin₂ ρ (E f) (E g) - ε ≤ E[f g] ≤ StabThrMax₂ ρ (E f) (E g) + ε`.

The proof applies
`exists_gamma_pairTwoFunctionTwoSided_of_finiteSVD_and_rectangularGaussianCoefficientUpperRawTarget`
with the diagonal Gaussian product joint, for which the raw-product hypothesis holds with error
zero.
-/
theorem exists_gamma_pairTwoFunctionTwoSided_of_finiteSVD_and_diagonalGaussianCoefficientTrunc
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    {ρ ε : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hmax : ∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ)
    (hε : 0 < ε)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hfg : PairFunctionsMemIccLeftRight f g) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
      ∀ ζ : ℝ,
        truncReplacementTransferError (ζ + 2 * Real.sqrt ζ) 0 0 ζ ≤ ε / 2 →
        rectangularGaussianPairTargetTruncMean
            (gaussianCoefficientScalarTarget
              (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
              (pairBonamiSmoothedLeft
                (fun i : ℕ => marginalLeft (PXY i)) N γ f))
            (gaussianCoefficientScalarTarget
              (pairSVDRightChangedEnsembleSeq PXY EX EY) N
              (pairBonamiSmoothedRight
                (fun i : ℕ => marginalRight (PXY i)) N γ g))
          ≤ ζ →
        stabThrMin₂ ρ
            ((marginalLeft (pairTensorPrefixMass PXY N)).avg f)
            ((marginalRight (pairTensorPrefixMass PXY N)).avg g) - ε
          ≤ pairAvg (pairTensorPrefixMass PXY N) f g ∧
        pairAvg (pairTensorPrefixMass PXY N) f g
          ≤
            stabThrMax₂ ρ
              ((marginalLeft (pairTensorPrefixMass PXY N)).avg f)
              ((marginalRight (pairTensorPrefixMass PXY N)).avg g) + ε := by
  let EXsvd := pairSVDLeftChangedEnsembleSeq PXY EX EY
  let EYsvd := pairSVDRightChangedEnsembleSeq PXY EX EY
  let w := pairSVDWeightSeq PXY EX EY
  let θ : Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ :=
    gaussianCoeffDiagonalTheta w N
  let joint :
      Measure
        ((Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ) ×
          (Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ)) :=
    diagonalGaussianProductJoint (gaussianCoeffTargetDim (N + 1) m) θ
  let C :
      EuclideanFin (gaussianCoeffTargetDim (N + 1) m) →ₗ[ℝ]
        EuclideanFin (gaussianCoeffTargetDim (N + 1) m) :=
    diagonalEuclideanLinearMap (n := gaussianCoeffTargetDim (N + 1) m) θ
  have Hdiag : PairCoordinateDiagonalBasis PXY EXsvd EYsvd w := by
    change PairCoordinateDiagonalBasis PXY
      (fun i : ℕ =>
        (EX i).changeBasis (centeredPairSVDLeftMatrix (PXY i) (EX i) (EY i)))
      (fun i : ℕ =>
        (EY i).changeBasis (centeredPairSVDRightMatrix (PXY i) (EX i) (EY i)))
      (fun i : ℕ => centeredPairSVDWeight (PXY i) (EX i) (EY i))
    exact pairCoordinateDiagonalBasis_finiteSVD PXY EX EY
  have hw_zero : ∀ i : ℕ, w i 0 = 1 := Hdiag.weight_zero
  have hθabs :
      ∀ r : Fin (gaussianCoeffTargetDim (N + 1) m), |θ r| ≤ ρ := by
    simpa [θ] using
      abs_gaussianCoeffDiagonalTheta_le w N hρ.1.le
        (Hdiag.abs_weight_nonzero_le_of_maxCorrelationAtMost hmax)
  have hθsq :
      ∀ r : Fin (gaussianCoeffTargetDim (N + 1) m),
        θ r ^ (2 : ℕ) ≤ 1 := by
    exact sq_le_one_of_abs_le_rho
      (n := gaussianCoeffTargetDim (N + 1) m)
      (θ := θ) ⟨hρ.1.le, hρ.2.le⟩ hθabs
  have hC :
      ∀ x : EuclideanFin (gaussianCoeffTargetDim (N + 1) m),
        ‖C x‖ ≤ ρ * ‖x‖ := by
    simpa [C] using
      diagonalEuclideanLinearMap_norm_le_of_abs_le
        (n := gaussianCoeffTargetDim (N + 1) m)
        (θ := θ) hρ.1.le hθabs
  rcases
      exists_gamma_pairTwoFunctionTwoSided_of_finiteSVD_and_rectangularGaussianCoefficientUpperRawTarget
        PXY EXsvd EYsvd hρ hmax hε f g hfg with
    ⟨γ, hγ0, hγ1, hcore⟩
  refine ⟨γ, hγ0, hγ1, ?_⟩
  intro ζ hbudget htrunc
  let smoothedF : NonemptyTensorPowerType X N → ℝ :=
    pairBonamiSmoothedLeft (fun i : ℕ => marginalLeft (PXY i)) N γ f
  let smoothedG : NonemptyTensorPowerType Y N → ℝ :=
    pairBonamiSmoothedRight (fun i : ℕ => marginalRight (PXY i)) N γ g
  have hraw_eq :
      pairAvg (pairTensorPrefixMass PXY N) smoothedF smoothedG =
        rectangularGaussianCoefficientTargetRawProduct PXY EXsvd EYsvd joint
          smoothedF smoothedG := by
    have h :=
      pairBonamiSmoothedProductAvg_eq_rectangularGaussianCoefficientTargetRawProduct_canonicalDiagonal
        PXY EXsvd EYsvd w hw_zero Hdiag N γ f g
    simpa [joint, θ, smoothedF, smoothedG, pairBonamiSmoothedProductAvg,
      pairBonamiRawProductAvg, FiniteProbabilityMass.pairAvg] using h
  have hupperRaw :
      |pairAvg (pairTensorPrefixMass PXY N) smoothedF smoothedG -
          rectangularGaussianCoefficientTargetRawProduct PXY EXsvd EYsvd joint
            smoothedF smoothedG|
        ≤ 0 := by
    rw [hraw_eq]
    simp
  have hGaussian : IsGaussian joint := by
    exact isGaussian_diagonalGaussianProductJoint
      (n := gaussianCoeffTargetDim (N + 1) m) θ
  have hprob : IsProbabilityMeasure joint := by infer_instance
  have hfst :
      joint.map Prod.fst =
        gaussianPi (gaussianCoeffTargetDim (N + 1) m) := by
    simpa [joint] using
      diagonalGaussianProductJoint_map_fst
        (n := gaussianCoeffTargetDim (N + 1) m) θ
  have hsnd :
      joint.map Prod.snd =
        gaussianPi (gaussianCoeffTargetDim (N + 1) m) := by
    simpa [joint] using
      diagonalGaussianProductJoint_map_snd
        (n := gaussianCoeffTargetDim (N + 1) m) θ hθsq
  have hLR :
      ∀ u v : EuclideanFin (gaussianCoeffTargetDim (N + 1) m),
        covarianceBilinDual joint
            (leftProductDual
              (F := Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ)
              (euclideanLinearFormDual u))
            (rightProductDual
              (E := Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ)
              (euclideanLinearFormDual v)) =
          inner ℝ u (C v) := by
    intro u v
    simpa [joint, C] using
      covarianceBilinDual_diagonalGaussianProductJoint_left_right
        (n := gaussianCoeffTargetDim (N + 1) m) θ hθsq u v
  exact
    hcore 0 ζ C hC joint hGaussian hprob hfst hsnd hLR
      (by simpa using hbudget)
      (by simpa [smoothedF, smoothedG] using hupperRaw)
      (by simpa [EXsvd, EYsvd, smoothedF, smoothedG] using htrunc)

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
