import Slice.Harmonic.Gaussian.Measure
import Slice.Harmonic.Equivariant.Kernels
import Slice.Harmonic.Equivariant.Diagonalization
import ForMathlib.Data.Nat.DescFactorialRatio
import Boolean.Cube.BernoulliParam
import ForMathlib.Data.Nat.ChooseDescFactorial
import ForMathlib.Algebra.Order.WeightedDeviation
import Slice.Harmonic.CharacterNorm.Weights
import Slice.Harmonic.DegreeProjection
import Slice.Harmonic.L2Orthogonality
import Boolean.Cube.MonomialCoeff
import Boolean.Cube.Influence
import Invariance.FKMW.Influence.YoungCoeffBridge
import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer
import Invariance.FKMW.CubeGaussian.Smooth
import Invariance.FKMW.CubeGaussian.Lindeberg.Telescope
import Invariance.FKMW.CubeGaussian.Lindeberg.TelescopeSup
import Invariance.FKMW.CubeGaussian.Telescoped
import Invariance.FKMW.CubeGaussian.Main
import Invariance.FKMW.Smooth.SliceRaw
import Invariance.FKMW.Lipschitz.Centering
import Invariance.FKMW.Lipschitz.ToSmooth
import Invariance.FKMW.Lipschitz.Mollify
import Invariance.FKMW.Truncation.Lipschitz
import Invariance.FKMW.Truncation.LipschitzError
import Boolean.Cube.JuntaCoeff
import Invariance.FKMW.PolySplit.ThirdMomentBridge
import Invariance.FKMW.PolySplit.CubeL2FromFourthCore
import Invariance.FKMW.PolySplit.Fourth.BoundHalf
import Invariance.FKMW.PolySplit.IntegrabilityHalf
import Invariance.FKMW.PolySplit.SquareBridgeHalf
import Invariance.FKMW.PolySplit.ThirdMomentHalf
import Invariance.FKMW.PolySplit.ThirdMomentGeneralP
import Invariance.FKMW.Cutoff.SliceMixture
import Invariance.FKMW.Cutoff.Bump
import Invariance.FKMW.Cutoff.StandardizedWeight
import Invariance.FKMW.Cutoff.MixtureBound
import Invariance.FKMW.Cutoff.RatioBound
import Invariance.FKMW.Cutoff.Mass.LowerBound
import Invariance.FKMW.Cutoff.Mass.Positivity
import Invariance.FKMW.TwoVariable.TriBumpMollify

/-!
# Gaussian mollification error for the linear sum

Two integrability and error lemmas for test functions of the normalized Gaussian sum
`S(z) = (∑ i, z i) / √n` under the standard product Gaussian measure: a bounded continuous `ψ(S)`
is integrable, and a pointwise bound `|ψ - ψs| ≤ δ` gives `|E[ψ(S)] - E[ψs(S)]| ≤ δ`. They are used
in the cutoff-mass estimates.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

namespace Cutoff

/-- A bounded continuous function of the normalized linear Gaussian sum is integrable under the
standard product Gaussian measure. -/
theorem integrable_gaussian_linearSum_of_continuous_bdd
    {n : ℕ} (ψ : ℝ → ℝ) (B : ℝ) (hψ_cont : Continuous ψ)
    (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ B) :
    MeasureTheory.Integrable
      (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  let μ : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hlin_cont : Continuous (fun z : Fin n → ℝ => (∑ i : Fin n, z i) / Real.sqrt (n : ℝ)) := by
    fun_prop
  have hmeas :
      MeasureTheory.AEStronglyMeasurable
        (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) μ := by
    exact (hψ_cont.comp hlin_cont).aestronglyMeasurable
  refine MeasureTheory.Integrable.mono'
    (g := fun _ : Fin n → ℝ => B)
    (by simp)
    hmeas ?_
  filter_upwards with z
  simpa [Real.norm_eq_abs] using hψ_bdd ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))

/-- If `ψ` and `ψs` are continuous and bounded and `|ψ - ψs| ≤ δ` pointwise, then the Gaussian
means of `ψ(S)` and `ψs(S)`, for the normalized sum `S(z) = (∑ i, z i)/√n`, differ by at most
`δ`. -/
theorem abs_gaussianMean_linearSum_sub_le_of_pointwise_sub_le
    {n : ℕ} (ψ ψs : ℝ → ℝ) (Bψ Bψs δ : ℝ)
    (hψ_cont : Continuous ψ) (hψs_cont : Continuous ψs)
    (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ Bψ) (hψs_bdd : ∀ t : ℝ, |ψs t| ≤ Bψs)
    (hpoint : ∀ t : ℝ, |ψ t - ψs t| ≤ δ) :
    |Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
        Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))| ≤ δ := by
  have hF :
      MeasureTheory.Integrable
        (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) :=
    integrable_gaussian_linearSum_of_continuous_bdd (n := n) ψ Bψ hψ_cont hψ_bdd
  have hG :
      MeasureTheory.Integrable
        (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) :=
    integrable_gaussian_linearSum_of_continuous_bdd (n := n) ψs Bψs hψs_cont hψs_bdd
  exact Invariance.FKMW.TwoVarInvariance.CutoffMollify.abs_gaussianMean_sub_le_of_pointwise_sub_le
    (n := n)
    (F := fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))
    (G := fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))
    (δ := δ) hF hG (fun z => hpoint ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))

end Cutoff

end Invariance.FKMW
