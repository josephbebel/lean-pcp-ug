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

/-!
# Smooth approximation of Lipschitz test functions

If a test function `ψ` is within `δs` of a continuous `ψs` at the slice values `f S` and within
`δg` at all values of the harmonic extension, then a bound `B` on the slice/Gaussian difference
of expectations for `ψs` gives the bound `B + δs + δg` for `ψ`
(`invariance_lipschitz_from_bounded_smooth_pointwise` for Lipschitz `ψ` and bounded `ψs`,
`invariance_lipschitz_from_pointwise_smooth_approx` when the Gaussian integrability of `ψ` is
assumed). The file also proves that a bounded continuous test function composed with the
harmonic extension at `p + √(p(1-p)) x` is integrable for the standard Gaussian `x`.
-/

open Finset

namespace Invariance.FKMW
open Slice Probability

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}

/-- For a continuous `ψ` with `|ψ| ≤ B`, the function
`x ↦ ψ(P(p + √(p(1-p)) x))` is integrable for the standard Gaussian measure on `ℝⁿ`, where `P` is
the harmonic extension of `f`. The Lipschitz analogue is
`GaussianIntegrability.integrable_psi_harmonicExtension_affine_gaussianPi_of_lipschitz`. -/
theorem integrable_psi_harmonicExtension_affine_gaussianPi_of_continuous_bdd
    {n r : ℕ} (f : Slice n r → ℝ) (p : ℝ)
    (ψ : ℝ → ℝ) (B : ℝ)
    (hψ_cont : Continuous ψ) (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ B) :
    MeasureTheory.Integrable
      (fun x : Fin n → ℝ =>
        ψ (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
      (Gaussian.gaussianPi n) := by
  have h_int_g :
      MeasureTheory.Integrable (fun x : Fin n → ℝ =>
          harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i))
        (Gaussian.gaussianPi n) :=
    GaussianIntegrability.integrable_harmonicExtension_affine_gaussianPi
      (n := n) (r := r) f p
  have hmeas :
      MeasureTheory.AEStronglyMeasurable
        (fun x : Fin n → ℝ =>
          ψ (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
        (Gaussian.gaussianPi n) :=
    hψ_cont.comp_aestronglyMeasurable h_int_g.aestronglyMeasurable
  refine MeasureTheory.Integrable.mono'
    (g := fun _ : Fin n → ℝ => B)
    (by
      exact MeasureTheory.integrable_const B)
    hmeas ?_
  filter_upwards with x
  simpa [Real.norm_eq_abs] using
    hψ_bdd (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i))

/-- Let `ψ` be `C`-Lipschitz and `ψs` continuous with `|ψs| ≤ 1`, with `|ψ - ψs| ≤ δs` at the
slice values `f S` and `|ψ - ψs| ≤ δg` at every value of the harmonic extension `P` of `f`. If
`|E_S ψs(f S) - gaussianMeanP n p (ψs ∘ P)| ≤ B`, then
`|E_S ψ(f S) - gaussianMeanP n p (ψ ∘ P)| ≤ B + δs + δg`. -/
theorem invariance_lipschitz_from_bounded_smooth_pointwise
    {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (p : ℝ)
    (ψ ψs : ℝ → ℝ)
    (C : ℝ) (hC_pos : 0 < C)
    (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (B δs δg : ℝ) (hδs : 0 ≤ δs) (hδg : 0 ≤ δg)
    (hψs_cont : Continuous ψs) (hψs_bdd : ∀ t : ℝ, |ψs t| ≤ 1)
    (hslice_pointwise : ∀ S : Slice n r, |ψ (f S) - ψs (f S)| ≤ δs)
    (hgauss_pointwise :
      ∀ x : Fin n → ℝ, |ψ (harmonicExtension f x) - ψs (harmonicExtension f x)| ≤ δg)
    (hsmooth :
      |avg (fun S : Slice n r => ψs (f S)) -
          gaussianMeanP n p (fun x => ψs (harmonicExtension f x))| ≤ B) :
    |avg (fun S : Slice n r => ψ (f S)) -
        gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| ≤
      B + δs + δg := by
  have h_int_ψ :
      MeasureTheory.Integrable (fun x : Fin n → ℝ =>
          ψ (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
        (Gaussian.gaussianPi n) := by
    exact GaussianIntegrability.integrable_psi_harmonicExtension_affine_gaussianPi_of_lipschitz
      (n := n) (r := r) (f := f) (p := p)
      (ψ := ψ) (K := ⟨C, le_of_lt hC_pos⟩) hψ
  have h_int_ψs :
      MeasureTheory.Integrable (fun x : Fin n → ℝ =>
          ψs (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
        (Gaussian.gaussianPi n) := by
    exact integrable_psi_harmonicExtension_affine_gaussianPi_of_continuous_bdd
      (n := n) (r := r) (f := f) (p := p) (ψ := ψs) (B := 1)
      hψs_cont hψs_bdd
  have happ :=
    smoothApprox_errors_of_pointwise
      (n := n) (r := r) (f := f) (p := p)
      (ψ := ψ) (ψs := ψs) (δs := δs) (δg := δg)
      hδs hδg hslice_pointwise hgauss_pointwise
      (by simpa [Gaussian.gaussianPi] using h_int_ψ)
      (by simpa [Gaussian.gaussianPi] using h_int_ψs)
  have hgauss :
      |gaussianMeanP n p (fun x => ψs (harmonicExtension f x)) -
          gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| ≤ δg := by
    simpa [abs_sub_comm] using happ.2
  exact invariance_lipschitz_from_smooth_approx
    (n := n) (r := r) (f := f) (p := p)
    (ψ := ψ) (ψs := ψs) (B := B) (δs := δs) (δg := δg)
    happ.1 hsmooth hgauss

/-- The transfer of `invariance_lipschitz_from_bounded_smooth_pointwise` for arbitrary `ψ` and
continuous `ψs`, assuming instead that `x ↦ ψ(P(p + √(p(1-p)) x))` is integrable for the standard
Gaussian measure: the bound `B` for `ψs` gives `B + δs + δg` for `ψ`. The integrability of `ψs`
follows from that of `ψ` and `|ψ - ψs| ≤ δg`. -/
theorem invariance_lipschitz_from_pointwise_smooth_approx
    {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (p : ℝ)
    (ψ ψs : ℝ → ℝ)
    (B δs δg : ℝ) (hδs : 0 ≤ δs) (hδg : 0 ≤ δg)
    (hslice_pointwise : ∀ S : Slice n r, |ψ (f S) - ψs (f S)| ≤ δs)
    (hgauss_pointwise :
      ∀ x : Fin n → ℝ, |ψ (harmonicExtension f x) - ψs (harmonicExtension f x)| ≤ δg)
    (h_int_ψ :
      MeasureTheory.Integrable (fun x : Fin n → ℝ =>
          ψ (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hψs_cont : Continuous ψs)
    (hsmooth :
      |avg (fun S : Slice n r => ψs (f S)) -
          gaussianMeanP n p (fun x => ψs (harmonicExtension f x))| ≤ B) :
    |avg (fun S : Slice n r => ψ (f S)) -
        gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| ≤
      B + δs + δg := by
  have h_int_ψs :
      MeasureTheory.Integrable (fun x : Fin n → ℝ =>
          ψs (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    have h_int_ψ_gauss :
        MeasureTheory.Integrable (fun x : Fin n → ℝ =>
            ψ (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
          (Gaussian.gaussianPi n) := by
      simpa [Gaussian.gaussianPi] using h_int_ψ
    have h_int_ψs_gauss :
        MeasureTheory.Integrable (fun x : Fin n → ℝ =>
            ψs (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
          (Gaussian.gaussianPi n) := by
      exact GaussianIntegrability.integrable_psi_harmonicExtension_affine_gaussianPi_of_pointwise_close
        (n := n) (r := r) (f := f) (p := p) (ψ := ψ) (ψs := ψs)
        (δ := δg) (hψs_cont := hψs_cont) (h_int_ψ := h_int_ψ_gauss)
        (hclose := hgauss_pointwise)
    simpa [Gaussian.gaussianPi] using h_int_ψs_gauss
  have happ :=
    smoothApprox_errors_of_pointwise
      (n := n) (r := r) (f := f) (p := p)
      (ψ := ψ) (ψs := ψs) (δs := δs) (δg := δg)
      hδs hδg hslice_pointwise hgauss_pointwise h_int_ψ h_int_ψs
  have hgauss :
      |gaussianMeanP n p (fun x => ψs (harmonicExtension f x)) -
          gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| ≤ δg := by
    simpa [abs_sub_comm] using happ.2
  exact invariance_lipschitz_from_smooth_approx
    (n := n) (r := r) (f := f) (p := p)
    (ψ := ψ) (ψs := ψs) (B := B) (δs := δs) (δg := δg)
    happ.1 hsmooth hgauss

end Invariance.FKMW
