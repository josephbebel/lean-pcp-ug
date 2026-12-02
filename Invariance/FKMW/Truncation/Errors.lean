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
import Invariance.FKMW.Centering.Basic

/-!
# Truncation errors for centered Lipschitz tests

For a `C`-Lipschitz `ψ` with `ψ 0 = 0`, replacing `ψ` by its truncation at height `M` changes
the slice average and the Gaussian expectation of `ψ ∘ f` (resp. `ψ` of the harmonic
extension) by at most `(C²/M)` times the corresponding second moment
(`abs_avg_centeredAtZero_sub_avg_truncate_le`,
`abs_gaussianMeanP_centeredAtZero_sub_gaussianMeanP_truncate_le`).
-/

open Finset

namespace Invariance.FKMW
open Probability Slice

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}
/-- Truncation error on the slice side: for a `C`-Lipschitz `ψ` and `M > 0`, replacing the
centered test `ψ - ψ 0` by its truncation at height `M` changes the slice average of the test
applied to `f` by at most `(C²/M) · avg (f²)`. -/
lemma abs_avg_centeredAtZero_sub_avg_truncate_le
    {n r : ℕ} [DecidableEq (Fin n)]
    [Nonempty (Slice n r)]
    (f : Slice n r → ℝ) {C : NNReal} {ψ : ℝ → ℝ}
    (hψ : LipschitzWith C ψ) {M : ℝ} (hM : 0 < M) :
    |avg (fun S : Slice n r => centeredAtZero ψ (f S)) -
        avg (fun S : Slice n r => LipschitzTruncation.truncate M (centeredAtZero ψ) (f S))|
      ≤ ((C : ℝ) ^ 2 / M) * avg (fun S : Slice n r => (f S) ^ 2) := by
  classical
  set a : Slice n r → ℝ := fun S => centeredAtZero ψ (f S)
  set b : Slice n r → ℝ := fun S => LipschitzTruncation.truncate M (centeredAtZero ψ) (f S)
  have hcard_ne : (Fintype.card (Slice n r) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Slice n r) ≠ 0)
  have havg_sub : avg (fun S : Slice n r => a S - b S) = avg a - avg b := by
    -- `avg (a-b) = avg a - avg b`
    unfold avg
    field_simp [hcard_ne]
    simp only [Slice, Finset.sum_sub_distrib]
  have h1 :
      |avg a - avg b| ≤ avg (fun S : Slice n r => |a S - b S|) := by
    have h :=
      abs_avg_le_avg_abs (fun S : Slice n r => a S - b S)
    simpa [havg_sub] using h
  have h2 :
      avg (fun S : Slice n r =>
          |a S - b S|)
        ≤
        avg (fun S : Slice n r => ((C : ℝ) ^ 2 / M) * (f S) ^ 2) := by
    -- pointwise bound + average monotonicity
    refine avg_le_avg_of_forall_le (f := fun S : Slice n r => |a S - b S|)
      (g := fun S : Slice n r => ((C : ℝ) ^ 2 / M) * (f S) ^ 2) ?_
    intro S
    simpa [a, b, mul_assoc, mul_left_comm, mul_comm, pow_two] using
      (LipschitzTruncation.abs_centeredAtZero_sub_truncate_le_sq
        (C := C) (ψ := ψ) hψ (M := M) hM (f S))
  have h3 :
      avg (fun S : Slice n r => ((C : ℝ) ^ 2 / M) * (f S) ^ 2) =
        ((C : ℝ) ^ 2 / M) * avg (fun S : Slice n r => (f S) ^ 2) := by
    -- pull out the constant from the average
    simp only [avg, Slice, div_eq_mul_inv, mul_comm, mul_left_comm, Fintype.card_finset_len, Fintype.card_fin,
      Finset.mul_sum, mul_assoc]
  calc
    |avg a - avg b| ≤ avg (fun S : Slice n r => |a S - b S|) := h1
    _ ≤ avg (fun S : Slice n r => ((C : ℝ) ^ 2 / M) * (f S) ^ 2) := h2
    _ = ((C : ℝ) ^ 2 / M) * avg (fun S : Slice n r => (f S) ^ 2) := h3

/-- Truncation error on the Gaussian side: for a `C`-Lipschitz `ψ` and `M > 0`, replacing the
centered test `ψ - ψ 0` by its truncation at height `M` changes the `p`-biased Gaussian mean of
the test applied to the harmonic extension `Hf` by at most `(C²/M) · E_G[(Hf)²]`. -/
lemma abs_gaussianMeanP_centeredAtZero_sub_gaussianMeanP_truncate_le
    {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (p : ℝ)
    {C : NNReal} {ψ : ℝ → ℝ} (hψ : LipschitzWith C ψ)
    {M : ℝ} (hM : 0 < M) :
    |gaussianMeanP n p (fun x => centeredAtZero ψ (harmonicExtension f x)) -
        gaussianMeanP n p (fun x =>
          LipschitzTruncation.truncate M (centeredAtZero ψ) (harmonicExtension f x))|
      ≤ ((C : ℝ) ^ 2 / M) *
        gaussianMeanP n p (fun x => (harmonicExtension f x) ^ (2 : ℕ)) := by
  classical
  let μ : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have h_int_sq :
      MeasureTheory.Integrable
          (fun x : Fin n → ℝ =>
            (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) ^ (2 : ℕ))
          μ := by
    simpa [Gaussian.gaussianPi, μ] using
      (GaussianIntegrability.integrable_harmonicExtension_sq_affine_gaussianPi (n := n) (r := r) f p)
  have h_int_ψ0 :
      MeasureTheory.Integrable
          (fun x : Fin n → ℝ =>
            centeredAtZero ψ (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
          μ := by
    have := GaussianIntegrability.integrable_psi_harmonicExtension_affine_gaussianPi_of_lipschitz
      (n := n) (r := r) (f := f) (p := p) (ψ := centeredAtZero ψ) (K := C)
      (LipschitzWith.centeredAtZeroFn (C := C) (ψ := ψ) hψ)
    simpa [Gaussian.gaussianPi, μ] using this
  have h_int_tr :
      MeasureTheory.Integrable
          (fun x : Fin n → ℝ =>
            LipschitzTruncation.truncate M (centeredAtZero ψ)
              (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
          μ := by
    have hψ0 : LipschitzWith C (centeredAtZero ψ) :=
      LipschitzWith.centeredAtZeroFn (C := C) (ψ := ψ) hψ
    have htr : LipschitzWith C (LipschitzTruncation.truncate M (centeredAtZero ψ)) := by
      simpa using
        (LipschitzTruncation.LipschitzWith.truncate (ψ := centeredAtZero ψ) (C := C) hψ0 M)
    have := GaussianIntegrability.integrable_psi_harmonicExtension_affine_gaussianPi_of_lipschitz
      (n := n) (r := r) (f := f) (p := p)
      (ψ := LipschitzTruncation.truncate M (centeredAtZero ψ)) (K := C) htr
    simpa [Gaussian.gaussianPi, μ] using this
  -- bound `|∫ (F-G)|` by `∫ ((C^2/M) * z^2)`
  have hpoint :
      ∀ x : Fin n → ℝ,
        |centeredAtZero ψ (harmonicExtension f x) -
            LipschitzTruncation.truncate M (centeredAtZero ψ) (harmonicExtension f x)|
          ≤ ((C : ℝ) ^ 2 / M) * (harmonicExtension f x) ^ 2 := by
    intro x
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using
      (LipschitzTruncation.abs_centeredAtZero_sub_truncate_le_sq
        (C := C) (ψ := ψ) hψ (M := M) hM (harmonicExtension f x))
  -- Unfold `gaussianMeanP` and integrate the pointwise bound.
  simp only [gaussianMeanP, Gaussian.gaussianMean, ge_iff_le]
  have hdiff :
      |∫ x : Fin n → ℝ,
            (centeredAtZero ψ
                (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) -
              LipschitzTruncation.truncate M (centeredAtZero ψ)
                (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i))) ∂μ|
        ≤ ∫ x : Fin n → ℝ,
            ((C : ℝ) ^ 2 / M) *
              (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) ^ 2 ∂μ := by
      have h_int_diff : MeasureTheory.Integrable (fun x =>
          centeredAtZero ψ
            (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) -
          LipschitzTruncation.truncate M (centeredAtZero ψ)
            (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i))) μ :=
        h_int_ψ0.sub h_int_tr
      have h_int_abs :
          MeasureTheory.Integrable
            (fun x : Fin n → ℝ =>
              |centeredAtZero ψ
                    (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) -
                  LipschitzTruncation.truncate M (centeredAtZero ψ)
                    (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i))|)
            μ := by
        simpa [Real.norm_eq_abs] using h_int_diff.norm
      have h_int_rhs :
          MeasureTheory.Integrable
            (fun x : Fin n → ℝ =>
              ((C : ℝ) ^ 2 / M) *
                (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) ^ 2)
            μ := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (h_int_sq.const_mul ((C : ℝ) ^ 2 / M))
      calc
        |∫ x : Fin n → ℝ,
            (centeredAtZero ψ
                (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) -
              LipschitzTruncation.truncate M (centeredAtZero ψ)
                (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i))) ∂μ|
            ≤ ∫ x : Fin n → ℝ,
                  |centeredAtZero ψ
                      (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) -
                    LipschitzTruncation.truncate M (centeredAtZero ψ)
                      (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i))| ∂μ := by
                exact MeasureTheory.abs_integral_le_integral_abs (μ := μ)
        _ ≤ ∫ x : Fin n → ℝ,
              ((C : ℝ) ^ 2 / M) *
                (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) ^ 2 ∂μ := by
              refine MeasureTheory.integral_mono h_int_abs h_int_rhs ?_
              intro x
              -- apply pointwise bound at the affine point
              simpa using hpoint (fun i => p + Real.sqrt (p * (1 - p)) * x i)

  -- Rewrite `|∫F - ∫G|` as `|∫(F-G)|` and pull out the constant.
  have hsub :
      (∫ x : Fin n → ℝ,
          centeredAtZero ψ (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) ∂μ) -
        (∫ x : Fin n → ℝ,
          LipschitzTruncation.truncate M (centeredAtZero ψ)
            (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) ∂μ)
        =
        ∫ x : Fin n → ℝ,
          (centeredAtZero ψ
              (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) -
            LipschitzTruncation.truncate M (centeredAtZero ψ)
              (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i))) ∂μ := by
    simpa using (MeasureTheory.integral_sub h_int_ψ0 h_int_tr).symm
  have hconst :
      (∫ x : Fin n → ℝ,
          ((C : ℝ) ^ 2 / M) *
            (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) ^ 2 ∂μ)
        =
        ((C : ℝ) ^ 2 / M) *
          (∫ x : Fin n → ℝ,
            (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) ^ 2 ∂μ) := by
    simpa [mul_assoc] using
      (MeasureTheory.integral_const_mul ((C : ℝ) ^ 2 / M)
        (fun x : Fin n → ℝ =>
          (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) ^ 2))
  have :
      |(∫ x : Fin n → ℝ,
          centeredAtZero ψ (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) ∂μ) -
        (∫ x : Fin n → ℝ,
          LipschitzTruncation.truncate M (centeredAtZero ψ)
            (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) ∂μ)|
        ≤ ((C : ℝ) ^ 2 / M) *
          (∫ x : Fin n → ℝ,
            (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) ^ 2 ∂μ) := by
    calc
      |(∫ x : Fin n → ℝ,
          centeredAtZero ψ (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) ∂μ) -
        (∫ x : Fin n → ℝ,
          LipschitzTruncation.truncate M (centeredAtZero ψ)
            (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) ∂μ)|
          = |∫ x : Fin n → ℝ,
              (centeredAtZero ψ
                  (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) -
                LipschitzTruncation.truncate M (centeredAtZero ψ)
                  (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i))) ∂μ| := by
              simp only [hsub]
      _ ≤ ∫ x : Fin n → ℝ,
            ((C : ℝ) ^ 2 / M) *
              (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) ^ 2 ∂μ := hdiff
      _ = ((C : ℝ) ^ 2 / M) *
          (∫ x : Fin n → ℝ,
            (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) ^ 2 ∂μ) := by
            simp only [hconst]
  simpa using this

end Invariance.FKMW
