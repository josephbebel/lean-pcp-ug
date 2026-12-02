import Slice.Dictator.Defs
import Slice.Fourier
import Slice.Fourier.Monomial.Indicator
import Slice.Johnson.Spectrum
import Slice.Harmonic.Polynomial.OperatorSurjective
import Slice.Harmonic.Polynomial.Dimension
import Slice.PermAction
import Slice.YoungBasis.TopSet
import Slice.YoungBasis.TopSetBallot
import Gaussian.CDF.Continuous
import Gaussian.CDF.ContDiff
import Gaussian.CDF.Derivatives
import Gaussian.CDF.Interval
import Gaussian.CDF.LinearBound
import Gaussian.CDF.Lipschitz
import Gaussian.CDF.Measurability
import Gaussian.CDF.Monotone
import Gaussian.CDF.Neg
import Gaussian.CDF.Quantile
import Gaussian.CDF.Surjective
import Gaussian.CDF.Zero
import Gaussian.Bivariate.GCI.Continuous
import Gaussian.Bivariate.GCI.Gap
import Gaussian.Bivariate.Coupling.Alternative
import Gaussian.Bivariate.Coupling.CharFun
import Gaussian.Bivariate.Coupling.SwapInvariant
import Gaussian.Bivariate.Arithmetic
import Gaussian.Bivariate.Basic
import Gaussian.Bivariate.BoundaryCorrelation
import Gaussian.Bivariate.BoundaryNull
import Gaussian.Bivariate.CDFContinuity
import Gaussian.Bivariate.CenteredHalfspace
import Gaussian.Bivariate.ConditionalCDF
import Gaussian.Bivariate.ConditionalStdDev
import Gaussian.Bivariate.GCI.Basic
import Gaussian.Bivariate.Coupling.Basic
import Gaussian.Bivariate.Decomposition
import Gaussian.Bivariate.Interval
import Gaussian.Bivariate.LinearForm
import Gaussian.Bivariate.LogConcavity
import Gaussian.Bivariate.Marginal
import Gaussian.Bivariate.MarginalBound
import Gaussian.Bivariate.Moments
import Gaussian.Bivariate.Coupling.Matrix
import Gaussian.Bivariate.Plackett.Monotonicity
import Gaussian.Bivariate.Density.Differentiability
import Gaussian.Bivariate.Density.PartialDerivatives
import Gaussian.Bivariate.Plackett.PDE
import Gaussian.Bivariate.Density.QuadraticForm
import Gaussian.Bivariate.Density.AsymptoticDecay
import Gaussian.Bivariate.Density.PolynomialBounds
import Gaussian.Bivariate.Density.DerivativeBounds
import Gaussian.Bivariate.Plackett.Coupling
import Gaussian.Bivariate.Density.HasPDF
import Gaussian.Bivariate.Plackett.CDFIntegral
import Gaussian.Bivariate.Density.DerivativeIntegrand
import Gaussian.Bivariate.Density.IntegrabilityOnIic
import Gaussian.Bivariate.Plackett.FTC
import Gaussian.Bivariate.Density.DifferentiabilityRho
import Gaussian.Bivariate.Density.Schwarz
import Gaussian.Bivariate.Plackett.CornerValue
import Gaussian.Bivariate.Plackett.MixedPartialHelpers
import Gaussian.Bivariate.Plackett.XDerivIntegral
import Gaussian.Bivariate.Plackett.MixedPartialBound
import Gaussian.Bivariate.Plackett.InnerIntegralDeriv
import Gaussian.Bivariate.Density.XDerivativeBounds
import Gaussian.Bivariate.Plackett.OuterIntegralHelpers
import Gaussian.Bivariate.Plackett.OuterIntegralDeriv
import Gaussian.Bivariate.Plackett.Formula
import Gaussian.Bivariate.GCI.PlackettGap
import Gaussian.Bivariate.Product
import Gaussian.Bivariate.Density.PDF
import Gaussian.Bivariate.Density.PDFProperties
import Gaussian.Bivariate.Properties
import Gaussian.Bivariate.Symmetric
import Gaussian.Bivariate.Zero
import Gaussian.Bivariate.ZeroRectangle
import Gaussian.Hermite.Arithmetic
import Gaussian.Hermite.BaseCase
import Gaussian.Hermite.Expansion.BorellPoincare
import Gaussian.Hermite.Expansion.CoefficientBound
import Gaussian.Hermite.Expansion.Completeness
import Gaussian.Hermite.ComposedGrowth
import Gaussian.Hermite.ComposedIntegrable
import Gaussian.Hermite.CorrelatedExpectation
import Gaussian.Hermite.Expansion.CorrelatedParseval
import Gaussian.Hermite.Derivative
import Gaussian.Hermite.Expansion.DerivativeCoeff
import Gaussian.Hermite.GrowthForIBP
import Gaussian.Hermite.Integrable
import Gaussian.Hermite.Integral
import Gaussian.Hermite.IntegralComposedBound
import Gaussian.Hermite.IntegralZero
import Gaussian.Hermite.Expansion.LinearApproxCoeff
import Gaussian.Hermite.LowDegree.Bounds
import Gaussian.Hermite.LowDegree.Projection
import Gaussian.Hermite.LowDegree.Noise
import Gaussian.Hermite.Expansion.TruncationBounds
import Gaussian.Hermite.Expansion.CoeffMassBounds
import Gaussian.Hermite.Expansion.NoiseStabilityDeficit
import Gaussian.Hermite.Expansion.DeficitBounds
import Gaussian.Hermite.LowDegree.FromDeficit
import Gaussian.Hermite.Multi
import Gaussian.Hermite.Multi.Level1Projection
import Gaussian.Hermite.Multivariate
import Gaussian.Hermite.NoiseOp
import Gaussian.Hermite.NoiseOpEigenfunction
import Gaussian.Hermite.Normalized
import Gaussian.Hermite.Orthogonal
import Gaussian.Hermite.Expansion.Parseval
import Gaussian.Hermite.PolynomialBound
import Gaussian.Hermite.ProductGrowth
import Slice.Influence.Coordinate
import Slice.Harmonic.Extension.Defs
import Slice.Harmonic.JohnsonEigenvalue
import Slice.Harmonic.FallingFactorialApprox
import Boolean.Cube.L2
import Boolean.Cube.Character
import Slice.Harmonic.PairChoice.Core
import Slice.Harmonic.PairChoice.SliceMoments
import Slice.Harmonic.PairChoice.CubeMoments
import Slice.Harmonic.MeasureComparison
import Slice.Harmonic.Extension.Shift
import Slice.CondCard
import Slice.Harmonic.CharacterNorm.CorrectionFactor

/-!
# Error term for slice norms of cube characters

Defines `cubeCharacterSqSliceErrorTerm n r d` and restates the explicit bound of
`avg_cubeCharacter_sq_slice_near_one_explicit` with it: for `p = r/n` and `|S| = d`, the slice
average of `ω_S²` lies within this error of `1` (`avg_cubeCharacter_sq_slice_near_one` and its
one-sided forms). The same bounds hold for the harmonic extension of `ω_S` restricted to the
slice, whose slice average of squares agrees with that of `ω_S`. The file also records the
expansion `‖ω_S - g‖² = 1 + ‖g‖² - 2⟨ω_S, g⟩` in `L²(μ_p)` (`cubeL2Sq_cubeCharacter_sub_eq`).
-/

open Finset

namespace Slice
open Probability Boolean

open BigOperators Real MeasureTheory Slice.Fourier

/-- Error term controlling the deviation of the slice `L²` norm of a cube character from `1`:
with `a = d²/r + d²/(n-r) + (d²/r)(d²/(n-r))` and `b = 2d²/n`, it is `a + b + a b`.

It is the bound produced by the hypergeometric computation in
`avg_cubeCharacter_sq_slice_near_one_explicit`, used in the character-invariance and
harmonic-projection estimates. -/
noncomputable def cubeCharacterSqSliceErrorTerm (n r d : ℕ) : ℝ :=
  ((d : ℝ) ^ 2 / r) + ((d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ)) +
    ((d : ℝ) ^ 2 / r) * ((d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ)) +
      (2 * (d : ℝ) ^ 2 / n) +
        (((d : ℝ) ^ 2 / r) + ((d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ)) +
            ((d : ℝ) ^ 2 / r) * ((d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ))) *
          (2 * (d : ℝ) ^ 2 / n)

/-- For `p = r/n`, `|S| = d`, `d² ≤ min(r, n - r)` and `d²/n ≤ 1/2`, the slice average of the
squared `p`-biased cube character satisfies
`|avg ω_S² - 1| ≤ cubeCharacterSqSliceErrorTerm n r d`. -/
lemma avg_cubeCharacter_sq_slice_near_one {n r d : ℕ} [DecidableEq (Fin n)]
    (hn : 0 < n) (hrn : r ≤ n) (hd : d ≤ r) (hd' : d ≤ n - r)
    (hr : 0 < r) (hnr : 0 < n - r)
    (hd_sq_r : d ^ 2 ≤ r) (hd_sq_nr : d ^ 2 ≤ n - r) (hd_sq_n : d ^ 2 ≤ n)
    (hε_small : (d : ℝ) ^ 2 / n ≤ 1/2)
    (p : ℝ) (hp : p = r / n)
    (S : Finset (Fin n)) (hS : S.card = d) :
    |avg (fun T : Slice n r => (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2) - 1|
      ≤ cubeCharacterSqSliceErrorTerm n r d := by
  simpa [cubeCharacterSqSliceErrorTerm] using
    (avg_cubeCharacter_sq_slice_near_one_explicit (n := n) (r := r) (d := d) (hn := hn) (hrn := hrn)
      (hd := hd) (hd' := hd') (hr := hr) (hnr := hnr) (hd_sq_r := hd_sq_r) (hd_sq_nr := hd_sq_nr)
      (hd_sq_n := hd_sq_n) (hε_small := hε_small) (p := p) (hp := hp) (S := S) (hS := hS))

lemma avg_cubeCharacter_sq_slice_le_one_add_error {n r d : ℕ} [DecidableEq (Fin n)]
    (hn : 0 < n) (hrn : r ≤ n) (hd : d ≤ r) (hd' : d ≤ n - r)
    (hr : 0 < r) (hnr : 0 < n - r)
    (hd_sq_r : d ^ 2 ≤ r) (hd_sq_nr : d ^ 2 ≤ n - r) (hd_sq_n : d ^ 2 ≤ n)
    (hε_small : (d : ℝ) ^ 2 / n ≤ 1/2)
    (p : ℝ) (hp : p = r / n)
    (S : Finset (Fin n)) (hS : S.card = d) :
    avg (fun T : Slice n r => (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2)
      ≤ 1 + cubeCharacterSqSliceErrorTerm n r d := by
  have h :=
    avg_cubeCharacter_sq_slice_near_one (n := n) (r := r) (d := d) (hn := hn) (hrn := hrn) (hd := hd)
      (hd' := hd') (hr := hr) (hnr := hnr) (hd_sq_r := hd_sq_r) (hd_sq_nr := hd_sq_nr) (hd_sq_n := hd_sq_n)
      (hε_small := hε_small) (p := p) (hp := hp) (S := S) (hS := hS)
  have h' :
      avg (fun T : Slice n r => (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2) - 1
        ≤ cubeCharacterSqSliceErrorTerm n r d := by
    exact (abs_sub_le_iff.mp h).1
  have :
      avg (fun T : Slice n r => (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2)
        ≤ cubeCharacterSqSliceErrorTerm n r d + 1 := by
    exact (sub_le_iff_le_add).1 h'
  simp [add_comm] at this
  exact this

lemma one_sub_error_le_avg_cubeCharacter_sq_slice {n r d : ℕ} [DecidableEq (Fin n)]
    (hn : 0 < n) (hrn : r ≤ n) (hd : d ≤ r) (hd' : d ≤ n - r)
    (hr : 0 < r) (hnr : 0 < n - r)
    (hd_sq_r : d ^ 2 ≤ r) (hd_sq_nr : d ^ 2 ≤ n - r) (hd_sq_n : d ^ 2 ≤ n)
    (hε_small : (d : ℝ) ^ 2 / n ≤ 1/2)
    (p : ℝ) (hp : p = r / n)
    (S : Finset (Fin n)) (hS : S.card = d) :
    1 - cubeCharacterSqSliceErrorTerm n r d
      ≤ avg (fun T : Slice n r => (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2) := by
  have h :=
    avg_cubeCharacter_sq_slice_near_one (n := n) (r := r) (d := d) (hn := hn) (hrn := hrn) (hd := hd)
      (hd' := hd') (hr := hr) (hnr := hnr) (hd_sq_r := hd_sq_r) (hd_sq_nr := hd_sq_nr) (hd_sq_n := hd_sq_n)
      (hε_small := hε_small) (p := p) (hp := hp) (S := S) (hS := hS)
  have h' :
      1 - avg (fun T : Slice n r => (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2)
        ≤ cubeCharacterSqSliceErrorTerm n r d := by
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using (abs_sub_le_iff.mp h).2
  have :
      1 ≤ cubeCharacterSqSliceErrorTerm n r d +
          avg (fun T : Slice n r => (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2) := by
    exact (sub_le_iff_le_add).1 h'
  -- `1 ≤ E + a` gives `1 - E ≤ a`.
  have :
      1 - cubeCharacterSqSliceErrorTerm n r d
        ≤ avg (fun T : Slice n r => (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2) := by
    exact (sub_le_iff_le_add).2 (by simpa [add_comm, add_left_comm, add_assoc] using this)
  exact this

/-- `‖ω_S - g‖² = 1 + ‖g‖² - 2⟨ω_S, g⟩` in `L²(μ_p)`, for `0 < p < 1`, since `‖ω_S‖² = 1`. -/
lemma cubeL2Sq_cubeCharacter_sub_eq {n : ℕ} {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (S : Finset (Fin n)) (g : (Fin n → Bool) → ℝ) :
    cubeL2Sq n p (fun x => Boolean.MultilinearPoly.cubeCharacter n p S x - g x) =
      1 + cubeL2Sq n p g - 2 * ⟪Boolean.MultilinearPoly.cubeCharacter n p S, g⟫cube[n,p] := by
  have hsub := Boolean.MultilinearPoly.cubeL2Sq_sub_eq (n := n) (p := p) (f := Boolean.MultilinearPoly.cubeCharacter n p S) (g := g)
  have hω : cubeL2Sq n p (Boolean.MultilinearPoly.cubeCharacter n p S) = 1 := by
    exact Boolean.MultilinearPoly.cubeL2Sq_cubeCharacter n p hp_pos hp_lt_one S
  simpa [hω, add_assoc, add_left_comm, add_comm, sub_eq_add_neg, mul_assoc] using hsub

lemma avg_harmonicExtension_cubeCharacter_sq_slice_le_one_add_error {n r d : ℕ}
    (hn : 0 < n) (hrn : r ≤ n) (hd : d ≤ r) (hd' : d ≤ n - r)
    (hr : 0 < r) (hnr : 0 < n - r)
    (hd_sq_r : d ^ 2 ≤ r) (hd_sq_nr : d ^ 2 ≤ n - r) (hd_sq_n : d ^ 2 ≤ n)
    (hε_small : (d : ℝ) ^ 2 / n ≤ 1/2)
    (p : ℝ) (hp : p = r / n)
    (S : Finset (Fin n)) (hS : S.card = d) :
    let ω_S := Boolean.MultilinearPoly.cubeCharacter n p S
    let ω_S_slice : Slice n r → ℝ := fun T => ω_S (fun i => i ∈ T.1)
    let ω_S_harmonic := harmonicExtension ω_S_slice
    avg (fun T : Slice n r => (ω_S_harmonic (fun i => if i ∈ T.1 then 1 else 0)) ^ 2)
      ≤ 1 + cubeCharacterSqSliceErrorTerm n r d := by
  intro ω_S ω_S_slice ω_S_harmonic
  classical
  have hEq :
      avg (fun T : Slice n r => (ω_S_harmonic (fun i => if i ∈ T.1 then 1 else 0)) ^ 2)
        =
        avg (fun T : Slice n r => (ω_S_slice T) ^ 2) := by
    simpa [ω_S_harmonic] using (Boolean.MultilinearPoly.avg_harmonicExtension_sq_on_slice_eq (n := n) (r := r) (f := ω_S_slice))
  have hChar :
      avg (fun T : Slice n r => (ω_S_slice T) ^ 2) ≤ 1 + cubeCharacterSqSliceErrorTerm n r d := by
    have h :=
      avg_cubeCharacter_sq_slice_le_one_add_error (n := n) (r := r) (d := d) (hn := hn) (hrn := hrn)
        (hd := hd) (hd' := hd') (hr := hr) (hnr := hnr) (hd_sq_r := hd_sq_r) (hd_sq_nr := hd_sq_nr)
        (hd_sq_n := hd_sq_n) (hε_small := hε_small) (p := p) (hp := hp) (S := S) (hS := hS)
    simpa [ω_S_slice, ω_S, add_comm, add_left_comm, add_assoc] using h
  simpa [hEq] using hChar

lemma one_sub_error_le_avg_harmonicExtension_cubeCharacter_sq_slice {n r d : ℕ}
    (hn : 0 < n) (hrn : r ≤ n) (hd : d ≤ r) (hd' : d ≤ n - r)
    (hr : 0 < r) (hnr : 0 < n - r)
    (hd_sq_r : d ^ 2 ≤ r) (hd_sq_nr : d ^ 2 ≤ n - r) (hd_sq_n : d ^ 2 ≤ n)
    (hε_small : (d : ℝ) ^ 2 / n ≤ 1/2)
    (p : ℝ) (hp : p = r / n)
    (S : Finset (Fin n)) (hS : S.card = d) :
    let ω_S := Boolean.MultilinearPoly.cubeCharacter n p S
    let ω_S_slice : Slice n r → ℝ := fun T => ω_S (fun i => i ∈ T.1)
    let ω_S_harmonic := harmonicExtension ω_S_slice
    1 - cubeCharacterSqSliceErrorTerm n r d
      ≤ avg (fun T : Slice n r => (ω_S_harmonic (fun i => if i ∈ T.1 then 1 else 0)) ^ 2) := by
  intro ω_S ω_S_slice ω_S_harmonic
  classical
  have hEq :
      avg (fun T : Slice n r => (ω_S_harmonic (fun i => if i ∈ T.1 then 1 else 0)) ^ 2)
        =
        avg (fun T : Slice n r => (ω_S_slice T) ^ 2) := by
    simpa [ω_S_harmonic] using (Boolean.MultilinearPoly.avg_harmonicExtension_sq_on_slice_eq (n := n) (r := r) (f := ω_S_slice))
  have hChar :
      1 - cubeCharacterSqSliceErrorTerm n r d ≤ avg (fun T : Slice n r => (ω_S_slice T) ^ 2) := by
    have h :=
      one_sub_error_le_avg_cubeCharacter_sq_slice (n := n) (r := r) (d := d) (hn := hn) (hrn := hrn)
        (hd := hd) (hd' := hd') (hr := hr) (hnr := hnr) (hd_sq_r := hd_sq_r) (hd_sq_nr := hd_sq_nr)
        (hd_sq_n := hd_sq_n) (hε_small := hε_small) (p := p) (hp := hp) (S := S) (hS := hS)
    simpa [ω_S_slice, ω_S] using h
  simpa [hEq] using hChar

/-- The two-sided bound of `avg_cubeCharacter_sq_slice_near_one` for the harmonic extension of
`ω_S` restricted to the slice: its slice average of squares is within
`cubeCharacterSqSliceErrorTerm n r d` of `1`. -/
lemma abs_avg_harmonicExtension_cubeCharacter_sq_slice_sub_one_le_error {n r d : ℕ}
    (hn : 0 < n) (hrn : r ≤ n) (hd : d ≤ r) (hd' : d ≤ n - r)
    (hr : 0 < r) (hnr : 0 < n - r)
    (hd_sq_r : d ^ 2 ≤ r) (hd_sq_nr : d ^ 2 ≤ n - r) (hd_sq_n : d ^ 2 ≤ n)
    (hε_small : (d : ℝ) ^ 2 / n ≤ 1/2)
    (p : ℝ) (hp : p = r / n)
    (S : Finset (Fin n)) (hS : S.card = d) :
    let ω_S := Boolean.MultilinearPoly.cubeCharacter n p S
    let ω_S_slice : Slice n r → ℝ := fun T => ω_S (fun i => i ∈ T.1)
    let ω_S_harmonic := harmonicExtension ω_S_slice
    |avg (fun T : Slice n r => (ω_S_harmonic (fun i => if i ∈ T.1 then 1 else 0)) ^ 2) - 1|
      ≤ cubeCharacterSqSliceErrorTerm n r d := by
  intro ω_S ω_S_slice ω_S_harmonic
  classical
  have hEq :
      avg (fun T : Slice n r => (ω_S_harmonic (fun i => if i ∈ T.1 then 1 else 0)) ^ 2)
        =
        avg (fun T : Slice n r => (ω_S (fun i => i ∈ T.1)) ^ 2) := by
    have := Boolean.MultilinearPoly.avg_harmonicExtension_sq_on_slice_eq (n := n) (r := r) (f := ω_S_slice)
    simpa [ω_S_harmonic, ω_S_slice] using this
  have h :=
    avg_cubeCharacter_sq_slice_near_one (n := n) (r := r) (d := d) (hn := hn) (hrn := hrn) (hd := hd)
      (hd' := hd') (hr := hr) (hnr := hnr) (hd_sq_r := hd_sq_r) (hd_sq_nr := hd_sq_nr)
      (hd_sq_n := hd_sq_n) (hε_small := hε_small) (p := p) (hp := hp) (S := S) (hS := hS)
  calc
    |avg (fun T : Slice n r => (ω_S_harmonic (fun i => if i ∈ T.1 then 1 else 0)) ^ 2) - 1|
        = |avg (fun T : Slice n r => (ω_S (fun i => i ∈ T.1)) ^ 2) - 1| := by
            rw [hEq]
    _ ≤ cubeCharacterSqSliceErrorTerm n r d := h

end Slice
