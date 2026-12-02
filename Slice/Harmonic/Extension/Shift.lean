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
import Slice.Harmonic.MeasureComparison
import Slice.CondCard
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Fourier.BoundedContinuousFunctionChar
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Logic.Basic
open Finset

/-!
# Shift invariance of harmonic extensions

Shift identities for the harmonic extension, with the telescoping argument that compares
evaluations after changing coordinates one at a time. The main result,
`harmonicExtension_shift_invariant`, is that the harmonic extension `F` of any slice function
satisfies `F(x + c·1) = F(x)` for every constant `c`, because `t ↦ F(x + t·1)` has derivative
`∑_k D_k F(x + t·1) = 0`.

## References

- Filmus, Kindler, Mossel, Wimmer (FKMW): "Invariance Principle on the Slice" (CCC 2016)
-/

namespace Slice

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}

namespace MultilinearPoly
open Boolean

/-! ### Harmonic Functions and Coordinate Differences -/

/-- For multilinear F, shifting coordinate i by any amount s gives:
    F(update y i (y_i + s)) - F(y) = s * (F(update y i 1) - F(update y i 0))

This is because F(update y i t) = (1-t)*F(update y i 0) + t*F(update y i 1),
so the difference depends linearly on the shift amount. -/
lemma harmonicExtension_shift_single {n r : ℕ} (f : Slice n r → ℝ)
    (y : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    harmonicExtension f (Function.update y i (y i + s)) - harmonicExtension f y =
    s * (harmonicExtension f (Function.update y i 1) -
         harmonicExtension f (Function.update y i 0)) := by
  set F := harmonicExtension f
  have h1 : F (Function.update y i (y i + s)) =
      (1 - (y i + s)) * F (Function.update y i 0) + (y i + s) * F (Function.update y i 1) :=
    harmonicExtension_multilinear' f i y (y i + s)
  have h2 : F y = F (Function.update y i (y i)) := by simp
  have h3 : F (Function.update y i (y i)) =
      (1 - y i) * F (Function.update y i 0) + y i * F (Function.update y i 1) :=
    harmonicExtension_multilinear' f i y (y i)
  calc F (Function.update y i (y i + s)) - F y
    = (1 - (y i + s)) * F (Function.update y i 0) + (y i + s) * F (Function.update y i 1) -
      ((1 - y i) * F (Function.update y i 0) + y i * F (Function.update y i 1)) := by rw [h1, h2, h3]
    _ = s * (F (Function.update y i 1) - F (Function.update y i 0)) := by ring

/-- Corollary: shifting coordinate i by 1 gives exactly D_i(y). -/
lemma harmonicExtension_shift_one {n r : ℕ} (f : Slice n r → ℝ)
    (y : Fin n → ℝ) (i : Fin n) :
    harmonicExtension f (Function.update y i (y i + 1)) - harmonicExtension f y =
    harmonicExtension f (Function.update y i 1) -
    harmonicExtension f (Function.update y i 0) := by
  have h := harmonicExtension_shift_single f y i 1
  simp only [one_mul] at h
  exact h

/-- The sum of partial derivatives at any shifted point is zero.
    This is just harmonicExtension_harmonic applied at y + t·1. -/
lemma harmonicExtension_harmonic_shifted {n r : ℕ} (f : Slice n r → ℝ)
    (x : Fin n → ℝ) (t : ℝ) :
    ∑ i : Fin n, (harmonicExtension f (Function.update (fun j => x j + t) i 1) -
                  harmonicExtension f (Function.update (fun j => x j + t) i 0)) = 0 :=
  harmonicExtension_harmonic f (fun j => x j + t)

/-- The discrete partial derivative D_i(y) is independent of y_i.

D_i(y) := F(update y i 1) - F(update y i 0) does not depend on y_i, since
`update (update y i a) i t = update y i t`. -/
lemma harmonicExtension_partial_indep_coord {n r : ℕ} (f : Slice n r → ℝ)
    (y : Fin n → ℝ) (i : Fin n) (a : ℝ) :
    harmonicExtension f (Function.update (Function.update y i a) i 1) -
    harmonicExtension f (Function.update (Function.update y i a) i 0) =
    harmonicExtension f (Function.update y i 1) -
    harmonicExtension f (Function.update y i 0) := by
  simp only [Function.update_idem]

/-- Intermediate point for telescoping: z^k has first k coordinates shifted by 1.
z^k_j = x_j + 1 for j < k, and z^k_j = x_j for j ≥ k.
So z^0 = x and z^n = x + 1. -/
def intermediatePoint (x : Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  fun j => if (j : ℕ) < k then x j + 1 else x j

/-- z^0 = x -/
lemma intermediatePoint_zero (x : Fin n → ℝ) :
    intermediatePoint x 0 = x := by
  ext j; simp [intermediatePoint]

/-- z^n = x + 1 (when k ≥ n) -/
lemma intermediatePoint_large (x : Fin n → ℝ) (k : ℕ) (hk : n ≤ k) :
    intermediatePoint x k = fun i => x i + 1 := by
  ext j
  simp only [intermediatePoint]
  have hj : (j : ℕ) < k := Nat.lt_of_lt_of_le j.isLt hk
  simp [hj]

/-- z^{k+1} differs from z^k only at coordinate k: z^{k+1}_k = x_k + 1, z^k_k = x_k -/
lemma intermediatePoint_step (x : Fin n → ℝ) (k : Fin n) :
    intermediatePoint x (k + 1) =
    Function.update (intermediatePoint x k) k (x k + 1) := by
  ext j
  simp only [intermediatePoint, Function.update]
  by_cases hj : j = k
  · -- j = k: LHS has (j : ℕ) < k + 1, RHS updates to x k + 1
    subst hj
    simp only [Nat.lt_add_one_iff, le_refl, ↓reduceIte, dite_true]
  · -- j ≠ k: update doesn't change j, compare the conditionals
    have hne : (j : ℕ) ≠ (k : ℕ) := fun h => hj (Fin.ext h)
    simp only [hj, dite_false]
    by_cases hjk : (j : ℕ) < (k : ℕ)
    · -- j < k, so j < k + 1
      have h1 : (j : ℕ) < (k : ℕ) + 1 := Nat.lt_add_one_of_lt hjk
      simp only [h1, hjk, ↓reduceIte]
    · -- j > k, so j ≥ k + 1
      have h1 : ¬((j : ℕ) < (k : ℕ) + 1) := by omega
      simp only [h1, hjk, ↓reduceIte]

/-- The value at coordinate k in z^k is x_k (not shifted) -/
lemma intermediatePoint_at_k (x : Fin n → ℝ) (k : Fin n) :
    intermediatePoint x k k = x k := by
  simp only [intermediatePoint, Nat.lt_irrefl, ↓reduceIte]

/-- F(z^{k+1}) - F(z^k) = D_k(z^k) where D_k(y) = F(update y k 1) - F(update y k 0) -/
lemma harmonicExtension_telescoping_step {n r : ℕ} (f : Slice n r → ℝ)
    (x : Fin n → ℝ) (k : Fin n) :
    harmonicExtension f (intermediatePoint x (k + 1)) -
    harmonicExtension f (intermediatePoint x k) =
    harmonicExtension f (Function.update (intermediatePoint x k) k 1) -
    harmonicExtension f (Function.update (intermediatePoint x k) k 0) := by
  rw [intermediatePoint_step]
  -- With z = intermediatePoint x k and z_k = x_k, multilinearity gives
  -- F(update z k (x_k + 1)) - F(z) = ((x_k + 1) - x_k)(F(update z k 1) - F(update z k 0)).
  set z := intermediatePoint x k with hz
  have hz_k : z k = x k := intermediatePoint_at_k x k
  -- Use multilinearity: F(update z k t) = (1-t)F(update z k 0) + t·F(update z k 1)
  have h1 : harmonicExtension f (Function.update z k (x k + 1)) =
      (1 - (x k + 1)) * harmonicExtension f (Function.update z k 0) +
      (x k + 1) * harmonicExtension f (Function.update z k 1) :=
    harmonicExtension_multilinear' f k z (x k + 1)
  have h2 : z = Function.update z k (z k) := (Function.update_eq_self k z).symm
  have h3 : harmonicExtension f z =
      (1 - z k) * harmonicExtension f (Function.update z k 0) +
      z k * harmonicExtension f (Function.update z k 1) := by
    conv_lhs => rw [h2]
    exact harmonicExtension_multilinear' f k z (z k)
  rw [h1, h3, hz_k]
  ring

/-! ### Univariate Analysis of Harmonic Extensions

For a harmonic multilinear function F, the function g(t) = F(x + t·1) is constant,
because g'(t) = ∑_k D_k(x + t·1) = 0 by harmonicity. -/

/-- The univariate function g(t) = F(x + t·1) for harmonic extension F.
This is used to show shift invariance: g is constant because its derivative is 0. -/
noncomputable def harmonicExtension_univariate {n r : ℕ} (f : Slice n r → ℝ) (x : Fin n → ℝ) : ℝ → ℝ :=
  fun t => harmonicExtension f (fun i => x i + t)

/-- Intermediate point for general h-shift: z^k has first k coordinates shifted by h.
z^k_j = y_j + h for j < k, and z^k_j = y_j for j ≥ k.
So z^0 = y and z^n = y + h·1. -/
def intermediatePointGen (y : Fin n → ℝ) (h : ℝ) (k : ℕ) : Fin n → ℝ :=
  fun j => if (j : ℕ) < k then y j + h else y j

/-- z^0 = y -/
lemma intermediatePointGen_zero (y : Fin n → ℝ) (h : ℝ) :
    intermediatePointGen y h 0 = y := by
  ext j; simp [intermediatePointGen]

/-- z^n = y + h·1 (when k ≥ n) -/
lemma intermediatePointGen_large (y : Fin n → ℝ) (h : ℝ) (k : ℕ) (hk : n ≤ k) :
    intermediatePointGen y h k = fun i => y i + h := by
  ext j
  simp only [intermediatePointGen]
  have hj : (j : ℕ) < k := Nat.lt_of_lt_of_le j.isLt hk
  simp [hj]

/-- The value at coordinate k in z^k is y_k (not shifted) -/
lemma intermediatePointGen_at_k (y : Fin n → ℝ) (h : ℝ) (k : Fin n) :
    intermediatePointGen y h k k = y k := by
  simp only [intermediatePointGen, Nat.lt_irrefl, ↓reduceIte]

/-- At h = 0, intermediatePointGen y 0 k = y for all k. -/
lemma intermediatePointGen_at_zero (y : Fin n → ℝ) (k : ℕ) :
    intermediatePointGen y 0 k = y := by
  ext j
  simp only [intermediatePointGen]
  split_ifs <;> ring

/-- Each coordinate of `intermediatePointGen y h k` differs from that of `y` by at most `|h|`. -/
lemma intermediatePointGen_dist_le {n : ℕ} (y : Fin n → ℝ) (h : ℝ) (k : ℕ) (j : Fin n) :
    |intermediatePointGen y h k j - y j| ≤ |h| := by
  simp only [intermediatePointGen]
  split_ifs with hjk
  · simp
  · simp

/-- The partial derivative D_k at a point y equals D_k at intermediatePointGen y 0 k. -/
lemma partialDeriv_at_intermediatePointGen_zero {n r : ℕ} (f : Slice n r → ℝ) (y : Fin n → ℝ) (k : Fin n) :
    harmonicExtension f (Function.update (intermediatePointGen y 0 k) k 1) -
    harmonicExtension f (Function.update (intermediatePointGen y 0 k) k 0) =
    harmonicExtension f (Function.update y k 1) - harmonicExtension f (Function.update y k 0) := by
  rw [intermediatePointGen_at_zero]

/-- The map h ↦ intermediatePointGen y h k is continuous. -/
lemma continuous_intermediatePointGen_h {n : ℕ} (y : Fin n → ℝ) (k : ℕ) :
    Continuous (fun h : ℝ => intermediatePointGen y h k) := by
  apply continuous_pi
  intro j
  simp only [intermediatePointGen]
  split_ifs with hjk
  · exact continuous_const_add (y j)
  · exact continuous_const

/-- z^{k+1} differs from z^k only at coordinate k: z^{k+1}_k = y_k + h, z^k_k = y_k -/
lemma intermediatePointGen_step (y : Fin n → ℝ) (h : ℝ) (k : Fin n) :
    intermediatePointGen y h (k + 1) =
    Function.update (intermediatePointGen y h k) k (y k + h) := by
  ext j
  simp only [intermediatePointGen, Function.update]
  by_cases hj : j = k
  · subst hj
    simp only [Nat.lt_add_one_iff, le_refl, ↓reduceIte, dite_true]
  · have hne : (j : ℕ) ≠ (k : ℕ) := fun hc => hj (Fin.ext hc)
    simp only [hj, dite_false]
    by_cases hjk : (j : ℕ) < (k : ℕ)
    · have h1 : (j : ℕ) < (k : ℕ) + 1 := Nat.lt_add_one_of_lt hjk
      simp only [h1, hjk, ↓reduceIte]
    · have h1 : ¬((j : ℕ) < (k : ℕ) + 1) := by omega
      simp only [h1, hjk, ↓reduceIte]

/-- F(z^{k+1}) - F(z^k) = h * D_k(z^k) where D_k(y) = F(update y k 1) - F(update y k 0).
This follows from multilinearity: shifting coordinate k by h gives h times the partial
derivative. -/
lemma harmonicExtension_telescoping_step_gen {n r : ℕ} (f : Slice n r → ℝ)
    (y : Fin n → ℝ) (h : ℝ) (k : Fin n) :
    harmonicExtension f (intermediatePointGen y h (k + 1)) -
    harmonicExtension f (intermediatePointGen y h k) =
    h * (harmonicExtension f (Function.update (intermediatePointGen y h k) k 1) -
         harmonicExtension f (Function.update (intermediatePointGen y h k) k 0)) := by
  rw [intermediatePointGen_step]
  set z := intermediatePointGen y h k with hz_def
  have hz_k : z k = y k := intermediatePointGen_at_k y h k
  -- `harmonicExtension_shift_single` at z, using z_k = y_k.
  have h_shift := harmonicExtension_shift_single f z k h
  rw [hz_k] at h_shift
  exact h_shift

/-- The telescoping sum for arbitrary h-shift.
F(y + h·1) - F(y) = ∑_k h * D_k(z^k) where z^k is the intermediate point.

This is not h * ∑_k D_k(y), because each D_k is evaluated at a different z^k. -/
lemma harmonicExtension_telescoping_sum_gen {n r : ℕ} (f : Slice n r → ℝ)
    (y : Fin n → ℝ) (h : ℝ) :
    harmonicExtension f (fun i => y i + h) - harmonicExtension f y =
    h * ∑ k : Fin n, (harmonicExtension f (Function.update (intermediatePointGen y h k) k 1) -
                      harmonicExtension f (Function.update (intermediatePointGen y h k) k 0)) := by
  -- Use telescoping: F(y + h·1) - F(y) = ∑_k [F(z^{k+1}) - F(z^k)]
  have h0 : intermediatePointGen y h 0 = y := intermediatePointGen_zero y h
  have hn : intermediatePointGen y h n = fun i => y i + h := intermediatePointGen_large y h n (le_refl n)
  have hstep : ∀ k : Fin n, harmonicExtension f (intermediatePointGen y h (k + 1)) -
      harmonicExtension f (intermediatePointGen y h k) =
      h * (harmonicExtension f (Function.update (intermediatePointGen y h k) k 1) -
           harmonicExtension f (Function.update (intermediatePointGen y h k) k 0)) :=
    fun k => harmonicExtension_telescoping_step_gen f y h k
  calc harmonicExtension f (fun i => y i + h) - harmonicExtension f y
    = harmonicExtension f (intermediatePointGen y h n) - harmonicExtension f (intermediatePointGen y h 0) := by
        rw [h0, hn]
    _ = ∑ k : Fin n, (harmonicExtension f (intermediatePointGen y h (k + 1)) -
                      harmonicExtension f (intermediatePointGen y h k)) := by
        -- Telescoping: a_n - a_0 = ∑_k (a_{k+1} - a_k)
        conv_lhs => rw [← Finset.sum_range_sub (fun k => harmonicExtension f (intermediatePointGen y h k))]
        rw [← Fin.sum_univ_eq_sum_range]
    _ = ∑ k : Fin n, h * (harmonicExtension f (Function.update (intermediatePointGen y h k) k 1) -
                          harmonicExtension f (Function.update (intermediatePointGen y h k) k 0)) := by
        congr 1
        ext k
        exact hstep k
    _ = h * ∑ k : Fin n, (harmonicExtension f (Function.update (intermediatePointGen y h k) k 1) -
                          harmonicExtension f (Function.update (intermediatePointGen y h k) k 0)) := by
        rw [Finset.mul_sum]

/-- The sum of discrete partial derivatives `D_k(y) = F(update y k 1) - F(update y k 0)` of the
harmonic extension vanishes at every diagonal shift `y = x + t·1` (harmonicity). -/
lemma harmonicExtension_univariate_deriv_sum {n r : ℕ} (f : Slice n r → ℝ) (x : Fin n → ℝ) (t : ℝ) :
    ∑ i : Fin n, (harmonicExtension f (Function.update (fun j => x j + t) i 1) -
                  harmonicExtension f (Function.update (fun j => x j + t) i 0)) = 0 :=
  harmonicExtension_harmonic_shifted f x t

/-! ### Differentiability of Harmonic Extensions

For a multilinear function F, the univariate function g(t) = F(x + t·1) is differentiable
with derivative g'(t) = ∑_k D_k(x + t·1). Since F is harmonic, g'(t) = 0, so g is constant. -/

/-- A multilinear polynomial evaluation is continuous.

The evaluation p.eval x = ∑_S c_S · ∏_{i ∈ S} x_i is a finite sum of products of projections,
hence continuous. -/
lemma continuous_eval {n : ℕ} (p : MultilinearPoly n) :
    Continuous (fun x : Fin n → ℝ => p.eval x) := by
  unfold MultilinearPoly.eval
  apply continuous_finsetSum
  intro S _hS
  apply Continuous.mul
  · exact continuous_const
  · -- a finite product of coordinate projections
    apply continuous_finsetProd
    intro i _hi
    exact continuous_apply i

/-- The harmonic extension is continuous.

This follows from the fact that harmonicExtension is the evaluation of a multilinear polynomial,
and multilinear polynomial evaluations are continuous. -/
lemma harmonicExtension_continuous {n r : ℕ} (f : Slice n r → ℝ) :
    Continuous (harmonicExtension f) := by
  obtain ⟨p, _, hp_eval⟩ := (harmonicExtension_spec f).degree_le
  have heq : harmonicExtension f = p.eval := by
    ext x
    exact (hp_eval x).symm
  rw [heq]
  exact MultilinearPoly.continuous_eval p

/-- The function y ↦ update y k c is continuous for any constant c. -/
lemma continuous_update_const {n : ℕ} (k : Fin n) (c : ℝ) :
    Continuous (fun y : Fin n → ℝ => Function.update y k c) := by
  apply continuous_pi
  intro i
  by_cases h : i = k
  · subst h
    simp only [Function.update_self]
    exact continuous_const
  · simp only [Function.update_of_ne h]
    exact continuous_apply i

/-- The partial derivative D_k(y) = F(update y k 1) - F(update y k 0) is continuous in y,
since the harmonic extension is continuous. -/
lemma harmonicExtension_partialDeriv_continuous {n r : ℕ} (f : Slice n r → ℝ) (k : Fin n) :
    Continuous (fun y => harmonicExtension f (Function.update y k 1) -
                         harmonicExtension f (Function.update y k 0)) := by
  apply Continuous.sub
  · -- y ↦ F(update y k 1)
    apply Continuous.comp (g := fun y => harmonicExtension f y)
    · exact harmonicExtension_continuous f
    · exact continuous_update_const k 1
  · -- y ↦ F(update y k 0)
    apply Continuous.comp (g := fun y => harmonicExtension f y)
    · exact harmonicExtension_continuous f
    · exact continuous_update_const k 0

/-- The function h ↦ D_k(intermediatePointGen y h k) is continuous in h. -/
lemma continuous_partialDeriv_intermediatePointGen {n r : ℕ} (f : Slice n r → ℝ)
    (y : Fin n → ℝ) (k : Fin n) :
    Continuous (fun h : ℝ =>
      harmonicExtension f (Function.update (intermediatePointGen y h k) k 1) -
      harmonicExtension f (Function.update (intermediatePointGen y h k) k 0)) := by
  apply Continuous.sub
  · apply Continuous.comp (harmonicExtension_continuous f)
    apply Continuous.comp (continuous_update_const k 1)
    exact continuous_intermediatePointGen_h y k
  · apply Continuous.comp (harmonicExtension_continuous f)
    apply Continuous.comp (continuous_update_const k 0)
    exact continuous_intermediatePointGen_h y k

/-- If f(t+h) - f(t) = h * g(h) for all h, and g is continuous at 0, then HasDerivAt f (g 0) t. -/
lemma hasDerivAt_of_forall_eq_mul {f g : ℝ → ℝ} {t : ℝ}
    (h_eq : ∀ h : ℝ, f (t + h) - f t = h * g h)
    (hg_cont : ContinuousAt g 0) :
    HasDerivAt f (g 0) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  -- When s ≠ t: slope = (f(t+(s-t)) - f(t)) / (s-t) = ((s-t) * g(s-t)) / (s-t) = g(s-t)
  have h_slope : ∀ s : ℝ, s ≠ t → slope f t s = g (s - t) := by
    intro s hs
    have hne : s - t ≠ 0 := sub_ne_zero.mpr hs
    simp only [slope, vsub_eq_sub, smul_eq_mul, inv_mul_eq_div]
    have heq : s = t + (s - t) := by ring
    rw [heq, h_eq (s - t)]
    ring_nf
    field_simp [hne]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  -- By continuity of g at 0, ∃ δ > 0 such that |h| < δ → |g(h) - g(0)| < ε
  rw [Metric.continuousAt_iff] at hg_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := hg_cont ε hε
  refine ⟨δ, hδ_pos, ?_⟩
  intro s hs_ne hs_dist
  rw [h_slope s hs_ne]
  have h_st_small : dist (s - t) 0 < δ := by
    simp only [Real.dist_eq, sub_zero, abs_sub_comm] at hs_dist ⊢
    exact hs_dist
  exact hδ h_st_small

/-- The univariate function g(t) = F(x + t·1) has derivative equal to ∑_k D_k(x + t·1).

Proof: by the telescoping identity `harmonicExtension_telescoping_sum_gen`,
`g(t+h) - g(t) = h · ∑_k D_k(z^k(h))`, and the right-hand factor is continuous in `h`
(`hasDerivAt_of_forall_eq_mul`). -/
lemma harmonicExtension_univariate_hasDerivAt {n r : ℕ} (f : Slice n r → ℝ) (x : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (harmonicExtension_univariate f x)
      (∑ k : Fin n, (harmonicExtension f (Function.update (fun j => x j + t) k 1) -
                     harmonicExtension f (Function.update (fun j => x j + t) k 0))) t := by
  set y : Fin n → ℝ := fun i => x i + t with hy_def
  -- Define g(h) = ∑_k D_k(intermediatePointGen y h k)
  let g : ℝ → ℝ := fun h => ∑ k : Fin n,
    (harmonicExtension f (Function.update (intermediatePointGen y h k) k 1) -
     harmonicExtension f (Function.update (intermediatePointGen y h k) k 0))
  have hg_zero : g 0 = ∑ k : Fin n, (harmonicExtension f (Function.update y k 1) -
                                     harmonicExtension f (Function.update y k 0)) := by
    simp only [g]
    congr 1
    ext k
    rw [partialDeriv_at_intermediatePointGen_zero]
  have h_deriv := hasDerivAt_of_forall_eq_mul (f := harmonicExtension_univariate f x) (g := g) (t := t)
    (h_eq := ?h_eq) (hg_cont := ?hg_cont)
  case h_eq =>
    intro h
    simp only [harmonicExtension_univariate]
    -- LHS = F(x + (t+h)) - F(x + t) = F(y + h) - F(y)
    have heq1 : (fun i => x i + (t + h)) = (fun i => y i + h) := by ext i; simp [hy_def]; ring
    have heq2 : (fun i => x i + t) = y := by ext i; simp [hy_def]
    rw [heq1, heq2]
    -- By telescoping
    exact harmonicExtension_telescoping_sum_gen f y h
  case hg_cont =>
    -- g is continuous at 0 (finite sum of continuous functions)
    apply Continuous.continuousAt
    apply continuous_finsetSum
    intro k _
    exact continuous_partialDeriv_intermediatePointGen f y k
  convert h_deriv using 1
  rw [hg_zero]

/-- The univariate function g(t) = F(x + t·1) is differentiable. -/
lemma harmonicExtension_univariate_differentiable {n r : ℕ} (f : Slice n r → ℝ) (x : Fin n → ℝ) :
    Differentiable ℝ (harmonicExtension_univariate f x) := fun t =>
  (harmonicExtension_univariate_hasDerivAt f x t).differentiableAt

/-- The derivative of g(t) = F(x + t·1) is ∑_k D_k(x + t·1). -/
lemma harmonicExtension_univariate_deriv {n r : ℕ} (f : Slice n r → ℝ) (x : Fin n → ℝ) (t : ℝ) :
    deriv (harmonicExtension_univariate f x) t =
      ∑ k : Fin n, (harmonicExtension f (Function.update (fun j => x j + t) k 1) -
                    harmonicExtension f (Function.update (fun j => x j + t) k 0)) :=
  (harmonicExtension_univariate_hasDerivAt f x t).deriv

/-- The derivative of g(t) = F(x + t·1) is zero: g'(t) = ∑_k D_k(x + t·1) = 0 by
harmonicity. -/
lemma harmonicExtension_univariate_deriv_eq_zero {n r : ℕ} (f : Slice n r → ℝ) (x : Fin n → ℝ) (t : ℝ) :
    deriv (harmonicExtension_univariate f x) t = 0 := by
  rw [harmonicExtension_univariate_deriv]
  exact harmonicExtension_univariate_deriv_sum f x t

/-- For the harmonic extension F, g(t) = F(x + t·1) is constant, since g is differentiable with
g' = 0. -/
lemma harmonicExtension_univariate_const {n r : ℕ} (f : Slice n r → ℝ) (x : Fin n → ℝ) (s t : ℝ) :
    harmonicExtension_univariate f x s = harmonicExtension_univariate f x t := by
  apply is_const_of_deriv_eq_zero (harmonicExtension_univariate_differentiable f x)
  intro u
  exact harmonicExtension_univariate_deriv_eq_zero f x u

/-- For the harmonic extension F, F(x + 1) - F(x) = 0: the diagonal restriction
g(t) = F(x + t·1) is constant (`harmonicExtension_univariate_const`), so g(1) = g(0). -/
lemma harmonicExtension_shift_all_one_eq_zero {n r : ℕ} (f : Slice n r → ℝ) (x : Fin n → ℝ) :
    harmonicExtension f (fun i => x i + 1) - harmonicExtension f x = 0 := by
  -- By harmonicExtension_univariate_const: g(1) = g(0), i.e., F(x + 1) = F(x)
  have hconst := harmonicExtension_univariate_const f x 1 0
  simp only [harmonicExtension_univariate, add_zero] at hconst
  linarith

/-- For the harmonic extension F, F(x + 1) = F(x). -/
lemma harmonicExtension_shift_by_one {n r : ℕ} (f : Slice n r → ℝ) (x : Fin n → ℝ) :
    harmonicExtension f (fun i => x i + 1) = harmonicExtension f x := by
  have h := harmonicExtension_shift_all_one_eq_zero f x
  linarith

/-- For the harmonic extension F, F(x + k) = F(x) for any natural number k, by iterating
`harmonicExtension_shift_by_one`. -/
lemma harmonicExtension_shift_by_nat {n r : ℕ} (f : Slice n r → ℝ) (x : Fin n → ℝ) (k : ℕ) :
    harmonicExtension f (fun i => x i + k) = harmonicExtension f x := by
  induction k with
  | zero => simp
  | succ m ih =>
    have heq : (fun i => x i + ↑(m + 1)) = (fun i => (x i + ↑m) + 1) := by
      ext i
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    rw [heq, harmonicExtension_shift_by_one]
    exact ih

/-- For the harmonic extension F, F(x - k) = F(x) for any natural number k. -/
lemma harmonicExtension_shift_by_neg_nat {n r : ℕ} (f : Slice n r → ℝ) (x : Fin n → ℝ) (k : ℕ) :
    harmonicExtension f (fun i => x i - k) = harmonicExtension f x := by
  -- F(x - k) = F((x - k) + k) by shift_by_nat = F(x)
  have h := harmonicExtension_shift_by_nat f (fun i => x i - k) k
  simp only [sub_add_cancel] at h
  exact h.symm

/-- For the harmonic extension F, F(x + k) = F(x) for every integer k. -/
lemma harmonicExtension_g_eq_at_integers {n r : ℕ} (f : Slice n r → ℝ) (x : Fin n → ℝ) (k : ℤ) :
    harmonicExtension f (fun i => x i + k) = harmonicExtension f x := by
  cases k with
  | ofNat m =>
    exact harmonicExtension_shift_by_nat f x m
  | negSucc m =>
    simp only [Int.cast_negSucc]
    have h : (fun i => x i + (-(m + 1 : ℕ) : ℝ)) = (fun i => x i - (m + 1 : ℕ)) := by
      ext i; ring
    rw [h]
    exact harmonicExtension_shift_by_neg_nat f x (m + 1)

/-- Harmonic extensions are invariant under constant shifts: for any constant c ∈ ℝ,
  F(x₁ + c, x₂ + c, ..., xₙ + c) = F(x₁, x₂, ..., xₙ).

This is the property behind FKMW Lemma 3.3: harmonic functions depend only on coordinate
differences xᵢ - xⱼ, so they have the same distribution on Gaussian space G_p and on the
Gaussian slice γ_{p,q}.

**Proof**: the harmonicity condition ∑ᵢ ∂F/∂xᵢ = 0 says that the derivative of F along the
diagonal direction (1, 1, ..., 1) vanishes, so t ↦ F(x + t·1) is constant
(`harmonicExtension_univariate_const`).

**Reference**: FKMW Lemma 3.3 and its proof. -/
lemma harmonicExtension_shift_invariant {n r : ℕ} (f : Slice n r → ℝ)
    (x : Fin n → ℝ) (c : ℝ) :
    harmonicExtension f (fun i => x i + c) = harmonicExtension f x := by
  set F := harmonicExtension f with hF
  set g := fun t => F (fun i => x i + t) with hg

  -- g is constant: g(t) = g(0) for all t
  have g_const : ∀ t, g t = g 0 := by
    intro t
    have h := harmonicExtension_univariate_const f x t 0
    simp only [harmonicExtension_univariate, add_zero] at h
    show F (fun i => x i + t) = F (fun i => x i + 0)
    simp only [add_zero]
    exact h

  have g_0_eq : g 0 = F x := by simp [hg]
  calc g c = g 0 := g_const c
    _ = F x := g_0_eq


end MultilinearPoly

end Slice
