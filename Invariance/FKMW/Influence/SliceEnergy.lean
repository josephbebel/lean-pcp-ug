import Slice.Dictator.Defs
import Slice.Fourier
import Slice.Fourier.Monomial.Indicator
import Slice.Fourier.Parseval
import Slice.Fourier.EfronStein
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
import Slice.Harmonic.Extension.Parseval
import Boolean.Polynomial.Influence
import Boolean.Polynomial.L2Norm
import Boolean.Polynomial.InfluenceBounds
import Gaussian.NoiseStability.BooleanBridge
import Gaussian.Borell.HalfspaceIndicator
import Gaussian.OU.ViaNoiseOp
import Gaussian.Borell.CrossingCore
import Slice.Harmonic.Extension.DegreeBound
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

/-!
# Total slice influence and the Johnson-walk energy

The total slice influence `∑ i, sliceInfluence f i` equals `4r(n-r)/n` times the Johnson-walk
energy of `f` (`total_sliceInfluence_eq_four_mul_energy`). Combined with the spectral
decomposition of the energy this gives the spectral formula
`∑ i, sliceInfluence f i = ∑_d 4 d (1 - (d-1)/n) ‖f^{=d}‖²`
(`total_sliceInfluence_spectral_four`).
-/

open Finset

namespace Invariance.FKMW

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}

namespace MultilinearPoly
open Slice Probability

open scoped BigOperators

/-- Total slice influence equals a constant multiple of the Johnson-walk energy.

This is an algebraic unpacking of the definitions:
- `pairwiseSliceInfluence` sums squared differences under a transposition `(i,j)`;
- summing over all ordered `(i,j)` counts each Johnson transition twice;
- `sliceInfluence` averages pairwise influences by `(1/n)`;
- `energy` is the uniform average over Johnson transitions, with the conventional `1/2` factor.

It turns the spectral decomposition of `energy` (`energy_decomposition`) into a spectral formula
for `∑ i, sliceInfluence f i`.

Note: with these definitions (which follow the paper's definition of slice influence), the
resulting spectral coefficients carry a factor `4` compared to the exponent
`d * (1 - (d-1)/n)` used in the paper's heat operator.
-/
lemma total_sliceInfluence_eq_four_mul_energy {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ) :
    (∑ i : Fin n, sliceInfluence f i) =
      (4 * (r : ℝ) * (n - r : ℝ) / (n : ℝ)) * energy f := by
  -- Denominators are nonzero under `0 < r < n`.
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le hr (le_of_lt hrn)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn_pos)
  have hcard_pos : 0 < Fintype.card (Slice n r) :=
    card_slice_pos (n := n) (m := r) (Nat.le_of_lt hrn)
  have hcard0 : (Fintype.card (Slice n r) : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hcard_pos)
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
  have hnr_pos : 0 < n - r := Nat.sub_pos_of_lt hrn
  have hnr0_nat : ((n - r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hnr_pos)
  have hnr0 : (n : ℝ) - (r : ℝ) ≠ 0 := by
    have h : (r : ℝ) < (n : ℝ) := by exact_mod_cast hrn
    linarith
  have hdenom0 :
      (2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * ((r : ℝ) * ((n : ℝ) - (r : ℝ))) ≠ 0 := by
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero h2 hcard0) (mul_ne_zero hr0 hnr0)
  have henergy :
      energy f =
        edgeSum f /
          ((2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * ((r : ℝ) * ((n : ℝ) - (r : ℝ)))) :=
    energy_eq_of_denom_ne_zero (n := n) (m := r) (f := f) hdenom0

  -- For a fixed slice element `S`, summing over all ordered `(i,j)` transpositions
  -- counts each Johnson transition twice.
  have hS_sum :
      ∀ S : Slice n r,
        (∑ i : Fin n, ∑ j : Fin n,
            (if h : i ∈ S.1 ∧ j ∉ S.1 then
              (f S - f (Slice.swap S i h.1 j h.2)) ^ 2
            else if h : j ∈ S.1 ∧ i ∉ S.1 then
              (f S - f (Slice.swap S j h.1 i h.2)) ^ 2
            else 0)) =
          2 * (transitions S).attach.sum (fun ab =>
            (f S - f (step S ab.1.1 ab.1.2 ab.2)) ^ 2) := by
    intro S
    classical
    -- Each transition `(a, b)` from `S` (`a ∈ S`, `b ∉ S`) is counted twice: once by the first
    -- branch at `(i, j) = (a, b)` and once by the second branch at `(i, j) = (b, a)`.
    let edgeSq (a b : Fin n) (ha : a ∈ S.val) (hb : b ∉ S.val) : ℝ :=
      (f S - f (Slice.swap S a ha b hb)) ^ 2

    have hLHS_split : (∑ i : Fin n, ∑ j : Fin n,
          (if h : i ∈ S.1 ∧ j ∉ S.1 then (f S - f (Slice.swap S i h.1 j h.2)) ^ 2
           else if h : j ∈ S.1 ∧ i ∉ S.1 then (f S - f (Slice.swap S j h.1 i h.2)) ^ 2
           else 0)) =
        (∑ i : Fin n, ∑ j : Fin n,
          (if h : i ∈ S.1 ∧ j ∉ S.1 then (f S - f (Slice.swap S i h.1 j h.2)) ^ 2
           else 0)) +
        (∑ i : Fin n, ∑ j : Fin n,
          (if h : j ∈ S.1 ∧ i ∉ S.1 then (f S - f (Slice.swap S j h.1 i h.2)) ^ 2
           else 0)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h1 : i ∈ S.1 ∧ j ∉ S.1
      · -- Only the first branch applies, since `j ∉ S`.
        have hnotboth : ¬(j ∈ S.1 ∧ i ∉ S.1) := fun h2 => h1.2 h2.1
        simp only [h1, and_true, not_true_eq_false, and_false, not_false_eq_true, add_zero, ↓reduceDIte]
      · -- The first branch does not apply.
        simp only [h1, ↓reduceDIte, zero_add]

    -- Each of the two sums is the sum over the Johnson transitions from `S`.
    have hsum1 : (∑ i : Fin n, ∑ j : Fin n,
          (if h : i ∈ S.1 ∧ j ∉ S.1 then (f S - f (Slice.swap S i h.1 j h.2)) ^ 2
           else 0)) =
        (transitions S).attach.sum (fun ab =>
          (f S - f (step S ab.1.1 ab.1.2 ab.2)) ^ 2) := by
      have hfilter_eq : ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
          (fun ij => ij.1 ∈ S.1 ∧ ij.2 ∉ S.1) = transitions S := by
        ext ij
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact mem_transitions.symm
      have hstep1 : (∑ i : Fin n, ∑ j : Fin n,
              (if h : i ∈ S.1 ∧ j ∉ S.1 then (f S - f (Slice.swap S i h.1 j h.2)) ^ 2 else 0)) =
          ∑ ij ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
              (if h : ij.1 ∈ S.1 ∧ ij.2 ∉ S.1 then (f S - f (Slice.swap S ij.1 h.1 ij.2 h.2)) ^ 2
               else 0) := by rw [Finset.sum_product]
      have hstep2 : ∑ ij ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
              (if h : ij.1 ∈ S.1 ∧ ij.2 ∉ S.1 then (f S - f (Slice.swap S ij.1 h.1 ij.2 h.2)) ^ 2
               else 0) =
          ∑ ij ∈ transitions S,
              (if h : ij.1 ∈ S.1 ∧ ij.2 ∉ S.1 then (f S - f (Slice.swap S ij.1 h.1 ij.2 h.2)) ^ 2
               else 0) := by
        rw [← hfilter_eq, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro ij _
        split_ifs with h <;> rfl
      have hstep3 : ∑ ij ∈ transitions S,
              (if h : ij.1 ∈ S.1 ∧ ij.2 ∉ S.1 then (f S - f (Slice.swap S ij.1 h.1 ij.2 h.2)) ^ 2
               else 0) =
          (transitions S).attach.sum (fun ab =>
              (f S - f (step S ab.1.1 ab.1.2 ab.2)) ^ 2) := by
        rw [← Finset.sum_attach]
        apply Finset.sum_congr rfl
        intro ab _
        have hmem := mem_transitions.mp ab.2
        simp only [hmem.1, hmem.2, and_self, not_false_eq_true, ↓reduceDIte]
        unfold step
        rfl
      rw [hstep1, hstep2, hstep3]

    have hsum2 : (∑ i : Fin n, ∑ j : Fin n,
          (if h : j ∈ S.1 ∧ i ∉ S.1 then (f S - f (Slice.swap S j h.1 i h.2)) ^ 2
           else 0)) =
        (transitions S).attach.sum (fun ab =>
          (f S - f (step S ab.1.1 ab.1.2 ab.2)) ^ 2) := by
      -- This is the first sum with `i` and `j` exchanged.
      calc (∑ i : Fin n, ∑ j : Fin n,
              (if h : j ∈ S.1 ∧ i ∉ S.1 then (f S - f (Slice.swap S j h.1 i h.2)) ^ 2 else 0))
          = ∑ j : Fin n, ∑ i : Fin n,
              (if h : j ∈ S.1 ∧ i ∉ S.1 then (f S - f (Slice.swap S j h.1 i h.2)) ^ 2 else 0) := by
            rw [Finset.sum_comm]
        _ = (∑ i : Fin n, ∑ j : Fin n,
              (if h : i ∈ S.1 ∧ j ∉ S.1 then (f S - f (Slice.swap S i h.1 j h.2)) ^ 2 else 0)) := by
            rfl
        _ = (transitions S).attach.sum (fun ab =>
              (f S - f (step S ab.1.1 ab.1.2 ab.2)) ^ 2) := hsum1

    rw [hLHS_split, hsum1, hsum2, two_mul]

  -- Write the total influence as `1/n` times the sum of all pairwise influences.
  have hsum_pairwise :
      (∑ i : Fin n, sliceInfluence f i) =
        (1 / (n : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, pairwiseSliceInfluence f i j) := by
    simp [sliceInfluence, Finset.mul_sum]
  -- Expand `pairwiseSliceInfluence` and swap the sums with `avg`.
  have hsum_pairwise' :
      (∑ i : Fin n, ∑ j : Fin n, pairwiseSliceInfluence f i j) =
        (1 / (Fintype.card (Slice n r) : ℝ)) *
          ∑ S : Slice n r,
            (∑ i : Fin n, ∑ j : Fin n,
              (if h : i ∈ S.1 ∧ j ∉ S.1 then
                (f S - f (Slice.swap S i h.1 j h.2)) ^ 2
              else if h : j ∈ S.1 ∧ i ∉ S.1 then
                (f S - f (Slice.swap S j h.1 i h.2)) ^ 2
              else 0)) := by
    simp only [pairwiseSliceInfluence, Probability.avg, div_eq_mul_inv]
    rw [one_mul]
    have hstep1 : ∀ i j : Fin n, (∑ S : Slice n r,
          (if h : i ∈ S.1 ∧ j ∉ S.1 then (f S - f (Slice.swap S i h.1 j h.2)) ^ 2
           else if h : j ∈ S.1 ∧ i ∉ S.1 then (f S - f (Slice.swap S j h.1 i h.2)) ^ 2
           else 0)) * (Fintype.card (Slice n r) : ℝ)⁻¹ =
        (Fintype.card (Slice n r) : ℝ)⁻¹ * (∑ S : Slice n r,
          (if h : i ∈ S.1 ∧ j ∉ S.1 then (f S - f (Slice.swap S i h.1 j h.2)) ^ 2
           else if h : j ∈ S.1 ∧ i ∉ S.1 then (f S - f (Slice.swap S j h.1 i h.2)) ^ 2
           else 0)) := fun i j => mul_comm _ _
    trans (∑ i : Fin n, ∑ j : Fin n, (Fintype.card (Slice n r) : ℝ)⁻¹ * (∑ S : Slice n r,
          (if h : i ∈ S.1 ∧ j ∉ S.1 then (f S - f (Slice.swap S i h.1 j h.2)) ^ 2
           else if h : j ∈ S.1 ∧ i ∉ S.1 then (f S - f (Slice.swap S j h.1 i h.2)) ^ 2
           else 0)))
    · apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; convert hstep1 i j
    trans (∑ i : Fin n, (Fintype.card (Slice n r) : ℝ)⁻¹ * (∑ j : Fin n, ∑ S : Slice n r,
          (if h : i ∈ S.1 ∧ j ∉ S.1 then (f S - f (Slice.swap S i h.1 j h.2)) ^ 2
           else if h : j ∈ S.1 ∧ i ∉ S.1 then (f S - f (Slice.swap S j h.1 i h.2)) ^ 2
           else 0)))
    · apply Finset.sum_congr rfl; intro i _; rw [← Finset.mul_sum]
    rw [← Finset.mul_sum]
    congr 1
    simp only [Finset.sum_comm (α := Fin n) (γ := Slice n r)]

  -- Apply the per-`S` identity and recognize `edgeSum`.
  have hsum_pairwise'' :
      (∑ i : Fin n, ∑ j : Fin n, pairwiseSliceInfluence f i j) =
        (2 / (Fintype.card (Slice n r) : ℝ)) * edgeSum f := by
    rw [hsum_pairwise']
    simp only [hS_sum]
    simp only [edgeSum, div_eq_mul_inv, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc, one_mul]

  -- Put everything together and rewrite `energy`.
  rw [hsum_pairwise, hsum_pairwise'']
  rw [henergy]
  field_simp [hn0, hcard0, hr0, hnr0]
  ring

/-- The coefficient identity
`(4r(n-r)/n) · ((nd - d(d-1))/(r(n-r))) = 4d(1 - (d-1)/n)` for `0 < r < n`. -/
lemma influence_energy_coeff_eq (hn : 0 < n) (hr : 0 < r) (hrn : r < n) (d : ℕ) :
    (4 * (r : ℝ) * (n - r : ℝ) / (n : ℝ)) * ((n * d - d * (d - 1) : ℝ) / ((r : ℝ) * (n - r : ℝ))) =
      4 * (d : ℝ) * (1 - ((d : ℝ) - 1) / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hr
  have hnr0 : ((n : ℝ) - (r : ℝ)) ≠ 0 := by
    have : (r : ℕ) < n := hrn
    have h : (r : ℝ) < (n : ℝ) := by exact_mod_cast this
    linarith
  field_simp

/-- Spectral formula for the total slice influence: for `0 < r < n`,
`∑ᵢ Inf^s_i[f] = ∑_{d ≤ min r (n-r)} 4d(1 - (d-1)/n) ‖f^{=d}‖²`. -/
lemma total_sliceInfluence_spectral_four {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ) :
    ∑ i : Fin n, sliceInfluence f i =
      ∑ d ∈ Finset.range (min r (n - r) + 1),
        (4 : ℝ) * ((d : ℝ) * (1 - (d - 1) / n)) * avg (fun S => (degreeProj d f S)^2) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le hr (le_of_lt hrn)
  -- Convert `∑ sliceInfluence` to `energy`, then use `energy_decomposition`.
  have hsum_energy :=
    total_sliceInfluence_eq_four_mul_energy (n := n) (r := r) (hr := hr) (hrn := hrn) f
  -- Expand energy spectrally.
  have hE := energy_decomposition (n := n) (r := r) hr hrn f
  -- Replace `maxDeg` by `min r (n-r)`.
  have hmax : maxDeg n r = min r (n - r) := by rfl
  calc ∑ i : Fin n, sliceInfluence f i
      = (4 * (r : ℝ) * (n - r : ℝ) / (n : ℝ)) * energy f := hsum_energy
    _ = (4 * (r : ℝ) * (n - r : ℝ) / (n : ℝ)) *
        ∑ s ∈ Finset.range (maxDeg n r + 1), (1 - eigenval n r s) * l2NormSq (degreeProj s f) := by
          congr 2
          convert hE
    _ = (4 * (r : ℝ) * (n - r : ℝ) / (n : ℝ)) *
        ∑ s ∈ Finset.range (min r (n - r) + 1), (1 - eigenval n r s) * l2NormSq (degreeProj s f) := by
          congr 2
    _ = ∑ d ∈ Finset.range (min r (n - r) + 1),
          (4 * (r : ℝ) * (n - r : ℝ) / (n : ℝ)) * ((1 - eigenval n r d) * l2NormSq (degreeProj d f)) := by
          rw [Finset.mul_sum]
    _ = ∑ d ∈ Finset.range (min r (n - r) + 1),
          (4 : ℝ) * ((d : ℝ) * (1 - (d - 1) / n)) * avg (fun S => (degreeProj d f S)^2) := by
          apply Finset.sum_congr rfl
          intro d _
          -- Convert `l2NormSq` to an `avg` of squares.
          have hl2 : l2NormSq (degreeProj d f) = avg (fun S => (degreeProj d f S)^2) := by
            simp only [l2NormSq, l2Inner, pow_two, Probability.avg]
          -- Use the explicit formula for `1 - eigenval`.
          have hone : (1 : ℝ) - eigenval n r d =
              ((n * d - d * (d - 1) : ℝ) / ((r : ℝ) * (n - r : ℝ))) :=
            one_sub_eigenval (n := n) (r := r) (s := d)
          rw [hl2, hone]
          have hcoeff := influence_energy_coeff_eq hn hr hrn d
          calc 4 * (r : ℝ) * (n - r : ℝ) / (n : ℝ) *
                ((n * d - d * (d - 1) : ℝ) / ((r : ℝ) * (n - r : ℝ)) *
                  avg (fun S => (degreeProj d f S)^2))
              = (4 * (r : ℝ) * (n - r : ℝ) / (n : ℝ) *
                  ((n * d - d * (d - 1) : ℝ) / ((r : ℝ) * (n - r : ℝ)))) *
                avg (fun S => (degreeProj d f S)^2) := by ring
            _ = 4 * (d : ℝ) * (1 - ((d : ℝ) - 1) / (n : ℝ)) *
                avg (fun S => (degreeProj d f S)^2) := by rw [hcoeff]
            _ = 4 * ((d : ℝ) * (1 - (d - 1) / n)) * avg (fun S => (degreeProj d f S)^2) := by
                ring

end MultilinearPoly

end Invariance.FKMW
