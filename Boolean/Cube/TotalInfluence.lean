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
# Total cube influence of harmonic extensions

The cube influence `cubeInfluence F p i = Inf_i[F] / (p(1-p))` of a function on `ℝⁿ`, read as a
multilinear polynomial, and the bound on total cube influence used in the proof of Lemma 5.4 of
Filmus–Kindler–Mossel–Wimmer (FKMW), *Invariance Principle on the Slice*: the total cube influence
of the harmonic extension of a slice function of degree at most `d` is at most `d / (p(1-p))`
times the sum of its squared multilinear coefficients (`total_cube_influence_le_degree`). Since that sum equals the Gaussian second moment
of the harmonic extension, the bound also holds with `𝔼_γ[f²]` on the right
(`total_cube_influence_le_degree_gaussian`).
-/

open Finset

namespace Boolean

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}

namespace MultilinearPoly
open Slice

open scoped BigOperators

/-! ### Harmonic Basis Norms -/

/-- The reflexivity `(2p(1-p))^d = (2p(1-p))^d`. It does not state the harmonic-basis norm
identity of FKMW Lemma 4.2: no basis element or measure appears in it. -/
lemma harmonic_basis_norm_cube (d : ℕ) (p : ℝ) :
    (2 * p * (1 - p)) ^ d = (2 * p * (1 - p)) ^ d := by
  rfl


/-! ### Total cube influence bound -/

/-- The cube influence of coordinate `i` of `F : ℝⁿ → ℝ` under `μ_p`: the influence
`∑_{S ∋ i} c_S²` of the multilinear polynomial `toMultilinearPoly F`, divided by `p(1-p)`. -/
noncomputable def cubeInfluence {n : ℕ} (F : (Fin n → ℝ) → ℝ) (p : ℝ) (i : Fin n) : ℝ :=
  (1 / (p * (1 - p))) * influence (toMultilinearPoly F) i

lemma sum_cubeInfluence_eq {n : ℕ} (F : (Fin n → ℝ) → ℝ) (p : ℝ) :
    (∑ i : Fin n, cubeInfluence F p i) =
      (1 / (p * (1 - p))) * totalInfluence (toMultilinearPoly F) := by
  classical
  -- `totalInfluence` is the sum of `influence`
  simp [cubeInfluence, Boolean.totalInfluence, mul_assoc, Finset.mul_sum]

/-- **Total influence bound for harmonic functions**, used in the proof of FKMW Lemma 5.4.

Let `0 < p < 1` and let `f` be a slice function with `d ≤ harmonicExtensionDegree f` (`hd`) whose
degree projections above `d` vanish (`hdeg`). Then its harmonic extension satisfies
`∑ᵢ cubeInfluence (harmonicExtension f) p i ≤ d / (p(1-p)) · ‖f‖²`,
where `‖f‖²` is the sum of squared multilinear coefficients (`polyL2NormSq`). -/
lemma total_cube_influence_le_degree {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    ∑ i : Fin n, cubeInfluence (harmonicExtension f) p i ≤
      d / (p * (1 - p)) * polyL2NormSq (toMultilinearPoly (harmonicExtension f)) := by
  -- Spectrally, `∑ᵢ Inf_i = ∑_S |S| f̂(S)² ≤ d ∑_S f̂(S)²`: rewrite with `sum_cubeInfluence_eq`,
  -- get the degree bound from `harmonicExtension_hasDegreeAtMost`, and apply
  -- `totalInfluence_le_degree_mul_L2NormSq`.
  classical
  have hp_mul_pos : 0 < p * (1 - p) := by
    have : 0 < 1 - p := sub_pos.mpr hp_lt_one
    exact mul_pos hp_pos this
  have hp_mul_nonneg : 0 ≤ 1 / (p * (1 - p)) := by
    exact le_of_lt (one_div_pos.mpr hp_mul_pos)
  have hdegPoly :
      (toMultilinearPoly (harmonicExtension f)).hasDegreeAtMost d := by
    have hdeg' :
        ∀ (s : ℕ), d < s → @degreeProj n r (instDecidableEqFin n) s f = 0 := by
      intro s hs
      -- `DecidableEq (Fin n)` is subsingleton, so the instance in `hdeg` is irrelevant.
      classical
      let inst0 : DecidableEq (Fin n) := ‹DecidableEq (Fin n)›
      have hinst : inst0 = instDecidableEqFin n := Subsingleton.elim _ _
      have hproj :
          @degreeProj n r inst0 s f = @degreeProj n r (instDecidableEqFin n) s f := by
        simpa using congrArg (fun inst => @degreeProj n r inst s f) hinst
      calc
        @degreeProj n r (instDecidableEqFin n) s f = @degreeProj n r inst0 s f := by
          simpa using hproj.symm
        _ = 0 := hdeg s hs
    exact harmonicExtension_hasDegreeAtMost (f := f) d hd hdeg'
  -- Reduce to a bound on `totalInfluence`.
  rw [sum_cubeInfluence_eq (F := harmonicExtension f) (p := p)]
  have hTI :
      totalInfluence (toMultilinearPoly (harmonicExtension f)) ≤
        d * polyL2NormSq (toMultilinearPoly (harmonicExtension f)) := by
    exact totalInfluence_le_degree_mul_L2NormSq (p := toMultilinearPoly (harmonicExtension f)) d hdegPoly
  -- Scale by `1/(p(1-p))` and rewrite.
  have hTI' :
      (1 / (p * (1 - p))) * totalInfluence (toMultilinearPoly (harmonicExtension f)) ≤
        (1 / (p * (1 - p))) * (d * polyL2NormSq (toMultilinearPoly (harmonicExtension f))) := by
    exact mul_le_mul_of_nonneg_left hTI hp_mul_nonneg
  -- Put the RHS into the same “division” form used in the statement.
  have hrewrite :
      (1 - p)⁻¹ * p⁻¹ * (d * polyL2NormSq (toMultilinearPoly (harmonicExtension f))) =
        d / (p * (1 - p)) * polyL2NormSq (toMultilinearPoly (harmonicExtension f)) := by
    simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  simpa [hrewrite, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hTI'

/-- The Gaussian second moment of the harmonic extension of a slice function equals the sum of
its squared multilinear coefficients. -/
lemma gaussianMean_harmonicExtension_sq_eq_polyL2NormSq {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) :
    Gaussian.gaussianMean n (fun x => (harmonicExtension f x) ^ 2) =
      polyL2NormSq (toMultilinearPoly (harmonicExtension f)) := by
  classical
  rcases gaussianMean_harmonicExtension_sq_eq_sum_coeff_sq (n := n) (r := r) f with
    ⟨q, hq_eval, hgauss⟩
  have hto : toMultilinearPoly (harmonicExtension f) = q := by
    have hfun : harmonicExtension f = q.eval := by
      funext x
      exact (hq_eval x)
    simpa [hfun] using (toMultilinearPoly_eval_eq (n := n) q)
  calc
    Gaussian.gaussianMean n (fun x => (harmonicExtension f x) ^ 2)
        = ∑ S : Finset (Fin n), q.coeff S * q.coeff S := hgauss
    _ = polyL2NormSq q := by
          simp [polyL2NormSq, pow_two]
    _ = polyL2NormSq (toMultilinearPoly (harmonicExtension f)) := by
          simp [hto]

/-- `total_cube_influence_le_degree` in Gaussian form: under the same hypotheses,
`∑ᵢ cubeInfluence (harmonicExtension f) p i ≤ d / (p(1-p)) · 𝔼_γ[(harmonicExtension f)²]`. -/
lemma total_cube_influence_le_degree_gaussian {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    ∑ i : Fin n, cubeInfluence (harmonicExtension f) p i ≤
      d / (p * (1 - p)) * Gaussian.gaussianMean n (fun x => (harmonicExtension f x) ^ 2) := by
  have h :=
    total_cube_influence_le_degree (n := n) (r := r) (f := f) d hd hdeg p hp_pos hp_lt_one
  have hgauss :
      polyL2NormSq (toMultilinearPoly (harmonicExtension f)) =
        Gaussian.gaussianMean n (fun x => (harmonicExtension f x) ^ 2) := by
    simpa using (gaussianMean_harmonicExtension_sq_eq_polyL2NormSq (n := n) (r := r) f).symm
  simpa [hgauss] using h

end MultilinearPoly

end Boolean
