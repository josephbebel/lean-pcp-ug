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
import Slice.Harmonic.Extension.Shift
import Boolean.Polynomial.Influence
import Boolean.Polynomial.L2Norm
import Boolean.Polynomial.InfluenceBounds
import Gaussian.NoiseStability.BooleanBridge
import Gaussian.Borell.HalfspaceIndicator
import Gaussian.OU.ViaNoiseOp
import Gaussian.Borell.CrossingCore
import Slice.Harmonic.Polynomial.Uniqueness
import Slice.CondCard
import Slice.YoungBasis.Basic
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
# The Gaussian measure `𝒢_p` and harmonic extensions

Defines `gaussianMeanP n p`, expectation under the product Gaussian `𝒢_p` with coordinates
`Normal(p, p(1-p))`, and computes the Gaussian and biased-cube `L²` quantities of harmonic
extensions coefficientwise: after removing the mean shift `p` (harmonic extensions are invariant
under adding a constant to all coordinates), both equal `∑_S (p(1-p))^|S| · coeff_S²`
(`gaussianMeanP_harmonicExtension_sq_eq_sum_coeff_sq_weighted`,
`cubeL2Sq_harmonicExtension_sq_eq_gaussianMeanP`). The file also gives the bilinear version
(`gaussianMeanP_harmonicExtension_mul_eq_sum_coeff_mul_weighted`) and the value
`2^|A| (p(1-p))^|B|` for the extension of a Young basis function `χ_{A,B}`
(`gaussianMeanP_harmonicExtension_sq_restrictChiAB`).

## References

- Filmus, Kindler, Mossel, Wimmer (FKMW): "Invariance Principle on the Slice" (CCC 2016),
  Theorems 1.1 and 1.3
-/

namespace Slice
open Boolean

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}

/-! ### Gaussian measure conventions

FKMW use `𝒢_p`, the product Gaussian distribution with the same first
two moments as `μ_p` on `{0,1}`:
`x_i ∼ Normal(p, p(1-p))`, independent.

The library's `gaussianMean` is the standard Gaussian mean (`Normal(0,1)`), so we define
`gaussianMeanP` as the pushforward of `gaussianMean` under the affine map
`z ↦ p + √(p(1-p)) z`.
-/

/-- Expectation under the FKMW Gaussian `𝒢_p` (coordinates `Normal(p, p(1-p))`). -/
noncomputable def gaussianMeanP (n : ℕ) (p : ℝ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  Gaussian.gaussianMean n (fun z => f (fun i => p + Real.sqrt (p * (1 - p)) * z i))

/-! ### Invariance of Gaussian expectations under coordinate permutations -/

/-- The standard Gaussian mean on `ℝⁿ` is invariant under permuting coordinates. -/
lemma gaussianMean_comp_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : (Fin n → ℝ) → ℝ) :
    Gaussian.gaussianMean n (fun x => f (fun i => x (σ i))) = Gaussian.gaussianMean n f := by
  classical
  -- Use the measure-preserving coordinate permutation equivalence.
  let μ : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) (σ⁻¹)
  have hmp : MeasureTheory.MeasurePreserving e μ μ := by
    -- For constant one-dimensional marginals, reindexing leaves `μ` unchanged.
    simpa [μ, e] using
      (MeasureTheory.measurePreserving_piCongrLeft
        (μ := fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) (α := fun _ : Fin n => ℝ) (σ⁻¹))
  have h :=
    (MeasureTheory.MeasurePreserving.integral_comp' (μ := μ) (ν := μ) hmp (g := f))
  -- `e x` is `x ∘ σ`, since `e = piCongrLeft σ⁻¹`.
  have he : (fun x : Fin n → ℝ => f (e x)) = fun x => f (fun i => x (σ i)) := by
    funext x
    have hx : e x = fun i => x (σ i) := by
      funext i
      have hσ : (σ⁻¹).symm i = σ i :=
        congrArg (fun τ : Equiv.Perm (Fin n) => τ i) (Equiv.symm_symm σ)
      simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, hσ]
    simp [hx]
  change (∫ x : Fin n → ℝ, f (fun i => x (σ i)) ∂μ) = ∫ y : Fin n → ℝ, f y ∂μ
  simpa [he] using h

/-- `gaussianMeanP n p` is invariant under permuting coordinates. -/
lemma gaussianMeanP_comp_perm (n : ℕ) (p : ℝ) (σ : Equiv.Perm (Fin n)) (f : (Fin n → ℝ) → ℝ) :
    gaussianMeanP n p (fun x => f (fun i => x (σ i))) = gaussianMeanP n p f := by
  -- Reduce to `gaussianMean_comp_perm` with the affine pushforward integrand.
  unfold gaussianMeanP
  simpa [mul_assoc, add_assoc, add_left_comm, add_comm] using
    (gaussianMean_comp_perm n σ
      (fun x : Fin n → ℝ => f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))

/-! ### Removing the mean-shift in `gaussianMeanP` for harmonic extensions -/

/-- For harmonic extensions the mean shift `p` drops out: the `𝒢_p` mean of
`ψ ∘ harmonicExtension f` is the standard Gaussian mean of
`ψ (harmonicExtension f (√(p(1-p)) z))`. -/
lemma gaussianMeanP_harmonicExtension_eq_gaussianMean_scaled {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (p : ℝ) (ψ : ℝ → ℝ) :
    gaussianMeanP n p (fun x => ψ (harmonicExtension f x)) =
      Gaussian.gaussianMean n (fun z =>
        ψ (harmonicExtension f (fun i => Real.sqrt (p * (1 - p)) * z i))) := by
  classical
  unfold gaussianMeanP
  -- Remove the constant mean-shift `p` using harmonic shift-invariance.
  have hshift :
      (fun z : Fin n → ℝ =>
          ψ (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * z i))) =
        fun z : Fin n → ℝ =>
          ψ (harmonicExtension f (fun i => Real.sqrt (p * (1 - p)) * z i)) := by
    funext z
    have h :=
      MultilinearPoly.harmonicExtension_shift_invariant (f := f)
        (x := fun i => Real.sqrt (p * (1 - p)) * z i) (c := p)
    have h' :
        harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * z i) =
          harmonicExtension f (fun i => Real.sqrt (p * (1 - p)) * z i) := by
      simpa [add_comm, add_left_comm, add_assoc] using h
    simp [h']
  simp [hshift]

/-- The case `ψ = (·)²` of `gaussianMeanP_harmonicExtension_eq_gaussianMean_scaled`. -/
lemma gaussianMeanP_harmonicExtension_sq_eq_gaussianMean_scaled_sq {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (p : ℝ) :
    gaussianMeanP n p (fun x => (harmonicExtension f x) ^ 2) =
      Gaussian.gaussianMean n (fun z =>
        (harmonicExtension f (fun i => Real.sqrt (p * (1 - p)) * z i)) ^ 2) := by
  classical
  unfold gaussianMeanP
  have hshift :
      (fun z : Fin n → ℝ =>
          (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * z i)) ^ 2) =
        fun z : Fin n → ℝ =>
          (harmonicExtension f (fun i => Real.sqrt (p * (1 - p)) * z i)) ^ 2 := by
    funext z
    have h :=
      MultilinearPoly.harmonicExtension_shift_invariant (f := f)
        (x := fun i => Real.sqrt (p * (1 - p)) * z i) (c := p)
    have h' :
        harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * z i) =
          harmonicExtension f (fun i => Real.sqrt (p * (1 - p)) * z i) := by
      simpa [add_comm, add_left_comm, add_assoc] using h
    simp [h']
  simp [hshift]

namespace MultilinearPoly

open scoped BigOperators

/-- Scale a multilinear polynomial by multiplying the coefficient of each monomial `S`
by `c ^ S.card`. -/
noncomputable def scaleByCard {n : ℕ} (c : ℝ) (p : MultilinearPoly n) : MultilinearPoly n :=
  ⟨fun S => c ^ S.card * p.coeff S⟩

@[simp] lemma scaleByCard_coeff {n : ℕ} (c : ℝ) (p : MultilinearPoly n) (S : Finset (Fin n)) :
    (scaleByCard c p).coeff S = c ^ S.card * p.coeff S := rfl

lemma prod_mul_const (c : ℝ) {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) :
    (∏ i ∈ S, c * x i) = (c ^ S.card) * (∏ i ∈ S, x i) := by
  classical
  calc
    (∏ i ∈ S, c * x i) = (∏ i ∈ S, c) * (∏ i ∈ S, x i) := by
      simpa using (Finset.prod_mul_distrib : (∏ i ∈ S, (c : ℝ) * x i) = (∏ i ∈ S, c) * ∏ i ∈ S, x i)
    _ = (c ^ S.card) * (∏ i ∈ S, x i) := by simp

/-- Evaluating `scaleByCard c p` at `x` is evaluating `p` at `c • x`. -/
lemma eval_scaleByCard {n : ℕ} (c : ℝ) (p : MultilinearPoly n) (x : Fin n → ℝ) :
    (scaleByCard c p).eval x = p.eval (fun i => c * x i) := by
  classical
  unfold MultilinearPoly.eval
  refine Finset.sum_congr rfl ?_
  intro S hS
  have hprod : (∏ i ∈ S, c * x i) = (c ^ S.card) * (∏ i ∈ S, x i) :=
    prod_mul_const c S x
  simp [scaleByCard, hprod, mul_assoc, mul_comm]

lemma sqrt_pow_two_mul {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    (Real.sqrt a) ^ (2 * k) = a ^ k := by
  -- `a^(2k) = (a^2)^k` and `(sqrt a)^2 = a` for `a ≥ 0`.
  calc
    (Real.sqrt a) ^ (2 * k) = ((Real.sqrt a) ^ 2) ^ k := by
      simp [pow_mul]
    _ = a ^ k := by simp [Real.sq_sqrt ha]

/-- Gaussian `L²` of a polynomial evaluated on scaled inputs: the standard Gaussian mean of
`p(c·z)²` is `∑_S c^(2|S|) · coeff_S²` (coefficientwise Parseval). -/
lemma gaussianMean_eval_sq_smul_const {n : ℕ} (c : ℝ) (p : MultilinearPoly n) :
    Gaussian.gaussianMean n (fun z => (p.eval (fun i => c * z i)) ^ 2) =
      ∑ S : Finset (Fin n), (c ^ (2 * S.card)) * (p.coeff S) ^ 2 := by
  classical
  -- Replace `p.eval (c*z)` by evaluation of the scaled-coefficient polynomial.
  have heval : (fun z : Fin n → ℝ => (p.eval (fun i => c * z i)) ^ 2) =
      fun z : Fin n → ℝ => ((scaleByCard c p).eval z) ^ 2 := by
    funext z
    have := (eval_scaleByCard (n := n) (c := c) (p := p) z).symm
    simp [this]
  -- Coefficientwise Parseval on `scaleByCard c p`.
  have hparse :
      Gaussian.gaussianMean n (fun z => ((scaleByCard c p).eval z) ^ 2) =
        ∑ S : Finset (Fin n), (scaleByCard c p).coeff S * (scaleByCard c p).coeff S := by
    simpa [pow_two] using (Gaussian.Multilinear.gaussianMean_eval_sq (n := n) (p := scaleByCard c p))
  rw [heval, hparse]
  refine Finset.sum_congr rfl ?_
  intro S _
  simp [scaleByCard, pow_two, mul_left_comm, mul_comm]
  have hpow : c ^ (S.card * 2) = c ^ S.card * c ^ S.card := by
    simp [pow_two, pow_mul]
  simp [hpow, mul_assoc]

/-- Gaussian bilinear Parseval identity for scaled inputs: the standard Gaussian mean of
`p(c·z) q(c·z)` is `∑_S c^(2|S|) · p.coeff S · q.coeff S`. -/
lemma gaussianMean_eval_mul_smul_const {n : ℕ} (c : ℝ) (p q : MultilinearPoly n) :
    Gaussian.gaussianMean n (fun z => (p.eval (fun i => c * z i)) * (q.eval (fun i => c * z i))) =
      ∑ S : Finset (Fin n), (c ^ (2 * S.card)) * (p.coeff S) * (q.coeff S) := by
  classical
  -- Replace `p.eval (c*z)` by evaluation of the scaled-coefficient polynomial.
  have hp :
      (fun z : Fin n → ℝ => p.eval (fun i => c * z i)) =
        fun z : Fin n → ℝ => (scaleByCard c p).eval z := by
    funext z
    simpa using (eval_scaleByCard (n := n) (c := c) (p := p) z).symm
  have hq :
      (fun z : Fin n → ℝ => q.eval (fun i => c * z i)) =
        fun z : Fin n → ℝ => (scaleByCard c q).eval z := by
    funext z
    simpa using (eval_scaleByCard (n := n) (c := c) (p := q) z).symm
  have hparse :
      Gaussian.gaussianMean n (fun z => (scaleByCard c p).eval z * (scaleByCard c q).eval z) =
        ∑ S : Finset (Fin n), (scaleByCard c p).coeff S * (scaleByCard c q).coeff S := by
    simpa using
      (Gaussian.Multilinear.gaussianMean_eval_mul (n := n) (p := scaleByCard c p) (q := scaleByCard c q))
  have hfun :
      (fun z : Fin n → ℝ => (p.eval (fun i => c * z i)) * (q.eval (fun i => c * z i))) =
        fun z : Fin n → ℝ => (scaleByCard c p).eval z * (scaleByCard c q).eval z := by
    funext z
    have hpz : p.eval (fun i => c * z i) = (scaleByCard c p).eval z := by
      simpa using congrArg (fun F => F z) hp
    have hqz : q.eval (fun i => c * z i) = (scaleByCard c q).eval z := by
      simpa using congrArg (fun F => F z) hq
    simp [hpz, hqz]
  rw [hfun, hparse]
  refine Finset.sum_congr rfl ?_
  intro S _
  simp [scaleByCard_coeff]
  have hpow : c ^ (2 * S.card) = c ^ S.card * c ^ S.card := by
    calc
      c ^ (2 * S.card) = c ^ (S.card + S.card) := by
        simp [Nat.two_mul]
      _ = c ^ S.card * c ^ S.card := by
        simp [pow_add]
  rw [hpow]
  ring

end MultilinearPoly

/-!
### Gaussian quadratic form diagonalization (degreeProj decomposition)

The FKMW Gaussian quadratic form on the slice diagonalizes in the degree-projection
decomposition. That statement is
`exists_gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul` in
`Slice.Harmonic.DegreeProjection`; the lemmas below supply its coefficientwise input.
-/

/-- For `0 < p < 1`, the `𝒢_p` mean of `(harmonicExtension f)²` is
`∑_S (p(1-p))^|S| · coeff_S²`, where `coeff` are the coefficients of
`toMultilinearPoly (harmonicExtension f)`. -/
lemma gaussianMeanP_harmonicExtension_sq_eq_sum_coeff_sq_weighted {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    gaussianMeanP n p (fun x => (harmonicExtension f x) ^ 2) =
      ∑ S : Finset (Fin n),
        (p * (1 - p)) ^ S.card * (toMultilinearPoly (harmonicExtension f)).coeff S ^ 2 := by
  classical
  -- Remove the mean shift using harmonicity.
  rw [gaussianMeanP_harmonicExtension_sq_eq_gaussianMean_scaled_sq (n := n) (r := r) (f := f) (p := p)]
  have hf_multi : IsMultilinearFn (harmonicExtension f) :=
    (harmonicExtension_spec f).multilinear
  have heval : ∀ x, (toMultilinearPoly (harmonicExtension f)).eval x = harmonicExtension f x :=
    fun x => toMultilinearPoly_eval_eq_of_multilinear (n := n) hf_multi x
  -- Apply the scaled-input Parseval lemma.
  have hgauss :
      Gaussian.gaussianMean n (fun z =>
          ((toMultilinearPoly (harmonicExtension f)).eval (fun i => Real.sqrt (p * (1 - p)) * z i)) ^ 2) =
        ∑ S : Finset (Fin n),
          (Real.sqrt (p * (1 - p)) ^ (2 * S.card)) *
            (toMultilinearPoly (harmonicExtension f)).coeff S ^ 2 := by
    simpa using
      (MultilinearPoly.gaussianMean_eval_sq_smul_const (n := n) (c := Real.sqrt (p * (1 - p)))
        (p := toMultilinearPoly (harmonicExtension f)))
  have hp1p_nonneg : 0 ≤ p * (1 - p) := by
    have : 0 ≤ 1 - p := by linarith [hp_lt_one]
    exact mul_nonneg hp_pos.le this
  have hrepl :
      Gaussian.gaussianMean n (fun z =>
          (harmonicExtension f (fun i => Real.sqrt (p * (1 - p)) * z i)) ^ 2) =
        Gaussian.gaussianMean n (fun z =>
          ((toMultilinearPoly (harmonicExtension f)).eval (fun i => Real.sqrt (p * (1 - p)) * z i)) ^ 2) := by
    congr 1
    funext z
    simp [heval]
  rw [hrepl, hgauss]
  refine Finset.sum_congr rfl ?_
  intro S _
  -- `(sqrt a)^(2|S|) = a^|S|` for `a ≥ 0`.
  simp [MultilinearPoly.sqrt_pow_two_mul (a := p * (1 - p)) hp1p_nonneg]

/-- For `0 < p < 1`, the cube `L²(μ_p)` norm of a harmonic extension is
`∑_S (p(1-p))^|S| · coeff_S²`.

This uses harmonicity to remove the mean-shift `p` and orthonormality of the biased cube
characters to eliminate cross terms. -/
lemma cubeL2Sq_harmonicExtension_sq_eq_sum_coeff_sq_weighted {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    cubeL2Sq n p (fun x => harmonicExtension f (fun i => if x i then 1 else 0)) =
      ∑ S : Finset (Fin n),
        (p * (1 - p)) ^ S.card * (toMultilinearPoly (harmonicExtension f)).coeff S ^ 2 := by
  classical
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos (by linarith [hp_lt_one])
  have hsqrt_ne : Real.sqrt (p * (1 - p)) ≠ 0 := Real.sqrt_ne_zero'.mpr hp1p_pos
  let c : ℝ := Real.sqrt (p * (1 - p))
  have hc_ne : c ≠ 0 := by simpa [c] using hsqrt_ne
  -- Rewrite `harmonicExtension f` as evaluation of its multilinear polynomial.
  have hf_multi : IsMultilinearFn (harmonicExtension f) := (harmonicExtension_spec f).multilinear
  have heval : ∀ x, (toMultilinearPoly (harmonicExtension f)).eval x = harmonicExtension f x :=
    fun x => toMultilinearPoly_eval_eq_of_multilinear (n := n) hf_multi x
  let q : MultilinearPoly n := toMultilinearPoly (harmonicExtension f)
  -- Standardized input `z(x) = (x - p)/sqrt(p(1-p))`.
  let z : (Fin n → Bool) → Fin n → ℝ :=
    fun x i => ((if x i then 1 else 0) - p) / c
  -- The cube integrand equals evaluation of the scaled coefficient polynomial at `z(x)`.
  have hfun :
      ∀ x : Fin n → Bool,
        harmonicExtension f (fun i => if x i then 1 else 0) =
          (MultilinearPoly.scaleByCard c q).eval (z x) := by
    intro x
    -- Remove the mean-shift using harmonicity.
    have hshift :=
      MultilinearPoly.harmonicExtension_shift_invariant (f := f)
        (x := fun i => ((if x i then 1 else 0) - p)) (c := p)
    have hadd :
        (fun i => p + ((if x i then 1 else 0) - p)) = fun i => (if x i then 1 else 0) := by
      funext i
      by_cases hxi : x i <;> simp [hxi]
    have hcenter :
        harmonicExtension f (fun i => if x i then 1 else 0) =
          harmonicExtension f (fun i => ((if x i then 1 else 0) - p)) := by
      simpa [hadd] using hshift
    -- Replace `harmonicExtension` by `q.eval`, then pull out the scalar `c` using `scaleByCard`.
    have hq :
        harmonicExtension f (fun i => ((if x i then 1 else 0) - p)) =
          q.eval (fun i => ((if x i then 1 else 0) - p)) := by
      symm
      simpa [q] using (heval (fun i => ((if x i then 1 else 0) - p)))
    have hq' :
        q.eval (fun i => ((if x i then 1 else 0) - p)) =
          q.eval (fun i => c * z x i) := by
      congr
      funext i
      have hz :
          (c * ((if x i then 1 else 0) - p)) / c = (if x i then 1 else 0) - p := by
        simpa using
          (mul_div_cancel_left₀ (b := ((if x i then 1 else 0) - p)) (a := c) hc_ne)
      have hz' : c * z x i = (if x i then 1 else 0) - p := by
        simpa [z, mul_div_assoc, mul_assoc] using hz
      simpa using hz'.symm
    simp [q, z, MultilinearPoly.eval_scaleByCard, hcenter, hq, hq']
  -- Apply cube Parseval to the cube-character expansion of the evaluation at `z(x)`.
  have hparse :
      cubeL2Sq n p (fun x => (MultilinearPoly.scaleByCard c q).eval (z x)) =
        ∑ S : Finset (Fin n), ((MultilinearPoly.scaleByCard c q).coeff S) ^ 2 := by
    classical
    refine
      (MultilinearPoly.cubeL2Sq_eq_sum_sq_of_eq_sum_cubeCharacter (n := n) (p := p)
        (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
        (g := fun x => (MultilinearPoly.scaleByCard c q).eval (z x))
        (s := (Finset.univ : Finset (Finset (Fin n))))
        (c := fun S => (MultilinearPoly.scaleByCard c q).coeff S) ?_)
    intro x
    simp [MultilinearPoly.eval, MultilinearPoly.cubeCharacter, z, c, mul_assoc]
  have hcube :
      cubeL2Sq n p (fun x => harmonicExtension f (fun i => if x i then 1 else 0)) =
        cubeL2Sq n p (fun x => (MultilinearPoly.scaleByCard c q).eval (z x)) := by
    unfold cubeL2Sq
    simp [hfun]
  rw [hcube, hparse]
  -- Convert scaled coefficients to the weighted `q.coeff` squares.
  refine Finset.sum_congr rfl ?_
  intro S _
  have hp1p_nonneg : 0 ≤ p * (1 - p) := le_of_lt hp1p_pos
  -- `(scaleByCard c q).coeff S = c^|S| * q.coeff S` and `c = sqrt(p(1-p))`.
  have hc_pow : c ^ (2 * S.card) = (p * (1 - p)) ^ S.card := by
    have : c ^ (2 * S.card) = (c ^ 2) ^ S.card := by
      simp [pow_mul]
    rw [this]
    simp [c, hp1p_nonneg]
  have :
      ((MultilinearPoly.scaleByCard c q).coeff S) ^ 2 =
        (p * (1 - p)) ^ S.card * (q.coeff S) ^ 2 := by
    calc
      ((MultilinearPoly.scaleByCard c q).coeff S) ^ 2
          = (c ^ S.card * q.coeff S) ^ 2 := by
              simp [MultilinearPoly.scaleByCard, q]
      _ = (c ^ S.card) ^ 2 * (q.coeff S) ^ 2 := by
            simpa using (mul_pow (c ^ S.card) (q.coeff S) 2)
      _ = c ^ (2 * S.card) * (q.coeff S) ^ 2 := by
            have hpow : (c ^ S.card) ^ 2 = c ^ (2 * S.card) := by
              have h := (pow_mul c S.card 2).symm
              have hmul : S.card * 2 = 2 * S.card := Nat.mul_comm S.card 2
              simpa [hmul] using h
            simp [hpow]
      _ = (p * (1 - p)) ^ S.card * (q.coeff S) ^ 2 := by
            simp [hc_pow]
  simpa [q] using this

/-- For harmonic extensions and `0 < p < 1`, cube `L²(μ_p)` agrees with `gaussianMeanP` of the
square. -/
lemma cubeL2Sq_harmonicExtension_sq_eq_gaussianMeanP {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    cubeL2Sq n p (fun x => harmonicExtension f (fun i => if x i then 1 else 0)) =
      gaussianMeanP n p (fun x => (harmonicExtension f x) ^ 2) := by
  rw [cubeL2Sq_harmonicExtension_sq_eq_sum_coeff_sq_weighted (n := n) (r := r) (f := f) (p := p)
      hp_pos hp_lt_one]
  rw [gaussianMeanP_harmonicExtension_sq_eq_sum_coeff_sq_weighted (n := n) (r := r) (f := f) (p := p)
      hp_pos hp_lt_one]

/-- For `r ≤ n`, a Young basis function `χ_{A,B}` (`|A| = |B| ≤ min r (n-r)`, `A`, `B`
disjoint) and `0 < p < 1`, the `𝒢_p` mean of the square of the harmonic extension of its restriction to the
slice is `2^|A| (p(1-p))^|B|`. -/
lemma gaussianMeanP_harmonicExtension_sq_restrictChiAB {n r : ℕ} [DecidableEq (Fin n)]
    (A B : Finset (Fin n)) (hrn : r ≤ n) (hdeg : A.card ≤ min r (n - r))
    (hcard : A.card = B.card) (hdisj : Disjoint A B)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    gaussianMeanP n p (fun x =>
        (harmonicExtension (n := n) (r := r) (restrictSlice (n := n) (r := r) (YoungBasis.chiAB A B)) x) ^ 2) =
      (2 ^ A.card : ℝ) * (p * (1 - p)) ^ B.card := by
  classical
  have hp_harm : MultilinearPoly.harmonicOp (n := n) (YoungBasis.chiAB A B) = 0 := by
    simpa using YoungBasis.chiAB_harmonic (n := n) A B
  have hp_deg0 : (YoungBasis.chiAB A B).hasDegreeAtMost A.card :=
    YoungBasis.chiAB_hasDegreeAtMost (n := n) A B
  have hp_deg : (YoungBasis.chiAB A B).hasDegreeAtMost (min r (n - r)) :=
    MultilinearPoly.hasDegreeAtMost_mono (n := n) (p := YoungBasis.chiAB A B) hdeg hp_deg0
  have heq :
      harmonicExtension (n := n) (r := r) (restrictSlice (n := n) (r := r) (YoungBasis.chiAB A B)) =
        (YoungBasis.chiAB A B).eval := by
    simpa using
      (harmonicExtension_restrictSlice_eq_eval (n := n) (r := r) hrn (YoungBasis.chiAB A B) hp_harm hp_deg)
  have hpoly :
      toMultilinearPoly (n := n)
          (harmonicExtension (n := n) (r := r) (restrictSlice (n := n) (r := r) (YoungBasis.chiAB A B))) =
        YoungBasis.chiAB A B := by
    calc
      toMultilinearPoly (n := n)
            (harmonicExtension (n := n) (r := r) (restrictSlice (n := n) (r := r) (YoungBasis.chiAB A B)))
          = toMultilinearPoly (n := n) ((YoungBasis.chiAB A B).eval) := by
              simp [heq]
      _ = YoungBasis.chiAB A B := by
            simpa using (toMultilinearPoly_eval_eq (n := n) (p := YoungBasis.chiAB A B))
  rw [gaussianMeanP_harmonicExtension_sq_eq_sum_coeff_sq_weighted (n := n) (r := r)
    (f := restrictSlice (n := n) (r := r) (YoungBasis.chiAB A B)) (p := p) hp_pos hp_lt_one]
  -- Rewrite the coefficient polynomial using `hpoly` and count the coefficient squares of `chiAB`.
  have hsum :
      (∑ S : Finset (Fin n),
          (p * (1 - p)) ^ S.card *
            (toMultilinearPoly (n := n)
                  (harmonicExtension (n := n) (r := r)
                    (restrictSlice (n := n) (r := r) (YoungBasis.chiAB A B)))).coeff S ^ 2) =
        ∑ S : Finset (Fin n), (p * (1 - p)) ^ S.card * (YoungBasis.chiAB_coeff A B S) ^ 2 := by
    rw [hpoly]
    simp [YoungBasis.chiAB]
  rw [hsum]
  simpa using
    (YoungBasis.sum_weight_mul_chiAB_coeff_sq (n := n) (A := A) (B := B) hcard hdisj
      (w := fun d => (p * (1 - p)) ^ d))

/-- For `0 < p < 1`, the `𝒢_p` mean of `harmonicExtension f · harmonicExtension g` is
`∑_S (p(1-p))^|S| · coeff_S(f) · coeff_S(g)`. -/
lemma gaussianMeanP_harmonicExtension_mul_eq_sum_coeff_mul_weighted {n r : ℕ} [DecidableEq (Fin n)]
    (f g : Slice n r → ℝ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    gaussianMeanP n p (fun x => (harmonicExtension f x) * (harmonicExtension g x)) =
      ∑ S : Finset (Fin n),
        (p * (1 - p)) ^ S.card *
          (toMultilinearPoly (harmonicExtension f)).coeff S *
          (toMultilinearPoly (harmonicExtension g)).coeff S := by
  classical
  -- Remove the mean shift using harmonicity (separately for `f` and `g`).
  unfold gaussianMeanP
  have hshift_f :
      (fun z : Fin n → ℝ =>
          harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * z i)) =
        fun z : Fin n → ℝ =>
          harmonicExtension f (fun i => Real.sqrt (p * (1 - p)) * z i) := by
    funext z
    have h :=
      MultilinearPoly.harmonicExtension_shift_invariant (f := f)
        (x := fun i => Real.sqrt (p * (1 - p)) * z i) (c := p)
    simpa [add_comm, add_left_comm, add_assoc] using h
  have hshift_g :
      (fun z : Fin n → ℝ =>
          harmonicExtension g (fun i => p + Real.sqrt (p * (1 - p)) * z i)) =
        fun z : Fin n → ℝ =>
          harmonicExtension g (fun i => Real.sqrt (p * (1 - p)) * z i) := by
    funext z
    have h :=
      MultilinearPoly.harmonicExtension_shift_invariant (f := g)
        (x := fun i => Real.sqrt (p * (1 - p)) * z i) (c := p)
    simpa [add_comm, add_left_comm, add_assoc] using h
  -- Rewrite `harmonicExtension` as evaluation of its multilinear polynomial.
  have hf_multi : IsMultilinearFn (harmonicExtension f) :=
    (harmonicExtension_spec f).multilinear
  have hg_multi : IsMultilinearFn (harmonicExtension g) :=
    (harmonicExtension_spec g).multilinear
  have heval_f : ∀ x, (toMultilinearPoly (harmonicExtension f)).eval x = harmonicExtension f x :=
    fun x => toMultilinearPoly_eval_eq_of_multilinear (n := n) hf_multi x
  have heval_g : ∀ x, (toMultilinearPoly (harmonicExtension g)).eval x = harmonicExtension g x :=
    fun x => toMultilinearPoly_eval_eq_of_multilinear (n := n) hg_multi x
  have hrepl :
      Gaussian.gaussianMean n (fun z =>
          harmonicExtension f (fun i => Real.sqrt (p * (1 - p)) * z i) *
            harmonicExtension g (fun i => Real.sqrt (p * (1 - p)) * z i)) =
        Gaussian.gaussianMean n (fun z =>
          (toMultilinearPoly (harmonicExtension f)).eval (fun i => Real.sqrt (p * (1 - p)) * z i) *
            (toMultilinearPoly (harmonicExtension g)).eval (fun i => Real.sqrt (p * (1 - p)) * z i)) := by
    congr 1
    funext z
    simp [heval_f, heval_g]
  -- Apply the scaled-input Gaussian bilinear Parseval lemma.
  have hgauss :
      Gaussian.gaussianMean n (fun z =>
          (toMultilinearPoly (harmonicExtension f)).eval (fun i => Real.sqrt (p * (1 - p)) * z i) *
            (toMultilinearPoly (harmonicExtension g)).eval (fun i => Real.sqrt (p * (1 - p)) * z i)) =
        ∑ S : Finset (Fin n),
          (Real.sqrt (p * (1 - p)) ^ (2 * S.card)) *
            (toMultilinearPoly (harmonicExtension f)).coeff S *
            (toMultilinearPoly (harmonicExtension g)).coeff S := by
    simpa using
      (MultilinearPoly.gaussianMean_eval_mul_smul_const (n := n) (c := Real.sqrt (p * (1 - p)))
        (p := toMultilinearPoly (harmonicExtension f))
        (q := toMultilinearPoly (harmonicExtension g)))
  have hp1p_nonneg : 0 ≤ p * (1 - p) := by
    have : 0 ≤ 1 - p := by linarith [hp_lt_one]
    exact mul_nonneg hp_pos.le this
  have hshift :
      (fun z : Fin n → ℝ =>
          harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * z i) *
            harmonicExtension g (fun i => p + Real.sqrt (p * (1 - p)) * z i)) =
        fun z : Fin n → ℝ =>
          harmonicExtension f (fun i => Real.sqrt (p * (1 - p)) * z i) *
            harmonicExtension g (fun i => Real.sqrt (p * (1 - p)) * z i) := by
    funext z
    have hsf :
        harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * z i) =
          harmonicExtension f (fun i => Real.sqrt (p * (1 - p)) * z i) := by
      simpa using congrArg (fun F => F z) hshift_f
    have hsg :
        harmonicExtension g (fun i => p + Real.sqrt (p * (1 - p)) * z i) =
          harmonicExtension g (fun i => Real.sqrt (p * (1 - p)) * z i) := by
      simpa using congrArg (fun F => F z) hshift_g
    simp [hsf, hsg]
  rw [hshift, hrepl, hgauss]
  refine Finset.sum_congr rfl ?_
  intro S _
  simp [MultilinearPoly.sqrt_pow_two_mul (a := p * (1 - p)) hp1p_nonneg]
