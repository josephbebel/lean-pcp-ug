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
import Slice.Harmonic.Extension.Basic
import Slice.Harmonic.JohnsonEigenvalue
import Slice.Harmonic.FallingFactorialApprox
import Boolean.Cube.L2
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
# Biased-cube characters and Fourier coefficients

Fourier analysis on the `p`-biased cube `({0,1}ⁿ, μ_p)`, `0 < p < 1`: the characters
`ω_S(x) = ∏_{i∈S} (x_i - p)/√(p(1-p))` (`cubeCharacter`), the point weight `cubeWeight`, the
weighted inner product `cubeInner` and the Fourier coefficients `cubeFourierCoeff`.

## Main results

* `cubeCharacter_orthonormal`: the characters are orthonormal in `L²(μ_p)`.
* `cubeL2Sq_sum_cubeCharacter`: Parseval's identity for a finite linear combination of
  characters, and its consequences for inner products and differences.
* `cubeL2Sq_sum_le_card_mul_sum_cubeL2Sq` and its variants: Cauchy–Schwarz bounds for
  `‖∑ a_i g_i‖²`, used to transfer an approximation of each character to an approximation of a
  function depending on a set of coordinates (`cubeL2Sq_sum_cubeCharacter_sub_sum_le`).
* `abs_cubeInner_le_sqrt_mul_sqrt`: Cauchy–Schwarz for `cubeInner`; hence `|f̂(S)| ≤ ‖f‖`.
* `cubeCharacter_decomp_along`: the orthogonal decomposition `f = f̂(S) ω_S + η`.
* `lipschitz_cs`: for a `C`-Lipschitz `ψ`, `|𝔼 ψ(f) - 𝔼 ψ(g)| ≤ C ‖f - g‖₂` (FKMW Lemma 3.1).

## References

- Filmus, Kindler, Mossel, Wimmer (FKMW): "Invariance Principle on the Slice" (CCC 2016).
-/

namespace Boolean

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}

namespace MultilinearPoly
open Probability Slice

open scoped BigOperators

/-! ### Characters of the biased cube -/

/-- **Fourier character on the biased cube**

For a subset S ⊆ [n], the Fourier character ω_S : {0,1}ⁿ → ℝ under the biased
product measure μ_p (where each coordinate is 1 with probability p) is:

  ω_S(x) = ∏_{i∈S} ((x_i - p) / √(p(1-p)))

These characters form an orthonormal basis for L²(μ_p):
  ⟨ω_S, ω_T⟩_{μ_p} = 1 if S = T, 0 otherwise

**Reference**: Filmus–Kindler–Mossel–Wimmer, Section 2.1. -/
noncomputable def cubeCharacter (n : ℕ) (p : ℝ) (S : Finset (Fin n)) : (Fin n → Bool) → ℝ :=
  fun x => ∏ i ∈ S, ((if x i then 1 else 0) - p) / Real.sqrt (p * (1 - p))

/-- The single-coordinate factor `(x_i - p)/√(p(1-p))` has mean `0` under `μ_p`. -/
lemma cubeCharacter_single_avg_zero (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    p * ((1 - p) / Real.sqrt (p * (1 - p))) +
    (1 - p) * ((-p) / Real.sqrt (p * (1 - p))) = 0 := by
  have h_pq_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
  have h_sqrt_ne : Real.sqrt (p * (1 - p)) ≠ 0 := Real.sqrt_ne_zero'.mpr h_pq_pos
  field_simp
  ring

/-- The single-coordinate factor `(x_i - p)/√(p(1-p))` has second moment `1` under `μ_p`. -/
lemma cubeCharacter_single_avg_one (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    p * ((1 - p) / Real.sqrt (p * (1 - p)))^2 +
    (1 - p) * ((-p) / Real.sqrt (p * (1 - p)))^2 = 1 := by
  have h_pq_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
  have h_sqrt_pos : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr h_pq_pos
  have h_sqrt_ne : Real.sqrt (p * (1 - p)) ≠ 0 := ne_of_gt h_sqrt_pos
  have h_sq : Real.sqrt (p * (1 - p))^2 = p * (1 - p) := Real.sq_sqrt (le_of_lt h_pq_pos)
  field_simp
  rw [h_sq]
  ring

/-- The `μ_p`-expectation of the coordinate-`i` factor of `ω_S · ω_T`, as a function of whether
`i ∈ S` (`inS`) and whether `i ∈ T` (`inT`). -/
noncomputable def cubeCharacterFactor (p : ℝ) (inS inT : Bool) : ℝ :=
  if inS then
    if inT then
      -- i ∈ S ∩ T: E[(x_i - p)²/(p(1-p))]
      p * ((1 - p) / Real.sqrt (p * (1 - p)))^2 +
      (1 - p) * ((-p) / Real.sqrt (p * (1 - p)))^2
    else
      -- i ∈ S \ T: E[(x_i - p)/√(p(1-p))]
      p * ((1 - p) / Real.sqrt (p * (1 - p))) +
      (1 - p) * ((-p) / Real.sqrt (p * (1 - p)))
  else
    if inT then
      -- i ∈ T \ S: E[(x_i - p)/√(p(1-p))]
      p * ((1 - p) / Real.sqrt (p * (1 - p))) +
      (1 - p) * ((-p) / Real.sqrt (p * (1 - p)))
    else
      -- i ∉ S ∪ T: E[1] = 1
      1

/-- The per-coordinate factor equals 1 when i ∈ S ∩ T. -/
lemma cubeCharacterFactor_inter (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    cubeCharacterFactor p true true = 1 := by
  simp only [cubeCharacterFactor, ↓reduceIte]
  exact cubeCharacter_single_avg_one p hp_pos hp_lt_one

/-- The per-coordinate factor equals 0 when i ∈ S Δ T. -/
lemma cubeCharacterFactor_symmDiff (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (inS inT : Bool) (h : inS ≠ inT) :
    cubeCharacterFactor p inS inT = 0 := by
  cases inS <;> cases inT <;> simp_all [cubeCharacterFactor, cubeCharacter_single_avg_zero p hp_pos hp_lt_one]

/-- The per-coordinate factor equals 1 when i ∉ S ∪ T. -/
lemma cubeCharacterFactor_outside (p : ℝ) :
    cubeCharacterFactor p false false = 1 := by
  simp [cubeCharacterFactor]

/-- The coordinate-`i` factor of `ω_S · ω_T` at the bit `b`, multiplied by the `μ_p`-weight of
`b`. -/
noncomputable def cubeCharacterWeighted (p : ℝ) (inS inT : Bool) (b : Bool) : ℝ :=
  let charVal := ((if b then 1 else 0) - p) / Real.sqrt (p * (1 - p))
  let weight := if b then p else (1 - p)
  (if inS then charVal else 1) * (if inT then charVal else 1) * weight

/-- Summing `cubeCharacterWeighted` over `b : Bool` gives `cubeCharacterFactor`. -/
lemma cubeCharacterWeighted_sum (p : ℝ)
    (inS inT : Bool) :
    (∑ b : Bool, cubeCharacterWeighted p inS inT b) = cubeCharacterFactor p inS inT := by
  simp only [Fintype.sum_bool, cubeCharacterWeighted, cubeCharacterFactor]
  cases inS <;> cases inT <;> simp <;> ring

/-- The integrand factors as a product over all coordinates. -/
lemma cube_integrand_eq_prod (n : ℕ) (p : ℝ) (S T : Finset (Fin n))
    (x : Fin n → Bool) :
    cubeCharacter n p S x * cubeCharacter n p T x *
      ∏ i : Fin n, (if x i then p else (1 - p)) =
    ∏ i : Fin n, cubeCharacterWeighted p (i ∈ S) (i ∈ T) (x i) := by
  classical
  simp only [cubeCharacter, cubeCharacterWeighted]
  -- The character products only contribute factors for i ∈ S (resp. T).
  -- Rewrite `∏_{i∈S} f(x_i)` as `∏_i (if i ∈ S then f(x_i) else 1)`.
  have hS : ∏ i ∈ S, ((if x i then 1 else 0) - p) / Real.sqrt (p * (1 - p)) =
      ∏ i : Fin n, if i ∈ S then ((if x i then 1 else 0) - p) / Real.sqrt (p * (1 - p)) else 1 := by
    rw [← Finset.prod_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hT : ∏ i ∈ T, ((if x i then 1 else 0) - p) / Real.sqrt (p * (1 - p)) =
      ∏ i : Fin n, if i ∈ T then ((if x i then 1 else 0) - p) / Real.sqrt (p * (1 - p)) else 1 := by
    rw [← Finset.prod_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hS, hT]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  ext i
  simp only [decide_eq_true_eq]

/-- The `μ_p`-weighted sum of `ω_S · ω_T` over the cube is the product of the per-coordinate
expectations `cubeCharacterFactor` (Fubini for the product measure). -/
lemma cube_sum_eq_prod_factor (n : ℕ) (p : ℝ)
    (S T : Finset (Fin n)) :
    (∑ x : Fin n → Bool, cubeCharacter n p S x * cubeCharacter n p T x *
      ∏ i : Fin n, if x i then p else (1 - p)) =
    ∏ i : Fin n, cubeCharacterFactor p (i ∈ S) (i ∈ T) := by
  classical
  -- The integrand factors as a product over coordinates.
  have h1 : ∀ x, cubeCharacter n p S x * cubeCharacter n p T x *
      ∏ i : Fin n, (if x i then p else (1 - p)) =
      ∏ i : Fin n, cubeCharacterWeighted p (i ∈ S) (i ∈ T) (x i) :=
    cube_integrand_eq_prod n p S T
  simp_rw [h1]
  -- Fubini for the product measure: ∑_x ∏_i g(i, x_i) = ∏_i ∑_b g(i, b).
  rw [← Fintype.piFinset_univ]
  rw [Finset.sum_prod_piFinset]
  -- Each coordinate sum is `cubeCharacterFactor`.
  congr 1
  ext i
  exact cubeCharacterWeighted_sum p (decide (i ∈ S)) (decide (i ∈ T))

/-- For `0 < p < 1` the cube characters are orthonormal: `⟨ω_S, ω_T⟩_{μ_p} = δ_{S,T}`. -/
lemma cubeCharacter_orthonormal (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (S T : Finset (Fin n)) :
    (∑ x : Fin n → Bool, cubeCharacter n p S x * cubeCharacter n p T x *
      ∏ i : Fin n, if x i then p else (1 - p)) = if S = T then 1 else 0 := by
  rw [cube_sum_eq_prod_factor n p S T]
  by_cases hST : S = T
  case pos =>
    -- Case S = T: each factor is 1
    subst hST
    simp only [ite_true]
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : i ∈ S
    · simp only [hi, decide_true]
      exact cubeCharacterFactor_inter p hp_pos hp_lt_one
    · simp only [hi, decide_false]
      exact cubeCharacterFactor_outside p
  case neg =>
    -- Case S ≠ T: there exists i with factor = 0
    simp only [hST, ite_false]
    -- Some coordinate lies in the symmetric difference.
    have h_exists : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra h_all
      push Not at h_all
      apply hST
      ext i
      specialize h_all i
      tauto
    obtain ⟨i, hi⟩ := h_exists
    -- The product contains a zero factor
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hi with
    | inl h =>
      simp only [h.1, h.2, decide_true, decide_false]
      exact cubeCharacterFactor_symmDiff p hp_pos hp_lt_one true false (by simp)
    | inr h =>
      simp only [h.1, h.2, decide_true, decide_false]
      exact cubeCharacterFactor_symmDiff p hp_pos hp_lt_one false true (by simp)

/-- `L²(μ_p)` of a finite linear combination of cube characters.

This is the cube-side Parseval identity restricted to a finite character set: by orthonormality,
cross terms vanish and only the diagonal coefficients remain. -/
lemma cubeL2Sq_sum_cubeCharacter (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (s : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ) :
    cubeL2Sq n p (fun x => ∑ S ∈ s, c S * cubeCharacter n p S x) =
      ∑ S ∈ s, (c S) ^ 2 := by
  classical
  -- Expand the square and compute the weighted sum using orthonormality.
  unfold cubeL2Sq
  set w : (Fin n → Bool) → ℝ := fun x => ∏ i : Fin n, if x i then p else (1 - p)
  change
    (Finset.univ.sum (fun x : Fin n → Bool =>
        (∑ S ∈ s, c S * cubeCharacter n p S x) ^ 2 * w x)) =
      ∑ S ∈ s, (c S) ^ 2
  have h_expand (x : Fin n → Bool) :
      (∑ S ∈ s, c S * cubeCharacter n p S x) ^ 2 * w x =
        ∑ S ∈ s, ∑ T ∈ s,
          (c S * c T) *
            (cubeCharacter n p S x * cubeCharacter n p T x * w x) := by
    simp [pow_two, w]
    have h_prod :
        (∑ S ∈ s, c S * cubeCharacter n p S x) * (∑ T ∈ s, c T * cubeCharacter n p T x) =
          ∑ S ∈ s, ∑ T ∈ s,
            (c S * cubeCharacter n p S x) * (c T * cubeCharacter n p T x) := by
      simpa using
        (Finset.sum_mul_sum s s
          (fun S : Finset (Fin n) => c S * cubeCharacter n p S x)
          (fun T : Finset (Fin n) => c T * cubeCharacter n p T x))
    rw [h_prod]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro S hS
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro T hT
    ring
  have hLHS :
      (Finset.univ.sum (fun x : Fin n → Bool =>
          (∑ S ∈ s, c S * cubeCharacter n p S x) ^ 2 * w x)) =
        Finset.univ.sum (fun x : Fin n → Bool =>
          ∑ S ∈ s, ∑ T ∈ s,
            (c S * c T) *
              (cubeCharacter n p S x * cubeCharacter n p T x * w x)) := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    simpa using h_expand (x := x)
  rw [hLHS]
  -- Swap summations: sum over characters first, then over cube points.
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro S hS
  -- For fixed `S`, swap the cube sum with the `T`-sum.
  rw [Finset.sum_comm]
  -- Evaluate the inner cube sum for each `T` using orthonormality.
  have h_inner (T : Finset (Fin n)) :
      (∑ x : Fin n → Bool,
          (c S * c T) * (cubeCharacter n p S x * cubeCharacter n p T x * w x)) =
        if S = T then c S * c T else 0 := by
    have h_pull :
        (∑ x : Fin n → Bool,
            (c S * c T) * (cubeCharacter n p S x * cubeCharacter n p T x * w x)) =
          (c S * c T) *
            ∑ x : Fin n → Bool, cubeCharacter n p S x * cubeCharacter n p T x * w x := by
      simp [Finset.mul_sum, mul_assoc]
    rw [h_pull]
    have hST :
        (∑ x : Fin n → Bool,
            cubeCharacter n p S x * cubeCharacter n p T x * w x) = if S = T then 1 else 0 := by
      simpa [w, mul_assoc, mul_left_comm, mul_comm] using cubeCharacter_orthonormal n p hp_pos hp_lt_one S T
    by_cases hEq : S = T
    · subst hEq
      simp [hST]
    · simp [hST, hEq]
  -- Only the diagonal term `T = S` survives.
  have hTsum :
      (∑ T ∈ s,
          ∑ x : Fin n → Bool,
            (c S * c T) * (cubeCharacter n p S x * cubeCharacter n p T x * w x)) =
        c S * c S := by
    have h_rewrite :
        (∑ T ∈ s,
            ∑ x : Fin n → Bool,
              (c S * c T) * (cubeCharacter n p S x * cubeCharacter n p T x * w x)) =
          ∑ T ∈ s, (if S = T then c S * c T else 0) := by
      refine Finset.sum_congr rfl ?_
      intro T hT
      simp [h_inner T]
    rw [h_rewrite]
    refine (Finset.sum_eq_single_of_mem S hS ?_).trans ?_
    · intro T hT hTS
      have hST : S ≠ T := by
        intro h
        exact hTS h.symm
      simp [hST]
    · simp
  simpa [pow_two] using hTsum

/-- Cube characters have unit `μ_p`-`L²` norm. -/
lemma cubeL2Sq_cubeCharacter (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (S : Finset (Fin n)) :
    cubeL2Sq n p (cubeCharacter n p S) = 1 := by
  -- This is the diagonal case of orthonormality.
  have h :=
    cubeCharacter_orthonormal n p hp_pos hp_lt_one S S
  simpa [cubeL2Sq, pow_two, mul_assoc, mul_left_comm, mul_comm] using h

/-- If `g` is a finite linear combination of cube characters, then its `μ_p`-`L²` norm is the
sum of the squared coefficients. -/
lemma cubeL2Sq_eq_sum_sq_of_eq_sum_cubeCharacter (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (g : (Fin n → Bool) → ℝ) (s : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ)
    (hg : ∀ x, g x = ∑ S ∈ s, c S * cubeCharacter n p S x) :
    cubeL2Sq n p g = ∑ S ∈ s, (c S) ^ 2 := by
  classical
  have hg' :
      cubeL2Sq n p g = cubeL2Sq n p (fun x => ∑ S ∈ s, c S * cubeCharacter n p S x) := by
    unfold cubeL2Sq
    simp [hg]
  rw [hg']
  exact cubeL2Sq_sum_cubeCharacter n p hp_pos hp_lt_one s c

/-- Weight of a point `x ∈ {0,1}^n` under the biased product measure `μ_p`. -/
noncomputable def cubeWeight (n : ℕ) (p : ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if x i then p else (1 - p)

/-- The biased cube weight sums to `1` (the product measure is a probability measure). -/
lemma sum_cubeWeight_eq_one (n : ℕ) (p : ℝ) :
    (∑ x : Fin n → Bool, cubeWeight n p x) = 1 := by
  classical
  unfold cubeWeight
  -- Factorization: sum over the cube equals product of per-coordinate sums.
  rw [← Fintype.piFinset_univ]
  let g : Fin n → Bool → ℝ := fun _ b => if b then p else (1 - p)
  have hg : (fun x : Fin n → Bool => ∏ i : Fin n, if x i then p else (1 - p)) =
      fun x : Fin n → Bool => ∏ i : Fin n, g i (x i) := by
    rfl
  simp_rw [hg]
  rw [Finset.sum_prod_piFinset]
  -- Each coordinate sum is `p + (1-p) = 1`.
  simp [g]

/-- Nonnegativity of the biased cube weight, assuming `0 ≤ p ≤ 1`. -/
lemma cubeWeight_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin n → Bool) :
    0 ≤ cubeWeight n p x := by
  classical
  unfold cubeWeight
  refine Finset.prod_nonneg ?_
  intro i hi
  by_cases hx : x i
  · simp [hx, hp0]
  · have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    simp [hx, this]

/-- Cauchy–Schwarz for the biased cube `L²` norm of a finite sum: for `0 ≤ p ≤ 1`,
`‖∑_{i∈s} a_i g_i‖² ≤ |s| · ∑_{i∈s} ‖a_i g_i‖²`. -/
lemma cubeL2Sq_sum_le_card_mul_sum_cubeL2Sq (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Finset ι) (a : ι → ℝ) (g : ι → (Fin n → Bool) → ℝ) :
    cubeL2Sq n p (fun x => ∑ i ∈ s, a i * g i x) ≤
      (s.card : ℝ) * ∑ i ∈ s, cubeL2Sq n p (fun x => a i * g i x) := by
  classical
  -- Pointwise inequality: `(∑ u_i)^2 ≤ card * ∑ u_i^2`.
  have h_point (x : Fin n → Bool) :
      (∑ i ∈ s, a i * g i x) ^ 2 ≤
        (s.card : ℝ) * ∑ i ∈ s, (a i * g i x) ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => a i * g i x))
  -- Multiply by the nonnegative weight and sum over `x`.
  unfold cubeL2Sq
  have hw_nonneg : ∀ x : Fin n → Bool, 0 ≤ cubeWeight n p x :=
    fun x => cubeWeight_nonneg n hp0 hp1 x
  have hsum :
      (∑ x : Fin n → Bool, (∑ i ∈ s, a i * g i x) ^ 2 * cubeWeight n p x) ≤
        ∑ x : Fin n → Bool, ((s.card : ℝ) * ∑ i ∈ s, (a i * g i x) ^ 2) * cubeWeight n p x := by
    refine Finset.sum_le_sum ?_
    intro x hx
    have := mul_le_mul_of_nonneg_right (h_point x) (hw_nonneg x)
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  -- Rearrange the RHS: pull out `card` and swap the finite sums.
  have hrewrite :
      (∑ x : Fin n → Bool, ((s.card : ℝ) * ∑ i ∈ s, (a i * g i x) ^ 2) * cubeWeight n p x) =
        (s.card : ℝ) * ∑ i ∈ s, ∑ x : Fin n → Bool, (a i * g i x) ^ 2 * cubeWeight n p x := by
    classical
    have h0 :
        (Finset.univ.sum fun x : Fin n → Bool =>
            ((s.card : ℝ) * ∑ i ∈ s, (a i * g i x) ^ 2) * cubeWeight n p x) =
          (s.card : ℝ) * Finset.univ.sum fun x : Fin n → Bool =>
            (∑ i ∈ s, (a i * g i x) ^ 2) * cubeWeight n p x := by
      have h_pointwise :
          (Finset.univ.sum fun x : Fin n → Bool =>
              ((s.card : ℝ) * ∑ i ∈ s, (a i * g i x) ^ 2) * cubeWeight n p x) =
            Finset.univ.sum fun x : Fin n → Bool =>
              (s.card : ℝ) * ((∑ i ∈ s, (a i * g i x) ^ 2) * cubeWeight n p x) := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        ring
      rw [h_pointwise]
      simpa using
        (Finset.mul_sum (s := (Finset.univ : Finset (Fin n → Bool)))
          (f := fun x : Fin n → Bool => (∑ i ∈ s, (a i * g i x) ^ 2) * cubeWeight n p x)
          (a := (s.card : ℝ))).symm
    rw [h0]
    have h1 :
        (Finset.univ.sum fun x : Fin n → Bool =>
            (∑ i ∈ s, (a i * g i x) ^ 2) * cubeWeight n p x) =
          Finset.univ.sum fun x : Fin n → Bool =>
            ∑ i ∈ s, (a i * g i x) ^ 2 * cubeWeight n p x := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (Finset.sum_mul (s := s) (f := fun i => (a i * g i x) ^ 2) (a := cubeWeight n p x))
    rw [h1]
    -- Swap the `x`-sum with the `i`-sum.
    simpa [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using
      congrArg (fun t => (s.card : ℝ) * t)
        (Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Bool))) (t := s)
          (f := fun x i => (a i * g i x) ^ 2 * cubeWeight n p x))
  calc
    (∑ x : Fin n → Bool, (∑ i ∈ s, a i * g i x) ^ 2 * ∏ j : Fin n, if x j then p else (1 - p))
        ≤ ∑ x : Fin n → Bool, ((s.card : ℝ) * ∑ i ∈ s, (a i * g i x) ^ 2) * cubeWeight n p x := by
            simpa [cubeWeight] using hsum
    _ = (s.card : ℝ) * ∑ i ∈ s, ∑ x : Fin n → Bool, (a i * g i x) ^ 2 * cubeWeight n p x := hrewrite
    _ = (s.card : ℝ) * ∑ i ∈ s, cubeL2Sq n p (fun x => a i * g i x) := by
          simp [cubeL2Sq, cubeWeight]

/-- Scaling in `cubeL2Sq`: `‖a·f‖² = a² ‖f‖²`. -/
lemma cubeL2Sq_smul (n : ℕ) (p : ℝ) (a : ℝ) (f : (Fin n → Bool) → ℝ) :
    cubeL2Sq n p (fun x => a * f x) = a ^ 2 * cubeL2Sq n p f := by
  classical
  unfold cubeL2Sq
  simp [pow_two, mul_assoc, mul_left_comm, mul_comm, Finset.mul_sum]

/-- Coefficient-weighted Cauchy–Schwarz bound on the cube: the `L²(μ_p)` norm of a finite sum
is bounded by `|s|` times the sum of coefficient squares times the component norms. -/
lemma cubeL2Sq_sum_le_card_mul_sum_sq_mul_cubeL2Sq (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Finset ι) (a : ι → ℝ) (g : ι → (Fin n → Bool) → ℝ) :
    cubeL2Sq n p (fun x => ∑ i ∈ s, a i * g i x) ≤
      (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2 * cubeL2Sq n p (g i) := by
  classical
  have h :=
    cubeL2Sq_sum_le_card_mul_sum_cubeL2Sq (n := n) (p := p) hp0 hp1 s a g
  -- Rewrite each component `cubeL2Sq` using `cubeL2Sq_smul`.
  have hrewrite :
      (∑ i ∈ s, cubeL2Sq n p (fun x => a i * g i x)) =
        ∑ i ∈ s, (a i) ^ 2 * cubeL2Sq n p (g i) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp [cubeL2Sq_smul]
  simpa [hrewrite] using h

/-- Cauchy–Schwarz for an error of linear combinations: for `0 ≤ p ≤ 1`,
`‖∑_{i∈s} a_i (u_i - v_i)‖² ≤ |s| · ∑_{i∈s} a_i² ‖u_i - v_i‖²`. -/
lemma cubeL2Sq_sum_sub_le_card_mul_sum_sq_mul_cubeL2Sq_sub (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Finset ι) (a : ι → ℝ) (u v : ι → (Fin n → Bool) → ℝ) :
    cubeL2Sq n p (fun x => ∑ i ∈ s, a i * (u i x - v i x)) ≤
      (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2 * cubeL2Sq n p (fun x => u i x - v i x) := by
  -- Apply the coefficient-weighted Cauchy–Schwarz lemma with `g i := u i - v i`.
  simpa [sub_eq_add_neg, mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm] using
    (cubeL2Sq_sum_le_card_mul_sum_sq_mul_cubeL2Sq (n := n) (p := p) hp0 hp1 s a
      (fun i x => u i x - v i x))

/-- The case `s = coords.powerset` of `cubeL2Sq_sum_sub_le_card_mul_sum_sq_mul_cubeL2Sq_sub`,
where the loss `|s|` is `2^{|coords|}`. -/
lemma cubeL2Sq_sum_sub_le_two_pow_card_mul_sum_sq_mul_cubeL2Sq_sub (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (coords : Finset (Fin n)) (a : Finset (Fin n) → ℝ)
    (u v : Finset (Fin n) → (Fin n → Bool) → ℝ) :
    cubeL2Sq n p (fun x => ∑ S ∈ coords.powerset, a S * (u S x - v S x)) ≤
      ((2 : ℕ) ^ coords.card : ℝ) *
        ∑ S ∈ coords.powerset, (a S) ^ 2 * cubeL2Sq n p (fun x => u S x - v S x) := by
  classical
  have h :=
    cubeL2Sq_sum_sub_le_card_mul_sum_sq_mul_cubeL2Sq_sub (n := n) (p := p) hp0 hp1
      (s := coords.powerset) (a := a) (u := u) (v := v)
  simpa using (h.trans_eq (by
    congr 2
    simp))

/-- Transfer of character approximations to linear combinations: if for every `S ⊆ coords`
`‖ω_S - tilde S‖² ≤ ε S`, then `f = ∑_{S ⊆ coords} hat S · ω_S` and
`fT = ∑_{S ⊆ coords} hat S · tilde S` satisfy `‖f - fT‖² ≤ 2^{|coords|} ∑_S (hat S)² ε S`. -/
lemma cubeL2Sq_sum_cubeCharacter_sub_sum_le (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (coords : Finset (Fin n))
    (hat : Finset (Fin n) → ℝ)
    (tilde : Finset (Fin n) → (Fin n → Bool) → ℝ)
    (ε : Finset (Fin n) → ℝ)
    (hε : ∀ S ∈ coords.powerset,
      cubeL2Sq n p (fun x => cubeCharacter n p S x - tilde S x) ≤ ε S) :
    let f : (Fin n → Bool) → ℝ := fun x => ∑ S ∈ coords.powerset, hat S * cubeCharacter n p S x
    let fT : (Fin n → Bool) → ℝ := fun x => ∑ S ∈ coords.powerset, hat S * tilde S x
    cubeL2Sq n p (fun x => f x - fT x) ≤
      ((2 : ℕ) ^ coords.card : ℝ) * ∑ S ∈ coords.powerset, (hat S) ^ 2 * ε S := by
  classical
  intro f fT
  -- Rewrite `f - fT` as a sum of coefficients times differences.
  have hdiff :
      (fun x => f x - fT x) =
        fun x => ∑ S ∈ coords.powerset, hat S * (cubeCharacter n p S x - tilde S x) := by
    funext x
    simp [f, fT, sub_eq_add_neg, Finset.sum_add_distrib, mul_add]
  -- Apply the powerset-indexed Cauchy–Schwarz bound.
  have h0 :=
    cubeL2Sq_sum_sub_le_two_pow_card_mul_sum_sq_mul_cubeL2Sq_sub (n := n) (p := p) hp0 hp1
      (coords := coords) (a := hat) (u := fun S x => cubeCharacter n p S x) (v := tilde)
  -- Rewrite and bound termwise using `hε`.
  have h1 :
      ∑ S ∈ coords.powerset, (hat S) ^ 2 * cubeL2Sq n p (fun x => cubeCharacter n p S x - tilde S x) ≤
        ∑ S ∈ coords.powerset, (hat S) ^ 2 * ε S := by
    refine Finset.sum_le_sum ?_
    intro S hS
    have := hε S hS
    have hhat : 0 ≤ (hat S) ^ 2 := sq_nonneg (hat S)
    exact mul_le_mul_of_nonneg_left this hhat
  have hmain :
      cubeL2Sq n p (fun x => ∑ S ∈ coords.powerset, hat S * (cubeCharacter n p S x - tilde S x)) ≤
        ((2 : ℕ) ^ coords.card : ℝ) *
          ∑ S ∈ coords.powerset, (hat S) ^ 2 * ε S := by
    calc
      cubeL2Sq n p (fun x => ∑ S ∈ coords.powerset, hat S * (cubeCharacter n p S x - tilde S x))
          ≤ ((2 : ℕ) ^ coords.card : ℝ) *
              ∑ S ∈ coords.powerset, (hat S) ^ 2 *
                cubeL2Sq n p (fun x => cubeCharacter n p S x - tilde S x) := h0
      _ ≤ ((2 : ℕ) ^ coords.card : ℝ) * ∑ S ∈ coords.powerset, (hat S) ^ 2 * ε S := by
            exact mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ((2 : ℕ) ^ coords.card : ℝ))
  simpa [hdiff] using hmain

/-- Weighted `L²` inner product on the biased cube `({0,1}^n, μ_p)`. -/
noncomputable def cubeInner (n : ℕ) (p : ℝ) (f g : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x : Fin n → Bool, f x * g x * cubeWeight n p x

notation "⟪" f ", " g "⟫cube[" n "," p "]" => cubeInner n p f g

lemma cubeL2Sq_eq_cubeInner (n : ℕ) (p : ℝ) (f : (Fin n → Bool) → ℝ) :
    cubeL2Sq n p f = ⟪f, f⟫cube[n,p] := by
  simp [cubeL2Sq, cubeInner, cubeWeight, pow_two, mul_assoc]

lemma cubeInner_comm (n : ℕ) (p : ℝ) (f g : (Fin n → Bool) → ℝ) :
    ⟪f, g⟫cube[n,p] = ⟪g, f⟫cube[n,p] := by
  classical
  unfold cubeInner cubeWeight
  refine Finset.sum_congr rfl ?_
  intro x hx
  ring

lemma cubeInner_add_left (n : ℕ) (p : ℝ) (f₁ f₂ g : (Fin n → Bool) → ℝ) :
    ⟪(fun x => f₁ x + f₂ x), g⟫cube[n,p] = ⟪f₁, g⟫cube[n,p] + ⟪f₂, g⟫cube[n,p] := by
  unfold cubeInner cubeWeight
  simp [mul_add, add_mul, mul_assoc, mul_comm, Finset.sum_add_distrib]

lemma cubeInner_add_right (n : ℕ) (p : ℝ) (f g₁ g₂ : (Fin n → Bool) → ℝ) :
    ⟪f, (fun x => g₁ x + g₂ x)⟫cube[n,p] = ⟪f, g₁⟫cube[n,p] + ⟪f, g₂⟫cube[n,p] := by
  simpa [cubeInner_comm] using (cubeInner_add_left n p g₁ g₂ f)

lemma cubeInner_smul_left (n : ℕ) (p : ℝ) (a : ℝ) (f g : (Fin n → Bool) → ℝ) :
    ⟪(fun x => a * f x), g⟫cube[n,p] = a * ⟪f, g⟫cube[n,p] := by
  unfold cubeInner cubeWeight
  simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

lemma cubeInner_smul_right (n : ℕ) (p : ℝ) (a : ℝ) (f g : (Fin n → Bool) → ℝ) :
    ⟪f, (fun x => a * g x)⟫cube[n,p] = a * ⟪f, g⟫cube[n,p] := by
  simpa [cubeInner_comm] using (cubeInner_smul_left n p a g f)

lemma cubeInner_neg_left (n : ℕ) (p : ℝ) (f g : (Fin n → Bool) → ℝ) :
    ⟪(fun x => -f x), g⟫cube[n,p] = -⟪f, g⟫cube[n,p] := by
  unfold cubeInner cubeWeight
  simp [mul_assoc, mul_comm, Finset.sum_neg_distrib]

lemma cubeInner_neg_right (n : ℕ) (p : ℝ) (f g : (Fin n → Bool) → ℝ) :
    ⟪f, (fun x => -g x)⟫cube[n,p] = -⟪f, g⟫cube[n,p] := by
  simpa [cubeInner_comm] using (cubeInner_neg_left n p g f)

lemma cubeInner_sub_left (n : ℕ) (p : ℝ) (f₁ f₂ g : (Fin n → Bool) → ℝ) :
    ⟪(fun x => f₁ x - f₂ x), g⟫cube[n,p] = ⟪f₁, g⟫cube[n,p] - ⟪f₂, g⟫cube[n,p] := by
  simp [sub_eq_add_neg, cubeInner_add_left, cubeInner_neg_left]

lemma cubeInner_sub_right (n : ℕ) (p : ℝ) (f g₁ g₂ : (Fin n → Bool) → ℝ) :
    ⟪f, (fun x => g₁ x - g₂ x)⟫cube[n,p] = ⟪f, g₁⟫cube[n,p] - ⟪f, g₂⟫cube[n,p] := by
  simpa [cubeInner_comm] using (cubeInner_sub_left n p g₁ g₂ f)

lemma cubeL2Sq_sub_eq (n : ℕ) (p : ℝ) (f g : (Fin n → Bool) → ℝ) :
    cubeL2Sq n p (fun x => f x - g x) =
      cubeL2Sq n p f + cubeL2Sq n p g - 2 * ⟪f, g⟫cube[n,p] := by
  classical
  -- Expand `‖f-g‖² = ⟪f-g, f-g⟫`.
  rw [cubeL2Sq_eq_cubeInner, cubeL2Sq_eq_cubeInner, cubeL2Sq_eq_cubeInner]
  have hgf : ⟪g, f⟫cube[n,p] = ⟪f, g⟫cube[n,p] := by
    simp [cubeInner_comm]
  calc
    ⟪(fun x => f x - g x), (fun x => f x - g x)⟫cube[n,p]
        =
        ⟪f, (fun x => f x - g x)⟫cube[n,p] - ⟪g, (fun x => f x - g x)⟫cube[n,p] := by
          simp [cubeInner_sub_left]
    _ =
        (⟪f, f⟫cube[n,p] - ⟪f, g⟫cube[n,p]) - (⟪g, f⟫cube[n,p] - ⟪g, g⟫cube[n,p]) := by
          simp [cubeInner_sub_right]
    _ = ⟪f, f⟫cube[n,p] + ⟪g, g⟫cube[n,p] - 2 * ⟪f, g⟫cube[n,p] := by
          simp [hgf, two_mul, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

lemma cubeL2Sq_sub_comm (n : ℕ) (p : ℝ) (f g : (Fin n → Bool) → ℝ) :
    cubeL2Sq n p (fun x => f x - g x) = cubeL2Sq n p (fun x => g x - f x) := by
  classical
  unfold cubeL2Sq
  refine Finset.sum_congr rfl ?_
  intro x hx
  have : (f x - g x) ^ 2 = (g x - f x) ^ 2 := by
    ring
  simp [this]

lemma cubeL2Sq_add_eq (n : ℕ) (p : ℝ) (f g : (Fin n → Bool) → ℝ) :
    cubeL2Sq n p (fun x => f x + g x) =
      cubeL2Sq n p f + cubeL2Sq n p g + 2 * ⟪f, g⟫cube[n,p] := by
  classical
  -- Expand `‖f+g‖² = ⟪f+g, f+g⟫`.
  rw [cubeL2Sq_eq_cubeInner, cubeL2Sq_eq_cubeInner, cubeL2Sq_eq_cubeInner]
  calc
    ⟪(fun x => f x + g x), (fun x => f x + g x)⟫cube[n,p]
        =
        ⟪f, (fun x => f x + g x)⟫cube[n,p] + ⟪g, (fun x => f x + g x)⟫cube[n,p] := by
          simp [cubeInner_add_left]
    _ =
        (⟪f, f⟫cube[n,p] + ⟪f, g⟫cube[n,p]) + (⟪g, f⟫cube[n,p] + ⟪g, g⟫cube[n,p]) := by
          simp [cubeInner_add_right, add_assoc]
    _ = ⟪f, f⟫cube[n,p] + ⟪g, g⟫cube[n,p] + 2 * ⟪f, g⟫cube[n,p] := by
          have hgf : ⟪g, f⟫cube[n,p] = ⟪f, g⟫cube[n,p] := by
            simp [cubeInner_comm]
          simp [hgf, two_mul, add_assoc, add_left_comm, add_comm]

lemma cubeInner_sum_left (n : ℕ) (p : ℝ) (s : Finset ι) (F : ι → (Fin n → Bool) → ℝ)
    (g : (Fin n → Bool) → ℝ) :
    ⟪(fun x => ∑ i ∈ s, F i x), g⟫cube[n,p] = ∑ i ∈ s, ⟪F i, g⟫cube[n,p] := by
  classical
  unfold cubeInner cubeWeight
  change
    (Finset.univ.sum fun x : Fin n → Bool =>
        (∑ i ∈ s, F i x) * g x * ∏ j : Fin n, if x j then p else (1 - p)) =
      ∑ i ∈ s, Finset.univ.sum fun x : Fin n → Bool =>
        F i x * g x * ∏ j : Fin n, if x j then p else (1 - p)
  have hx (x : Fin n → Bool) :
      (∑ i ∈ s, F i x) * (g x * ∏ j : Fin n, if x j then p else (1 - p)) =
        ∑ i ∈ s, F i x * (g x * ∏ j : Fin n, if x j then p else (1 - p)) := by
    simp [Finset.sum_mul]
  have hLHS :
      (Finset.univ.sum fun x : Fin n → Bool =>
          (∑ i ∈ s, F i x) * g x * ∏ j : Fin n, if x j then p else (1 - p)) =
        Finset.univ.sum fun x : Fin n → Bool =>
          ∑ i ∈ s, F i x * g x * ∏ j : Fin n, if x j then p else (1 - p) := by
    refine Finset.sum_congr rfl ?_
    intro x hx'
    simpa [mul_assoc] using (hx x)
  rw [hLHS]
  -- Swap the two finite sums (`x ∈ univ` and `i ∈ s`).
  simpa using
    (Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Bool))) (t := s)
      (f := fun x i => F i x * g x * ∏ j : Fin n, if x j then p else (1 - p)))

lemma cubeInner_sum_right (n : ℕ) (p : ℝ) (s : Finset ι) (f : (Fin n → Bool) → ℝ)
    (G : ι → (Fin n → Bool) → ℝ) :
    ⟪f, (fun x => ∑ i ∈ s, G i x)⟫cube[n,p] = ∑ i ∈ s, ⟪f, G i⟫cube[n,p] := by
  simpa [cubeInner_comm] using (cubeInner_sum_left n p s G f)

lemma cubeInner_cubeCharacter (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (S T : Finset (Fin n)) :
    ⟪cubeCharacter n p S, cubeCharacter n p T⟫cube[n,p] = if S = T then 1 else 0 := by
  simpa [cubeInner, cubeWeight, mul_assoc, mul_left_comm, mul_comm] using
    cubeCharacter_orthonormal n p hp_pos hp_lt_one S T

/-- Cube Fourier coefficient with respect to the orthonormal basis `{cubeCharacter n p S}`. -/
noncomputable def cubeFourierCoeff (n : ℕ) (p : ℝ) (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  ⟪f, cubeCharacter n p S⟫cube[n,p]

lemma cubeInner_cubeCharacter_left_eq_cubeFourierCoeff (n : ℕ) (p : ℝ)
    (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    ⟪cubeCharacter n p S, f⟫cube[n,p] = cubeFourierCoeff n p f S := by
  simp [cubeFourierCoeff, cubeInner_comm]

lemma cubeFourierCoeff_eq_half_norm_add_sub {n : ℕ} {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    cubeFourierCoeff n p g S =
      (cubeL2Sq n p (fun x => g x + cubeCharacter n p S x) - cubeL2Sq n p g - 1) / 2 := by
  -- Expand `‖g+ω‖² = ‖g‖² + ‖ω‖² + 2⟪g,ω⟫` and solve for `⟪g,ω⟫`.
  have hω : cubeL2Sq n p (cubeCharacter n p S) = 1 :=
    cubeL2Sq_cubeCharacter n p hp_pos hp_lt_one S
  have hadd :=
    cubeL2Sq_add_eq (n := n) (p := p) (f := g) (g := cubeCharacter n p S)
  have hcoeff : cubeFourierCoeff n p g S = ⟪g, cubeCharacter n p S⟫cube[n,p] := by
    rfl
  have :
      2 * cubeFourierCoeff n p g S =
        cubeL2Sq n p (fun x => g x + cubeCharacter n p S x) - cubeL2Sq n p g - 1 := by
    have hadd' :
        cubeL2Sq n p (fun x => g x + cubeCharacter n p S x) - cubeL2Sq n p g - cubeL2Sq n p (cubeCharacter n p S)
          = 2 * ⟪g, cubeCharacter n p S⟫cube[n,p] := by
      linarith [hadd]
    simpa [cubeFourierCoeff, hω] using hadd'.symm
  linarith

/-- Cauchy–Schwarz for the biased cube inner product: for `0 ≤ p ≤ 1`,
`|⟪f, g⟫_{μ_p}| ≤ ‖f‖ · ‖g‖`. -/
lemma abs_cubeInner_le_sqrt_mul_sqrt (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f g : (Fin n → Bool) → ℝ) :
    |⟪f, g⟫cube[n,p]| ≤ Real.sqrt (cubeL2Sq n p f) * Real.sqrt (cubeL2Sq n p g) := by
  classical
  -- Weighted Cauchy–Schwarz: reduce to the finset Cauchy–Schwarz on `a_x = f(x)√w(x)`.
  -- (This avoids having to set up an explicit inner product space instance.)
  let w : (Fin n → Bool) → ℝ := fun x => cubeWeight n p x
  have hw_nonneg : ∀ x : Fin n → Bool, 0 ≤ w x := fun x => cubeWeight_nonneg n hp0 hp1 x
  let a : (Fin n → Bool) → ℝ := fun x => f x * Real.sqrt (w x)
  let b : (Fin n → Bool) → ℝ := fun x => g x * Real.sqrt (w x)

  have hsum :
      (∑ x : Fin n → Bool, a x * b x) = ⟪f, g⟫cube[n,p] := by
    unfold cubeInner
    simp [a, b, w, mul_assoc, mul_left_comm, mul_comm, hw_nonneg]

  have ha2 : (∑ x : Fin n → Bool, (a x) ^ 2) = cubeL2Sq n p f := by
    classical
    unfold cubeL2Sq
    refine Finset.sum_congr rfl ?_
    intro x hx
    have hwx : 0 ≤ cubeWeight n p x := cubeWeight_nonneg n hp0 hp1 x
    -- `(f(x)√w(x))^2 = f(x)^2*w(x)`.
    dsimp [a, w]
    calc
      (f x * Real.sqrt (cubeWeight n p x)) ^ 2
          = (f x * Real.sqrt (cubeWeight n p x)) *
              (f x * Real.sqrt (cubeWeight n p x)) := by
            simp [pow_two]
      _ = (f x * f x) * (Real.sqrt (cubeWeight n p x) * Real.sqrt (cubeWeight n p x)) := by
            ring
      _ = (f x * f x) * cubeWeight n p x := by
            simp [Real.mul_self_sqrt hwx]
      _ = (f x) ^ 2 * cubeWeight n p x := by
            simp [pow_two, mul_assoc]

  have hb2 : (∑ x : Fin n → Bool, (b x) ^ 2) = cubeL2Sq n p g := by
    classical
    unfold cubeL2Sq
    refine Finset.sum_congr rfl ?_
    intro x hx
    have hwx : 0 ≤ cubeWeight n p x := cubeWeight_nonneg n hp0 hp1 x
    dsimp [b, w]
    calc
      (g x * Real.sqrt (cubeWeight n p x)) ^ 2
          = (g x * Real.sqrt (cubeWeight n p x)) *
              (g x * Real.sqrt (cubeWeight n p x)) := by
            simp [pow_two]
      _ = (g x * g x) * (Real.sqrt (cubeWeight n p x) * Real.sqrt (cubeWeight n p x)) := by
            ring
      _ = (g x * g x) * cubeWeight n p x := by
            simp [Real.mul_self_sqrt hwx]
      _ = (g x) ^ 2 * cubeWeight n p x := by
            simp [pow_two, mul_assoc]

  -- Apply finset Cauchy–Schwarz twice, for `a` and for `-a`, to get an absolute value bound.
  have h_upper :
      (∑ x : Fin n → Bool, a x * b x)
        ≤ Real.sqrt (cubeL2Sq n p f) * Real.sqrt (cubeL2Sq n p g) := by
    have hcs :=
      Real.sum_mul_le_sqrt_mul_sqrt (s := (Finset.univ : Finset (Fin n → Bool))) (f := a) (g := b)
    simpa [ha2, hb2] using hcs

  have h_lower :
      -(Real.sqrt (cubeL2Sq n p f) * Real.sqrt (cubeL2Sq n p g))
        ≤ (∑ x : Fin n → Bool, a x * b x) := by
    -- Apply C-S to `-a` and `b` to get `∑ (-a)*b ≤ bound`, i.e. `-∑ a*b ≤ bound`.
    have hcs :=
      Real.sum_mul_le_sqrt_mul_sqrt
        (s := (Finset.univ : Finset (Fin n → Bool))) (f := fun x => -a x) (g := b)
    have hcs' :
        -(∑ x : Fin n → Bool, a x * b x)
          ≤ Real.sqrt (cubeL2Sq n p f) * Real.sqrt (cubeL2Sq n p g) := by
      have hneg :
          (∑ x : Fin n → Bool, (-a x) * b x) = -(∑ x : Fin n → Bool, a x * b x) := by
        simp [Finset.sum_neg_distrib]
      have ha2neg : (∑ x : Fin n → Bool, (-a x) ^ 2) = ∑ x : Fin n → Bool, (a x) ^ 2 := by
        simp [pow_two]
      simpa [hneg, ha2neg, ha2, hb2] using hcs
    linarith

  have h_upper' : ⟪f, g⟫cube[n,p] ≤ Real.sqrt (cubeL2Sq n p f) * Real.sqrt (cubeL2Sq n p g) := by
    simpa [hsum] using h_upper
  have h_lower' :
      -(Real.sqrt (cubeL2Sq n p f) * Real.sqrt (cubeL2Sq n p g)) ≤ ⟪f, g⟫cube[n,p] := by
    simpa [hsum] using h_lower
  exact (abs_le.2 ⟨h_lower', h_upper'⟩)

lemma abs_cubeFourierCoeff_le_sqrt_cubeL2Sq (n : ℕ) {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    |cubeFourierCoeff n p f S| ≤ Real.sqrt (cubeL2Sq n p f) := by
  have hp0 : 0 ≤ p := le_of_lt hp_pos
  have hp1 : p ≤ 1 := le_of_lt hp_lt_one
  -- Apply Cauchy–Schwarz with `g = ω_S` and use `‖ω_S‖² = 1`.
  have h :=
    abs_cubeInner_le_sqrt_mul_sqrt (n := n) (p := p) hp0 hp1 f (cubeCharacter n p S)
  have hω : Real.sqrt (cubeL2Sq n p (cubeCharacter n p S)) = 1 := by
    have : cubeL2Sq n p (cubeCharacter n p S) = 1 :=
      cubeL2Sq_cubeCharacter n p hp_pos hp_lt_one S
    simp [this]
  simpa [cubeFourierCoeff, hω, mul_assoc] using h

lemma cubeFourierCoeff_cubeCharacter (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (S T : Finset (Fin n)) :
    cubeFourierCoeff n p (cubeCharacter n p T) S = if S = T then 1 else 0 := by
  classical
  by_cases hST : S = T
  · subst hST
    simp [cubeFourierCoeff, cubeInner_cubeCharacter n p hp_pos hp_lt_one]
  · have hTS : T ≠ S := by
      intro h
      exact hST h.symm
    simp [cubeFourierCoeff, cubeInner_cubeCharacter n p hp_pos hp_lt_one, hST, hTS]

lemma abs_cubeFourierCoeff_sub_le_sqrt_cubeL2Sq_sub (n : ℕ) (p : ℝ) (hp_pos : 0 < p)
    (hp_lt_one : p < 1) (f g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    |cubeFourierCoeff n p f S - cubeFourierCoeff n p g S|
      ≤ Real.sqrt (cubeL2Sq n p (fun x => f x - g x)) := by
  -- Use linearity: `coeff(f-g) = coeff(f) - coeff(g)` and the Cauchy–Schwarz coefficient bound.
  have :
      |cubeFourierCoeff n p (fun x => f x - g x) S|
        ≤ Real.sqrt (cubeL2Sq n p (fun x => f x - g x)) := by
    simpa using abs_cubeFourierCoeff_le_sqrt_cubeL2Sq (n := n) (p := p) hp_pos hp_lt_one
      (f := fun x => f x - g x) (S := S)
  have hlin :
      cubeFourierCoeff n p (fun x => f x - g x) S =
        cubeFourierCoeff n p f S - cubeFourierCoeff n p g S := by
    simp [cubeFourierCoeff, cubeInner_sub_left]
  simpa [hlin] using this

lemma avg_harmonicExtension_sq_on_slice_eq {n r : ℕ} (f : Slice n r → ℝ) :
    avg (fun S : Slice n r =>
        (harmonicExtension f (fun i => if i ∈ S.1 then 1 else 0)) ^ 2)
      =
      avg (fun S : Slice n r => (f S) ^ 2) := by
  classical
  -- Pointwise, `harmonicExtension f` agrees with `f` on the slice.
  refine congrArg avg ?_
  funext S
  exact congrArg (fun t : ℝ => t ^ 2) (harmonicExtension_slice_eq (f := f) S)

lemma cubeFourierCoeff_add (n : ℕ) (p : ℝ) (f g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    cubeFourierCoeff n p (fun x => f x + g x) S =
      cubeFourierCoeff n p f S + cubeFourierCoeff n p g S := by
  simp [cubeFourierCoeff, cubeInner_add_left]

lemma cubeFourierCoeff_smul (n : ℕ) (p : ℝ) (a : ℝ) (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    cubeFourierCoeff n p (fun x => a * f x) S = a * cubeFourierCoeff n p f S := by
  simp [cubeFourierCoeff, cubeInner_smul_left]

lemma cubeFourierCoeff_sum_left (n : ℕ) (p : ℝ) (s : Finset ι) (F : ι → (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    cubeFourierCoeff n p (fun x => ∑ i ∈ s, F i x) S =
      ∑ i ∈ s, cubeFourierCoeff n p (F i) S := by
  classical
  simp [cubeFourierCoeff, cubeInner_sum_left]

/-- Orthogonal decomposition along a character: for `0 < p < 1`, with `c = f̂(S)` and
`η = f - c · ω_S`, `η` is orthogonal to `ω_S` and `‖f‖² = c² + ‖η‖²`. -/
lemma cubeCharacter_decomp_along {n : ℕ} {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (S : Finset (Fin n)) (f : (Fin n → Bool) → ℝ) :
    let ω : (Fin n → Bool) → ℝ := cubeCharacter n p S
    let c : ℝ := cubeFourierCoeff n p f S
    let η : (Fin n → Bool) → ℝ := fun x => f x - c * ω x
    ⟪ω, η⟫cube[n,p] = 0 ∧
      cubeL2Sq n p f = c ^ 2 + cubeL2Sq n p η := by
  intro ω c η
  have hω : cubeL2Sq n p ω = 1 := cubeL2Sq_cubeCharacter n p hp_pos hp_lt_one S
  have hωη : ⟪ω, η⟫cube[n,p] = 0 := by
    -- `⟪ω, f - c ω⟫ = ⟪ω,f⟫ - c⟪ω,ω⟫ = c - c*1`.
    have hωf : ⟪ω, f⟫cube[n,p] = c := by
      simp [ω, c, cubeInner_cubeCharacter_left_eq_cubeFourierCoeff]
    have hωω : ⟪ω, ω⟫cube[n,p] = 1 := by
      simpa [cubeL2Sq_eq_cubeInner] using hω
    have hsub :=
      cubeInner_sub_right (n := n) (p := p) (f := ω) (g₁ := f) (g₂ := fun x => c * ω x)
    calc
      ⟪ω, η⟫cube[n,p]
          = ⟪ω, f⟫cube[n,p] - ⟪ω, (fun x => c * ω x)⟫cube[n,p] := by
              simpa [η] using hsub
      _ = c - (c * ⟪ω, ω⟫cube[n,p]) := by
              simp [cubeInner_smul_right, hωf]
      _ = 0 := by
              simp [hωω]
  have hnorm :
      cubeL2Sq n p f = c ^ 2 + cubeL2Sq n p η := by
    -- Write `f = c ω + η` and use orthogonality to drop the cross term.
    have hf : f = fun x => c * ω x + η x := by
      funext x
      simp [η, sub_eq_add_neg]
    -- Expand the square; the cross term vanishes since `⟪ω,η⟫ = 0`.
    calc
      cubeL2Sq n p f
          = cubeL2Sq n p (fun x => c * ω x + η x) := by
              simp [hf]
      _ = cubeL2Sq n p (fun x => c * ω x) + cubeL2Sq n p η + 2 * ⟪(fun x => c * ω x), η⟫cube[n,p] := by
              simpa using (cubeL2Sq_add_eq (n := n) (p := p) (f := fun x => c * ω x) (g := η))
      _ = c ^ 2 * cubeL2Sq n p ω + cubeL2Sq n p η + 2 * (c * ⟪ω, η⟫cube[n,p]) := by
              have hnorm1 : cubeL2Sq n p (fun x => c * ω x) = c ^ 2 * cubeL2Sq n p ω := by
                simpa using (cubeL2Sq_smul (n := n) (p := p) (a := c) (f := ω))
              have hinner1 : ⟪(fun x => c * ω x), η⟫cube[n,p] = c * ⟪ω, η⟫cube[n,p] := by
                simp [cubeInner_smul_left]
              simp [hnorm1, hinner1]
      _ = c ^ 2 + cubeL2Sq n p η := by
              simp [hω, hωη]
  exact ⟨hωη, by simpa [add_comm, add_left_comm, add_assoc] using hnorm⟩

lemma cubeL2Sq_cubeCharacter_sub_eq_sq_one_sub_coeff_add {n : ℕ} {p : ℝ}
    (hp_pos : 0 < p) (hp_lt_one : p < 1) (S : Finset (Fin n)) (f : (Fin n → Bool) → ℝ) :
    let ω : (Fin n → Bool) → ℝ := cubeCharacter n p S
    let c : ℝ := cubeFourierCoeff n p f S
    let η : (Fin n → Bool) → ℝ := fun x => f x - c * ω x
    cubeL2Sq n p (fun x => ω x - f x) = (1 - c) ^ 2 + cubeL2Sq n p η := by
  intro ω c η
  have hω : cubeL2Sq n p ω = 1 := cubeL2Sq_cubeCharacter n p hp_pos hp_lt_one S
  have hωf : ⟪ω, f⟫cube[n,p] = c := by
    simp [ω, c, cubeInner_cubeCharacter_left_eq_cubeFourierCoeff]
  have hdecomp :=
    (cubeCharacter_decomp_along (n := n) (p := p) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (S := S)
        (f := f))
  have hdecomp' : ⟪ω, η⟫cube[n,p] = 0 ∧ cubeL2Sq n p f = c ^ 2 + cubeL2Sq n p η := by
    simpa [ω, c, η] using hdecomp
  -- Expand `‖ω - f‖²` and substitute the orthogonal decomposition of `f`.
  have hsub :=
    cubeL2Sq_sub_eq (n := n) (p := p) (f := ω) (g := f)
  have hf_norm : cubeL2Sq n p f = c ^ 2 + cubeL2Sq n p η := hdecomp'.2
  calc
    cubeL2Sq n p (fun x => ω x - f x)
        = cubeL2Sq n p ω + cubeL2Sq n p f - 2 * ⟪ω, f⟫cube[n,p] := by
            simpa using hsub
    _ = 1 + (c ^ 2 + cubeL2Sq n p η) - 2 * c := by
            simp [hω, hf_norm, hωf]
    _ = (1 - c) ^ 2 + cubeL2Sq n p η := by
            ring

lemma cubeFourierCoeff_sum_cubeCharacter (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (s : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    cubeFourierCoeff n p (fun x => ∑ T ∈ s, c T * cubeCharacter n p T x) S =
      if S ∈ s then c S else 0 := by
  classical
  -- Use linearity in the first argument and orthonormality.
  unfold cubeFourierCoeff
  have :
      ⟪(fun x => ∑ T ∈ s, c T * cubeCharacter n p T x), cubeCharacter n p S⟫cube[n,p] =
        ∑ T ∈ s, c T * ⟪cubeCharacter n p T, cubeCharacter n p S⟫cube[n,p] := by
    have hsum :=
      cubeInner_sum_left (n := n) (p := p) (s := s)
        (F := fun T x => c T * cubeCharacter n p T x) (g := cubeCharacter n p S)
    simpa [cubeInner_smul_left, mul_assoc, mul_left_comm, mul_comm] using hsum
  rw [this]
  -- Evaluate each inner product using orthonormality.
  by_cases hS : S ∈ s
  · refine (Finset.sum_eq_single_of_mem S hS ?_).trans ?_
    · intro T hT hTS
      have hneq : T ≠ S := hTS
      have hTS' : T = S → False := fun h => hneq h
      have hST : T = S → False := hTS'
      have h_inner :
          ⟪cubeCharacter n p T, cubeCharacter n p S⟫cube[n,p] = 0 := by
        have : T ≠ S := hneq
        simp [cubeInner_cubeCharacter n p hp_pos hp_lt_one, this]
      simp [h_inner]
    · -- Diagonal term `T = S`.
      simp [cubeInner_cubeCharacter n p hp_pos hp_lt_one, hS]
  · -- If `S ∉ s`, every term has `T ≠ S`, hence inner product is 0.
    have : ∀ T ∈ s, S ≠ T := by
      intro T hT hST
      exact hS (hST ▸ hT)
    refine (Finset.sum_eq_zero ?_).trans ?_
    · intro T hT
      have hST : S ≠ T := this T hT
      have hTS : T ≠ S := by
        intro h
        exact hST h.symm
      simp [cubeInner_cubeCharacter n p hp_pos hp_lt_one, hTS]
    · simp [hS]

/-- Inner product of two finite linear combinations of cube characters. -/
lemma cubeInner_sum_cubeCharacter (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (s : Finset (Finset (Fin n))) (c d : Finset (Fin n) → ℝ) :
    ⟪(fun x => ∑ S ∈ s, c S * cubeCharacter n p S x),
      (fun x => ∑ S ∈ s, d S * cubeCharacter n p S x)⟫cube[n,p] =
        ∑ S ∈ s, c S * d S := by
  classical
  -- Linearity in the left argument + Fourier coefficient calculation.
  have hsum :=
    cubeInner_sum_left (n := n) (p := p) (s := s)
      (F := fun S x => c S * cubeCharacter n p S x)
      (g := fun x => ∑ T ∈ s, d T * cubeCharacter n p T x)
  have hcoeff :
      ∀ S : Finset (Fin n),
        ⟪cubeCharacter n p S, (fun x => ∑ T ∈ s, d T * cubeCharacter n p T x)⟫cube[n,p] =
          if S ∈ s then d S else 0 := by
    intro S
    have := cubeFourierCoeff_sum_cubeCharacter n p hp_pos hp_lt_one s d S
    simpa [cubeFourierCoeff, cubeInner_comm] using this
  have hsum' :
      ⟪(fun x => ∑ S ∈ s, c S * cubeCharacter n p S x),
          (fun x => ∑ T ∈ s, d T * cubeCharacter n p T x)⟫cube[n,p] =
        ∑ S ∈ s, c S * (if S ∈ s then d S else 0) := by
    simpa [cubeInner_smul_left, hcoeff, mul_assoc, mul_left_comm, mul_comm] using hsum
  rw [hsum']
  simp

/-- `L²(μ_p)` of the difference of two finite character expansions is the sum of squared
coefficient differences. -/
lemma cubeL2Sq_sub_sum_cubeCharacter (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (s : Finset (Finset (Fin n))) (c d : Finset (Fin n) → ℝ) :
    cubeL2Sq n p (fun x =>
        (∑ S ∈ s, c S * cubeCharacter n p S x) -
        (∑ S ∈ s, d S * cubeCharacter n p S x)) =
      ∑ S ∈ s, (c S - d S) ^ 2 := by
  classical
  -- Rewrite the difference as a single finite sum with coefficients `(c S - d S)`.
  have hdiff :
      (fun x =>
          (∑ S ∈ s, c S * cubeCharacter n p S x) -
          (∑ S ∈ s, d S * cubeCharacter n p S x)) =
        fun x => ∑ S ∈ s, (c S - d S) * cubeCharacter n p S x := by
    funext x
    have hsub :
        (∑ S ∈ s, c S * cubeCharacter n p S x) -
            (∑ S ∈ s, d S * cubeCharacter n p S x) =
          ∑ S ∈ s, (c S * cubeCharacter n p S x - d S * cubeCharacter n p S x) := by
      simp
    rw [hsub]
    refine Finset.sum_congr rfl ?_
    intro S hS
    ring
  -- Apply the finite Parseval lemma.
  simpa [hdiff] using cubeL2Sq_sum_cubeCharacter n p hp_pos hp_lt_one s (fun S => c S - d S)

/-! ### Averages of Lipschitz functionals -/

/-- Monotonicity of `avg`: if `f ≤ g` pointwise then `avg f ≤ avg g`. -/
lemma avg_le_avg_of_mono {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ a, a ∈ Finset.univ → f a ≤ g a) :
    avg f ≤ avg g := by
  unfold avg
  apply div_le_div_of_nonneg_right
  · exact Finset.sum_le_sum h
  · exact Nat.cast_nonneg _

/-- The average of `|f|` is at most `√(avg f²)` (the `L¹ ≤ L²` inequality for the uniform
average). The proof applies Cauchy–Schwarz in the form `(∑ |f|)² ≤ |α| · ∑ f²`. -/
lemma avg_abs_le_sqrt_avg_sq {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    avg (fun a => |f a|) ≤ Real.sqrt (avg (fun a => (f a)^2)) := by
  classical
  unfold avg
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := hcard_pos.ne'
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => |f a|) (fun _ => (1 : ℝ))
  simp only [one_pow, Finset.sum_const, Finset.card_univ, mul_one] at hCS
  have h_abs_sq : ∀ a : α, |f a| ^ 2 = (f a) ^ 2 := fun a => sq_abs (f a)
  simp only [h_abs_sq] at hCS
  simp only [nsmul_eq_mul, mul_one] at hCS
  have h_sum_nonneg : 0 ≤ ∑ a : α, |f a| := Finset.sum_nonneg (fun a _ => abs_nonneg (f a))
  have h_sq_nonneg : 0 ≤ ∑ a : α, f a ^ 2 := Finset.sum_nonneg (fun a _ => sq_nonneg (f a))
  have h_div_nonneg : 0 ≤ (∑ a : α, f a ^ 2) / Fintype.card α :=
    div_nonneg h_sq_nonneg (le_of_lt hcard_pos)
  rw [Real.le_sqrt (div_nonneg h_sum_nonneg (le_of_lt hcard_pos)) h_div_nonneg]
  rw [div_pow]
  rw [div_le_div_iff₀ (pow_pos hcard_pos 2) hcard_pos]
  calc (∑ a ∈ Finset.univ, |f a|) ^ 2 * ↑(Fintype.card α)
      ≤ (∑ a ∈ Finset.univ, f a ^ 2) * ↑(Fintype.card α) * ↑(Fintype.card α) := by
          have := mul_le_mul_of_nonneg_right hCS (le_of_lt hcard_pos)
          linarith
    _ = (∑ a ∈ Finset.univ, f a ^ 2) * ↑(Fintype.card α) ^ 2 := by ring

/-- **Lipschitz–Cauchy–Schwarz lemma** (FKMW Lemma 3.1).

For a `C`-Lipschitz `ψ : ℝ → ℝ` and `f, g` on a finite nonempty type,
`|avg (ψ ∘ f) - avg (ψ ∘ g)| ≤ C · √(avg (f - g)²)`. -/
lemma lipschitz_cs {α : Type*} [Fintype α] [Nonempty α]
    (ψ : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hψ : ∀ x y, |ψ x - ψ y| ≤ C * |x - y|)
    (f g : α → ℝ) :
    |avg (fun a => ψ (f a)) - avg (fun a => ψ (g a))| ≤
      C * Real.sqrt (avg (fun a => (f a - g a)^2)) := by
  -- Write the difference of averages as an average of differences
  have h_diff : avg (fun a => ψ (f a)) - avg (fun a => ψ (g a)) =
      avg (fun a => ψ (f a) - ψ (g a)) := by
    unfold avg
    simp only [Finset.sum_sub_distrib, sub_div]
  rw [h_diff]
  -- Lipschitz bound pointwise
  have h_bound : ∀ a, |ψ (f a) - ψ (g a)| ≤ C * |f a - g a| := fun a => hψ (f a) (g a)
  have h_avg_abs : |avg (fun a => ψ (f a) - ψ (g a))| ≤
      avg (fun a => |ψ (f a) - ψ (g a)|) := by
    unfold avg
    have hN_nonneg : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
    rw [abs_div, abs_of_nonneg hN_nonneg]
    apply div_le_div_of_nonneg_right
    · exact Finset.abs_sum_le_sum_abs (fun a => ψ (f a) - ψ (g a)) Finset.univ
    · exact hN_nonneg
  calc |avg (fun a => ψ (f a) - ψ (g a))|
      ≤ avg (fun a => |ψ (f a) - ψ (g a)|) := h_avg_abs
    _ ≤ avg (fun a => C * |f a - g a|) := by
        apply avg_le_avg_of_mono
        intro a _
        exact h_bound a
    _ = C * avg (fun a => |f a - g a|) := by
        unfold avg
        rw [← Finset.mul_sum]
        ring
    _ ≤ C * Real.sqrt (avg (fun a => (f a - g a)^2)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact avg_abs_le_sqrt_avg_sq (fun a => f a - g a)

end MultilinearPoly


end Boolean
