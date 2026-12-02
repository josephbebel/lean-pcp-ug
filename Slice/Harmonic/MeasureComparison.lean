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
import ForMathlib.Data.Nat.ChooseDescFactorial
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
# Slice-vs-product measure comparison

Exact counting identities and comparison lemmas relating the uniform slice measure on
`Slice n r` to the Bernoulli product measure with `p = r/n`, for events that fix few
coordinates. The ratio `C(n-J, r-J)/C(n, r) / p^J` is written as a product of factors
`slice_ratio_factor n r i` (`slice_prod_ratio`) whose deviations from `1` are summed
(`sum_ratio_deviation_bound`); the file also counts slice sets containing `A` and avoiding `B`
(`slice_cond_card_disjoint`) and gives the corresponding slice averages.

## References

- Filmus, Kindler, Mossel, Wimmer (FKMW): "Invariance Principle on the Slice" (CCC 2016),
  Lemma 3.4 (proved in `Slice.Harmonic.MeasureCloseness` from the estimates here)
-/

namespace Slice
open Probability

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}

/-- The slice-to-product probability ratio factor for index i.
    Each factor is (r-i)·n / (r·(n-i)) = [(r-i)/(n-i)] / [r/n]. -/
noncomputable def slice_ratio_factor (n r : ℕ) (i : ℕ) : ℝ :=
  ((r - i : ℕ) : ℝ) * n / (r * (n - i))

/-- Each slice ratio factor deviates from 1 by exactly -i(n-r)/(r(n-i)). -/
lemma slice_ratio_factor_sub_one {n r : ℕ} (hr : 0 < r) (i : ℕ)
    (hi : i < n) (hir : i ≤ r) :
    slice_ratio_factor n r i - 1 = -(i : ℝ) * (n - r) / (r * (n - i)) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hni_pos : (0 : ℝ) < n - i := by
    exact sub_pos.2 (by exact_mod_cast hi)
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  have hni_ne : (n : ℝ) - i ≠ 0 := ne_of_gt hni_pos
  have hden_ne : (r : ℝ) * (n - i) ≠ 0 := mul_ne_zero hr_ne hni_ne
  unfold slice_ratio_factor
  rw [Nat.cast_sub hir]
  field_simp
  ring

/-- Absolute deviation of the slice ratio factor: |f(i) - 1| = i(n-r)/(r(n-i)). -/
lemma slice_ratio_factor_sub_one_abs {n r : ℕ} (hr : 0 < r) (hrn : r ≤ n)
    (i : ℕ) (hi : i < n) (hir : i ≤ r) :
    |slice_ratio_factor n r i - 1| = (i : ℝ) * (n - r) / (r * (n - i)) := by
  rw [slice_ratio_factor_sub_one hr i hi hir]
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hni_pos : (0 : ℝ) < n - i := by
    exact sub_pos.2 (by exact_mod_cast hi)
  have h_num_nonneg : 0 ≤ (i : ℝ) * (n - r) := by
    apply mul_nonneg (Nat.cast_nonneg i)
    exact sub_nonneg.2 (by exact_mod_cast hrn)
  have h_den_pos : 0 < (r : ℝ) * (n - i) := mul_pos hr_pos hni_pos
  rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg i),
      abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hrn)),
      abs_of_pos h_den_pos]

/-- Each slice ratio factor with `i < r` is positive. -/
lemma slice_ratio_factor_pos {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
    (i : ℕ) (hi : i < r) :
    0 < slice_ratio_factor n r i := by
  unfold slice_ratio_factor
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hir : i ≤ r := hi.le
  have hin : i < n := hi.trans_le hrn
  have hri_pos : (0 : ℝ) < r - i := by
    exact sub_pos.2 (by exact_mod_cast hi)
  have hni_pos : (0 : ℝ) < n - i := by
    exact sub_pos.2 (by exact_mod_cast hin)
  apply div_pos
  · apply mul_pos
    · rw [Nat.cast_sub hir]; linarith
    · exact hn_pos
  · exact mul_pos hr_pos hni_pos

/-- Sum of i for i < J equals J(J-1)/2. -/
lemma sum_range_eq_half_sq_sub {J : ℕ} :
    ∑ i ∈ Finset.range J, (i : ℝ) = (J : ℝ) * (J - 1) / 2 := by
  have h := Finset.sum_range_id_mul_two J
  have h_real : (∑ i ∈ Finset.range J, (i : ℝ)) * 2 = (J : ℝ) * (J - 1) := by
    rw [← Nat.cast_sum, ← Nat.cast_two, ← Nat.cast_mul, h, Nat.cast_mul]
    cases' Nat.eq_zero_or_pos J with hJ0 hJ_pos
    · subst hJ0; norm_num
    · congr 1; rw [Nat.cast_sub hJ_pos]; norm_num
  linarith

/-- Product of factors (1 + εᵢ) where ∑|εᵢ| ≤ S satisfies |∏(1+εᵢ) - 1| ≤ 2S when S ≤ 1/2. -/
lemma prod_one_plus_eps_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (ε : ι → ℝ)
    (hε_small : ∀ i ∈ s, |ε i| ≤ 1/2)
    (S : ℝ) (hS : ∑ i ∈ s, |ε i| ≤ S) (hS_small : S ≤ 1/2) :
    |∏ i ∈ s, (1 + ε i) - 1| ≤ 2 * S := by
  induction s using Finset.induction generalizing S with
  | empty =>
    simp only [Finset.prod_empty, sub_self, abs_zero]
    apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    calc (0 : ℝ) ≤ ∑ _ ∈ ∅, |ε _| := by simp
               _ ≤ S := hS
  | @insert a s' ha ih =>
    rw [Finset.prod_insert ha]
    have h_sum_insert : ∑ i ∈ insert a s', |ε i| = |ε a| + ∑ i ∈ s', |ε i| :=
      Finset.sum_insert ha
    let prod_s' := ∏ i ∈ s', (1 + ε i)
    have h_expand : (1 + ε a) * prod_s' - 1 = (prod_s' - 1) + ε a + ε a * (prod_s' - 1) := by ring
    rw [h_expand]
    have hεa_small : |ε a| ≤ 1/2 := hε_small a (Finset.mem_insert_self a s')
    have h_s'_small : ∀ i ∈ s', |ε i| ≤ 1/2 :=
      fun i hi => hε_small i (Finset.mem_insert_of_mem hi)
    have h_sum_s' : ∑ i ∈ s', |ε i| ≤ S - |ε a| := by
      have h1 : ∑ i ∈ insert a s', |ε i| ≤ S := hS
      rw [h_sum_insert] at h1; linarith
    have hS_s'_small : S - |ε a| ≤ 1/2 := by linarith [abs_nonneg (ε a)]
    have ih_bound : |prod_s' - 1| ≤ 2 * (S - |ε a|) := by
      exact ih h_s'_small (S - |ε a|) h_sum_s' hS_s'_small
    have h_cross : |ε a * (prod_s' - 1)| ≤ |ε a| * (2 * (S - |ε a|)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ih_bound (abs_nonneg _)
    calc |prod_s' - 1 + ε a + ε a * (prod_s' - 1)|
        ≤ |prod_s' - 1| + |ε a| + |ε a * (prod_s' - 1)| := abs_add_three _ _ _
      _ ≤ 2 * (S - |ε a|) + |ε a| + |ε a| * (2 * (S - |ε a|)) := by linarith [ih_bound, h_cross]
      _ = 2 * S - 2 * |ε a| + |ε a| + 2 * |ε a| * S - 2 * |ε a|^2 := by ring
      _ = 2 * S - |ε a| + 2 * |ε a| * S - 2 * |ε a|^2 := by ring
      _ ≤ 2 * S := by nlinarith [abs_nonneg (ε a), sq_nonneg (|ε a|), hS_small]

/-- The slice probability as a product of falling factorial ratios: for `0 < r`, `J ≤ r ≤ n`
and `J < n`,
C(n-J, r-J) / C(n, r) = ∏_{i<J} (r-i)/(n-i). -/
lemma slice_prob_as_prod {n r J : ℕ} (hn : 0 < n) (hr : 0 < r) (hJ : J ≤ r) (hrn : r ≤ n)
    (hJ_lt : J < n) :
    (Nat.choose (n - J) (r - J) : ℝ) / Nat.choose n r =
    ∏ i ∈ Finset.range J, ((r : ℝ) - i) / ((n : ℝ) - i) := by
  have hrn' : r ≤ n := hrn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  cases' Nat.eq_zero_or_pos J with hJ0 hJpos
  · -- J = 0 case
    subst hJ0
    simp only [Nat.sub_zero, Finset.range_zero, Finset.prod_empty]
    have h_pos : (0 : ℝ) < Nat.choose n r := Nat.cast_pos.mpr (Nat.choose_pos hrn')
    exact div_self (ne_of_gt h_pos)
  · -- J > 0 case: use descFactorial identity
    have hJn : J ≤ n := hJ.trans hrn
    -- C(n-J, r-J) * C(n, J) = C(n, r) * C(r, J), so C(n-J, r-J) / C(n, r) = C(r, J) / C(n, J).
    have h_identity : Nat.choose (n - J) (r - J) * Nat.choose n J = Nat.choose n r * Nat.choose r J := by
      have h1 : Nat.choose n r * Nat.choose r J = Nat.choose n J * Nat.choose (n - J) (r - J) :=
        Nat.choose_mul hJ
      linarith [h1]
    have h_CnJ_pos : (0 : ℝ) < Nat.choose n J := Nat.cast_pos.mpr (Nat.choose_pos hJn)
    have h_Cnr_pos : (0 : ℝ) < Nat.choose n r := Nat.cast_pos.mpr (Nat.choose_pos hrn')
    have h_ratio_eq : (Nat.choose (n - J) (r - J) : ℝ) / Nat.choose n r =
        (Nat.choose r J : ℝ) / Nat.choose n J := by
      have h_id_real : (Nat.choose (n - J) (r - J) : ℝ) * Nat.choose n J =
          (Nat.choose n r : ℝ) * Nat.choose r J := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_inj]
        exact h_identity
      field_simp
      linarith [h_id_real]
    rw [h_ratio_eq]
    -- C(r, J) / C(n, J) = ∏_{i<J} (r-i) / ∏_{i<J} (n-i), both numerators over J!.
    have h_CrJ : (Nat.choose r J : ℝ) = (∏ i ∈ Finset.range J, ((r : ℝ) - i)) / J.factorial := by
      have h_eq : ∏ i ∈ Finset.range J, (r - i) = r.descFactorial J :=
        (Nat.descFactorial_eq_prod_range r J).symm
      have h_prod_eq : (∏ i ∈ Finset.range J, ((r : ℝ) - i)) = ∏ i ∈ Finset.range J, ((r - i : ℕ) : ℝ) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [Nat.cast_sub (hi.le.trans hJ)]
      rw [h_prod_eq, ← Nat.cast_prod, h_eq]
      have h_div : Nat.choose r J = r.descFactorial J / J.factorial :=
        Nat.choose_eq_descFactorial_div_factorial r J
      have h_fact_ne : (J.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero J)
      rw [h_div, Nat.cast_div (Nat.factorial_dvd_descFactorial r J) h_fact_ne]
    have h_CnJ : (Nat.choose n J : ℝ) = (∏ i ∈ Finset.range J, ((n : ℝ) - i)) / J.factorial := by
      have h_eq : ∏ i ∈ Finset.range J, (n - i) = n.descFactorial J :=
        (Nat.descFactorial_eq_prod_range n J).symm
      have h_prod_eq : (∏ i ∈ Finset.range J, ((n : ℝ) - i)) = ∏ i ∈ Finset.range J, ((n - i : ℕ) : ℝ) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [Nat.cast_sub (hi.le.trans hJn)]
      rw [h_prod_eq, ← Nat.cast_prod, h_eq]
      have h_div : Nat.choose n J = n.descFactorial J / J.factorial :=
        Nat.choose_eq_descFactorial_div_factorial n J
      have h_fact_ne : (J.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero J)
      rw [h_div, Nat.cast_div (Nat.factorial_dvd_descFactorial n J) h_fact_ne]
    rw [h_CrJ, h_CnJ]
    have hJ_fact_pos : (0 : ℝ) < J.factorial := Nat.cast_pos.mpr (Nat.factorial_pos J)
    have h_prod_n_pos : (0 : ℝ) < ∏ i ∈ Finset.range J, ((n : ℝ) - i) := by
      apply Finset.prod_pos
      intro i hi
      rw [Finset.mem_range] at hi
      exact sub_pos.2 (by exact_mod_cast (hi.trans_le hJn))
    have h_prod_n_ne : ∏ i ∈ Finset.range J, ((n : ℝ) - i) ≠ 0 := ne_of_gt h_prod_n_pos
    have h_fact_ne : (J.factorial : ℝ) ≠ 0 := ne_of_gt hJ_fact_pos
    have h_div_cancel : (∏ i ∈ Finset.range J, ((r : ℝ) - i)) / J.factorial /
        ((∏ i ∈ Finset.range J, ((n : ℝ) - i)) / J.factorial) =
        (∏ i ∈ Finset.range J, ((r : ℝ) - i)) / (∏ i ∈ Finset.range J, ((n : ℝ) - i)) := by
      field_simp
    rw [h_div_cancel, Finset.prod_div_distrib]

/-- For `0 < r`, `J ≤ r ≤ n`, `J < n` and `p = r/n > 0`, the ratio
`C(n-J, r-J)/C(n, r) / p^J` of slice and product probabilities equals
`∏_{i<J} slice_ratio_factor n r i`. -/
lemma slice_prod_ratio {n r J : ℕ} (hn : 0 < n) (hr : 0 < r) (hJ : J ≤ r) (hrn : r ≤ n)
    (hJ_lt : J < n) (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) :
    let slice_prob := (Nat.choose (n - J) (r - J) : ℝ) / Nat.choose n r
    let prod_prob := p ^ J
    slice_prob / prod_prob = ∏ i ∈ Finset.range J, slice_ratio_factor n r i := by
  intro slice_prob prod_prob
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hp_eq : p = (r : ℝ) / n := hp
  have hprod_pos : 0 < prod_prob := pow_pos hp_pos J
  have hprod_ne : prod_prob ≠ 0 := ne_of_gt hprod_pos
  -- slice_prob = ∏_{i<J} (r-i)/(n-i)
  have h_slice : slice_prob = ∏ i ∈ Finset.range J, ((r : ℝ) - i) / ((n : ℝ) - i) :=
    slice_prob_as_prod hn hr hJ hrn hJ_lt
  -- prod_prob = (r/n)^J = ∏_{i<J} r/n
  have h_prod : prod_prob = ∏ _i ∈ Finset.range J, (r : ℝ) / n := by
    show p ^ J = _
    rw [hp_eq, Finset.prod_const, Finset.card_range]
  -- slice_prob / prod_prob = ∏_{i<J} [(r-i)/(n-i)] / [r/n] = ∏_{i<J} slice_ratio_factor n r i
  rw [h_slice, h_prod]
  rw [Finset.prod_div_distrib]
  have h_prod_pos_ne : ∏ _i ∈ Finset.range J, (r : ℝ) / n ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact div_ne_zero (ne_of_gt hr_pos) (ne_of_gt hn_pos)
  have h_prod_ni_ne : ∏ i ∈ Finset.range J, ((n : ℝ) - i) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    rw [Finset.mem_range] at hi
    rw [sub_ne_zero, ne_eq, Nat.cast_inj]
    have hJn : J ≤ n := hJ.trans hrn
    omega
  rw [div_div]
  rw [← Finset.prod_mul_distrib]
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hJn : J ≤ n := hJ.trans hrn
  have hni_ne : (n : ℝ) - i ≠ 0 := by
    rw [sub_ne_zero, ne_eq, Nat.cast_inj]; omega
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  unfold slice_ratio_factor
  have hir : i ≤ r := hi.le.trans hJ
  rw [Nat.cast_sub hir]
  field_simp [hr_ne, hni_ne]

/-- For `0 < r`, `J ≤ r ≤ n` and `J < n`, the sum of the deviations `i(n-r)/(r(n-i))` over
`i < J` is at most `J²(n-r)/(2r(n-J))`. -/
lemma sum_ratio_deviation_bound {n r J : ℕ} (hr : 0 < r) (hJ : J ≤ r) (hrn : r ≤ n)
    (hJ_small : J < n) :
    ∑ i ∈ Finset.range J, (i : ℝ) * ((n : ℝ) - r) / ((r : ℝ) * ((n : ℝ) - i)) ≤
    (J : ℝ)^2 * ((n : ℝ) - r) / (2 * (r : ℝ) * ((n : ℝ) - J)) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hJn : J ≤ n := hJ.trans hrn
  have hnJ_pos : (0 : ℝ) < n - J := by
    exact sub_pos.2 (by exact_mod_cast hJ_small)
  have h_bound : ∀ i ∈ Finset.range J,
      (i : ℝ) * ((n : ℝ) - r) / ((r : ℝ) * ((n : ℝ) - i)) ≤
      (i : ℝ) * ((n : ℝ) - r) / ((r : ℝ) * ((n : ℝ) - J)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hni_pos : (0 : ℝ) < (n : ℝ) - i := by
      exact sub_pos.2 (by exact_mod_cast (hi.trans_le hJn))
    apply div_le_div_of_nonneg_left
    · apply mul_nonneg (Nat.cast_nonneg i); rw [sub_nonneg, Nat.cast_le]; exact hrn
    · apply mul_pos hr_pos hnJ_pos
    · apply mul_le_mul_of_nonneg_left _ (le_of_lt hr_pos)
      rw [sub_le_sub_iff_left, Nat.cast_le]; exact hi.le
  have h_den_ne : (r : ℝ) * ((n : ℝ) - J) ≠ 0 := by
    apply mul_ne_zero (ne_of_gt hr_pos) (ne_of_gt hnJ_pos)
  have h_factor : ∀ i, (i : ℝ) * ((n : ℝ) - r) / ((r : ℝ) * ((n : ℝ) - J)) =
      ((n : ℝ) - r) / ((r : ℝ) * ((n : ℝ) - J)) * i := by
    intro i; ring
  calc ∑ i ∈ Finset.range J, (i : ℝ) * ((n : ℝ) - r) / ((r : ℝ) * ((n : ℝ) - i))
      ≤ ∑ i ∈ Finset.range J, (i : ℝ) * ((n : ℝ) - r) / ((r : ℝ) * ((n : ℝ) - J)) :=
        Finset.sum_le_sum h_bound
    _ = ∑ i ∈ Finset.range J, ((n : ℝ) - r) / ((r : ℝ) * ((n : ℝ) - J)) * (i : ℝ) := by
        congr 1; ext i; exact h_factor i
    _ = ((n : ℝ) - r) / ((r : ℝ) * ((n : ℝ) - J)) * ∑ i ∈ Finset.range J, (i : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ = ((n : ℝ) - r) / ((r : ℝ) * ((n : ℝ) - J)) * ((J : ℝ) * (J - 1) / 2) := by
        rw [sum_range_eq_half_sq_sub]
    _ ≤ ((J : ℝ)^2 / 2) * ((n : ℝ) - r) / ((r : ℝ) * ((n : ℝ) - J)) := by
        have hJ_nn : (0 : ℝ) ≤ J := Nat.cast_nonneg J
        have h1 : (J : ℝ) * (J - 1) / 2 ≤ (J : ℝ)^2 / 2 := by nlinarith
        have h_eq : ((n : ℝ) - r) / ((r : ℝ) * ((n : ℝ) - J)) * ((J : ℝ) * (J - 1) / 2) =
            ((J : ℝ) * (J - 1) / 2) * ((n : ℝ) - r) / ((r : ℝ) * ((n : ℝ) - J)) := by ring
        rw [h_eq]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right h1
        exact sub_nonneg.2 (by exact_mod_cast hrn)
    _ = (J : ℝ)^2 * ((n : ℝ) - r) / (2 * (r : ℝ) * ((n : ℝ) - J)) := by field_simp

/-- If additionally `J² ≤ r`, the deviation sum `∑_{i<J} i(n-r)/(r(n-i))` is at most `1/2`. -/
lemma sum_ratio_deviation_small {n r J : ℕ} (hr : 0 < r) (hJ : J ≤ r) (hrn : r ≤ n)
    (hJ_lt : J < n) (hJ_sq : J^2 ≤ r) :
    ∑ i ∈ Finset.range J, (i : ℝ) * ((n : ℝ) - r) / ((r : ℝ) * ((n : ℝ) - i)) ≤ 1/2 := by
  have h_bound := sum_ratio_deviation_bound hr hJ hrn hJ_lt
  -- The bound J²(n-r)/(2r(n-J)) is ≤ 1/2, i.e. J²(n-r) ≤ r(n-J).
  calc ∑ i ∈ Finset.range J, (i : ℝ) * ((n : ℝ) - r) / ((r : ℝ) * ((n : ℝ) - i))
      ≤ (J : ℝ)^2 * ((n : ℝ) - r) / (2 * (r : ℝ) * ((n : ℝ) - J)) := h_bound
    _ ≤ 1/2 := by
        have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
        have hnJ_pos : (0 : ℝ) < n - J := by
          exact sub_pos.2 (by exact_mod_cast hJ_lt)
        have h_den_pos : 0 < 2 * (r : ℝ) * ((n : ℝ) - J) := by positivity
        rw [div_le_iff₀ h_den_pos]
        have h_simp : (1 : ℝ) / 2 * (2 * (r : ℝ) * ((n : ℝ) - J)) = (r : ℝ) * ((n : ℝ) - J) := by
          ring
        rw [h_simp]
        have hJ_le_r : (J : ℝ) ≤ r := by exact_mod_cast hJ
        have hJ_sq_le_r : (J : ℝ) ^ 2 ≤ r := by
          have : (J ^ 2 : ℝ) ≤ r := by exact_mod_cast hJ_sq
          simpa [pow_two] using this
        have hnr_nonneg : 0 ≤ (n : ℝ) - r := by
          have : (r : ℝ) ≤ n := by exact_mod_cast hrn
          linarith
        have hn_sub : (n : ℝ) - r ≤ (n : ℝ) - J := by
          -- `n - r ≤ n - J` since `J ≤ r`.
          simpa using (sub_le_sub_left hJ_le_r (n : ℝ))
        calc
          (J : ℝ) ^ 2 * ((n : ℝ) - r)
              ≤ (r : ℝ) * ((n : ℝ) - r) := by
                  exact mul_le_mul_of_nonneg_right hJ_sq_le_r hnr_nonneg
          _ ≤ (r : ℝ) * ((n : ℝ) - J) := by
                  exact mul_le_mul_of_nonneg_left hn_sub (le_of_lt hr_pos)

/-! ### Slice conditional counting with exclusions -/

/-- Count slice sets which contain `A` and avoid `B`.

This is a two-sided variant of `slice_cond_card` (which only fixes inclusion of `A`):
if `A` and `B` are disjoint, `|A| = J ≤ r` and `|B| = K`, then

`|{S ∈ Slice(n,r) : A ⊆ S ∧ Disjoint S B}| = choose (n - (J+K)) (r - J)`:
such `S` correspond to the `(r-J)`-subsets of the complement of `A ∪ B`. -/
lemma slice_cond_card_disjoint {n r J K : ℕ} [DecidableEq (Fin n)]
    (A B : Finset (Fin n)) (hA : A.card = J) (hB : B.card = K) (hAB : Disjoint A B)
    (hJr : J ≤ r) :
    Fintype.card {S : Slice n r // A ⊆ S.1 ∧ Disjoint S.1 B} =
      Nat.choose (n - (J + K)) (r - J) := by
  classical
  -- Work with the remaining universe `C = univ \ (A ∪ B)`.
  set C : Finset (Fin n) := Finset.univ \ (A ∪ B) with hC_def
  have hC_card : C.card = n - (J + K) := by
    have hAUB : (A ∪ B).card = J + K := by
      simpa [hA, hB, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        (Finset.card_union_of_disjoint hAB)
    rw [hC_def, Finset.card_sdiff_of_subset (Finset.subset_univ (A ∪ B)), hAUB]
    simp
  -- Target finset: choose `r-J` elements from `C`.
  set target : Finset (Finset (Fin n)) := C.powersetCard (r - J) with htarget_def
  have h_card_target : target.card = Nat.choose (n - (J + K)) (r - J) := by
    rw [htarget_def, Finset.card_powersetCard, hC_card]
  -- Forward map: `S ↦ S \\ A`.
  have fwd :
      ∀ x : {S : Slice n r // A ⊆ S.1 ∧ Disjoint S.1 B}, x.1.1 \ A ∈ target := by
    intro x
    rcases x with ⟨S, hSA, hSB⟩
    rw [htarget_def, Finset.mem_powersetCard]
    constructor
    · intro y hy
      have hyS : y ∈ S.1 := (Finset.mem_sdiff.mp hy).1
      have hyA : y ∉ A := (Finset.mem_sdiff.mp hy).2
      have hyB : y ∉ B := by
        have : y ∉ B := by
          intro hyB
          exact (Finset.disjoint_left.mp hSB hyS hyB).elim
        exact this
      have : y ∈ C := by
        simp [C, hyA, hyB]
      exact this
    · -- |S \ A| = |S| - |A| = r - J
      simp [Finset.card_sdiff_of_subset hSA, S.2, hA]
  -- Backward map: `T ↦ A ∪ T`.
  have bwd :
      ∀ x : target,
        (A ∪ x.1).card = r ∧ A ⊆ A ∪ x.1 ∧ Disjoint (A ∪ x.1) B := by
    intro x
    rcases x with ⟨T, hT⟩
    have hT' : T ∈ target := by
      simpa using hT
    rw [htarget_def, Finset.mem_powersetCard] at hT'
    have hTsub : T ⊆ C := hT'.1
    have hDisjAT : Disjoint A T := by
      refine Finset.disjoint_left.2 ?_
      intro a haA haT
      have haC : a ∈ C := hTsub haT
      have : a ∉ A := by
        have : a ∉ A ∪ B := by
          simpa [hC_def, C] using (Finset.mem_sdiff.mp haC).2
        exact fun h => this (Finset.mem_union.mpr (Or.inl h))
      exact (this haA).elim
    have hDisjBT : Disjoint B T := by
      refine Finset.disjoint_left.2 ?_
      intro b hbB hbT
      have hbC : b ∈ C := hTsub hbT
      have : b ∉ B := by
        have : b ∉ A ∪ B := by
          simpa [hC_def, C] using (Finset.mem_sdiff.mp hbC).2
        exact fun h => this (Finset.mem_union.mpr (Or.inr h))
      exact (this hbB).elim
    have hDisjAB : Disjoint A B := hAB
    have hDisjAUB : Disjoint (A ∪ T) B := by
      exact Finset.disjoint_union_left.2 ⟨hDisjAB, hDisjBT.symm⟩
    have hcard : (A ∪ T).card = r := by
      have hcard_union : (A ∪ T).card = A.card + T.card := Finset.card_union_of_disjoint hDisjAT
      have hTcard : T.card = r - J := hT'.2
      calc
        (A ∪ T).card = A.card + T.card := hcard_union
        _ = J + (r - J) := by simp [hA, hTcard]
        _ = r := Nat.add_sub_of_le hJr
    refine ⟨hcard, Finset.subset_union_left, ?_⟩
    simp [hDisjAUB]
  let e : {S : Slice n r // A ⊆ S.1 ∧ Disjoint S.1 B} ≃ target :=
    { toFun := fun x => ⟨x.1.1 \ A, fwd x⟩
      invFun := fun x =>
        let h := bwd x
        ⟨⟨A ∪ x.1, h.1⟩, h.2.1, h.2.2⟩
      left_inv := by
        intro x
        rcases x with ⟨S, hSA, hSB⟩
        apply Subtype.ext
        apply Subtype.ext
        exact Finset.union_sdiff_of_subset hSA
      right_inv := by
        intro x
        rcases x with ⟨T, hT⟩
        apply Subtype.ext
        have hTsub : T ⊆ C := (by
          have := (Finset.mem_powersetCard.mp hT).1
          simpa [htarget_def, target] using this)
        have hDisjAT : Disjoint A T := by
          refine Finset.disjoint_left.2 ?_
          intro a haA haT'
          have haC : a ∈ C := hTsub haT'
          have : a ∉ A := by
            have : a ∉ A ∪ B := by
              simpa [hC_def, C] using (Finset.mem_sdiff.mp haC).2
            exact fun h => this (Finset.mem_union.mpr (Or.inl h))
          exact (this haA).elim
        exact Finset.union_sdiff_cancel_left hDisjAT }
  rw [Fintype.card_congr e]
  simp [Fintype.card_coe, h_card_target]

/-! ### Slice averages of inclusion/avoidance events -/

/-- For disjoint `A`, `B` with `|A| ≤ r`, the slice average of the indicator of
`A ⊆ S ∧ S ∩ B = ∅` is `C(n - |A| - |B|, r - |A|) / C(n, r)`. -/
lemma avg_indicator_subset_disjoint {n r : ℕ} [DecidableEq (Fin n)]
    (A B : Finset (Fin n)) (hAB : Disjoint A B) (hAr : A.card ≤ r) :
    avg (fun S : Slice n r => if A ⊆ S.1 ∧ Disjoint S.1 B then (1 : ℝ) else 0)
      =
      (Nat.choose (n - (A.card + B.card)) (r - A.card) : ℝ) / (Nat.choose n r : ℝ) := by
  classical
  have havg :
      avg (fun S : Slice n r => if A ⊆ S.1 ∧ Disjoint S.1 B then (1 : ℝ) else 0)
        =
        (((Finset.univ : Finset (Slice n r)).filter (fun S : Slice n r =>
              A ⊆ S.1 ∧ Disjoint S.1 B)).card : ℝ) / (Fintype.card (Slice n r) : ℝ) := by
    simpa using
      (Probability.avg_dite_indicator (α := Slice n r)
        (fun S : Slice n r => A ⊆ S.1 ∧ Disjoint S.1 B))
  let goodType := {S : Slice n r // A ⊆ S.1 ∧ Disjoint S.1 B}
  have hgood_finset :
      ((Finset.univ : Finset (Slice n r)).filter (fun S : Slice n r =>
          A ⊆ S.1 ∧ Disjoint S.1 B)).card = Fintype.card goodType := by
    simpa [goodType] using
      (Fintype.card_subtype (p := fun S : Slice n r => A ⊆ S.1 ∧ Disjoint S.1 B)).symm
  have hcount :
      Fintype.card goodType = Nat.choose (n - (A.card + B.card)) (r - A.card) := by
    simpa [goodType] using
      (slice_cond_card_disjoint (n := n) (r := r) (J := A.card) (K := B.card)
        A B rfl rfl hAB hAr)
  rw [havg, hgood_finset, hcount, Slice.card]

/-- For `|A| ≤ r`, the slice average of the indicator of `A ⊆ S` is
`C(n - |A|, r - |A|) / C(n, r)`. -/
lemma avg_indicator_subset {n r : ℕ} [DecidableEq (Fin n)]
    (A : Finset (Fin n)) (hAr : A.card ≤ r) :
    avg (fun S : Slice n r => if A ⊆ S.1 then (1 : ℝ) else 0)
      =
      (Nat.choose (n - A.card) (r - A.card) : ℝ) / (Nat.choose n r : ℝ) := by
  classical
  simpa using
    (avg_indicator_subset_disjoint (n := n) (r := r) (A := A) (B := (∅ : Finset (Fin n)))
      (hAB := by simp) (hAr := hAr))


end Slice
