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

/-!
# Hypergeometric formula for slice norms of cube characters

Exact computations behind the character-invariance estimate (Lemma 5.2 of Filmus, Kindler,
Mossel and Wimmer, *Invariance principle on the slice*, CCC 2016). For a `p`-biased cube
character `ω_S` with `|S| = d`:

* `cubeCharacter_sq_restrictSlice`: the value of `ω_S²` at a slice point `T` depends only on
  `|S ∩ T|` and `|S \ T|`;
* `card_filter_slice_inter_eq_choose_mul_choose`: the number of `T ∈ Slice n r` with
  `|T ∩ S| = t` is `C(d, t) C(n-d, r-t)`;
* `avg_cubeCharacter_sq_slice` and `avg_cubeCharacter_sq_slice_simplify`: the slice average of
  `ω_S²` as a hypergeometric sum over `t`, with and without square roots;
* `ideal_avg_cubeCharacter_sq_eq_one`: the binomial identity the sum is compared with;
* `hypergeom_weight_factorization`: the hypergeometric weight written with descending factorials.
-/

open Slice.MultilinearPoly
open Finset

namespace Slice
open Probability

open BigOperators Real MeasureTheory Slice.Fourier

/-- The square of the cube character `ω_S` at a slice indicator `T` equals
`((1-p)/√(p(1-p)))^(2|S ∩ T|) · ((-p)/√(p(1-p)))^(2|S \ T|)`. -/
lemma cubeCharacter_sq_restrictSlice (n r : ℕ) [DecidableEq (Fin n)]
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (S : Finset (Fin n)) (T : Slice n r) :
    (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2 =
      (((1 - p) / Real.sqrt (p * (1 - p))) ^ (2 * (S ∩ T.1).card)) *
        (((-p) / Real.sqrt (p * (1 - p))) ^ (2 * (S \ T.1).card)) := by
  classical
  set q : ℝ := Real.sqrt (p * (1 - p))
  have hpq_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)

  -- Evaluate the character at a slice indicator.
  have h_eval :
      Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1) =
        ((1 - p) / q) ^ (S ∩ T.1).card * ((-p) / q) ^ (S \ T.1).card := by
    -- Split the product over `S` into `S ∩ T` and `S \ T`, and simplify each factor.
    have hsplit :
        (∏ i ∈ S, ((if (i ∈ T.1) then 1 else 0) - p) / q) =
          (∏ i ∈ S ∩ T.1, ((if (i ∈ T.1) then 1 else 0) - p) / q) *
            (∏ i ∈ S \ T.1, ((if (i ∈ T.1) then 1 else 0) - p) / q) := by
      -- `S` splits as `S ∩ T` and `S \ T` (disjoint union).
      simpa using
        (Finset.prod_inter_mul_prod_sdiff S T.1
          (fun i : Fin n => ((if (i ∈ T.1) then 1 else 0) - p) / q)).symm
    -- Simplify each product to a constant power.
    have hinter :
        (∏ i ∈ S ∩ T.1, ((if (i ∈ T.1) then 1 else 0) - p) / q) =
          ((1 - p) / q) ^ (S ∩ T.1).card := by
      -- On `S ∩ T`, the indicator is `1`.
      refine Finset.prod_eq_pow_card (s := S ∩ T.1)
        (f := fun i : Fin n => ((if (i ∈ T.1) then 1 else 0) - p) / q)
        (b := (1 - p) / q) ?_
      intro i hi
      have : i ∈ T.1 := (Finset.mem_inter.mp hi).2
      simp [this]
    have hsdiff :
        (∏ i ∈ S \ T.1, ((if (i ∈ T.1) then 1 else 0) - p) / q) =
          ((-p) / q) ^ (S \ T.1).card := by
      -- On `S \ T`, the indicator is `0`.
      refine Finset.prod_eq_pow_card (s := S \ T.1)
        (f := fun i : Fin n => ((if (i ∈ T.1) then 1 else 0) - p) / q)
        (b := (-p) / q) ?_
      intro i hi
      have : i ∉ T.1 := (Finset.mem_sdiff.mp hi).2
      simp [this]
    unfold Boolean.MultilinearPoly.cubeCharacter
    simp [q, hsplit, hinter, hsdiff]

  set a : ℝ := (1 - p) / q
  set b : ℝ := (-p) / q
  set t : ℕ := (S ∩ T.1).card
  set u : ℕ := (S \ T.1).card
  have h_rewrite : Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1) = a ^ t * b ^ u := by
    simpa [a, b, t, u] using h_eval
  -- `(a^t b^u)^2 = a^{2t} b^{2u}`
  calc
    (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2
        = (a ^ t * b ^ u) ^ 2 := by simp [h_rewrite]
    _ = (a ^ t * b ^ u) * (a ^ t * b ^ u) := by simp [pow_two]
    _ = (a ^ t * a ^ t) * (b ^ u * b ^ u) := by
          ring_nf
    _ = a ^ (t + t) * b ^ (u + u) := by
          simp [pow_add, mul_assoc]
    _ = a ^ (2 * t) * b ^ (2 * u) := by
          have ht : t + t = 2 * t := (two_mul t).symm
          have hu : u + u = 2 * u := (two_mul u).symm
          simp [ht, hu]
    _ = (((1 - p) / Real.sqrt (p * (1 - p))) ^ (2 * (S ∩ T.1).card)) *
          (((-p) / Real.sqrt (p * (1 - p))) ^ (2 * (S \ T.1).card)) := by
          simp [a, b, t, u, q]

/-- Counting lemma for hypergeometric intersections:
the number of `r`-subsets `T` with `|(T ∩ S)| = t` is `C(|S|, t) * C(n-|S|, r-t)`. -/
lemma card_filter_slice_inter_eq_choose_mul_choose {n r t : ℕ} [DecidableEq (Fin n)]
    (S : Finset (Fin n)) (ht : t ≤ r) :
    ((Finset.univ : Finset (Slice n r)).filter (fun T => (T.1 ∩ S).card = t)).card =
      Nat.choose S.card t * Nat.choose (n - S.card) (r - t) := by
  classical
  -- Complement of `S` in `Fin n`.
  set Sc : Finset (Fin n) := Finset.univ \ S
  have hSc_card : Sc.card = n - S.card := by
    have hSsub : S ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
    simpa [Sc, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_sdiff_of_subset hSsub)
  -- Target finset of pairs `(A,B)` with `A ⊆ S`, `|A| = t` and `B ⊆ Sc`, `|B| = r-t`.
  set Aset : Finset (Finset (Fin n)) := S.powersetCard t
  set Bset : Finset (Finset (Fin n)) := Sc.powersetCard (r - t)
  have hA_card : Aset.card = Nat.choose S.card t := by
    simp [Aset, Finset.card_powersetCard]
  have hB_card : Bset.card = Nat.choose (n - S.card) (r - t) := by
    simp [Bset, Finset.card_powersetCard, hSc_card]

  -- Bijection between `T` with `|(T∩S)|=t` and pairs `(A,B)` with `A ⊆ S`, `|A|=t` and
  -- `B ⊆ Sc`, `|B|=r-t`, via `A = T∩S` and `B = T\S`.
  have h_bij :
      ((Finset.univ : Finset (Slice n r)).filter (fun T => (T.1 ∩ S).card = t)).card =
        (Aset.product Bset).card := by
    refine Finset.card_bij (t := Aset.product Bset)
      (i := fun T _hT => (T.1 ∩ S, T.1 \ S)) ?_ ?_ ?_
    · intro T hT
      have hT' : (T.1 ∩ S).card = t := by
        simpa [Finset.mem_filter] using (Finset.mem_filter.mp hT).2
      -- Membership of `T.1 ∩ S` in `S.powersetCard t`.
      have hA_mem : (T.1 ∩ S) ∈ Aset := by
        simp [Aset, Finset.mem_powersetCard, hT', Finset.inter_subset_right]
      -- Membership of `T.1 \ S` in `Sc.powersetCard (r-t)`.
      have hB_mem : (T.1 \ S) ∈ Bset := by
        refine (Finset.mem_powersetCard).2 ?_
        refine ⟨?_, ?_⟩
        · intro x hx
          have hx' : x ∈ (Finset.univ : Finset (Fin n)) ∧ x ∉ S := by
            have : x ∉ S := (Finset.mem_sdiff.mp hx).2
            exact ⟨Finset.mem_univ x, this⟩
          simpa [Bset, Sc, Finset.mem_sdiff] using hx'
        · -- `|(T\S)| = r - t` since `|(T∩S)| = t` and `|T| = r`.
          have hsum :
              (T.1 ∩ S).card + (T.1 \ S).card = r := by
            have := Finset.card_inter_add_card_sdiff T.1 S
            simp [T.property]
          have : r - t = (T.1 \ S).card := by
            apply (Nat.sub_eq_iff_eq_add ht).2
            have : (T.1 \ S).card + t = r := by
              simpa [hT', Nat.add_comm] using hsum
            exact this.symm
          simp [this]
      exact Finset.mem_product.2 ⟨hA_mem, hB_mem⟩
    · -- Injective: reconstruct `T.1` from `T.1 ∩ S` and `T.1 \ S`.
      intro T₁ hT₁ T₂ hT₂ hEq
      have hA : T₁.1 ∩ S = T₂.1 ∩ S := by
        simpa using congrArg Prod.fst hEq
      have hB : T₁.1 \ S = T₂.1 \ S := by
        simpa using congrArg Prod.snd hEq
      apply Subtype.ext
      calc
        T₁.1 = (T₁.1 \ S) ∪ (T₁.1 ∩ S) := by
          simpa using (Finset.sdiff_union_inter T₁.1 S).symm
        _ = (T₂.1 \ S) ∪ (T₂.1 ∩ S) := by simp [hA, hB]
        _ = T₂.1 := by
          simpa using (Finset.sdiff_union_inter T₂.1 S)
    · -- Surjective: given `(A,B)` build `T := A ∪ B`.
      rintro ⟨A, B⟩ hAB
      have hA : A ∈ Aset := (Finset.mem_product.mp hAB).1
      have hB : B ∈ Bset := (Finset.mem_product.mp hAB).2
      have hA' : A ⊆ S ∧ A.card = t := by
        simpa [Aset] using (Finset.mem_powersetCard.mp hA)
      have hB' : B ⊆ Sc ∧ B.card = r - t := by
        simpa [Bset] using (Finset.mem_powersetCard.mp hB)
      -- Disjointness since `B ⊆ Sc = univ\S`.
      have hdisj : Disjoint A B := by
        refine (Finset.disjoint_left.mpr ?_)
        intro x hxA hxB
        have hxS : x ∈ S := hA'.1 hxA
        have hxSc : x ∉ S := by
          have : x ∈ Sc := hB'.1 hxB
          simpa [Sc, Finset.mem_sdiff] using (Finset.mem_sdiff.mp this).2
        exact hxSc hxS
      have hcard_union : (A ∪ B).card = r := by
        rw [Finset.card_union_of_disjoint hdisj, hA'.2, hB'.2]
        exact Nat.add_sub_of_le ht
      have h_inter : ((A ∪ B) ∩ S).card = t := by
        -- `(A ∪ B) ∩ S = A` since `A ⊆ S` and `B ⊆ Sc`.
        have hB_inter : B ∩ S = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          have hxB : x ∈ B := (Finset.mem_inter.mp hx).1
          have hxS : x ∈ S := (Finset.mem_inter.mp hx).2
          have hxSc : x ∈ Sc := hB'.1 hxB
          have : x ∉ S := by
            simpa [Sc, Finset.mem_sdiff] using (Finset.mem_sdiff.mp hxSc).2
          exact this hxS
        have : (A ∪ B) ∩ S = A := by
          ext x
          constructor
          · intro hx
            have hxAorB : x ∈ A ∨ x ∈ B := (Finset.mem_union.mp (Finset.mem_inter.mp hx).1)
            have hxS : x ∈ S := (Finset.mem_inter.mp hx).2
            cases hxAorB with
            | inl hxA => exact hxA
            | inr hxB =>
              have : x ∈ B ∩ S := Finset.mem_inter.mpr ⟨hxB, hxS⟩
              simp [hB_inter] at this
          · intro hxA
            refine Finset.mem_inter.mpr ?_
            refine ⟨?_, hA'.1 hxA⟩
            exact Finset.mem_union.mpr (Or.inl hxA)
        simp [this, hA'.2]
      refine ⟨⟨A ∪ B, hcard_union⟩, ?_, ?_⟩
      · -- membership in the filtered set
        simp [Finset.mem_filter, h_inter]
      · -- the forward map gives back `(A, B)`
        have hArec : (A ∪ B) ∩ S = A := by
          ext x
          constructor
          · intro hx
            have hxAorB : x ∈ A ∨ x ∈ B := (Finset.mem_union.mp (Finset.mem_inter.mp hx).1)
            have hxS : x ∈ S := (Finset.mem_inter.mp hx).2
            cases hxAorB with
            | inl hxA => exact hxA
            | inr hxB =>
              have hxSc : x ∈ Sc := hB'.1 hxB
              have : x ∉ S := by
                simpa [Sc, Finset.mem_sdiff] using (Finset.mem_sdiff.mp hxSc).2
              exact (this hxS).elim
          · intro hxA
            refine Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hxA), hA'.1 hxA⟩
        have hBrec : (A ∪ B) \ S = B := by
          ext x
          constructor
          · intro hx
            have hxU : x ∈ A ∪ B := (Finset.mem_sdiff.mp hx).1
            have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
            have hxAorB : x ∈ A ∨ x ∈ B := Finset.mem_union.mp hxU
            cases hxAorB with
            | inr hxB => exact hxB
            | inl hxA =>
              have : x ∈ S := hA'.1 hxA
              exact (hxS this).elim
          · intro hxB
            refine Finset.mem_sdiff.mpr ?_
            refine ⟨Finset.mem_union.mpr (Or.inr hxB), ?_⟩
            have hxSc : x ∈ Sc := hB'.1 hxB
            simpa [Sc, Finset.mem_sdiff] using (Finset.mem_sdiff.mp hxSc).2
        simp [hArec, hBrec]

  calc
    ((Finset.univ : Finset (Slice n r)).filter (fun T => (T.1 ∩ S).card = t)).card
        = (Aset.product Bset).card := h_bij
    _ = Aset.card * Bset.card := by simp [Finset.card_product]
    _ = Nat.choose S.card t * Nat.choose (n - S.card) (r - t) := by
          simp [hA_card, hB_card]

/-- Slice `L²` norm of a cube character as an explicit hypergeometric sum: for `|S| = d ≤ r`,
`avg_{T ∈ Slice n r} ω_S(T)² = (∑_t C(d,t) C(n-d,r-t) a^(2t) b^(2(d-t))) / C(n,r)` with
`a = (1-p)/√(p(1-p))` and `b = -p/√(p(1-p))`.

The intersection size `|T ∩ S|` is hypergeometric under the uniform slice measure. This is the
exact identity behind the estimate of Lemma 5.2 of Filmus–Kindler–Mossel–Wimmer. -/
lemma avg_cubeCharacter_sq_slice {n r d : ℕ} [DecidableEq (Fin n)]
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (S : Finset (Fin n)) (hS : S.card = d) (hd : d ≤ r) :
    avg (fun T : Slice n r => (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2) =
      (∑ t : Fin (d + 1),
          ((Nat.choose d t.1 * Nat.choose (n - d) (r - t.1) : ℕ) : ℝ) *
            (((1 - p) / Real.sqrt (p * (1 - p))) ^ (2 * t.1)) *
              (((-p) / Real.sqrt (p * (1 - p))) ^ (2 * (d - t.1)))) /
        (Nat.choose n r : ℝ) := by
  classical
  unfold avg
  simp only [Slice.card]
  -- Decompose the total sum over the fibers of `t = |T ∩ S|`.
  let g : Slice n r → Fin (d + 1) := fun T =>
    ⟨(T.1 ∩ S).card, by
      have hle : (T.1 ∩ S).card ≤ S.card :=
        Finset.card_le_card (Finset.inter_subset_right : T.1 ∩ S ⊆ S)
      -- `S.card = d`, so `|(T ∩ S)| ≤ d`.
      have : (T.1 ∩ S).card ≤ d := by simpa [hS] using hle
      exact Nat.lt_succ_of_le this⟩
  have hsum_fiber :
      (∑ t : Fin (d + 1), ∑ T ∈ (Finset.univ : Finset (Slice n r)) with g T = t,
          (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2) =
        ∑ T ∈ (Finset.univ : Finset (Slice n r)),
          (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2 := by
    simpa using (Finset.sum_fiberwise (s := (Finset.univ : Finset (Slice n r)))
      (g := g) (f := fun T => (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2))
  rw [← hsum_fiber]
  -- each fiber sum is explicit, since the integrand depends only on `t.1`
  have hfiber_eval :
      ∀ t : Fin (d + 1),
        (∑ T ∈ (Finset.univ : Finset (Slice n r)) with g T = t,
            (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2) =
          ((Nat.choose d t.1 * Nat.choose (n - d) (r - t.1) : ℕ) : ℝ) *
            (((1 - p) / Real.sqrt (p * (1 - p))) ^ (2 * t.1)) *
              (((-p) / Real.sqrt (p * (1 - p))) ^ (2 * (d - t.1))) := by
    intro t
    -- the summand in the closed form of `cubeCharacter_sq_restrictSlice`, with
    -- `|S ∩ T| = t` and `|S \ T| = d - t`
    have hsummand :
        ∀ T : Slice n r, g T = t →
          (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2 =
            (((1 - p) / Real.sqrt (p * (1 - p))) ^ (2 * t.1)) *
              (((-p) / Real.sqrt (p * (1 - p))) ^ (2 * (d - t.1))) := by
      intro T hT
      have htcard : (T.1 ∩ S).card = t.1 := by
        simpa [g] using congrArg (fun u => u.1) hT
      have hscard : (S ∩ T.1).card = t.1 := by
        simpa [Finset.inter_comm] using htcard
      have hsdiff : (S \ T.1).card = d - t.1 := by
        have hsum := Finset.card_inter_add_card_sdiff S T.1
        have hsum' : (S ∩ T.1).card + (S \ T.1).card = d := by simp [hS]
        have hle : (S ∩ T.1).card ≤ d := by
          have : (S ∩ T.1).card ≤ S.card :=
            Finset.card_le_card (Finset.inter_subset_left : S ∩ T.1 ⊆ S)
          simpa [hS] using this
        have : d - (S ∩ T.1).card = (S \ T.1).card := by
          apply (Nat.sub_eq_iff_eq_add hle).2
          simpa [Nat.add_comm] using hsum'.symm
        simpa [hscard] using this.symm
      have hsq := cubeCharacter_sq_restrictSlice (n := n) (r := r) (p := p)
        hp_pos hp_lt_one S T
      simpa [hscard, hsdiff] using hsq
    -- Replace the fiber-sum by a constant times the fiber cardinality.
    have hsum_const :
        (∑ T ∈ (Finset.univ : Finset (Slice n r)) with g T = t,
            (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2) =
          ((Finset.card ((Finset.univ : Finset (Slice n r)).filter (fun T => g T = t)) : ℝ) *
            ((((1 - p) / Real.sqrt (p * (1 - p))) ^ (2 * t.1)) *
              (((-p) / Real.sqrt (p * (1 - p))) ^ (2 * (d - t.1))))) := by
      set sf : Finset (Slice n r) := (Finset.univ.filter fun T : Slice n r => g T = t)
      have hsum_sf :
          (∑ T ∈ (Finset.univ : Finset (Slice n r)) with g T = t,
              (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2) =
            ∑ T ∈ sf, (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2 := by
        simp [sf]
      rw [hsum_sf]
      set c : ℝ :=
        (((1 - p) / Real.sqrt (p * (1 - p))) ^ (2 * t.1)) *
          (((-p) / Real.sqrt (p * (1 - p))) ^ (2 * (d - t.1)))
      have hc : ∀ T ∈ sf, (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2 = c := by
        intro T hT
        have hgt : g T = t := by
          simpa [sf] using (Finset.mem_filter.mp hT).2
        simpa [c] using hsummand T hgt
      have hsum_const := Finset.sum_eq_card_nsmul (s := sf)
        (f := fun T : Slice n r => (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2)
        (b := c) hc
      simpa [sf, c, nsmul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hsum_const
    -- Compute the fiber cardinality using the intersection-count lemma.
    have hcard_fiber :
        ((Finset.univ : Finset (Slice n r)).filter (fun T => g T = t)).card =
          Nat.choose d t.1 * Nat.choose (n - d) (r - t.1) := by
      have ht_le_d : t.1 ≤ d := Nat.lt_succ_iff.mp t.2
      have ht' : t.1 ≤ r := le_trans ht_le_d hd
      have hfilter :
          (Finset.univ.filter fun T : Slice n r => g T = t) =
            (Finset.univ.filter fun T : Slice n r => (T.1 ∩ S).card = t.1) := by
        ext T
        simp [Finset.mem_filter, g]
        constructor
        · intro h
          exact congrArg (fun u : Fin (d + 1) => u.1) h
        · intro h
          exact Fin.ext h
      simpa [hfilter, hS] using (card_filter_slice_inter_eq_choose_mul_choose (n := n) (r := r)
        (t := t.1) S ht')
    have hcard_fiber_cast :
        (Finset.card ((Finset.univ : Finset (Slice n r)).filter (fun T => g T = t)) : ℝ) =
          (Nat.choose d t.1 * Nat.choose (n - d) (r - t.1) : ℝ) := by
      exact_mod_cast hcard_fiber
    calc
      (∑ T ∈ (Finset.univ : Finset (Slice n r)) with g T = t,
          (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2)
          =
        (((1 - p) / Real.sqrt (p * (1 - p))) ^ (2 * t.1)) *
              (((-p) / Real.sqrt (p * (1 - p))) ^ (2 * (d - t.1))) *
            (Nat.choose d t.1 * Nat.choose (n - d) (r - t.1) : ℝ) := by
          simpa [hcard_fiber_cast, mul_assoc, mul_left_comm, mul_comm] using hsum_const
      _ =
        ((Nat.choose d t.1 * Nat.choose (n - d) (r - t.1) : ℕ) : ℝ) *
          (((1 - p) / Real.sqrt (p * (1 - p))) ^ (2 * t.1)) *
            (((-p) / Real.sqrt (p * (1 - p))) ^ (2 * (d - t.1))) := by
          simp [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm]
  simp [hfiber_eval, mul_assoc, mul_left_comm, mul_comm]

/-- Binomial normalization identity:

`∑_{t=0}^d (d choose t) (1-p)^t p^(d-t) = ((1-p) + p)^d = 1`.

This is the value of the slice sum of `avg_cubeCharacter_sq_slice_simplify` when the
hypergeometric weights are replaced by binomial ones (independent coordinates). -/
lemma ideal_avg_cubeCharacter_sq_eq_one (d : ℕ) (p : ℝ) :
    (∑ t ∈ Finset.range (d + 1),
        (Nat.choose d t : ℝ) * ((1 - p) ^ t) * (p ^ (d - t))) = 1 := by
  -- Binomial theorem in the form matching the target sum.
  have hbinom :
      ((1 - p) + p) ^ d =
        ∑ t ∈ Finset.range (d + 1), ((1 - p) ^ t) * (p ^ (d - t)) * (Nat.choose d t : ℝ) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using (add_pow (1 - p) p d)
  have hswap :
      (∑ t ∈ Finset.range (d + 1), ((1 - p) ^ t) * (p ^ (d - t)) * (Nat.choose d t : ℝ)) =
        ∑ t ∈ Finset.range (d + 1), (Nat.choose d t : ℝ) * ((1 - p) ^ t) * (p ^ (d - t)) := by
    refine Finset.sum_congr rfl ?_
    intro t ht
    ring
  have hone : ((1 - p) + p) ^ d = 1 := by simp
  have hsum : ((1 - p) + p) ^ d =
      ∑ t ∈ Finset.range (d + 1), (Nat.choose d t : ℝ) * ((1 - p) ^ t) * (p ^ (d - t)) :=
    hbinom.trans hswap
  exact hsum.symm.trans hone

/-- Even powers remove the square root: `(a/√b)^(2k) = (a²/b)^k` for `b > 0`.

This turns the summand of `avg_cubeCharacter_sq_slice`,
`((1-p)/√(p(1-p)))^(2t) · ((-p)/√(p(1-p)))^(2(d-t))`, into `((1-p)/p)^t · (p/(1-p))^(d-t)`. -/
lemma pow_div_sqrt_even (a b : ℝ) (k : ℕ) (hb : 0 < b) :
    (a / Real.sqrt b) ^ (2 * k) = (a ^ 2 / b) ^ k := by
  calc
    (a / Real.sqrt b) ^ (2 * k) = ((a / Real.sqrt b) ^ 2) ^ k := by
      simpa [Nat.mul_assoc] using (pow_mul (a / Real.sqrt b) 2 k)
    _ = ((a ^ 2) / (Real.sqrt b) ^ 2) ^ k := by
      simp [div_pow]
    _ = (a ^ 2 / b) ^ k := by
      -- `sqrt b` squares to `b` since `b > 0`.
      have hsq : (Real.sqrt b) ^ 2 = b := by
        simpa [pow_two] using (Real.sq_sqrt (le_of_lt hb))
      simp [hsq]

/-- `ω_S(T)² = ((1-p)/p)^|S ∩ T| · (p/(1-p))^|S \ T|` for `T` in the slice: the square-root-free
form of `cubeCharacter_sq_restrictSlice`. -/
lemma cubeCharacter_sq_restrictSlice_simplify (n r : ℕ) [DecidableEq (Fin n)]
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (S : Finset (Fin n)) (T : Slice n r) :
    (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2 =
      ((1 - p) / p) ^ ((S ∩ T.1).card) * (p / (1 - p)) ^ ((S \ T.1).card) := by
  have hb : 0 < p * (1 - p) := by
    exact mul_pos hp_pos (sub_pos.2 hp_lt_one)
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have h1p_ne : (1 - p) ≠ 0 := ne_of_gt (sub_pos.2 hp_lt_one)
  have hsq :=
    cubeCharacter_sq_restrictSlice (n := n) (r := r) (p := p)
      (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (S := S) (T := T)
  -- The signs disappear because the exponent is even.
  -- (1) The `S ∩ T` factor.
  have hST :
      ((1 - p) / Real.sqrt (p * (1 - p))) ^ (2 * (S ∩ T.1).card) =
        ((1 - p) / p) ^ ((S ∩ T.1).card) := by
    have h :=
      (pow_div_sqrt_even (a := (1 - p)) (b := p * (1 - p)) (k := (S ∩ T.1).card) hb)
    -- `(1-p)^2 / (p(1-p)) = (1-p)/p`
    have hfrac : (1 - p) ^ 2 / (p * (1 - p)) = (1 - p) / p := by
      field_simp [hp_ne, h1p_ne]
    simpa [hfrac] using h
  have hST' :
      ((1 - p) / Real.sqrt (p * (1 - p))) ^ ((S ∩ T.1).card * 2) =
        ((1 - p) / p) ^ ((S ∩ T.1).card) := by
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hST
  -- (2) The `S \ T` factor.
  have hSdT :
      ((-p) / Real.sqrt (p * (1 - p))) ^ (2 * (S \ T.1).card) =
        (p / (1 - p)) ^ ((S \ T.1).card) := by
    have h :=
      (pow_div_sqrt_even (a := (-p)) (b := p * (1 - p)) (k := (S \ T.1).card) hb)
    -- `(-p)^2 / (p(1-p)) = p/(1-p)`
    have hfrac : p ^ 2 / (p * (1 - p)) = p / (1 - p) := by
      field_simp [hp_ne, h1p_ne]
    simpa [hfrac] using h
  simpa [hST', hSdT, mul_assoc, mul_left_comm, mul_comm] using hsq

/-- The square-root-free form of `avg_cubeCharacter_sq_slice`: for `|S| = d ≤ r`,
`avg_{T ∈ Slice n r} ω_S(T)² = (∑_t C(d,t) C(n-d,r-t) ((1-p)/p)^t (p/(1-p))^(d-t)) / C(n,r)`. -/
lemma avg_cubeCharacter_sq_slice_simplify {n r d : ℕ} [DecidableEq (Fin n)]
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (S : Finset (Fin n)) (hS : S.card = d) (hd : d ≤ r) :
    avg (fun T : Slice n r => (Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2) =
      (∑ t : Fin (d + 1),
          ((Nat.choose d t.1 * Nat.choose (n - d) (r - t.1) : ℕ) : ℝ) *
            (((1 - p) / p) ^ t.1) * ((p / (1 - p)) ^ (d - t.1))) /
        (Nat.choose n r : ℝ) := by
  have h :=
    avg_cubeCharacter_sq_slice (n := n) (r := r) (d := d) (p := p)
      (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (S := S) hS hd
  -- Simplify each factor in the summand: the even powers remove `Real.sqrt`.
  have hb : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.2 hp_lt_one)
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have h1p_ne : (1 - p) ≠ 0 := ne_of_gt (sub_pos.2 hp_lt_one)
  refine h.trans ?_
  congr 1
  refine Finset.sum_congr rfl ?_
  intro t ht
  -- First factor (intersection).
  have hA :
      (((1 - p) / Real.sqrt (p * (1 - p))) ^ (2 * t.1)) = (((1 - p) / p) ^ t.1) := by
    have hpow := pow_div_sqrt_even (a := (1 - p)) (b := p * (1 - p)) (k := t.1) hb
    have hfrac : (1 - p) ^ 2 / (p * (1 - p)) = (1 - p) / p := by
      field_simp [hp_ne, h1p_ne]
    simpa [hfrac] using hpow
  -- Second factor (difference).
  have hB :
      (((-p) / Real.sqrt (p * (1 - p))) ^ (2 * (d - t.1))) =
        ((p / (1 - p)) ^ (d - t.1)) := by
    have hpow := pow_div_sqrt_even (a := (-p)) (b := p * (1 - p)) (k := (d - t.1)) hb
    have hfrac : p ^ 2 / (p * (1 - p)) = p / (1 - p) := by
      field_simp [hp_ne, h1p_ne]
    simpa [hfrac] using hpow
  rw [hA, hB]

/-- The hypergeometric fiber weight with descending factorials: for `t ≤ d ≤ min(r, n - r)`,
`C(d,t) C(n-d,r-t) / C(n,r) = C(d,t) (r)_t (n-r)_(d-t) / (n)_d`.

The descending factorials `(r)_t` and `(n-r)_(d-t)` are then compared with `r^t` and
`(n-r)^(d-t)` in `characterCorrectionFactor_deviation`. -/
lemma hypergeom_weight_factorization {n r d t : ℕ} (hrn : r ≤ n) (hd : d ≤ r) (hd' : d ≤ n - r)
    (ht : t ≤ d) :
    ((Nat.choose d t * Nat.choose (n - d) (r - t) : ℕ) : ℝ) / (Nat.choose n r : ℝ) =
      (Nat.choose d t : ℝ) *
        (r.descFactorial t : ℝ) *
        ((n - r).descFactorial (d - t) : ℝ) /
        (n.descFactorial d : ℝ) := by
  classical
  have hd_n : d ≤ n := le_trans hd hrn
  have hrt : t ≤ r := le_trans ht hd
  have hdt_nr : d - t ≤ n - r := le_trans (Nat.sub_le _ _) hd'
  have hr_le_nd : r ≤ n - d := by
    have : r + d ≤ n := by
      have h := Nat.add_le_add_left hd' r
      simpa [Nat.add_sub_of_le hrn, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
    exact Nat.le_sub_of_add_le this
  have hrtd : r - t ≤ n - d := le_trans (Nat.sub_le _ _) hr_le_nd

  -- The ℕ identity: the fiber weight written with descending factorials.
  have hNat :
      Nat.choose (n - d) (r - t) * n.descFactorial d =
        Nat.choose n r * r.descFactorial t * (n - r).descFactorial (d - t) := by
    -- Multiply both sides by a common positive factorial factor and cancel.
    let F : ℕ := Nat.factorial (r - t) * Nat.factorial (n - r - (d - t))
    have hFpos : 0 < F := by
      simp [F, Nat.factorial_pos]
    have hdiff : (n - d) - (r - t) = n - r - (d - t) := by
      omega
    have h_choose_nd :
        Nat.choose (n - d) (r - t) * Nat.factorial (r - t) * Nat.factorial ((n - d) - (r - t)) =
          Nat.factorial (n - d) :=
      Nat.choose_mul_factorial_mul_factorial hrtd
    have h_choose_nr : Nat.choose n r * Nat.factorial r * Nat.factorial (n - r) = Nat.factorial n :=
      Nat.choose_mul_factorial_mul_factorial hrn
    have hn_desc : Nat.factorial (n - d) * n.descFactorial d = Nat.factorial n :=
      Nat.factorial_mul_descFactorial hd_n
    have hr_desc : Nat.factorial (r - t) * r.descFactorial t = Nat.factorial r :=
      Nat.factorial_mul_descFactorial hrt
    have hnr_desc :
        Nat.factorial (n - r - (d - t)) * (n - r).descFactorial (d - t) = Nat.factorial (n - r) :=
      Nat.factorial_mul_descFactorial hdt_nr

    have h_left : (Nat.choose (n - d) (r - t) * n.descFactorial d) * F = Nat.factorial n := by
      calc
        (Nat.choose (n - d) (r - t) * n.descFactorial d) * F
            =
              (Nat.choose (n - d) (r - t) * Nat.factorial (r - t) *
                  Nat.factorial (n - r - (d - t))) *
                n.descFactorial d := by
                simp [F, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ =
              (Nat.choose (n - d) (r - t) * Nat.factorial (r - t) *
                  Nat.factorial ((n - d) - (r - t))) *
                n.descFactorial d := by
                simp [hdiff]
        _ = Nat.factorial (n - d) * n.descFactorial d := by
                simp [h_choose_nd]
        _ = Nat.factorial n := by simpa using hn_desc

    have h_right :
        (Nat.choose n r * r.descFactorial t * (n - r).descFactorial (d - t)) * F = Nat.factorial n := by
      have hr_desc' : r.descFactorial t * Nat.factorial (r - t) = Nat.factorial r := by
        simpa [Nat.mul_comm] using hr_desc
      have hnr_desc' :
          (n - r).descFactorial (d - t) * Nat.factorial (n - r - (d - t)) = Nat.factorial (n - r) := by
        simpa [Nat.mul_comm] using hnr_desc
      calc
        (Nat.choose n r * r.descFactorial t * (n - r).descFactorial (d - t)) * F
            =
              Nat.choose n r *
                ((r.descFactorial t * Nat.factorial (r - t)) *
                  ((n - r).descFactorial (d - t) * Nat.factorial (n - r - (d - t)))) := by
                simp [F, Nat.mul_assoc, Nat.mul_left_comm]
        _ = Nat.choose n r * (Nat.factorial r * Nat.factorial (n - r)) := by
                simp [hr_desc', hnr_desc']
        _ = Nat.factorial n := by
                simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h_choose_nr

    -- Cancel the common positive factor `F`.
    exact Nat.mul_right_cancel hFpos (by simp [h_left, h_right])

  -- clear denominators in ℝ and cast the ℕ identity
  have hchoose_ne : (Nat.choose n r : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos hrn))
  have hdesc_ne : (n.descFactorial d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt ((Nat.descFactorial_pos).2 hd_n))
  field_simp [hchoose_ne, hdesc_ne]
  have hNat_cast :
      (Nat.choose (n - d) (r - t) * n.descFactorial d : ℝ) =
        (Nat.choose n r * r.descFactorial t * (n - r).descFactorial (d - t) : ℝ) := by
    exact_mod_cast hNat
  simpa [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using congrArg (fun x => (Nat.choose d t : ℝ) * x) hNat_cast

end Slice
