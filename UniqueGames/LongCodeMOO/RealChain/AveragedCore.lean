import UniqueGames.LongCodeMOO.RealChain.CommonApprox

/-!
# Averaged one-coordinate statements for the real-basis replacement chain

This file defines the two one-coordinate evaluations used in the hybrid (replacement) argument
behind the Mossel–O'Donnell–Oleszkiewicz (MOO) invariance principle, for the replacement chain on
the real orthonormal ensemble of `UniqueGames.LongCodeMOO.RealChain.Basic`:

* `longCodePaperRealChainDiscreteEval`: the test function at the chain state with the `k`-th
  discrete coordinate averaged out;
* `longCodePaperRealChainGaussianEval`: the same with the `k`-th coordinate replaced by a fresh
  Gaussian block.

It also states, as `Prop`-valued definitions, the four facts the hybrid argument combines: the
endpoint identity, the one-step increment identity, and the discrete and Gaussian third-moment
bounds. None of them is proved in this file.
-/

namespace UniqueGames
section

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The test function `Ψ` applied to the chain state at coordinate `k`, averaged over the value
`a` of the `k`-th discrete coordinate: `E_a Ψ(base + discrete block at x[k ↦ a])`. -/
def longCodePaperRealChainDiscreteEval
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) : ℝ :=
  Probability.avg (fun a : LongCodeValue q =>
    Ψ (longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
      longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
        (Function.update x k a) y))

/-- The test function `Ψ` applied to the chain base at coordinate `k` plus the active Gaussian block
with the real coordinate coefficients `longCodePaperRealChainCoordCoeff`, averaged over a fresh
standard Gaussian vector `yk` for the `k`-th coordinate. -/
def longCodePaperRealChainGaussianEval
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) : ℝ :=
  Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
    (fun yk =>
      Ψ (longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
        longCodePaperRealGaussianBlock (q := q)
          (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y) yk))

/-- The endpoint identity of the chain: for every `0 < γ < 1`, `0 < τ < 1/2`, every
`[0, 1]`-valued `h` on `[q]^R` with mean `1/q` and all degree-`≤ d` influences at most `τ`, and
every test function `Ψ`, the chain test average after all `R` coordinates are replaced equals the
Gaussian mean of `Ψ` composed with the canonical Gaussian polynomial
`longCodeCanonicalGaussianPoly d h`.

This is a universal claim used as a hypothesis; it is not proved here. Compare
`longCodePaperRealChainTestAverage_all_endpoint`, which identifies the step-`R` average with the
Gaussian mean of `Ψ ∘ longCodePaperRealChainEndpointPoly γ d h`: that polynomial carries the
smoothing factors `(1 - γ)^|β|`, which `longCodeCanonicalGaussianPoly d h` does not. -/
def MooUniformQaryPaperRealChainEndpoint
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ Ψ : ℝ → ℝ,
        longCodePaperRealChainTestAverage (q := q) (R := R) γ d h Ψ R
          =
        Gaussian.gaussianMean
          (longCodeCanonicalGaussianDim (q := q) (R := R) d)
          (fun z => Ψ (longCodeCanonicalGaussianPoly (q := q) (R := R) d h z))

/-- The one-step increment identity: under the same hypotheses on `γ`, `τ` and `h`, for every `Ψ`
with a uniform third-derivative bound and every coordinate `i`, the difference of the chain test
averages at steps `i + 1` and `i` equals the average over `x` and `y` of
`longCodePaperRealChainGaussianEval - longCodePaperRealChainDiscreteEval` at coordinate `i`. -/
def MooUniformQaryPaperRealChainIncrementRealization
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ Ψ : ℝ → ℝ, ∀ M : ℝ,
        MooUniformThirdDerivBound Ψ M →
      ∀ i : Fin R,
        longCodePaperRealChainTestAverage (q := q) (R := R) γ d h Ψ (i.1 + 1) -
            longCodePaperRealChainTestAverage (q := q) (R := R) γ d h Ψ i.1
          =
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              longCodePaperRealChainGaussianEval (q := q) (R := R) γ d i h Ψ x y -
              longCodePaperRealChainDiscreteEval (q := q) (R := R) γ d i h Ψ x y))

/-- The discrete third-moment bound: under the same hypotheses on `γ`, `τ` and `h`, for every
coordinate `i` the averaged cubic majorant of the discrete block,
`E_{x,y} E_a |discrete block|³`, is at most `(8 √q)^d · Inf_i^{≤d}(h)^{3/2}`. -/
def MooUniformQaryPaperRealChainDiscreteCubicBound
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ i : Fin R,
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y => longCodePaperRealChainDiscreteCubicMajorant
              (q := q) (R := R) γ d i h x y))
          ≤
        (8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

/-- The Gaussian third-moment bound: under the same hypotheses on `γ`, `τ` and `h`, for every
coordinate `i` the averaged cubic majorant of the active Gaussian block is at most
`(8 √q)^d · Inf_i^{≤d}(h)^{3/2}`. -/
def MooUniformQaryPaperRealChainGaussianCubicBound
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ i : Fin R,
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y => longCodePaperRealChainGaussianCubicMajorant
              (q := q) (R := R) γ d i h x y))
          ≤
        (8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

end

end
end UniqueGames
