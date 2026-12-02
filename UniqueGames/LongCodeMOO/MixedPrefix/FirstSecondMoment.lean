import UniqueGames.LongCodeMOO.MixedPrefix.MomentMatching

/-!
# First- and second-moment cancellation for the mixed-prefix step

In the step-`k` Taylor expansion of the Mossel–O'Donnell–Oleszkiewicz (MOO) replacement chain,
the proof does not match the Gaussian and discrete linear and quadratic terms directly. It uses:

* first-moment cancellation: both linear terms (block times `Ψ'(base)`) average to zero;
* second-moment matching: the two quadratic terms (squared block times `Ψ''(base)/2`) have equal
  averages.

This file states these two propositions and derives `MooUniformQaryMixedPrefixSecondOrderMatch`
from them.
-/

namespace UniqueGames
section

noncomputable section

/-- The proposition that, under the hypotheses of the invariance theorem, for every `Ψ` and `k`
both the Gaussian and the discrete linear terms of the step-`k` expansion average to zero over
`x` and Gaussian `z`. -/
def MooUniformQaryMixedPrefixFirstMomentCancellation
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
        ∀ k : ℕ, ∀ hk : k < R,
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z =>
                longCodeMixedPrefixStepLinearGaussian (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z)) = 0 ∧
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z =>
                longCodeMixedPrefixStepLinearDiscrete (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z)) = 0

/-- The proposition that, under the hypotheses of the invariance theorem, for every `Ψ` and `k`
the Gaussian and discrete quadratic terms of the step-`k` expansion have equal averages over `x`
and Gaussian `z`. -/
def MooUniformQaryMixedPrefixSecondMomentCancellation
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
        ∀ k : ℕ, ∀ hk : k < R,
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z =>
                longCodeMixedPrefixStepQuadraticGaussian (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z))
            =
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z =>
                longCodeMixedPrefixStepQuadraticDiscrete (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z))

/-- First-moment cancellation gives the linear match `MooUniformQaryMixedPrefixLinearMatch`. -/
theorem mooUniformQaryMixedPrefixLinearMatch_of_firstMomentCancellation
    {q : ℕ} [NeZero q]
    (hfirst : MooUniformQaryMixedPrefixFirstMomentCancellation q) :
    MooUniformQaryMixedPrefixLinearMatch q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ k hk
  rcases hfirst γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ k hk with ⟨hG, hD⟩
  rw [hG, hD]

/-- Integrability, first-moment cancellation and second-moment matching give the second-order
match `MooUniformQaryMixedPrefixSecondOrderMatch`. -/
theorem mooUniformQaryMixedPrefixSecondOrderMatch_of_firstSecondMoment
    {q : ℕ} [NeZero q]
    (hLQint : MooUniformQaryMixedPrefixLinearQuadraticIntegrable q)
    (hfirst : MooUniformQaryMixedPrefixFirstMomentCancellation q)
    (hsecond : MooUniformQaryMixedPrefixSecondMomentCancellation q) :
    MooUniformQaryMixedPrefixSecondOrderMatch q := by
  apply mooUniformQaryMixedPrefixSecondOrderMatch_of_linearQuadratic (q := q)
  · exact hLQint
  · exact mooUniformQaryMixedPrefixLinearMatch_of_firstMomentCancellation (q := q) hfirst
  · exact hsecond

end

end
end UniqueGames
