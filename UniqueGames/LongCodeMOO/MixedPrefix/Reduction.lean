import UniqueGames.LongCodeMOO.MixedPrefix.Chain
import UniqueGames.LongCodeMOO.Core.ExplicitSingleSwap

/-!
# Invariance from the mixed-prefix step bound

The smoothed low-degree part of `h` decomposes into disjoint last-coordinate blocks, so the
replacement of discrete coordinates by Gaussian ones can be carried out along the concrete chain
`longCodeMixedPrefixTestAverage`. This file shows that a bound on each step of that chain
(`MooUniformQaryMixedPrefixStepBound`) gives the single-swap statement at the explicit Gaussian
witness, and hence the invariance statement `MooUniformQaryThirdDerivInvariancePrimitive`.
-/

namespace UniqueGames
section

noncomputable section

/-- The step bound for the mixed-prefix chain, asserted for all `0 < γ < 1`, `0 < τ < 1/2`, all
`h : [q]^R → [0,1]` of mean `1/q` with degree-`d` influences at most `τ`, and all `C³` test
functions `Ψ` with `|Ψ'''| ≤ M`: there are numbers `B k` with
`|chain(k+1) - chain(k)| ≤ (M/3) · B k` and `B k ≤ (8√q)^d · Inf_k^{≤d}(h)^{3/2}` for `k < R`. -/
def MooUniformQaryMixedPrefixStepBound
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
        ∃ B : ℕ → ℝ,
          (∀ k : ℕ, k < R →
            |longCodeMixedPrefixTestAverage (q := q) (R := R) γ d h Ψ (k + 1) -
                longCodeMixedPrefixTestAverage (q := q) (R := R) γ d h Ψ k|
              ≤ M * ((1 : ℝ) / 3) * B k) ∧
          (∀ k : ℕ, k < R →
            B k ≤ (8 * Real.sqrt q) ^ d *
              ((if hk : k < R then
                  longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩
                else 0) ^ (3 / 2 : ℝ)))

/-- The mixed-prefix step bound gives the single-swap statement at the explicit Gaussian
witness, with the chain `longCodeMixedPrefixTestAverage` as the interpolating sequence. -/
theorem mooUniformQarySingleSwapAtExplicitWitness_of_mixedPrefix
    {q : ℕ} [NeZero q]
    (hmix : MooUniformQaryMixedPrefixStepBound q) :
    MooUniformQarySingleSwapAtExplicitWitness q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ M hC3
  rcases hmix γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3 with
    ⟨B, hstep, hblock⟩
  refine ⟨longCodeMixedPrefixTestAverage (q := q) (R := R) γ d h Ψ, B, ?_, ?_, ?_, ?_⟩
  · exact longCodeMixedPrefixTestAverage_zero (q := q) (R := R) γ d h Ψ
  · exact longCodeMixedPrefixTestAverage_all (q := q) (R := R) γ d h Ψ
  · intro k hk
    exact hstep k hk
  · intro k hk
    exact hblock k hk

/-- The mixed-prefix step bound implies the invariance statement
`MooUniformQaryThirdDerivInvariancePrimitive`. This is the test-function comparison only; the
additional stability conditions of the stronger invariance statements are not derived from it.
-/

theorem mooUniformQaryThirdDerivInvariancePrimitive_of_mixedPrefix
    {q : ℕ} [NeZero q]
    (hmix : MooUniformQaryMixedPrefixStepBound q) :
    MooUniformQaryThirdDerivInvariancePrimitive q := by
  exact
    mooUniformQaryThirdDerivInvariancePrimitive_of_singleSwapAtExplicitWitness
      (q := q)
      (mooUniformQarySingleSwapAtExplicitWitness_of_mixedPrefix (q := q) hmix)

end

end
end UniqueGames
