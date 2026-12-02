import UniqueGames.LongCodeMOO.MixedPrefix.Reduction
import UniqueGames.LongCodeMOO.MixedPrefix.Step

/-!
# Local comparison along the mixed-prefix chain

The mixed-prefix chain interpolates between the smoothed discrete polynomial (step `0`) and its
Gaussian counterpart (step `R`): at step `k` the last-coordinate blocks at coordinates `< k` are
Gaussian and the others discrete. This file writes consecutive chain values in terms of the
common step base `longCodeMixedPrefixStepBase` of `UniqueGames.LongCodeMOO.MixedPrefix.Step`,
as the averages of

* `Ψ (base + discreteBlock)` (chain value at step `k`) and
* `Ψ (base + gaussianBlock)` (chain value at step `k + 1`),

and shows that a bound on the difference of these two averages at every step yields the
invariance statement `MooUniformQaryThirdDerivInvariancePrimitive`.
-/

namespace UniqueGames
section

noncomputable section

/-- `Ψ` evaluated at the step base plus the discrete smoothed last-coordinate block at `k`. -/
def longCodeMixedPrefixStepDiscreteEval
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) : ℝ :=
  Ψ <|
    longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z +
      Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d ⟨k, hk⟩ h x)

/-- `Ψ` evaluated at the step base plus the Gaussian last-coordinate block at `k`. -/
def longCodeMixedPrefixStepGaussianEval
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) : ℝ :=
  Ψ <|
    longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z +
      longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d ⟨k, hk⟩ h z

/-- Average over the discrete point `x` and the Gaussian vector `z` of
`longCodeMixedPrefixStepDiscreteEval`. -/
def longCodeMixedPrefixStepDiscreteAverage
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R)
    (Ψ : ℝ → ℝ) : ℝ :=
  Probability.avg (fun x : LongCodePoint q R =>
    Gaussian.gaussianMean
      (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (fun z =>
        longCodeMixedPrefixStepDiscreteEval (q := q) (R := R) γ d h hk Ψ x z))

/-- Average over the discrete point `x` and the Gaussian vector `z` of
`longCodeMixedPrefixStepGaussianEval`. -/
def longCodeMixedPrefixStepGaussianAverage
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R)
    (Ψ : ℝ → ℝ) : ℝ :=
  Probability.avg (fun x : LongCodePoint q R =>
    Gaussian.gaussianMean
      (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (fun z =>
        longCodeMixedPrefixStepGaussianEval (q := q) (R := R) γ d h hk Ψ x z))

/-- The replacement error at step `k`: the absolute difference between the Gaussian and the
discrete step averages. -/
def longCodeMixedPrefixStepGap
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R)
    (Ψ : ℝ → ℝ) : ℝ :=
  |longCodeMixedPrefixStepGaussianAverage (q := q) (R := R) γ d h hk Ψ -
      longCodeMixedPrefixStepDiscreteAverage (q := q) (R := R) γ d h hk Ψ|

/-- `longCodeMixedPrefixStepGap` as a function of `k : ℕ`, set to `0` for `k ≥ R`. -/
def longCodeMixedPrefixStepGapAt
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (k : ℕ) : ℝ :=
  if hk : k < R then
    longCodeMixedPrefixStepGap (q := q) (R := R) γ d h hk Ψ
  else 0

/-- The chain value at step `k` is the discrete step average at `k`. -/
theorem longCodeMixedPrefixTestAverage_eq_stepDiscrete
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R) (Ψ : ℝ → ℝ) :
    longCodeMixedPrefixTestAverage (q := q) (R := R) γ d h Ψ k
      =
    longCodeMixedPrefixStepDiscreteAverage (q := q) (R := R) γ d h hk Ψ := by
  unfold longCodeMixedPrefixTestAverage longCodeMixedPrefixStepDiscreteAverage
    longCodeMixedPrefixStepDiscreteEval
  apply avg_congr
  intro x
  congr 1
  funext z
  rw [← longCodeMixedPrefixPoly_eq_stepBase_add_discrete (q := q) (R := R) γ d h hk x z]

/-- The chain value at step `k + 1` is the Gaussian step average at `k`. -/
theorem longCodeMixedPrefixTestAverage_succ_eq_stepGaussian
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R) (Ψ : ℝ → ℝ) :
    longCodeMixedPrefixTestAverage (q := q) (R := R) γ d h Ψ (k + 1)
      =
    longCodeMixedPrefixStepGaussianAverage (q := q) (R := R) γ d h hk Ψ := by
  unfold longCodeMixedPrefixTestAverage longCodeMixedPrefixStepGaussianAverage
    longCodeMixedPrefixStepGaussianEval
  apply avg_congr
  intro x
  congr 1
  funext z
  rw [← longCodeMixedPrefixPoly_succ_eq_stepBase_add_gaussian (q := q) (R := R) γ d h hk x z]

/-- The local comparison statement for the mixed-prefix chain, asserted for all parameters
`0 < γ < 1`, `0 < τ < 1/2`, all `h : [q]^R → [0,1]` of mean `1/q` whose degree-`d` influences
are at most `τ`, and all `C³` test functions `Ψ` with `|Ψ'''| ≤ M`: there are numbers `B k` such
that the replacement error at every step `k` is at most `(M/3) · B k`, and
`B k ≤ (8√q)^d · Inf_k^{≤d}(h)^{3/2}` for `k < R`. It is a hypothesis of the theorems below. -/
def MooUniformQaryMixedPrefixLocalComparison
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
          (∀ k : ℕ,
            longCodeMixedPrefixStepGapAt (q := q) (R := R) γ d h Ψ k
              ≤ M * ((1 : ℝ) / 3) * B k) ∧
          (∀ k : ℕ, k < R →
            B k ≤ (8 * Real.sqrt q) ^ d *
              ((if hk : k < R then
                  longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩
                else 0) ^ (3 / 2 : ℝ)))

/-- The local comparison statement implies the step bound `MooUniformQaryMixedPrefixStepBound`. -/
theorem mooUniformQaryMixedPrefixStepBound_of_localComparison
    {q : ℕ} [NeZero q]
    (hlocal : MooUniformQaryMixedPrefixLocalComparison q) :
    MooUniformQaryMixedPrefixStepBound q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ M hC3
  rcases hlocal γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3 with ⟨B, hstep, hblock⟩
  refine ⟨B, ?_, ?_⟩
  intro k hk
  · rw [longCodeMixedPrefixTestAverage_succ_eq_stepGaussian (q := q) (R := R) γ d h hk Ψ]
    rw [longCodeMixedPrefixTestAverage_eq_stepDiscrete (q := q) (R := R) γ d h hk Ψ]
    simpa [longCodeMixedPrefixStepGapAt, longCodeMixedPrefixStepGap, hk] using hstep k
  · intro k hk
    exact hblock k hk

/-- The local comparison statement implies the invariance statement
`MooUniformQaryThirdDerivInvariancePrimitive`, by telescoping along the mixed-prefix chain. -/
theorem mooUniformQaryThirdDerivInvariancePrimitive_of_localComparison
    {q : ℕ} [NeZero q]
    (hlocal : MooUniformQaryMixedPrefixLocalComparison q) :
    MooUniformQaryThirdDerivInvariancePrimitive q := by
  apply mooUniformQaryThirdDerivInvariancePrimitive_of_mixedPrefix (q := q)
  exact mooUniformQaryMixedPrefixStepBound_of_localComparison (q := q) hlocal

end

end
end UniqueGames
