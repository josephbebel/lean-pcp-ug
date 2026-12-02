import UniqueGames.LongCodeMOO.MixedPrefix.LocalComparison

/-!
# Scalar step bound for the mixed-prefix chain

The local step of the mixed-prefix chain in the Mossel–O'Donnell–Oleszkiewicz (MOO) invariance
argument compares, for each coordinate `k`, the averages of

* `Ψ (base + gaussianBlock)` and
* `Ψ (base + discreteBlock)`.

The telescoping argument along the chain needs a bound on the difference of these two averaged
values, the scalar step gap `longCodeMixedPrefixStepGapAt`. This file states that bound
(`MooUniformQaryMixedPrefixScalarBound`) and derives the invariance statement from it.

A bound on the average of the pointwise differences is a different statement: turning it into
a bound on the difference of the Gaussian means needs integrability and linearity of the mean,
which are not part of `MooUniformQaryMixedPrefixScalarBound`.
-/

namespace UniqueGames
section

noncomputable section

/-- The scalar step bound for the mixed-prefix chain, asserted for all `0 < γ < 1`,
`0 < τ < 1/2`, all `h : [q]^R → [0,1]` of mean `1/q` with degree-`d` influences at most `τ`, and
all `C³` test functions `Ψ` with `|Ψ'''| ≤ M`: there are numbers `B k` with step gap at `k` at
most `(M/3) · B k` and `B k ≤ (8√q)^d · Inf_k^{≤d}(h)^{3/2}` for every `k` (with influence `0`
for `k ≥ R`). -/
def MooUniformQaryMixedPrefixScalarBound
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
          (∀ k : ℕ,
            B k ≤ (8 * Real.sqrt q) ^ d *
              ((if hk : k < R then
                  longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩
                else 0) ^ (3 / 2 : ℝ)))

/-- The scalar step bound implies the local comparison statement. -/
theorem mooUniformQaryMixedPrefixLocalComparison_of_scalarBound
    {q : ℕ} [NeZero q]
    (hscalar : MooUniformQaryMixedPrefixScalarBound q) :
    MooUniformQaryMixedPrefixLocalComparison q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ M hC3
  rcases hscalar γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3 with
    ⟨B, hstep, hblock⟩
  refine ⟨B, hstep, ?_⟩
  intro k hk
  simpa [hk] using hblock k

/-- The scalar step bound implies the invariance statement
`MooUniformQaryThirdDerivInvariancePrimitive`. -/
theorem mooUniformQaryThirdDerivInvariancePrimitive_of_scalarBound
    {q : ℕ} [NeZero q]
    (hscalar : MooUniformQaryMixedPrefixScalarBound q) :
    MooUniformQaryThirdDerivInvariancePrimitive q := by
  apply mooUniformQaryThirdDerivInvariancePrimitive_of_localComparison (q := q)
  exact mooUniformQaryMixedPrefixLocalComparison_of_scalarBound (q := q) hscalar

end

end
end UniqueGames
