import UniqueGames.LongCodeMOO.MixedPrefix.Discrete.FiberReduction

/-!
# Fiber invariance of the mixed-prefix base from future blocks

The mixed-prefix base `longCodeMixedPrefixStepBase` at step `k` consists of

* the global mean;
* Gaussian last-support blocks for indices `< k`;
* `0` at the active index `k`;
* smoothed discrete last-support blocks for indices `> k`.

Invariance of the base under updating discrete coordinate `k` therefore follows from invariance of
the later smoothed discrete blocks under that update.
-/

namespace UniqueGames
section

noncomputable section

/-- The proposition that, under the hypotheses of the invariance theorem, every smoothed
last-support block at an index `i > k` is unchanged (in its real part) by updating coordinate `k`.

This is a strong universal claim used as a hypothesis, and it fails in general: the block at `i`
contains every frequency with last support coordinate `i`, including those with `α k ≠ 0`. For
`q = R = 2` and `d = 2`, `h = 1/2 + c χ_{(1,1)}` with small `c > 0` satisfies the hypotheses, and
its block at `i = 1` depends on coordinate `0`. -/
def MooUniformQaryFutureBlockFiberInvariant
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
      ∀ k : ℕ, ∀ hk : k < R,
        ∀ i : Fin R,
          k < i.1 →
          ∀ x : LongCodePoint q R,
            ∀ a : LongCodeValue q,
              Complex.re
                (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h
                  (Function.update x ⟨k, hk⟩ a))
                =
              Complex.re
                (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)

/-- If every later smoothed block is invariant under updating coordinate `k`, so is the
mixed-prefix base at step `k`. -/
theorem longCodeMixedPrefixStepBase_update_of_futureBlockFiberInvariant
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R)
    (hfuture :
      ∀ i : Fin R,
        k < i.1 →
        ∀ x : LongCodePoint q R,
          ∀ a : LongCodeValue q,
            Complex.re
              (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h
                (Function.update x ⟨k, hk⟩ a))
              =
            Complex.re
              (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x))
    (x : LongCodePoint q R) (a : LongCodeValue q)
    (z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) :
    longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk
      (Function.update x ⟨k, hk⟩ a) z
      =
    longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z := by
  unfold longCodeMixedPrefixStepBase
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i hi
  by_cases hlt : i.1 < k
  · simp [hlt]
  · by_cases hik : i = ⟨k, hk⟩
    · simp [hik]
    · have hklt : k < i.1 := by
        have hle : k ≤ i.1 := Nat.le_of_not_lt hlt
        have hne : k ≠ i.1 := by
          intro hki
          apply hik
          ext
          simp [hki]
        exact lt_of_le_of_ne hle hne
      simp [hlt, hik, hfuture i hklt x a]

/-- `MooUniformQaryFutureBlockFiberInvariant` implies
`MooUniformQaryMixedPrefixBaseFiberInvariant`. -/
theorem mooUniformQaryMixedPrefixBaseFiberInvariant_of_futureBlockFiberInvariant
    {q : ℕ} [NeZero q]
    (hfuture : MooUniformQaryFutureBlockFiberInvariant q) :
    MooUniformQaryMixedPrefixBaseFiberInvariant q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf k hk x a z
  exact longCodeMixedPrefixStepBase_update_of_futureBlockFiberInvariant
    (q := q) (R := R) γ d h hk
    (hfuture γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf k hk)
    x a z

end

end
end UniqueGames
