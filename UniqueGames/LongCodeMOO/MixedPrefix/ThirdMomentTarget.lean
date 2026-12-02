import UniqueGames.LongCodeMOO.MixedPrefix.LocalComparison

/-!
# Third-moment bound for the mixed-prefix step

This file states the cubic-moment bound for the two block variables of a mixed-prefix step (the
Gaussian and the smoothed discrete last-coordinate block), which turns the Taylor-remainder
estimate into a bound at the influence scale `(8√q)^d · Inf_k^{≤d}(h)^{3/2}`.
-/

namespace UniqueGames
section

noncomputable section

/-- The third-moment bound for the mixed-prefix step, with the cubic moments written as
averages over both the discrete point `x` and the Gaussian vector `z`: for all `0 < γ < 1`,
`0 < τ < 1/2` and all `h : [q]^R → [0,1]` of mean `1/q` with degree-`d` influences at most `τ`,
there are numbers `BG k`, `BD k` bounding the averaged cubic moments of the Gaussian and the
smoothed discrete last-coordinate blocks at `k`, with
`BG k + BD k ≤ 2 (8√q)^d · Inf_k^{≤d}(h)^{3/2}` for every `k < R`. -/
def MooUniformQaryMixedPrefixThirdMomentBound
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
      ∃ BG BD : ℕ → ℝ,
        (∀ k : ℕ, ∀ hk : k < R,
          Probability.avg (fun _ : LongCodePoint q R =>
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z =>
                |longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d ⟨k, hk⟩ h z| ^ 3))
            ≤ BG k) ∧
        (∀ k : ℕ, ∀ hk : k < R,
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun _ =>
                |Complex.re
                  (longCodeSmoothedLowDegreeLastCoordBlockC
                    (q := q) (R := R) γ d ⟨k, hk⟩ h x)| ^ 3))
            ≤ BD k) ∧
        (∀ k : ℕ, ∀ hk : k < R,
          BG k + BD k ≤ (2 : ℝ) * (8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h
              ⟨k, hk⟩ ^ (3 / 2 : ℝ)))

end

end
end UniqueGames
