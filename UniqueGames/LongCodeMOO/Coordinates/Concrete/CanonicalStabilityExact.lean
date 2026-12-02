import UniqueGames.LongCodeMOO.Invariance.Mean

/-!
# Canonical Gaussian witnesses at a fixed noise rate

A Gaussian witness `W` for `h` is canonical at noise rate `ρ` if its mean is the mean of the
smoothed low-degree part of `h` and its Gaussian noise stability at `ρ` is the low-degree weighted
Fourier mass `∑_{|α| ≤ d} ρ^{|α|} |ĥ(α)|²` at the same `ρ`. The rate `ρ` is a separate parameter,
not tied to the smoothing parameter `1 - γ`. `MooUniformQaryExactCanonicalUpgrade` asks for a
witness that is both primitive and canonical at `ρ`.
-/

namespace UniqueGames
section

noncomputable section

/-- `W` is canonical for `h` at noise rate `ρ`: its Gaussian mean equals the mean of the
smoothed low-degree part `longCodeSmoothedLowDegreePart γ d h`, and its Gaussian noise stability
at `ρ` equals `longCodeLowDegreeWeightedFourierMass ρ d h`. -/
def IsMooUniformQaryCanonicalWitnessAt
    (q : ℕ) [NeZero q] (ρ : ℝ)
    {R : ℕ} [NeZero R]
    (γ : ℝ) (d : ℕ)
    (h : LongCodeRealFunc q R)
    (W : MooGaussianWitness) : Prop :=
  gaussianMean W.n W.s =
    longCodeMean (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h) ∧
  Gaussian.gaussianNoiseStability W.n ρ W.s =
    longCodeLowDegreeWeightedFourierMass (q := q) (R := R) ρ d h

/-- The proposition that, under the hypotheses of the invariance theorem (`0 < γ < 1`,
`0 < τ < 1/2`, `h` with values in `[0, 1]`, mean `1/q` and degree-`≤ d` influences at most `τ`),
there is a Gaussian witness that is both a primitive witness for `h` and canonical at `ρ`. -/
def MooUniformQaryExactCanonicalUpgrade
    (q : ℕ) [NeZero q] (ρ : ℝ) : Prop :=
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
      ∃ W : MooGaussianWitness,
        IsMooUniformQaryPrimitiveWitness q γ d τ h W ∧
        IsMooUniformQaryCanonicalWitnessAt q ρ γ d h W

/-!
A canonical witness at `ρ` has Gaussian stability equal to
`longCodeLowDegreeWeightedFourierMass ρ d h`. This alone gives neither

* a comparison with `longCodeLowDegreeWeightedFourierMass (1 - γ) d h`, nor
* a comparison with the noise stability `longCodeInner h (longCodeNoise ρ h)`,

and neither is derived here.
-/

end

end
end UniqueGames
