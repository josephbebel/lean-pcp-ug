import UniqueGames.LongCodeMOO.Analytic.ThirdDerivBound
import UniqueGames.LongCodeMOO.MixedPrefix.LocalComparison

/-!
# Second-order Taylor expansion of the mixed-prefix step

This file defines the second-order Taylor polynomials of `Ψ(base + block)` around the step base
of the mixed-prefix chain, for the Gaussian and for the discrete block at coordinate `k`, and
states the two properties of them used in the Mossel–O'Donnell–Oleszkiewicz (MOO) invariance
argument:

* `MooUniformQaryMixedPrefixSecondOrderMatch`: the averaged Gaussian and discrete Taylor
  polynomials agree;
* `MooUniformQaryMixedPrefixTaylorRemainderBound`: the cubic Taylor remainders are bounded by
  `M/6` times quantities controlled by `(8√q)^d · Inf_k^{≤d}(h)^{3/2}`.
-/

namespace UniqueGames
section

noncomputable section

/-- Gaussian second-order Taylor polynomial at step `k`:
`Ψ(base) + Ψ'(base) · Q_k + (Ψ''(base)/2) · Q_k²`, with `Q_k` the Gaussian last-coordinate block
at `k`. -/
def longCodeMixedPrefixStepTaylor2GaussianEval
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) : ℝ :=
  let base := longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z
  let g := longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d ⟨k, hk⟩ h z
  Ψ base + deriv Ψ base * g + (iteratedDeriv 2 Ψ base / 2) * g ^ 2

/-- Discrete second-order Taylor polynomial at step `k`:
`Ψ(base) + Ψ'(base) · u + (Ψ''(base)/2) · u²`, with `u` the smoothed discrete last-coordinate
block at `k`. -/
def longCodeMixedPrefixStepTaylor2DiscreteEval
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) : ℝ :=
  let base := longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z
  let u := Complex.re
    (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d ⟨k, hk⟩ h x)
  Ψ base + deriv Ψ base * u + (iteratedDeriv 2 Ψ base / 2) * u ^ 2

/-- Second-order matching for the mixed-prefix step: for all admissible parameters and `h` (as in
`MooUniformQaryMixedPrefixStepBound`), every `Ψ : ℝ → ℝ` and every step `k < R`, the averaged
Gaussian and discrete second-order Taylor polynomials are equal. -/
def MooUniformQaryMixedPrefixSecondOrderMatch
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
                longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z))
            =
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z =>
                longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z))

/-- Cubic Taylor-remainder bound for the mixed-prefix step: for all admissible parameters and
`h`, and all `C³` test functions `Ψ` with `|Ψ'''| ≤ M`, there are numbers `BG k`, `BD k` bounding
the averaged Gaussian and discrete Taylor remainders at step `k` by `(M/6) · BG k` and
`(M/6) · BD k`, with `BG k + BD k ≤ 2 (8√q)^d · Inf_k^{≤d}(h)^{3/2}`. -/
def MooUniformQaryMixedPrefixTaylorRemainderBound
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
        ∃ BG BD : ℕ → ℝ,
          (∀ k : ℕ, ∀ hk : k < R,
            |Probability.avg (fun x : LongCodePoint q R =>
                Gaussian.gaussianMean
                  (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (fun z =>
                    longCodeMixedPrefixStepGaussianEval (q := q) (R := R) γ d h
                      (k := k) hk Ψ x z -
                    longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R) γ d h
                      (k := k) hk Ψ x z))|
              ≤ M * ((1 : ℝ) / 6) * BG k) ∧
          (∀ k : ℕ, ∀ hk : k < R,
            |Probability.avg (fun x : LongCodePoint q R =>
                Gaussian.gaussianMean
                  (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (fun z =>
                    longCodeMixedPrefixStepDiscreteEval (q := q) (R := R) γ d h
                      (k := k) hk Ψ x z -
                    longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
                      (k := k) hk Ψ x z))|
              ≤ M * ((1 : ℝ) / 6) * BD k) ∧
          (∀ k : ℕ, ∀ hk : k < R,
            BG k + BD k ≤ (2 : ℝ) * (8 * Real.sqrt q) ^ d *
              (longCodeLowDegreeInfluence (q := q) (R := R) d h
                ⟨k, hk⟩ ^ (3 / 2 : ℝ)))

end

end
end UniqueGames
