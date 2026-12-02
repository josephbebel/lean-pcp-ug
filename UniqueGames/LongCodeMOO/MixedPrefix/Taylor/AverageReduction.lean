import UniqueGames.LongCodeMOO.MixedPrefix.ThirdMomentSimplification
import UniqueGames.LongCodeMOO.MixedPrefix.Taylor.Core

/-!
# Taylor remainders through cubic block moments

The cubic Taylor-remainder bound `MooUniformQaryMixedPrefixTaylorRemainderBound` of
`UniqueGames.LongCodeMOO.MixedPrefix.Taylor.Core` combines two separate estimates:

* the Taylor-remainder estimate, which bounds each remainder by `M/6` times the averaged cubic
  moment of the corresponding block (`MooUniformQaryMixedPrefixAverageTaylorRemainder`);
* the block third-moment bound `MooUniformQaryBlockThirdMomentBound`, which bounds the sum of
  the Gaussian and the discrete cubic block moments by `2 (8√q)^d · Inf_k^{≤d}(h)^{3/2}`.

This file states the first estimate and proves that the two together give the remainder bound.
-/

namespace UniqueGames
section

noncomputable section

/-- The averaged Taylor-remainder estimate: for all admissible parameters and `h`, and all `C³`
test functions `Ψ` with `|Ψ'''| ≤ M`, the averaged Gaussian Taylor remainder at step `k` is at
most `(M/6) · E|Q_k|³`, and the averaged discrete remainder at most `(M/6)` times the average of
`|u_k|³`, where `Q_k` and `u_k` are the Gaussian and the smoothed discrete last-coordinate
blocks at `k`. -/
def MooUniformQaryMixedPrefixAverageTaylorRemainder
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
        (∀ k : ℕ, ∀ hk : k < R,
          |Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean
                (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (fun z =>
                  longCodeMixedPrefixStepGaussianEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z -
                  longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z))|
            ≤
          M * ((1 : ℝ) / 6) *
            Probability.avg (fun _ : LongCodePoint q R =>
              Gaussian.gaussianMean
                (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (fun z =>
                  |longCodeCanonicalGaussianLastCoordBlock
                    (q := q) (R := R) d ⟨k, hk⟩ h z| ^ 3))) ∧
        (∀ k : ℕ, ∀ hk : k < R,
          |Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean
                (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (fun z =>
                  longCodeMixedPrefixStepDiscreteEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z -
                  longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z))|
            ≤
          M * ((1 : ℝ) / 6) *
            Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean
                (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (fun _ =>
                  |Complex.re
                    (longCodeSmoothedLowDegreeLastCoordBlockC
                      (q := q) (R := R) γ d ⟨k, hk⟩ h x)| ^ 3)))

/-- The averaged Taylor-remainder estimate and the block third-moment bound give the cubic
Taylor-remainder bound `MooUniformQaryMixedPrefixTaylorRemainderBound`. -/
theorem mooUniformQaryMixedPrefixTaylorRemainderBound_of_averageTaylor_and_blockThirdMoment
    {q : ℕ} [NeZero q]
    (havg : MooUniformQaryMixedPrefixAverageTaylorRemainder q)
    (hthird : MooUniformQaryBlockThirdMomentBound q) :
    MooUniformQaryMixedPrefixTaylorRemainderBound q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ M hC3
  rcases hthird γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf with
    ⟨BG, BD, hBG, hBD, hsum⟩
  have hM0 : 0 ≤ M := mooUniformThirdDerivBound_nonneg hC3
  have hfac : 0 ≤ M * ((1 : ℝ) / 6) := by
    nlinarith
  refine ⟨BG, BD, ?_, ?_, hsum⟩
  · intro k hk
    calc
      |Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean
            (longCodeCanonicalGaussianDim (q := q) (R := R) d)
            (fun z =>
              longCodeMixedPrefixStepGaussianEval (q := q) (R := R) γ d h
                (k := k) hk Ψ x z -
              longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R) γ d h
                (k := k) hk Ψ x z))|
        ≤
      M * ((1 : ℝ) / 6) *
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean
            (longCodeCanonicalGaussianDim (q := q) (R := R) d)
            (fun z =>
              |longCodeCanonicalGaussianLastCoordBlock
                (q := q) (R := R) d ⟨k, hk⟩ h z| ^ 3)) :=
        (havg γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3).1 k hk
      _ ≤ M * ((1 : ℝ) / 6) * BG k := by
        rw [avg_gaussianMean_abs_longCodeCanonicalGaussianLastCoordBlock_pow_three
          (q := q) (R := R) d h hk]
        exact mul_le_mul_of_nonneg_left (hBG k hk) hfac
  · intro k hk
    calc
      |Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean
            (longCodeCanonicalGaussianDim (q := q) (R := R) d)
            (fun z =>
              longCodeMixedPrefixStepDiscreteEval (q := q) (R := R) γ d h
                (k := k) hk Ψ x z -
              longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
                (k := k) hk Ψ x z))|
        ≤
      M * ((1 : ℝ) / 6) *
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean
            (longCodeCanonicalGaussianDim (q := q) (R := R) d)
            (fun z =>
              |Complex.re
                (longCodeSmoothedLowDegreeLastCoordBlockC
                  (q := q) (R := R) γ d ⟨k, hk⟩ h x)| ^ 3)) :=
        (havg γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3).2 k hk
      _ ≤ M * ((1 : ℝ) / 6) * BD k := by
        rw [avg_gaussianMean_abs_longCodeSmoothedLowDegreeLastCoordBlockC_pow_three
          (q := q) (R := R) γ d h hk]
        exact mul_le_mul_of_nonneg_left (hBD k hk) hfac

end

end
end UniqueGames
