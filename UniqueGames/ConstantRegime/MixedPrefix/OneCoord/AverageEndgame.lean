import UniqueGames.ConstantRegime.MixedPrefix.OneCoord.FinalReduction
import UniqueGames.LongCodeMOO.MixedPrefix.Taylor.AverageReduction

/-!
# UniqueGames.ConstantRegime.MixedPrefix.OneCoord.AverageEndgame

Conditional one-coordinate endgame for the mixed-prefix MOO proof.

Under one-coordinate support and active `L²` saturation, the Taylor estimates used here are:

* an averaged Taylor cubic-remainder bound;
* the block third-moment / hypercontractive estimate.

Together with the stated stability, measurability, and integrability hypotheses, these
inputs imply the paper invariance bound.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

open MeasureTheory

noncomputable section

theorem mooUniformQaryThirdDerivInvariancePaperBound_of_oneCoordSupport_and_averageTaylor
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hsupp : MooUniformQaryLowDegreeOneCoordSupport q)
    (hsat : MooUniformQarySmoothedActiveL2Saturation q)
    (hstab : MooUniformQaryPrimitiveStabilityLaw q ρ)
    (hLQint : MooUniformQaryMixedPrefixLinearQuadraticIntegrable q)
    (hQ_meas :
      ∀ γ : ℝ, ∀ d : ℕ,
        ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
          ∀ Ψ : ℝ → ℝ, ∀ k : ℕ, ∀ hk : k < R,
            ∀ x : LongCodePoint q R,
              Measurable
                (fun z =>
                  deriv Ψ (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z)))
    (hprod_int :
      ∀ γ : ℝ, ∀ d : ℕ,
        ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
          ∀ Ψ : ℝ → ℝ, ∀ k : ℕ, ∀ hk : k < R,
            ∀ x : LongCodePoint q R,
              ∀ v : longCodeCanonicalGaussianIndex (q := q) (R := R) d,
                longCodeLastCoordBlockPred (q := q) d ⟨k, hk⟩ v.1.1 →
                Integrable
                  (fun z =>
                    deriv Ψ (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) *
                      hermiteNormalizedMulti
                        (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                        (mooSingleCoordMultiIndex
                          (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                          (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
                          (longCodeDegree (q := q) (R := R) (v.1.1 : LongCodePoint q R))) z)
                  (Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
                    ProbabilityTheory.gaussianReal 0 1)))
    (hA_meas :
      ∀ γ : ℝ, ∀ d : ℕ,
        ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
          ∀ Ψ : ℝ → ℝ, ∀ k : ℕ, ∀ hk : k < R,
            ∀ x : LongCodePoint q R,
              Measurable
                (fun z =>
                  iteratedDeriv 2 Ψ
                    (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2))
    (hA_int :
      ∀ γ : ℝ, ∀ d : ℕ,
        ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
          ∀ Ψ : ℝ → ℝ, ∀ k : ℕ, ∀ hk : k < R,
            ∀ x : LongCodePoint q R,
              Integrable
                (fun z =>
                  iteratedDeriv 2 Ψ
                    (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2)
                (Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
                  ProbabilityTheory.gaussianReal 0 1)))
    (hdiag_int :
      ∀ γ : ℝ, ∀ d : ℕ,
        ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
          ∀ Ψ : ℝ → ℝ, ∀ k : ℕ, ∀ hk : k < R,
            ∀ x : LongCodePoint q R,
              ∀ v : longCodeCanonicalGaussianIndex (q := q) (R := R) d,
                longCodeLastCoordBlockPred (q := q) d ⟨k, hk⟩ v.1.1 →
                Integrable
                  (fun z =>
                    (iteratedDeriv 2 Ψ
                        (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2) *
                      (hermiteNormalizedMulti
                        (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                        (mooSingleCoordMultiIndex
                          (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                          (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
                          (longCodeDegree (q := q) (R := R) (v.1.1 : LongCodePoint q R))) z) ^ 2)
                  (Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
                    ProbabilityTheory.gaussianReal 0 1)))
    (hoff_int :
      ∀ γ : ℝ, ∀ d : ℕ,
        ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
          ∀ Ψ : ℝ → ℝ, ∀ k : ℕ, ∀ hk : k < R,
            ∀ x : LongCodePoint q R,
              ∀ v w : longCodeCanonicalGaussianIndex (q := q) (R := R) d,
                longCodeLastCoordBlockPred (q := q) d ⟨k, hk⟩ v.1.1 →
                longCodeLastCoordBlockPred (q := q) d ⟨k, hk⟩ w.1.1 →
                v ≠ w →
                Integrable
                  (fun z =>
                    let hv :=
                      hermiteNormalizedMulti
                        (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                        (mooSingleCoordMultiIndex
                          (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                          (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
                          (longCodeDegree (q := q) (R := R) (v.1.1 : LongCodePoint q R))) z;
                    let hw :=
                      hermiteNormalizedMulti
                        (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                        (mooSingleCoordMultiIndex
                          (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                          (longCodeCanonicalGaussianEquiv (q := q) (R := R) d w)
                          (longCodeDegree (q := q) (R := R) (w.1.1 : LongCodePoint q R))) z;
                    (iteratedDeriv 2 Ψ
                        (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2) *
                      hv * hw)
                  (Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
                    ProbabilityTheory.gaussianReal 0 1)))
    (hint : MooUniformQaryMixedPrefixTaylorIntegrable q)
    (havg : MooUniformQaryMixedPrefixAverageTaylorRemainder q)
    (hthird : MooUniformQaryBlockThirdMomentBound q) :
    MooUniformQaryThirdDerivInvariancePaperBound q ρ := by
  apply mooUniformQaryThirdDerivInvariancePaperBound_of_oneCoordSupport_and_l2Saturation
    (q := q) ρ hsupp hsat
  · exact hstab
  · exact hLQint
  · exact hQ_meas
  · exact hprod_int
  · exact hA_meas
  · exact hA_int
  · exact hdiag_int
  · exact hoff_int
  · exact hint
  · exact
      mooUniformQaryMixedPrefixTaylorRemainderBound_of_averageTaylor_and_blockThirdMoment
        (q := q) havg hthird

end

end UniqueGames.ConstantRegime
