import UniqueGames.ConstantRegime.MixedPrefix.ExplicitWitness
import UniqueGames.LongCodeMOO.MixedPrefix.Taylor.AverageReduction

/-!
# UniqueGames.ConstantRegime.MixedPrefix.OneCoord.ExplicitWitness

Direct explicit-witness consequences of the one-coordinate mixed-prefix route.

The explicit-witness and exact-canonical conclusions follow from one-coordinate low-degree
support, active `L²` saturation, an averaged Taylor cubic-remainder bound, and a block
third-moment bound, together with the stated measurability and integrability hypotheses.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

open MeasureTheory

noncomputable section

theorem
    mooUniformQarySingleSwapAtExplicitWitness_of_oneCoordSupport_and_averageTaylor_and_blockThirdMoment_and_l2Saturation
    {q : ℕ} [NeZero q]
    (hsupp : MooUniformQaryLowDegreeOneCoordSupport q)
    (hsat : MooUniformQarySmoothedActiveL2Saturation q)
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
    (hthird : MooUniformQaryBlockThirdMomentBound q)
    (havg : MooUniformQaryMixedPrefixAverageTaylorRemainder q) :
    MooUniformQarySingleSwapAtExplicitWitness q := by
  exact
    mooUniformQarySingleSwapAtExplicitWitness_of_oneCoordSupport_and_l2Saturation
      (q := q) hsupp hsat hLQint hQ_meas hprod_int hA_meas hA_int hdiag_int hoff_int hint
      (mooUniformQaryMixedPrefixTaylorRemainderBound_of_averageTaylor_and_blockThirdMoment
        (q := q) havg hthird)

theorem
    mooUniformQaryExactCanonicalUpgrade_of_oneCoordSupport_and_averageTaylor_and_blockThirdMoment_and_l2Saturation
    {q : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hsupp : MooUniformQaryLowDegreeOneCoordSupport q)
    (hsat : MooUniformQarySmoothedActiveL2Saturation q)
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
    (hthird : MooUniformQaryBlockThirdMomentBound q)
    (havg : MooUniformQaryMixedPrefixAverageTaylorRemainder q) :
    MooUniformQaryExactCanonicalUpgrade q ρ := by
  exact
    mooUniformQaryExactCanonicalUpgrade_of_oneCoordSupport_and_l2Saturation
      (q := q) ρ hρ hsupp hsat hLQint hQ_meas hprod_int hA_meas hA_int hdiag_int hoff_int hint
      (mooUniformQaryMixedPrefixTaylorRemainderBound_of_averageTaylor_and_blockThirdMoment
        (q := q) havg hthird)

end

end UniqueGames.ConstantRegime
