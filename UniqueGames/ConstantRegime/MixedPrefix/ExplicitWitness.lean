import UniqueGames.ConstantRegime.Coordinates.Concrete.CanonicalWitness
import UniqueGames.LongCodeMOO.MixedPrefix.BaseReduction
import UniqueGames.LongCodeMOO.MixedPrefix.OneCoord.ActiveLawReduction
import UniqueGames.LongCodeMOO.MixedPrefix.OneCoord.Support
import UniqueGames.ConstantRegime.MixedPrefix.StructuredReduction
import UniqueGames.LongCodeMOO.MixedPrefix.Taylor.Matching
import UniqueGames.LongCodeMOO.MixedPrefix.Taylor.AverageReduction

/-!
# UniqueGames.ConstantRegime.MixedPrefix.ExplicitWitness

Direct bridges from the mixed-prefix Taylor/moment frontier to the explicit Gaussian witness.

The active verifier route no longer needs the stronger paper-bound packaging here. The natural
upstream target is the explicit single-swap theorem, and then the fixed-`ρ` exact-canonical
upgrade follows immediately.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

noncomputable section

open MeasureTheory

theorem mooUniformQarySingleSwapAtExplicitWitness_of_secondOrderMatch
    {q : ℕ} [NeZero q]
    (hmatch : MooUniformQaryMixedPrefixSecondOrderMatch q)
    (hint : MooUniformQaryMixedPrefixTaylorIntegrable q)
    (hrem : MooUniformQaryMixedPrefixTaylorRemainderBound q) :
    MooUniformQarySingleSwapAtExplicitWitness q := by
  exact
    mooUniformQarySingleSwapAtExplicitWitness_of_mixedPrefix
      (q := q)
      (mooUniformQaryMixedPrefixStepBound_of_localComparison
        (q := q)
        (mooUniformQaryMixedPrefixLocalComparison_of_scalarBound
          (q := q)
          (mooUniformQaryMixedPrefixScalarBound_of_secondOrderMatch
            (q := q) hmatch hint hrem)))

theorem mooUniformQaryExactCanonicalUpgrade_of_secondOrderMatch
    {q : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hmatch : MooUniformQaryMixedPrefixSecondOrderMatch q)
    (hint : MooUniformQaryMixedPrefixTaylorIntegrable q)
    (hrem : MooUniformQaryMixedPrefixTaylorRemainderBound q) :
    MooUniformQaryExactCanonicalUpgrade q ρ := by
  exact
    mooUniformQaryExactCanonicalUpgrade_of_singleSwapAtExplicitWitness
      (q := q) ρ hρ
      (mooUniformQarySingleSwapAtExplicitWitness_of_secondOrderMatch
        (q := q) hmatch hint hrem)

theorem mooUniformQarySingleSwapAtExplicitWitness_of_structuredTargets
    {q : ℕ} [NeZero q]
    (hbase : MooUniformQaryMixedPrefixBaseFiberInvariant q)
    (hweight : MooUniformQaryMixedPrefixWeightedFiberMass q)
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
    (hrem : MooUniformQaryMixedPrefixTaylorRemainderBound q) :
    MooUniformQarySingleSwapAtExplicitWitness q := by
  exact
    mooUniformQarySingleSwapAtExplicitWitness_of_secondOrderMatch
      (q := q)
      (mooUniformQaryMixedPrefixSecondOrderMatch_of_baseFiberInvariant_and_weightedFiberMass
        (q := q) hbase hweight hLQint hQ_meas hprod_int hA_meas hA_int hdiag_int hoff_int)
      hint hrem

theorem mooUniformQaryExactCanonicalUpgrade_of_structuredTargets
    {q : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hbase : MooUniformQaryMixedPrefixBaseFiberInvariant q)
    (hweight : MooUniformQaryMixedPrefixWeightedFiberMass q)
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
    (hrem : MooUniformQaryMixedPrefixTaylorRemainderBound q) :
    MooUniformQaryExactCanonicalUpgrade q ρ := by
  exact
    mooUniformQaryExactCanonicalUpgrade_of_singleSwapAtExplicitWitness
      (q := q) ρ hρ
      (mooUniformQarySingleSwapAtExplicitWitness_of_structuredTargets
        (q := q) hbase hweight hLQint hQ_meas hprod_int hA_meas hA_int hdiag_int hoff_int
        hint hrem)

theorem mooUniformQarySingleSwapAtExplicitWitness_of_oneCoordSupport_and_l2Saturation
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
    (hrem : MooUniformQaryMixedPrefixTaylorRemainderBound q) :
    MooUniformQarySingleSwapAtExplicitWitness q := by
  exact
    mooUniformQarySingleSwapAtExplicitWitness_of_structuredTargets
      (q := q)
      (mooUniformQaryMixedPrefixBaseFiberInvariant_of_futureBlockFiberInvariant
        (q := q)
        (mooUniformQaryFutureBlockFiberInvariant_of_lowDegreeOneCoordSupport
          (q := q) hsupp))
      (mooUniformQaryMixedPrefixWeightedFiberMass_of_activeFiberSecondMomentLaw
        (q := q)
        (mooUniformQaryActiveFiberSecondMomentLaw_of_oneCoordSupport_and_l2Saturation
          (q := q) hsupp hsat))
      hLQint hQ_meas hprod_int hA_meas hA_int hdiag_int hoff_int hint hrem

theorem mooUniformQaryExactCanonicalUpgrade_of_oneCoordSupport_and_l2Saturation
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
    (hrem : MooUniformQaryMixedPrefixTaylorRemainderBound q) :
    MooUniformQaryExactCanonicalUpgrade q ρ := by
  exact
    mooUniformQaryExactCanonicalUpgrade_of_structuredTargets
      (q := q) ρ hρ
      (mooUniformQaryMixedPrefixBaseFiberInvariant_of_futureBlockFiberInvariant
        (q := q)
        (mooUniformQaryFutureBlockFiberInvariant_of_lowDegreeOneCoordSupport
          (q := q) hsupp))
      (mooUniformQaryMixedPrefixWeightedFiberMass_of_activeFiberSecondMomentLaw
        (q := q)
        (mooUniformQaryActiveFiberSecondMomentLaw_of_oneCoordSupport_and_l2Saturation
          (q := q) hsupp hsat))
      hLQint hQ_meas hprod_int hA_meas hA_int hdiag_int hoff_int hint hrem

end

end UniqueGames.ConstantRegime
