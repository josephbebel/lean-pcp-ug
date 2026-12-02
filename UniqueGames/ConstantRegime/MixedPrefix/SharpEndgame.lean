import UniqueGames.LongCodeMOO.MixedPrefix.FutureSupportReduction
import UniqueGames.LongCodeMOO.MixedPrefix.WeightedMassReduction
import UniqueGames.ConstantRegime.MixedPrefix.StructuredReduction

/-!
# UniqueGames.ConstantRegime.MixedPrefix.SharpEndgame

Conditional reduction from mixed-prefix support and moment identities to paper-strength
invariance.

The reduction combines:

* no backward Fourier support in future blocks;
* the active block fiber-second-moment law;
* Taylor remainder control;
* the block third-moment bounds supplied by the structured reduction.

The theorem also requires the stated measurability and integrability hypotheses and the
primitive stability law at `ρ`. The stronger claim that the four listed ingredients alone
produce the paper-strength statement is false as stated: primitive stability realization is
a separate required input.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

open MeasureTheory

noncomputable section

theorem mooUniformQaryThirdDerivInvariancePaperBound_of_sharpTargets
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hfuture : MooUniformQaryFutureBlockNoBackSupport q)
    (hlaw : MooUniformQaryActiveFiberSecondMomentLaw q)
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
    (hrem : MooUniformQaryMixedPrefixTaylorRemainderBound q) :
    MooUniformQaryThirdDerivInvariancePaperBound q ρ := by
  have hprim : MooUniformQaryThirdDerivInvariancePrimitive q :=
    mooUniformQaryThirdDerivInvariancePaperBound_of_structuredTargets
      (q := q)
      (mooUniformQaryMixedPrefixBaseFiberInvariant_of_futureBlockFiberInvariant
        (q := q)
        (mooUniformQaryFutureBlockFiberInvariant_of_noBackSupport (q := q) hfuture))
      (mooUniformQaryMixedPrefixWeightedFiberMass_of_activeFiberSecondMomentLaw
        (q := q) hlaw)
      hLQint hQ_meas hprod_int hA_meas hA_int hdiag_int hoff_int hint hrem
  exact mooUniformQaryThirdDerivInvariancePaperBound_of_primitive_and_stability
    (q := q) ρ hprim hstab

end

end UniqueGames.ConstantRegime
