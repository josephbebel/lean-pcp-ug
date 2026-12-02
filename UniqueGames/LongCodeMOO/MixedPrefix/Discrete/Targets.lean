import UniqueGames.LongCodeMOO.MixedPrefix.Discrete.Reduction
import UniqueGames.LongCodeMOO.MixedPrefix.FirstSecondMoment

/-!
# Discrete targets for mixed-prefix moment matching

Given the Gaussian averages, second-order matching of the mixed-prefix step reduces to two
discrete statements:

* `MooUniformQaryMixedPrefixDiscreteLinearZero`: the discrete linear term averages to zero;
* `MooUniformQaryMixedPrefixDiscreteQuadraticMass`: the discrete quadratic term averages to the
  averaged weight `Ψ''(base)/2` times the last-support Fourier mass.

This file states them and shows that, with measurability and integrability hypotheses, they imply
the first- and second-moment statements of `UniqueGames.LongCodeMOO.MixedPrefix.FirstSecondMoment`
and hence `MooUniformQaryMixedPrefixSecondOrderMatch`.

The integrability hypotheses of these theorems quantify over every `Ψ : ℝ → ℝ` with no growth
condition. For `Ψ'` growing like `exp (t ^ 4)` they fail as soon as the base contains a nonzero
Gaussian block, so as stated they cannot all hold.
-/

namespace UniqueGames
section
open Gaussian

open MeasureTheory

noncomputable section

/-- The proposition that, under the hypotheses of the invariance theorem, for every `Ψ` and `k`
the discrete linear term `Ψ'(base) · D_k(x)` of the step-`k` expansion has average zero over
`x` and Gaussian `z`. -/
def MooUniformQaryMixedPrefixDiscreteLinearZero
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
                longCodeMixedPrefixStepLinearDiscrete (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z)) = 0

/-- The proposition that, under the hypotheses of the invariance theorem, for every `Ψ` and `k`
the average of the discrete quadratic term `(Ψ''(base)/2) · D_k(x)²` equals the average of
`Ψ''(base)/2` times the last-support Fourier mass `∑ |ĥ(α)|²` at `k`. -/
def MooUniformQaryMixedPrefixDiscreteQuadraticMass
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
                longCodeMixedPrefixStepQuadraticDiscrete (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z))
            =
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z =>
                iteratedDeriv 2 Ψ
                  (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2)) *
            Finset.sum
              (Finset.univ.filter
                (fun α : LongCodePoint q R =>
                  longCodeLastCoordBlockPred (q := q) d ⟨k, hk⟩ α))
              (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))

/-- The discrete linear target, with measurability and integrability of `Ψ'(base)` against the
block's Hermite terms for every `Ψ`, gives the first-moment cancellation. -/
theorem mooUniformQaryMixedPrefixFirstMomentCancellation_of_discreteLinearZero
    {q : ℕ} [NeZero q]
    (hdisc : MooUniformQaryMixedPrefixDiscreteLinearZero q)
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
                    ProbabilityTheory.gaussianReal 0 1))) :
    MooUniformQaryMixedPrefixFirstMomentCancellation q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ k hk
  exact mixedPrefixFirstMoment_pair_of_discrete_eq_zero
    (q := q) (R := R) γ d h hk Ψ
    (hdisc γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ k hk)
    (hQ_meas γ d h Ψ k hk)
    (hprod_int γ d h Ψ k hk)

/-- The discrete quadratic target, with measurability and integrability of `Ψ''(base)/2` against
the block's Hermite squares and products for every `Ψ`, gives the second-moment cancellation. -/
theorem mooUniformQaryMixedPrefixSecondMomentCancellation_of_discreteQuadraticMass
    {q : ℕ} [NeZero q]
    (hdisc : MooUniformQaryMixedPrefixDiscreteQuadraticMass q)
    (hA_meas :
      ∀ γ : ℝ, ∀ d : ℕ,
        ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
          ∀ Ψ : ℝ → ℝ, ∀ k : ℕ, ∀ hk : k < R,
            ∀ x : LongCodePoint q R,
              Measurable
                (fun z =>
                  iteratedDeriv 2 Ψ
                    (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2))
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
                    ProbabilityTheory.gaussianReal 0 1))) :
    MooUniformQaryMixedPrefixSecondMomentCancellation q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ k hk
  exact mixedPrefixQuadratic_match_of_discrete_eq_lastCoordMass
    (q := q) (R := R) γ d h hk Ψ
    (hdisc γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ k hk)
    (hA_meas γ d h Ψ k hk)
    (hdiag_int γ d h Ψ k hk)
    (hoff_int γ d h Ψ k hk)

/-- The two discrete targets, with the integrability and measurability hypotheses (each quantified
over every `Ψ`), give the second-order match `MooUniformQaryMixedPrefixSecondOrderMatch`. -/
theorem mooUniformQaryMixedPrefixSecondOrderMatch_of_discreteTargets
    {q : ℕ} [NeZero q]
    (hlin : MooUniformQaryMixedPrefixDiscreteLinearZero q)
    (hquad : MooUniformQaryMixedPrefixDiscreteQuadraticMass q)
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
                    ProbabilityTheory.gaussianReal 0 1))) :
    MooUniformQaryMixedPrefixSecondOrderMatch q := by
  apply mooUniformQaryMixedPrefixSecondOrderMatch_of_firstSecondMoment (q := q)
  · exact hLQint
  · exact mooUniformQaryMixedPrefixFirstMomentCancellation_of_discreteLinearZero
      (q := q) hlin hQ_meas hprod_int
  · exact mooUniformQaryMixedPrefixSecondMomentCancellation_of_discreteQuadraticMass
      (q := q) hquad hA_meas hdiag_int hoff_int

end

end
end UniqueGames
