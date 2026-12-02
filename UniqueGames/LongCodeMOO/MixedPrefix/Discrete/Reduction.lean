import UniqueGames.LongCodeMOO.MixedPrefix.Gaussian.Averages

/-!
# Mixed-prefix moment matching from discrete averages

In one step of the mixed-prefix (hybrid) argument for the invariance principle, the linear and
quadratic Taylor terms of the Gaussian and the discrete step must have equal averages.  The
Gaussian averages are computed in `UniqueGames.LongCodeMOO.MixedPrefix.Gaussian.Averages`: the
linear one is zero, and the quadratic one is the average of `Ψ'' / 2` at the base point times the
Fourier mass of `h` on the last-coordinate block.  The two theorems here take the corresponding
identities for the discrete averages as hypotheses and conclude that the Gaussian and discrete
averages agree.  The measurability and integrability hypotheses are those needed to evaluate the
Gaussian averages.
-/

namespace UniqueGames
section
open Gaussian

open MeasureTheory

noncomputable section

/-- If the discrete linear term has average zero, so do both the Gaussian and the discrete linear
terms of the mixed-prefix step. -/
theorem mixedPrefixFirstMoment_pair_of_discrete_eq_zero
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R)
    (Ψ : ℝ → ℝ)
    (hdisc :
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean
          (longCodeCanonicalGaussianDim (q := q) (R := R) d)
          (fun z =>
            longCodeMixedPrefixStepLinearDiscrete (q := q) (R := R) γ d h hk Ψ x z)) = 0)
    (hQ_meas :
      ∀ x : LongCodePoint q R,
        Measurable
          (fun z =>
            deriv Ψ (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z)))
    (hprod_int :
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
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z =>
          longCodeMixedPrefixStepLinearGaussian (q := q) (R := R) γ d h hk Ψ x z)) = 0 ∧
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z =>
          longCodeMixedPrefixStepLinearDiscrete (q := q) (R := R) γ d h hk Ψ x z)) = 0 := by
  constructor
  · exact avg_gaussianMean_longCodeMixedPrefixStepLinearGaussian_eq_zero
      (q := q) (R := R) γ d h hk Ψ hQ_meas hprod_int
  · exact hdisc

/-- If the discrete quadratic term has average `E[Ψ''/2] · (Fourier mass of h on the last-coordinate
block)`, the Gaussian and discrete quadratic terms of the mixed-prefix step have the same
average. -/
theorem mixedPrefixQuadratic_match_of_discrete_eq_lastCoordMass
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R)
    (Ψ : ℝ → ℝ)
    (hdisc :
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean
          (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z =>
          longCodeMixedPrefixStepQuadraticDiscrete (q := q) (R := R) γ d h hk Ψ x z))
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
          (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)))
    (hA_meas :
      ∀ x : LongCodePoint q R,
        Measurable
          (fun z =>
            iteratedDeriv 2 Ψ
              (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2))
    (hdiag_int :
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
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z =>
          longCodeMixedPrefixStepQuadraticGaussian (q := q) (R := R) γ d h hk Ψ x z))
      =
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z =>
          longCodeMixedPrefixStepQuadraticDiscrete (q := q) (R := R) γ d h hk Ψ x z)) := by
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z =>
          longCodeMixedPrefixStepQuadraticGaussian (q := q) (R := R) γ d h hk Ψ x z))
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
        (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
          exact avg_gaussianMean_longCodeMixedPrefixStepQuadraticGaussian_eq_avg_mean_mul_lastCoordMass
            (q := q) (R := R) γ d h hk Ψ hA_meas hdiag_int hoff_int
    _ = Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z =>
          longCodeMixedPrefixStepQuadraticDiscrete (q := q) (R := R) γ d h hk Ψ x z)) := by
          exact hdisc.symm

end

end
end UniqueGames
