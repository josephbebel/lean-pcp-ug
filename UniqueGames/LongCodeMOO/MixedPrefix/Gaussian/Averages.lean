import UniqueGames.LongCodeMOO.MixedPrefix.Gaussian.Regularity

/-!
# Averaged Gaussian terms of the mixed-prefix step

Averaging the pointwise Gaussian identities over the discrete point `x`: the Gaussian linear term
of the step-`k` expansion averages to zero, and the Gaussian quadratic term averages to the
average of `Ψ''(base)/2` times the last-support Fourier mass `∑ |ĥ(α)|²` at `k`. These are the
Gaussian sides of the mixed-prefix moment-matching statements.
-/

namespace UniqueGames
section
open Gaussian

open MeasureTheory

noncomputable section

/-- The Gaussian linear term of the step-`k` expansion has average zero over `x` and Gaussian `z`,
given measurability and integrability of `Ψ'(base)` against the block's Hermite terms. -/
theorem avg_gaussianMean_longCodeMixedPrefixStepLinearGaussian_eq_zero
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R)
    (Ψ : ℝ → ℝ)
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
          longCodeMixedPrefixStepLinearGaussian (q := q) (R := R) γ d h hk Ψ x z)) = 0 := by
  simpa [Probability.avg] using
    (Probability.avg_eq_of_const
      (f := fun x : LongCodePoint q R =>
        Gaussian.gaussianMean
          (longCodeCanonicalGaussianDim (q := q) (R := R) d)
          (fun z =>
            longCodeMixedPrefixStepLinearGaussian (q := q) (R := R) γ d h hk Ψ x z))
      (g := fun _ : LongCodePoint q R => 0)
      (by
        intro x
        exact gaussianMean_longCodeMixedPrefixStepLinearGaussian_eq_zero
          (q := q) (R := R) γ d h hk Ψ x (hQ_meas x) (hprod_int x)))

/-- The average over `x` and Gaussian `z` of the Gaussian quadratic term `(Ψ''(base)/2) · B_k²`
equals the average of `Ψ''(base)/2` times `∑ |ĥ(α)|²` over the last-support block at `k`, given
measurability and integrability hypotheses on `Ψ''(base)/2`. -/
theorem avg_gaussianMean_longCodeMixedPrefixStepQuadraticGaussian_eq_avg_mean_mul_lastCoordMass
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R)
    (Ψ : ℝ → ℝ)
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
              (iteratedDeriv 2 Ψ
                  (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2) *
                (hermiteNormalizedMulti
                  (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (mooSingleCoordMultiIndex
                    (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                    (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
                    (longCodeDegree (q := q) (R := R) (v.1.1 : LongCodePoint q R))) z) *
                (hermiteNormalizedMulti
                  (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (mooSingleCoordMultiIndex
                    (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                    (longCodeCanonicalGaussianEquiv (q := q) (R := R) d w)
                    (longCodeDegree (q := q) (R := R) (w.1.1 : LongCodePoint q R))) z))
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
          iteratedDeriv 2 Ψ
            (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2)) *
      Finset.sum
        (Finset.univ.filter
          (fun α : LongCodePoint q R =>
            longCodeLastCoordBlockPred (q := q) d ⟨k, hk⟩ α))
        (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
  let mass : ℝ :=
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R =>
          longCodeLastCoordBlockPred (q := q) d ⟨k, hk⟩ α))
      (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))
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
            (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2) * mass) := by
        refine Probability.avg_eq_of_const ?_
        intro x
        simpa [mass] using
          gaussianMean_longCodeMixedPrefixStepQuadraticGaussian_eq_mean_mul_lastCoordMass
            (q := q) (R := R) γ d h hk Ψ x
            (hA_meas x) (hdiag_int x) (hoff_int x)
    _ =
    Probability.avg (fun x : LongCodePoint q R =>
      mass *
        Gaussian.gaussianMean
          (longCodeCanonicalGaussianDim (q := q) (R := R) d)
          (fun z =>
            iteratedDeriv 2 Ψ
              (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2)) := by
        refine Probability.avg_eq_of_const ?_
        intro x
        ring
    _ =
    mass *
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean
          (longCodeCanonicalGaussianDim (q := q) (R := R) d)
          (fun z =>
            iteratedDeriv 2 Ψ
              (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2)) := by
        rw [Probability.avg_mul_left]
    _ = _ := by
        ring

end

end
end UniqueGames
