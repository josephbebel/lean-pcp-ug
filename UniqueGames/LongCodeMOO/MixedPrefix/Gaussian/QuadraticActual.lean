import UniqueGames.LongCodeMOO.MixedPrefix.Gaussian.Actual
import UniqueGames.LongCodeMOO.GaussianLastBlock.Square

/-!
# Gaussian quadratic term of the mixed-prefix step

In the Taylor expansion of the mixed-prefix replacement step at coordinate `k`, the Gaussian
quadratic term is `(Ψ''(B)/2) · Q_k²`, where `B` is the step base and `Q_k` the Gaussian
last-coordinate block. Since `B` does not depend on the Gaussian variables of block `k`, its
Gaussian mean factors as `E[Ψ''(B)/2] · ∑ |ĥ(α)|²`, the sum running over the characters of the
last-coordinate block at `k`.
-/

namespace UniqueGames
section
open Gaussian

open MeasureTheory

noncomputable section

/-- Factorization of the Gaussian quadratic term of the mixed-prefix step: the Gaussian mean of
`(Ψ''(B)/2) · Q_k²` equals `E[Ψ''(B)/2]` times the Fourier mass of the last-coordinate block at
`k`, given measurability of `Ψ''(B)/2` and integrability of its products with pairs of
normalized Hermite monomials of the block. -/
theorem gaussianMean_longCodeMixedPrefixStepQuadraticGaussian_eq_mean_mul_lastCoordMass
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (hA_meas :
      Measurable
        (fun z =>
          iteratedDeriv 2 Ψ (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2))
    (hdiag_int :
      ∀ v : longCodeCanonicalGaussianIndex (q := q) (R := R) d,
        longCodeLastCoordBlockPred (q := q) d ⟨k, hk⟩ v.1.1 →
        Integrable
          (fun z =>
            (iteratedDeriv 2 Ψ (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2) *
              (hermiteNormalizedMulti
                (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (mooSingleCoordMultiIndex
                  (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
                  (longCodeDegree (q := q) (R := R) v.1.1)) z) ^ 2)
          (Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
            ProbabilityTheory.gaussianReal 0 1)))
    (hoff_int :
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
                  (longCodeDegree (q := q) (R := R) v.1.1)) z
            let hw :=
              hermiteNormalizedMulti
                (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (mooSingleCoordMultiIndex
                  (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (longCodeCanonicalGaussianEquiv (q := q) (R := R) d w)
                  (longCodeDegree (q := q) (R := R) w.1.1)) z
            (iteratedDeriv 2 Ψ (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2) *
              hv * hw)
          (Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
            ProbabilityTheory.gaussianReal 0 1))) :
    Gaussian.gaussianMean (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (fun z =>
        longCodeMixedPrefixStepQuadraticGaussian (q := q) (R := R) γ d h hk Ψ x z)
      =
    (Gaussian.gaussianMean (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (fun z =>
        iteratedDeriv 2 Ψ (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2)) *
      Finset.sum
        (Finset.univ.filter
          (fun α : LongCodePoint q R =>
            longCodeLastCoordBlockPred (q := q) d ⟨k, hk⟩ α))
        (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
  unfold longCodeMixedPrefixStepQuadraticGaussian
  exact gaussianMean_mul_sq_longCodeCanonicalGaussianLastCoordBlock_eq_gaussianMean_mul_lastCoordMass
    (q := q) (R := R) d ⟨k, hk⟩ h
    (fun z =>
      iteratedDeriv 2 Ψ (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2)
    hA_meas
    (by
      intro v hv z t
      simp [longCodeMixedPrefixStepBase_update_of_lastCoord
        (q := q) (R := R) γ d h hk x v hv z t])
    hdiag_int
    (by
      intro v w hv hw hvw
      simpa [mul_assoc] using hoff_int v w hv hw hvw)

end

end
end UniqueGames
