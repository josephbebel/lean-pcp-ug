import UniqueGames.LongCodeMOO.MixedPrefix.MomentMatching
import UniqueGames.LongCodeMOO.GaussianLastBlock.Mean

/-!
# Gaussian linear term of the mixed-prefix step

The mixed-prefix base at step `k` does not depend on the Gaussian coordinates of the
last-support block at `k` (`longCodeMixedPrefixStepBase_update_of_lastCoord`). Consequently the
Gaussian linear term `Ψ'(base) · B_k` of the step-`k` expansion has Gaussian mean zero, given
measurability and integrability of `Ψ'(base)` against the block's Hermite terms. These are the
last-support analogues of the single-coordinate lemmas of
`UniqueGames.LongCodeMOO.GaussianCoordinate.BlockMean`.
-/

namespace UniqueGames
section
open Gaussian

open MeasureTheory

noncomputable section

/-- The mixed-prefix base at step `k` is unchanged by updating the Gaussian coordinate of any
frequency in the last-support block at `k`. -/
theorem longCodeMixedPrefixStepBase_update_of_lastCoord
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R)
    (x : LongCodePoint q R)
    (v : longCodeCanonicalGaussianIndex (q := q) (R := R) d)
    (hvk : longCodeLastCoordBlockPred (q := q) d ⟨k, hk⟩ v.1.1)
    (z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) (t : ℝ) :
    longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x
      (Function.update z (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v) t)
      =
    longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z := by
  unfold longCodeMixedPrefixStepBase
  refine congrArg (longCodeMean h + ·) ?_
  refine Finset.sum_congr rfl ?_
  intro i hi
  by_cases hik : i.1 < k
  · have hneq : i ≠ ⟨k, hk⟩ := by
      intro hEq
      subst hEq
      exact Nat.lt_irrefl _ hik
    simp [hik, longCodeCanonicalGaussianLastCoordBlock_update_of_ne_lastCoord
      (q := q) (R := R) d ⟨k, hk⟩ i hneq h v hvk z t]
  · by_cases hEq : i = ⟨k, hk⟩
    · simp [hEq]
    · simp [hik, hEq]

/-- For each discrete point `x`, the Gaussian linear term `Ψ'(base) · B_k` of the step-`k`
expansion has Gaussian mean zero, provided `Ψ'(base)` is measurable in `z` and its products with
the Hermite terms of the block are integrable. -/
theorem gaussianMean_longCodeMixedPrefixStepLinearGaussian_eq_zero
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (hQ_meas :
      Measurable
        (fun z =>
          deriv Ψ (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z)))
    (hprod_int :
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
                  (longCodeDegree (q := q) (R := R) v.1.1)) z)
          (Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
            ProbabilityTheory.gaussianReal 0 1))) :
    Gaussian.gaussianMean (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (fun z =>
        longCodeMixedPrefixStepLinearGaussian (q := q) (R := R) γ d h hk Ψ x z) = 0 := by
  unfold longCodeMixedPrefixStepLinearGaussian
  apply gaussianMean_mul_longCodeCanonicalGaussianLastCoordBlock_eq_zero_of_update_invariant
    (q := q) (R := R) d ⟨k, hk⟩ h
    (fun z => deriv Ψ (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z))
  · exact hQ_meas
  · intro v hv z t
    simp [longCodeMixedPrefixStepBase_update_of_lastCoord
      (q := q) (R := R) γ d h hk x v hv z t]
  · intro v hv
    exact hprod_int v hv

end

end
end UniqueGames
