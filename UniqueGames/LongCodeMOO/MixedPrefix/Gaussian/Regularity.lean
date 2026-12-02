import UniqueGames.LongCodeMOO.MixedPrefix.Gaussian.QuadraticActual
import UniqueGames.LongCodeMOO.GaussianLastBlock.Regularity

/-!
# Regularity of the mixed-prefix step base

The step base `longCodeMixedPrefixStepBase` of the mixed-prefix chain, as a function of the
Gaussian variables, is measurable and integrable under the standard Gaussian measure.
-/

namespace UniqueGames
section

open MeasureTheory

noncomputable section

lemma measurable_longCodeMixedPrefixStepBase
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R)
    (x : LongCodePoint q R) :
    Measurable (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x) := by
  unfold longCodeMixedPrefixStepBase
  refine measurable_const.add ?_
  exact Finset.measurable_fun_sum (Finset.univ : Finset (Fin R)) (fun i _ =>
    by
      by_cases hik : i.1 < k
      · simp [hik]
        exact measurable_longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h
      · by_cases hEq : i = ⟨k, hk⟩
        · simp [hEq]
        · simp [hik, hEq])

lemma integrable_longCodeMixedPrefixStepBase
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R)
    (x : LongCodePoint q R) :
    Integrable
      (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x)
      (Measure.pi
        (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
          ProbabilityTheory.gaussianReal 0 1)) := by
  unfold longCodeMixedPrefixStepBase
  have hsum :
      Integrable
        (fun z =>
          ∑ i : Fin R,
            if i.1 < k then
              longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z
            else if i = ⟨k, hk⟩ then
              0
            else
              Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC
                (q := q) (R := R) γ d i h x))
        (Measure.pi
          (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
            ProbabilityTheory.gaussianReal 0 1)) := by
    refine integrable_finsetSum _ ?_
    intro i hi
    by_cases hik : i.1 < k
    · simp [hik]
      exact integrable_longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h
    · by_cases hEq : i = ⟨k, hk⟩
      · simp [hEq]
      · simp [hik, hEq]
  simpa using (integrable_const (c := longCodeMean h)).add hsum

end

end
end UniqueGames
