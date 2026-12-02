import UniqueGames.LongCodeMOO.MixedPrefix.Discrete.FiberReduction
import UniqueGames.LongCode.CosetRounding

/-!
# The weighted fiber-mass identity from a pointwise fiber law

The weighted discrete quadratic term of the mixed-prefix step has the form
`E_x E_z [A(x,z) · fiberSecondMoment(x)]`, where `A = Ψ''(base)/2` and `fiberSecondMoment(x)` is
the average over the value at coordinate `k` of the squared smoothed block. This file shows that
if the fiber second moment equals the Fourier mass of the last-coordinate block at every point
(`MooUniformQaryActiveFiberSecondMomentLaw`), the weighted identity
`MooUniformQaryMixedPrefixWeightedFiberMass` follows by pulling the constant out of the mean.
-/

namespace UniqueGames
section

open MeasureTheory

noncomputable section

/-- The pointwise fiber law: for all admissible parameters and `h`, every step `k < R` and every
point `x`, the average over `a` of the squared smoothed last-coordinate block at
`x` with `x_k = a` equals the unsmoothed Fourier mass `∑ |ĥ(α)|²` of the last-coordinate block
at `k`.

Averaging over `x` turns the left side into `∑ (1-γ)^{2|α|} |ĥ(α)|²`, which is smaller than the
right side whenever the block is nonzero and `γ > 0`; the assertion therefore fails as soon as
some admissible `h` has a nonzero last-coordinate block. -/
def MooUniformQaryActiveFiberSecondMomentLaw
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
      ∀ k : ℕ, ∀ hk : k < R,
        ∀ x : LongCodePoint q R,
          Probability.avg (fun a : LongCodeValue q =>
            (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d
              ⟨k, hk⟩ h (Function.update x ⟨k, hk⟩ a)) ^ 2)
            =
          Finset.sum
            (Finset.univ.filter
              (fun α : LongCodePoint q R =>
                longCodeLastCoordBlockPred (q := q) d ⟨k, hk⟩ α))
            (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))

/-- The Gaussian mean commutes with multiplication by a constant on the right. -/
lemma gaussianMean_mul_const
    (n : ℕ) (f : (Fin n → ℝ) → ℝ) (c : ℝ) :
    Gaussian.gaussianMean n (fun z => f z * c) =
      Gaussian.gaussianMean n f * c := by
  unfold Gaussian.gaussianMean gaussianMean
  rw [MeasureTheory.integral_mul_const]

/-- The pointwise fiber law implies the weighted fiber-mass identity. -/
theorem mooUniformQaryMixedPrefixWeightedFiberMass_of_activeFiberSecondMomentLaw
    {q : ℕ} [NeZero q]
    (hlaw : MooUniformQaryActiveFiberSecondMomentLaw q) :
    MooUniformQaryMixedPrefixWeightedFiberMass q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ k hk
  let C : ℝ :=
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
          (iteratedDeriv 2 Ψ
              (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2) *
            Probability.avg (fun a : LongCodeValue q =>
              (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d
                ⟨k, hk⟩ h (Function.update x ⟨k, hk⟩ a)) ^ 2)))
      =
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z =>
          (iteratedDeriv 2 Ψ
              (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2) * C)) := by
        apply Probability.avg_eq_of_const
        intro x
        apply Gaussian.gaussianMean_eq_of_pointwise
        intro z
        rw [hlaw γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf k hk x]
    _ =
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z =>
          iteratedDeriv 2 Ψ
            (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2) * C) := by
        apply Probability.avg_eq_of_const
        intro x
        exact gaussianMean_mul_const _ _ _
    _ =
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z =>
          iteratedDeriv 2 Ψ
            (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2)) * C := by
        calc
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z =>
                iteratedDeriv 2 Ψ
                  (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2) * C)
            =
          Probability.avg (fun x : LongCodePoint q R =>
            C *
              Gaussian.gaussianMean
                (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (fun z =>
                  iteratedDeriv 2 Ψ
                    (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2)) := by
              refine Probability.avg_eq_of_const ?_
              intro x
              ring
          _ =
          C *
            Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean
                (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (fun z =>
                  iteratedDeriv 2 Ψ
                    (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2)) := by
              rw [Probability.avg_mul_left]
          _ = _ := by
              ring
    _ =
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
          rfl

end

end
end UniqueGames
