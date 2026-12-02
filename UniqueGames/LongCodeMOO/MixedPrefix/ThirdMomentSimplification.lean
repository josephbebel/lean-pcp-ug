import UniqueGames.LongCodeMOO.MixedPrefix.ThirdMomentTarget

/-!
# The block third-moment bound without redundant averages

The third-moment statement `MooUniformQaryMixedPrefixThirdMomentBound` of
`UniqueGames.LongCodeMOO.MixedPrefix.ThirdMomentTarget` carries redundant outer averages:

* the Gaussian last-coordinate block does not depend on the discrete point `x`;
* the smoothed discrete block does not depend on the Gaussian vector `z`.

This file removes those averages, states the bound in terms of the Gaussian and discrete block
third moments themselves (`MooUniformQaryBlockThirdMomentBound`), and shows that it implies the
form with the averages.
-/

namespace UniqueGames
section

open MeasureTheory

noncomputable section

/-- The block third-moment bound: for all `0 < γ < 1`, `0 < τ < 1/2` and all `h : [q]^R → [0,1]`
of mean `1/q` with degree-`d` influences at most `τ`, there are numbers `BG k`, `BD k` with
`E|Q_k|³ ≤ BG k`, `avg_x |u_k(x)|³ ≤ BD k` and
`BG k + BD k ≤ 2 (8√q)^d · Inf_k^{≤d}(h)^{3/2}` for every `k < R`, where `Q_k` and `u_k` are the
Gaussian and the smoothed discrete last-coordinate blocks at `k`. -/
def MooUniformQaryBlockThirdMomentBound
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
      ∃ BG BD : ℕ → ℝ,
        (∀ k : ℕ, ∀ hk : k < R,
          Gaussian.gaussianMean
            (longCodeCanonicalGaussianDim (q := q) (R := R) d)
            (fun z =>
              |longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d ⟨k, hk⟩ h z| ^ 3)
            ≤ BG k) ∧
        (∀ k : ℕ, ∀ hk : k < R,
          Probability.avg (fun x : LongCodePoint q R =>
            |Complex.re
              (longCodeSmoothedLowDegreeLastCoordBlockC
                (q := q) (R := R) γ d ⟨k, hk⟩ h x)| ^ 3)
            ≤ BD k) ∧
        (∀ k : ℕ, ∀ hk : k < R,
          BG k + BD k ≤ (2 : ℝ) * (8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h
              ⟨k, hk⟩ ^ (3 / 2 : ℝ)))

lemma avg_gaussianMean_abs_longCodeCanonicalGaussianLastCoordBlock_pow_three
    {q R : ℕ} [NeZero q]
    (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R) :
    Probability.avg (fun _ : LongCodePoint q R =>
      Gaussian.gaussianMean
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z =>
          |longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d ⟨k, hk⟩ h z| ^ 3))
      =
    Gaussian.gaussianMean
      (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (fun z =>
        |longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d ⟨k, hk⟩ h z| ^ 3) := by
  calc
    Probability.avg (fun _ : LongCodePoint q R =>
      Gaussian.gaussianMean
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z =>
          |longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d ⟨k, hk⟩ h z| ^ 3))
      =
    Probability.avg (fun _ : LongCodePoint q R =>
      Gaussian.gaussianMean
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z =>
          |longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d ⟨k, hk⟩ h z| ^ 3)) := by
          apply Probability.avg_eq_of_const
          intro x
          rfl
    _ =
    Gaussian.gaussianMean
      (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (fun z =>
        |longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d ⟨k, hk⟩ h z| ^ 3) := by
          simpa using
            (avg_const (α := LongCodePoint q R)
              (c := Gaussian.gaussianMean
                (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (fun z =>
                  |longCodeCanonicalGaussianLastCoordBlock
                    (q := q) (R := R) d ⟨k, hk⟩ h z| ^ 3)))

lemma gaussianMean_abs_longCodeSmoothedLowDegreeLastCoordBlockC_pow_three
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (i : Fin R) (x : LongCodePoint q R) :
    Gaussian.gaussianMean
      (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (fun _ =>
        |Complex.re
          (longCodeSmoothedLowDegreeLastCoordBlockC
            (q := q) (R := R) γ d i h x)| ^ 3)
      =
    |Complex.re
      (longCodeSmoothedLowDegreeLastCoordBlockC
        (q := q) (R := R) γ d i h x)| ^ 3 := by
  exact gaussianMean_const _ _

lemma avg_gaussianMean_abs_longCodeSmoothedLowDegreeLastCoordBlockC_pow_three
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R) :
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun _ =>
          |Complex.re
            (longCodeSmoothedLowDegreeLastCoordBlockC
              (q := q) (R := R) γ d ⟨k, hk⟩ h x)| ^ 3))
      =
    Probability.avg (fun x : LongCodePoint q R =>
      |Complex.re
        (longCodeSmoothedLowDegreeLastCoordBlockC
          (q := q) (R := R) γ d ⟨k, hk⟩ h x)| ^ 3) := by
  refine Probability.avg_eq_of_const ?_
  intro x
  exact gaussianMean_abs_longCodeSmoothedLowDegreeLastCoordBlockC_pow_three
    (q := q) (R := R) γ d h ⟨k, hk⟩ x

/-- The block third-moment bound implies `MooUniformQaryMixedPrefixThirdMomentBound`. -/
theorem mooUniformQaryMixedPrefixThirdMomentBound_of_blockThirdMoment
    {q : ℕ} [NeZero q]
    (hblock : MooUniformQaryBlockThirdMomentBound q) :
    MooUniformQaryMixedPrefixThirdMomentBound q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf
  rcases hblock γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf with
    ⟨BG, BD, hG, hD, hsum⟩
  refine ⟨BG, BD, ?_, ?_, hsum⟩
  · intro k hk
    calc
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean
          (longCodeCanonicalGaussianDim (q := q) (R := R) d)
          (fun z =>
            |longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d ⟨k, hk⟩ h z| ^ 3))
        =
      Gaussian.gaussianMean
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z =>
          |longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d ⟨k, hk⟩ h z| ^ 3) := by
            exact avg_gaussianMean_abs_longCodeCanonicalGaussianLastCoordBlock_pow_three
              (q := q) (R := R) d h hk
      _ ≤ BG k := hG k hk
  · intro k hk
    calc
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean
          (longCodeCanonicalGaussianDim (q := q) (R := R) d)
          (fun z =>
            |Complex.re
              (longCodeSmoothedLowDegreeLastCoordBlockC
                (q := q) (R := R) γ d ⟨k, hk⟩ h x)| ^ 3))
        =
      Probability.avg (fun x : LongCodePoint q R =>
        |Complex.re
          (longCodeSmoothedLowDegreeLastCoordBlockC
            (q := q) (R := R) γ d ⟨k, hk⟩ h x)| ^ 3) := by
            exact avg_gaussianMean_abs_longCodeSmoothedLowDegreeLastCoordBlockC_pow_three
              (q := q) (R := R) γ d h hk
      _ ≤ BD k := hD k hk

end

end
end UniqueGames
