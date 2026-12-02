import UniqueGames.LongCodeMOO.MixedPrefix.ThirdMomentSimplification
import UniqueGames.LongCodeMOO.MixedPrefix.OneCoord.Obstruction

/-!
# Splitting the block third-moment bound

The block third-moment bound `MooUniformQaryBlockThirdMomentBound` asks for bounds `BG k` on the
third absolute moment of the Gaussian last-support block, `BD k` on that of the smoothed discrete
last-support block, and `BG k + BD k ≤ 2 (8 √q)^d Inf_k^{3/2}`. This file derives it from separate
Gaussian and discrete bounds, each with prefactor `1`: one-sided bounds with prefactor `2` would
only give a total prefactor `4`.
-/

namespace UniqueGames
section

open scoped BigOperators
open MeasureTheory

noncomputable section

/-- The proposition that, under the hypotheses of the invariance theorem, the Gaussian
last-support block at each index `k` has `E|B_k|³ ≤ BG k ≤ (8 √q)^d Inf_k^{3/2}` for some `BG`,
where `Inf_k` is the degree-`d` influence of `h` at `k`. -/
def MooUniformQaryGaussianBlockThirdMomentBound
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
      ∃ BG : ℕ → ℝ,
        (∀ k : ℕ, ∀ hk : k < R,
          Gaussian.gaussianMean
            (longCodeCanonicalGaussianDim (q := q) (R := R) d)
            (fun z =>
              |longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d ⟨k, hk⟩ h z| ^ 3)
            ≤ BG k) ∧
        (∀ k : ℕ, ∀ hk : k < R,
          BG k ≤ (8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h
              ⟨k, hk⟩ ^ (3 / 2 : ℝ)))

/-- The proposition that, under the hypotheses of the invariance theorem, the smoothed discrete
last-support block at each index `k` has `E|D_k|³ ≤ BD k ≤ (8 √q)^d Inf_k^{3/2}` for some `BD`. -/
def MooUniformQaryDiscreteBlockThirdMomentBound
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
      ∃ BD : ℕ → ℝ,
        (∀ k : ℕ, ∀ hk : k < R,
          Probability.avg (fun x : LongCodePoint q R =>
            |Complex.re
              (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d ⟨k, hk⟩ h x)| ^ 3)
            ≤ BD k) ∧
        (∀ k : ℕ, ∀ hk : k < R,
          BD k ≤ (8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h
              ⟨k, hk⟩ ^ (3 / 2 : ℝ)))

/-- The Gaussian and discrete third-moment bounds together give the block third-moment bound. -/
theorem mooUniformQaryBlockThirdMomentBound_of_gaussian_and_discrete
    {q : ℕ} [NeZero q]
    (hG : MooUniformQaryGaussianBlockThirdMomentBound q)
    (hD : MooUniformQaryDiscreteBlockThirdMomentBound q) :
    MooUniformQaryBlockThirdMomentBound q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf
  rcases hG γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf with ⟨BG, hBG, hBGsum⟩
  rcases hD γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf with ⟨BD, hBD, hBDsum⟩
  refine ⟨BG, BD, ?_, ?_, ?_⟩
  · intro k hk
    exact hBG k hk
  · intro k hk
    exact hBD k hk
  · intro k hk
    calc
      BG k + BD k
          ≤
        (8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h
              ⟨k, by simpa using hk⟩ ^ (3 / 2 : ℝ))
          +
        (8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h
              ⟨k, by simpa using hk⟩ ^ (3 / 2 : ℝ)) := by
            gcongr
            · exact hBGsum k hk
            · exact hBDsum k hk
      _ =
        (2 : ℝ) * (8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h
              ⟨k, by simpa using hk⟩ ^ (3 / 2 : ℝ)) := by ring
      _ =
        (2 : ℝ) * (8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h
              ⟨k, by simpa using hk⟩ ^ (3 / 2 : ℝ)) := by ring

end

end
end UniqueGames
