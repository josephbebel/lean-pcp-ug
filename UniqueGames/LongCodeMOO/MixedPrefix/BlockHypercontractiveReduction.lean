import UniqueGames.LongCodeMOO.MixedPrefix.BlockThirdMomentSplit
import UniqueGames.LongCodeMOO.GaussianLastBlock.Stability
import UniqueGames.LongCodeMOO.Smoothed.LastCoordBlock

/-!
# Block third moments from hypercontractive bounds

The mixed-prefix block third-moment bound `MooUniformQaryBlockThirdMomentBound` follows from two
`L³`-versus-`L²` (hypercontractive) inequalities, taken as hypotheses:

* `MooUniformQaryGaussianBlockHypercontractive`, for the Gaussian last-support block;
* `MooUniformQaryDiscreteBlockHypercontractive`, for the smoothed discrete last-support block.

Each `L²` mass is bounded by the low-degree influence at the block's index, which gives the
separate Gaussian and discrete third-moment bounds and hence the combined one.
-/

namespace UniqueGames
section
open Gaussian

open scoped BigOperators
open MeasureTheory

noncomputable section

/-- The proposition that, under the hypotheses of the invariance theorem, the Gaussian
last-support block `B_k` satisfies `E|B_k|³ ≤ (8 √q)^d (∑_α |ĥ(α)|²)^{3/2}`, the sum over the
frequencies of the block (that is, `E|B_k|³ ≤ (8 √q)^d ‖B_k‖₂³`). -/
def MooUniformQaryGaussianBlockHypercontractive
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
        Gaussian.gaussianMean
          (longCodeCanonicalGaussianDim (q := q) (R := R) d)
          (fun z =>
            |longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d ⟨k, hk⟩ h z| ^ 3)
          ≤
        (8 * Real.sqrt q) ^ d *
          (Finset.sum
            (Finset.univ.filter
              (fun α : LongCodePoint q R =>
                longCodeLastCoordBlockPred (q := q) d ⟨k, hk⟩ α))
            (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)))
            ^ (3 / 2 : ℝ)

/-- The proposition that, under the hypotheses of the invariance theorem, the smoothed discrete
last-support block `D_k` satisfies `E|D_k|³ ≤ (8 √q)^d (E[D_k²])^{3/2}`. -/
def MooUniformQaryDiscreteBlockHypercontractive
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
        Probability.avg (fun x : LongCodePoint q R =>
          |Complex.re
            (longCodeSmoothedLowDegreeLastCoordBlockC
              (q := q) (R := R) γ d ⟨k, hk⟩ h x)| ^ 3)
          ≤
        (8 * Real.sqrt q) ^ d *
          (Probability.avg (fun x : LongCodePoint q R =>
            (longCodeSmoothedLowDegreeLastCoordBlock
              (q := q) (R := R) γ d ⟨k, hk⟩ h x) ^ 2))
            ^ (3 / 2 : ℝ)

/-- The Gaussian hypercontractive bound gives the Gaussian block third-moment bound, with the
block mass bounded by the low-degree influence. -/
theorem mooUniformQaryGaussianBlockThirdMoment_of_hypercontractive
    {q : ℕ} [NeZero q]
    (hG : MooUniformQaryGaussianBlockHypercontractive q) :
    MooUniformQaryGaussianBlockThirdMomentBound q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf
  let BG : ℕ → ℝ := fun k =>
    if hk : k < R then
      (8 * Real.sqrt q) ^ d *
        (Finset.sum
          (Finset.univ.filter
            (fun α : LongCodePoint q R =>
              longCodeLastCoordBlockPred (q := q) d ⟨k, hk⟩ α))
          (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)))
          ^ (3 / 2 : ℝ)
    else
      0
  refine ⟨BG, ?_, ?_⟩
  · intro k hk
    simp [BG, hk]
    exact hG γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf k hk
  · intro k hk
    simp [BG, hk]
    have hmass_le :
        Finset.sum
          (Finset.univ.filter
            (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d ⟨k, hk⟩ α))
          (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))
          ≤
        longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ := by
      calc
        Finset.sum
          (Finset.univ.filter
            (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d ⟨k, hk⟩ α))
          (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))
            =
          gaussianNoiseStability
            (longCodeCanonicalGaussianDim (q := q) (R := R) d)
            1
            (longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d ⟨k, hk⟩ h) := by
              symm
              simpa using
                gaussianNoiseStability_longCodeCanonicalGaussianLastCoordBlock
                  (q := q) (R := R) (ρ := 1) (by constructor <;> norm_num) d ⟨k, hk⟩ h
        _ ≤ longCodeLowDegreeWeightedInfluence (q := q) (R := R) 1 d h ⟨k, hk⟩ := by
              exact gaussianNoiseStability_longCodeCanonicalGaussianLastCoordBlock_le_weightedInfluence
                (q := q) (R := R) (ρ := 1) (by constructor <;> norm_num) d ⟨k, hk⟩ h
        _ ≤ longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ := by
              exact longCodeLowDegreeWeightedInfluence_le_lowDegreeInfluence
                (q := q) (R := R) (ρ := 1) (by norm_num) (by norm_num) d ⟨k, hk⟩ h
    have hmass_nonneg :
        0 ≤
          Finset.sum
            (Finset.univ.filter
              (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d ⟨k, hk⟩ α))
            (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
      exact Finset.sum_nonneg fun α hα => Complex.normSq_nonneg _
    have hI_nonneg :
        0 ≤ longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ := by
      exact longCodeLowDegreeInfluence_nonneg_mixedPrefix (q := q) (R := R) d ⟨k, hk⟩ h
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hmass_nonneg hmass_le (by positivity))
      (by positivity)

/-- The discrete hypercontractive bound gives the discrete block third-moment bound, with the
block's `L²` mass bounded by the low-degree influence. -/
theorem mooUniformQaryDiscreteBlockThirdMoment_of_hypercontractive
    {q : ℕ} [NeZero q]
    (hD : MooUniformQaryDiscreteBlockHypercontractive q) :
    MooUniformQaryDiscreteBlockThirdMomentBound q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf
  let BD : ℕ → ℝ := fun k =>
    if hk : k < R then
      (8 * Real.sqrt q) ^ d *
        (Probability.avg (fun x : LongCodePoint q R =>
          (longCodeSmoothedLowDegreeLastCoordBlock
            (q := q) (R := R) γ d ⟨k, hk⟩ h x) ^ 2))
          ^ (3 / 2 : ℝ)
    else
      0
  refine ⟨BD, ?_, ?_⟩
  · intro k hk
    simp [BD, hk]
    exact hD γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf k hk
  · intro k hk
    simp [BD, hk]
    have hsq_le :
        Probability.avg (fun x : LongCodePoint q R =>
          (longCodeSmoothedLowDegreeLastCoordBlock
            (q := q) (R := R) γ d ⟨k, hk⟩ h x) ^ 2)
          ≤
        longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ := by
      calc
        Probability.avg (fun x : LongCodePoint q R =>
          (longCodeSmoothedLowDegreeLastCoordBlock
            (q := q) (R := R) γ d ⟨k, hk⟩ h x) ^ 2)
            ≤
          longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h ⟨k, hk⟩ := by
              exact avg_sq_longCodeSmoothedLowDegreeLastCoordBlock_le_weightedInfluence
                (q := q) (R := R) γ d ⟨k, hk⟩ h
        _ ≤ longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ := by
              exact longCodeLowDegreeWeightedInfluence_le_lowDegreeInfluence
                (q := q) (R := R) (ρ := (1 - γ) ^ 2)
                (by positivity)
                (by
                  have : γ ≤ 1 := by linarith
                  nlinarith)
                d ⟨k, hk⟩ h
    have hsq_nonneg :
        0 ≤
          Probability.avg (fun x : LongCodePoint q R =>
            (longCodeSmoothedLowDegreeLastCoordBlock
              (q := q) (R := R) γ d ⟨k, hk⟩ h x) ^ 2) := by
      exact Probability.avg_nonneg fun x => by positivity
    have hI_nonneg :
        0 ≤ longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ := by
      exact longCodeLowDegreeInfluence_nonneg_mixedPrefix (q := q) (R := R) d ⟨k, hk⟩ h
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hsq_nonneg hsq_le (by positivity))
      (by positivity)

/-- The Gaussian and discrete hypercontractive bounds together give the mixed-prefix block
third-moment bound. -/
theorem mooUniformQaryBlockThirdMoment_of_hypercontractive
    {q : ℕ} [NeZero q]
    (hG : MooUniformQaryGaussianBlockHypercontractive q)
    (hD : MooUniformQaryDiscreteBlockHypercontractive q) :
    MooUniformQaryBlockThirdMomentBound q := by
  exact
    mooUniformQaryBlockThirdMomentBound_of_gaussian_and_discrete
      (q := q)
      (mooUniformQaryGaussianBlockThirdMoment_of_hypercontractive (q := q) hG)
      (mooUniformQaryDiscreteBlockThirdMoment_of_hypercontractive (q := q) hD)

end

end
end UniqueGames
