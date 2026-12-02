import UniqueGames.LongCodeMOO.MixedPrefix.OneCoord.Active
import UniqueGames.LongCodeMOO.MixedPrefix.Blocks
import UniqueGames.LongCodeMOO.GaussianLastBlock.Stability

/-!
# Influences and last-coordinate mass under one-coordinate support

When every low-degree nonzero Fourier coefficient of `h` sits on a character supported on one
coordinate, the Fourier mass of the last-coordinate block at `i` equals the low-degree influence
`Inf_i^{≤d}(h)`. This file uses the identity to restate the active fiber second-moment bound of
`UniqueGames.LongCodeMOO.MixedPrefix.OneCoord.Active` in terms of influences, and to identify
the Gaussian noise stability at `ρ = 1` (the second moment) of the Gaussian last-coordinate
block with the influence.
-/

namespace UniqueGames
section
open Gaussian

open scoped BigOperators

noncomputable section

/-- Under one-coordinate support, `Inf_i^{≤d}(h)` equals the Fourier mass of the
last-coordinate block at `i`. -/
theorem longCodeLowDegreeInfluence_eq_lastCoordMass_of_lowDegreeOneCoordSupport
    {q R : ℕ} [NeZero q]
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (hsupp :
      ∀ β : LongCodePoint q R,
        longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0 →
        longCodeDegree (q := q) β ≤ d →
        ∀ i j : Fin R,
          β i ≠ 0 →
          i ≠ j →
          β j = 0) :
    longCodeLowDegreeInfluence (q := q) (R := R) d h i
      =
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R =>
          longCodeLastCoordBlockPred (q := q) d i α))
      (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
  classical
  let S : Finset (LongCodePoint q R) :=
    Finset.univ.filter
      (fun α : LongCodePoint q R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ d)
  let T : Finset (LongCodePoint q R) :=
    Finset.univ.filter
      (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α)
  have hsub : T ⊆ S := by
    intro α hα
    simp only [T, S, Finset.mem_filter] at hα ⊢
    exact ⟨by simp, (hα.2).1, (hα.2).2.1⟩
  have hsum :
      Finset.sum T
        (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))
        =
      Finset.sum S
        (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
    refine Finset.sum_subset_zero_on_sdiff hsub ?_ ?_
    · intro α hα
      rcases Finset.mem_sdiff.mp hα with ⟨hαS, hαT⟩
      have hαi : α i ≠ 0 := (Finset.mem_filter.mp hαS).2.1
      have hαdeg : longCodeDegree (q := q) α ≤ d := (Finset.mem_filter.mp hαS).2.2
      have hcoeff :
          longCodeFourierCoeffReal (q := q) (R := R) h α = 0 := by
        by_contra hcoeff
        have hpred :
            longCodeLastCoordBlockPred (q := q) d i α :=
          longCodeLastCoordBlockPred_of_lowDegreeOneCoordSupport
            (q := q) (R := R) d i h hsupp hcoeff hαi hαdeg
        exact hαT (by simp [T, hpred])
      simp [hcoeff]
    · intro α hα
      rfl
  change
    Finset.sum S
      (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))
      =
    Finset.sum T
      (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))
  exact hsum.symm

/-- Under one-coordinate support, the fiber second moment over coordinate `i` of the smoothed
last-coordinate block is at most `(1 - γ)² · Inf_i^{≤d}(h)`. -/
theorem activeFiberSecondMoment_le_weightedInfluenceCoord_of_lowDegreeOneCoordSupport
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (hsupp :
      ∀ β : LongCodePoint q R,
        longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0 →
        longCodeDegree (q := q) β ≤ d →
        ∀ i j : Fin R,
          β i ≠ 0 →
          i ≠ j →
          β j = 0)
    (x : LongCodePoint q R) :
    Probability.avg (fun a : LongCodeValue q =>
      (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h
        (Function.update x i a)) ^ 2)
      ≤
    ((1 - γ) ^ 2) * longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
  rw [longCodeLowDegreeInfluence_eq_lastCoordMass_of_lowDegreeOneCoordSupport
    (q := q) (R := R) d i h hsupp]
  exact activeFiberSecondMoment_le_mul_lastCoordMass_of_lowDegreeOneCoordSupport
    (q := q) (R := R) γ d i h hsupp x

/-- Under one-coordinate support, the Gaussian second moment of the Gaussian last-coordinate
block at `i` equals `Inf_i^{≤d}(h)`. -/
theorem gaussianNoiseStability_one_lastCoordBlock_eq_influence_of_lowDegreeOneCoordSupport
    {q R : ℕ} [NeZero q]
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (hsupp :
      ∀ β : LongCodePoint q R,
        longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0 →
        longCodeDegree (q := q) β ≤ d →
        ∀ i j : Fin R,
          β i ≠ 0 →
          i ≠ j →
          β j = 0) :
    gaussianNoiseStability
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        1
        (longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h)
      =
    longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
  rw [gaussianNoiseStability_longCodeCanonicalGaussianLastCoordBlock
    (q := q) (R := R) (ρ := 1) (by constructor <;> norm_num) d i h]
  rw [longCodeLowDegreeInfluence_eq_lastCoordMass_of_lowDegreeOneCoordSupport
    (q := q) (R := R) d i h hsupp]
  refine Finset.sum_congr rfl ?_
  intro α hα
  simp

end

end
end UniqueGames
