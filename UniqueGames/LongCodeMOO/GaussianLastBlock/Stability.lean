import UniqueGames.LongCodeMOO.GaussianLastBlock.CoeffMass
import UniqueGames.LongCodeMOO.GaussianLastBlock.Mean

/-!
# Noise stability of the Gaussian last-support block

For `ρ ∈ [0, 1]`, the Gaussian noise stability of the last-support block at `i` equals
`∑ ρ^|α| |ĥ(α)|²` over the frequencies `α` of the block, and is therefore at most the low-degree
`ρ`-weighted influence of `h` at `i`.
-/

namespace UniqueGames
section
open Gaussian

open scoped BigOperators

noncomputable section

/-- For `ρ ∈ [0, 1]`, the Gaussian noise stability of the last-support block at `i` is
`∑ ρ^|α| |ĥ(α)|²`, the sum over the frequencies `α` with `longCodeLastCoordBlockPred d i α`. -/
theorem gaussianNoiseStability_longCodeCanonicalGaussianLastCoordBlock
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    gaussianNoiseStability
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        ρ
        (longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h)
      =
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
      (fun α =>
        ρ ^ longCodeDegree (q := q) α *
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
  have hblock :
      longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h
        =
      mooFiniteHermiteSum
        (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (Finset.univ.filter
          (fun v : longCodeCanonicalGaussianIndex (q := q) (R := R) d =>
            longCodeLastCoordBlockPred (q := q) d i v.1.1))
        (fun v => longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d (some v))
        (fun v => longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v)) := by
    funext z
    exact longCodeCanonicalGaussianLastCoordBlock_eq_sum (q := q) (R := R) d i h z
  rw [hblock]
  have hstab :=
    gaussianNoiseStability_mooFiniteHermiteSum
      (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (ι := longCodeCanonicalGaussianIndex (q := q) (R := R) d)
      ρ hρ
      (Finset.univ.filter
        (fun v : longCodeCanonicalGaussianIndex (q := q) (R := R) d =>
          longCodeLastCoordBlockPred (q := q) d i v.1.1))
      (fun v => longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d (some v))
      (fun v => longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v))
      (by
        intro u hu v hv huv
        let eu := longCodeCanonicalGaussianEquiv (q := q) (R := R) d u
        let ev := longCodeCanonicalGaussianEquiv (q := q) (R := R) d v
        have hdeg_u : 0 < longCodeDegree (q := q) (R := R) (u.1.1.1 : LongCodePoint q R) := by
          have hune : (u.1.1.1 : LongCodePoint q R) ≠ 0 := by
            intro huzero
            have hui : longCodeLastCoordBlockPred (q := q) d i (u.1.1.1 : LongCodePoint q R) :=
              (Finset.mem_filter.mp hu).2
            exact hui.1 (by simp [huzero])
          exact longCodeDegree_pos_of_ne_zero' (q := q) (R := R) hune
        have hcoord : eu = ev := by
          by_contra hne
          have hleft : longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d (some u) eu =
              longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d (some v) eu := by
            simpa using congrArg (fun f => f eu) huv
          have hright_zero :
              longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d (some v) eu = 0 := by
            simp [longCodeCanonicalGaussianMultiIndex, eu, ev, mooSingleCoordMultiIndex, hne]
          have hleft_val :
              longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d (some u) eu =
                longCodeDegree (q := q) (R := R) (u.1.1.1 : LongCodePoint q R) := by
            simp [longCodeCanonicalGaussianMultiIndex, eu, mooSingleCoordMultiIndex]
          rw [hleft_val, hright_zero] at hleft
          exact Nat.ne_of_gt hdeg_u hleft
        exact (longCodeCanonicalGaussianEquiv (q := q) (R := R) d).injective hcoord)
  rw [hstab]
  rw [sum_weighted_sq_longCodeCanonicalGaussianLastCoordBlockCoeff_eq
    (q := q) (R := R) (ρ := ρ) d i h]
  refine Finset.sum_congr rfl ?_
  intro α hα
  rw [Complex.normSq_apply]
  ring

/-- For `ρ ∈ [0, 1]`, the Gaussian noise stability of the last-support block at `i` is at most
the low-degree `ρ`-weighted influence `longCodeLowDegreeWeightedInfluence ρ d h i`. -/
theorem gaussianNoiseStability_longCodeCanonicalGaussianLastCoordBlock_le_weightedInfluence
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    gaussianNoiseStability
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        ρ
        (longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h)
      ≤
    longCodeLowDegreeWeightedInfluence (q := q) (R := R) ρ d h i := by
  rw [gaussianNoiseStability_longCodeCanonicalGaussianLastCoordBlock
    (q := q) (R := R) (ρ := ρ) (hρ := hρ) d i h]
  unfold longCodeLowDegreeWeightedInfluence
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (by
      intro α hα
      have hα' := (Finset.mem_filter.mp hα).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ α, hα'.1, hα'.2.1⟩)
    (by
      intro α hα hmem
      have hpow : 0 ≤ ρ ^ longCodeDegree (q := q) α := by
        exact pow_nonneg hρ.1 _
      nlinarith [hpow, Complex.normSq_nonneg (longCodeFourierCoeffReal (q := q) (R := R) h α)])

end

end
end UniqueGames
