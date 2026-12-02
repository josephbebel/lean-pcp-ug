import UniqueGames.LongCodeMOO.MixedPrefix.OneCoord.Support
import UniqueGames.LongCodeMOO.MixedPrefix.LastFiberAveraging

/-!
# Active-coordinate second moments under one-coordinate Fourier support

This file assumes that every nonzero Fourier coefficient of `h` of degree at most `d` sits on a
character supported on a single coordinate. Under this (strong) hypothesis the smoothed
last-coordinate block at `i` depends only on the value at coordinate `i`, every relevant
character has degree `1`, and the fiber second moment of the block over coordinate `i` does not
depend on the ambient point `x`. It is therefore the global second moment of the block, which is
bounded by the weighted influence `Inf_i^{≤d, (1-γ)²}(h)` and by the Fourier mass of the
last-coordinate block.

## Main results

* `activeFiberSecondMoment_le_weightedInfluence_of_lowDegreeOneCoordSupport`
* `activeFiberSecondMoment_le_lastCoordMass_of_lowDegreeOneCoordSupport`
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- Under one-coordinate support, a low-degree character with nonzero coefficient and
`β i ≠ 0` belongs to the last-coordinate block at `i`. -/
theorem longCodeLastCoordBlockPred_of_lowDegreeOneCoordSupport
    {q R : ℕ} [NeZero q]
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (hsupp :
      ∀ β : LongCodePoint q R,
        longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0 →
        longCodeDegree (q := q) β ≤ d →
        ∀ i j : Fin R,
          β i ≠ 0 →
          i ≠ j →
          β j = 0)
    {β : LongCodePoint q R}
    (hβcoeff : longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0)
    (hβi : β i ≠ 0)
    (hβdeg : longCodeDegree (q := q) β ≤ d) :
    longCodeLastCoordBlockPred (q := q) d i β := by
  refine ⟨hβi, hβdeg, ?_⟩
  intro j hij
  exact hsupp β hβcoeff hβdeg i j hβi (by
    intro hji
    exact Nat.lt_irrefl i.1 (by simp [hji] at hij))

/-- Under one-coordinate support, a low-degree character with nonzero coefficient and
`β i ≠ 0` has degree `1`. -/
theorem longCodeDegree_eq_one_of_lowDegreeOneCoordSupport
    {q R : ℕ} [NeZero q]
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (hsupp :
      ∀ β : LongCodePoint q R,
        longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0 →
        longCodeDegree (q := q) β ≤ d →
        ∀ i j : Fin R,
          β i ≠ 0 →
          i ≠ j →
          β j = 0)
    {β : LongCodePoint q R}
    (hβcoeff : longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0)
    (hβi : β i ≠ 0)
    (hβdeg : longCodeDegree (q := q) β ≤ d) :
    longCodeDegree (q := q) β = 1 := by
  have hzero :
      ∀ j : Fin R, j ≠ i → β j = 0 := by
    intro j hji
    exact hsupp β hβcoeff hβdeg i j hβi hji.symm
  have hsupport :
      longCodeSupport (q := q) β = ({i} : Finset (Fin R)) := by
    ext j
    simp [longCodeSupport]
    constructor
    · intro hj
      by_cases hji : j = i
      · simp [hji]
      · exact False.elim (hj (hzero j hji))
    · intro hj
      simpa [hj] using hβi
  simp [longCodeDegree, hsupport]

/-- Under one-coordinate support, the fiber second moment of the smoothed last-coordinate
block over coordinate `i` is the same at every point. -/
theorem activeFiberSecondMoment_eq_of_lowDegreeOneCoordSupport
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
    {x y : LongCodePoint q R} :
    Probability.avg (fun a : LongCodeValue q =>
      (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h
        (Function.update x i a)) ^ 2)
      =
    Probability.avg (fun a : LongCodeValue q =>
      (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h
        (Function.update y i a)) ^ 2) := by
  refine Probability.avg_eq_of_const ?_
  intro a
  congr 1
  exact longCodeSmoothedLowDegreeLastCoordBlock_eq_of_same_coord_of_lowDegreeOneCoordSupport
    (q := q) (R := R) γ d i h hsupp (by simp)

/-- Under one-coordinate support, the fiber second moment over coordinate `i` equals the
global second moment of the smoothed last-coordinate block. -/
theorem activeFiberSecondMoment_eq_avgSq_of_lowDegreeOneCoordSupport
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
      =
    Probability.avg (fun y : LongCodePoint q R =>
      (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h y) ^ 2) := by
  let F : LongCodePoint q R → ℝ := fun y =>
    Probability.avg (fun a : LongCodeValue q =>
      (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h
        (Function.update y i a)) ^ 2)
  have hconst : ∀ y : LongCodePoint q R, F y = F x := by
    intro y
    exact activeFiberSecondMoment_eq_of_lowDegreeOneCoordSupport
      (q := q) (R := R) γ d i h hsupp
  calc
    F x = Probability.avg F := by
      have havg :
          Probability.avg F = Probability.avg (fun _ : LongCodePoint q R => F x) := by
        apply Probability.avg_eq_of_const
        intro y
        exact hconst y
      have hconstAvg : Probability.avg (fun _ : LongCodePoint q R => F x) = F x := by
        unfold Probability.avg
        rw [Finset.sum_const, Finset.card_univ]
        field_simp
        simp [nsmul_eq_mul]
      exact (havg.trans hconstAvg).symm
    _ =
    Probability.avg (fun y : LongCodePoint q R =>
      (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h y) ^ 2) := by
          symm
          simpa [F] using
            (avg_mul_longCodeSmoothedLowDegreeLastCoordBlock_sq_eq_avg_mul_fiberAvgSq_of_fiberInvariant
              (q := q) (R := R) γ d i h (fun _ : LongCodePoint q R => 1)
              (by intro y a; rfl))

/-- Under one-coordinate support, the fiber second moment over coordinate `i` is at most the
low-degree weighted influence of `h` at `i` with weight `(1 - γ)²`. -/
theorem activeFiberSecondMoment_le_weightedInfluence_of_lowDegreeOneCoordSupport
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
    longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i := by
  rw [activeFiberSecondMoment_eq_avgSq_of_lowDegreeOneCoordSupport
    (q := q) (R := R) γ d i h hsupp x]
  exact avg_sq_longCodeSmoothedLowDegreeLastCoordBlock_le_weightedInfluence
    (q := q) (R := R) γ d i h

/-- Under one-coordinate support, the low-degree weighted influence with weight `ρ` equals `ρ`
times the Fourier mass of the last-coordinate block at `i`. -/
theorem longCodeLowDegreeWeightedInfluence_eq_mul_lastCoordMass_of_lowDegreeOneCoordSupport
    {q R : ℕ} [NeZero q]
    (ρ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (hsupp :
      ∀ β : LongCodePoint q R,
        longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0 →
        longCodeDegree (q := q) β ≤ d →
        ∀ i j : Fin R,
          β i ≠ 0 →
          i ≠ j →
          β j = 0) :
    longCodeLowDegreeWeightedInfluence (q := q) (R := R) ρ d h i
      =
    ρ *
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
        (fun α => ρ * Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))
        =
      Finset.sum S
        (fun α =>
          ρ ^ longCodeDegree (q := q) α *
            Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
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
      have hpred : longCodeLastCoordBlockPred (q := q) d i α :=
        (Finset.mem_filter.mp hα).2
      by_cases hcoeff :
          longCodeFourierCoeffReal (q := q) (R := R) h α = 0
      · simp [hcoeff]
      · have hdeg1 :
            longCodeDegree (q := q) α = 1 :=
          longCodeDegree_eq_one_of_lowDegreeOneCoordSupport
            (q := q) (R := R) d i h hsupp hcoeff hpred.1 hpred.2.1
        simp [hdeg1]
  change
    Finset.sum S
      (fun β =>
        ρ ^ longCodeDegree (q := q) β *
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h β))
      =
    ρ *
      Finset.sum T
        (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))
  rw [Finset.mul_sum]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hsum.symm

/-- Under one-coordinate support, the fiber second moment over coordinate `i` is at most
`(1 - γ)²` times the Fourier mass of the last-coordinate block at `i`. -/
theorem activeFiberSecondMoment_le_mul_lastCoordMass_of_lowDegreeOneCoordSupport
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
    ((1 - γ) ^ 2) *
      Finset.sum
        (Finset.univ.filter
          (fun α : LongCodePoint q R =>
            longCodeLastCoordBlockPred (q := q) d i α))
        (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
  calc
    Probability.avg (fun a : LongCodeValue q =>
      (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h
        (Function.update x i a)) ^ 2)
      ≤
    longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i :=
      activeFiberSecondMoment_le_weightedInfluence_of_lowDegreeOneCoordSupport
        (q := q) (R := R) γ d i h hsupp x
    _ =
    ((1 - γ) ^ 2) *
      Finset.sum
        (Finset.univ.filter
          (fun α : LongCodePoint q R =>
            longCodeLastCoordBlockPred (q := q) d i α))
        (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
          exact longCodeLowDegreeWeightedInfluence_eq_mul_lastCoordMass_of_lowDegreeOneCoordSupport
            (q := q) (R := R) ((1 - γ) ^ 2) d i h hsupp

/-- Under one-coordinate support and `0 ≤ γ ≤ 1`, the fiber second moment over coordinate `i`
is at most the Fourier mass of the last-coordinate block at `i`. -/
theorem activeFiberSecondMoment_le_lastCoordMass_of_lowDegreeOneCoordSupport
    {q R : ℕ} [NeZero q]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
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
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R =>
          longCodeLastCoordBlockPred (q := q) d i α))
      (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
  calc
    Probability.avg (fun a : LongCodeValue q =>
      (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h
        (Function.update x i a)) ^ 2)
      ≤
    ((1 - γ) ^ 2) *
      Finset.sum
        (Finset.univ.filter
          (fun α : LongCodePoint q R =>
            longCodeLastCoordBlockPred (q := q) d i α))
        (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) :=
      activeFiberSecondMoment_le_mul_lastCoordMass_of_lowDegreeOneCoordSupport
        (q := q) (R := R) γ d i h hsupp x
    _ ≤
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R =>
          longCodeLastCoordBlockPred (q := q) d i α))
      (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
        have hweight : (1 - γ) ^ 2 ≤ 1 := by
          have hsub : 0 ≤ 1 - γ := by linarith
          nlinarith
        have hnonneg :
            0 ≤
              Finset.sum
                (Finset.univ.filter
                  (fun α : LongCodePoint q R =>
                    longCodeLastCoordBlockPred (q := q) d i α))
                (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
          exact Finset.sum_nonneg fun α hα => Complex.normSq_nonneg _
        exact mul_le_of_le_one_left hnonneg hweight

end

end
end UniqueGames
