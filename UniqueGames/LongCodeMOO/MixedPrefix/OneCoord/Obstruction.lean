import UniqueGames.LongCodeMOO.MixedPrefix.OneCoord.ActiveLawReduction

/-!
# Saturation forces vanishing influence under one-coordinate support

Under one-coordinate Fourier support, the smoothed last-coordinate block `B_i = T_{1-γ} h_{=i}`
has `L²` mass at most `(1 - γ)² · Inf_i^{≤d}(h)`. Hence, for `0 < γ < 1`, the saturation
equality `avg |B_i|² = Inf_i^{≤d}(h)` forces `Inf_i^{≤d}(h) = 0`, and with it the Fourier mass of
the last-coordinate block and the fiber second moment of `B_i` vanish. This shows that
saturation hypotheses of this kind hold only for functions with no low-degree mass at `i`.
-/

namespace UniqueGames
section

noncomputable section

lemma longCodeLowDegreeInfluence_nonneg_mixedPrefix
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    0 ≤ longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
  unfold longCodeLowDegreeInfluence
  exact Finset.sum_nonneg fun α hα => Complex.normSq_nonneg _

/-- Under one-coordinate support and `0 < γ < 1`, the saturation equality
`avg |B_i|² = Inf_i^{≤d}(h)` forces `Inf_i^{≤d}(h) = 0`. -/
theorem longCodeLowDegreeInfluence_eq_zero_of_oneCoordSupport_and_l2Saturation
    {q R : ℕ} [NeZero q]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (hsupp :
      ∀ β : LongCodePoint q R,
        longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0 →
        longCodeDegree (q := q) β ≤ d →
        ∀ i j : Fin R,
          β i ≠ 0 →
          i ≠ j →
          β j = 0)
    (hsat :
      Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h x) ^ 2)
        =
      longCodeLowDegreeInfluence (q := q) (R := R) d h i) :
    longCodeLowDegreeInfluence (q := q) (R := R) d h i = 0 := by
  have hle :
      longCodeLowDegreeInfluence (q := q) (R := R) d h i
        ≤
      ((1 - γ) ^ 2) * longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
    calc
      longCodeLowDegreeInfluence (q := q) (R := R) d h i
        =
      Probability.avg (fun a : LongCodeValue q =>
        (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h
          (Function.update (0 : LongCodePoint q R) i a)) ^ 2) := by
            rw [← hsat]
            rw [← activeFiberSecondMoment_eq_avgSq_of_lowDegreeOneCoordSupport
              (q := q) (R := R) γ d i h hsupp (0 : LongCodePoint q R)]
      _ ≤ ((1 - γ) ^ 2) * longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
            exact activeFiberSecondMoment_le_weightedInfluenceCoord_of_lowDegreeOneCoordSupport
              (q := q) (R := R) γ d i h hsupp (0 : LongCodePoint q R)
  have hnonneg :
      0 ≤ longCodeLowDegreeInfluence (q := q) (R := R) d h i :=
    longCodeLowDegreeInfluence_nonneg_mixedPrefix (q := q) (R := R) d i h
  have hweight_lt : (1 - γ) ^ 2 < 1 := by
    have hsub_lt : 1 - γ < 1 := by linarith
    have hsub_pos : 0 < 1 - γ := by linarith
    nlinarith
  nlinarith

/-- Under one-coordinate support and `0 < γ < 1`, the saturation equality forces the Fourier
mass of the last-coordinate block at `i` to vanish. -/
theorem longCodeLastCoordMass_eq_zero_of_oneCoordSupport_and_l2Saturation
    {q R : ℕ} [NeZero q]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (hsupp :
      ∀ β : LongCodePoint q R,
        longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0 →
        longCodeDegree (q := q) β ≤ d →
        ∀ i j : Fin R,
          β i ≠ 0 →
          i ≠ j →
          β j = 0)
    (hsat :
      Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h x) ^ 2)
        =
      longCodeLowDegreeInfluence (q := q) (R := R) d h i) :
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R =>
          longCodeLastCoordBlockPred (q := q) d i α))
      (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) = 0 := by
  rw [← longCodeLowDegreeInfluence_eq_lastCoordMass_of_lowDegreeOneCoordSupport
    (q := q) (R := R) d i h hsupp]
  exact longCodeLowDegreeInfluence_eq_zero_of_oneCoordSupport_and_l2Saturation
    (q := q) (R := R) hγ0 hγ1 d i h hsupp hsat

/-- Under one-coordinate support and `0 < γ < 1`, the saturation equality forces the fiber
second moment of `B_i` over coordinate `i` to vanish at every point. -/
theorem activeFiberSecondMoment_eq_zero_of_oneCoordSupport_and_l2Saturation
    {q R : ℕ} [NeZero q]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (hsupp :
      ∀ β : LongCodePoint q R,
        longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0 →
        longCodeDegree (q := q) β ≤ d →
        ∀ i j : Fin R,
          β i ≠ 0 →
          i ≠ j →
          β j = 0)
    (hsat :
      Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h x) ^ 2)
        =
      longCodeLowDegreeInfluence (q := q) (R := R) d h i)
    (x : LongCodePoint q R) :
    Probability.avg (fun a : LongCodeValue q =>
      (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h
        (Function.update x i a)) ^ 2) = 0 := by
  rw [activeFiberSecondMoment_eq_avgSq_of_lowDegreeOneCoordSupport
    (q := q) (R := R) γ d i h hsupp x]
  rw [hsat]
  exact longCodeLowDegreeInfluence_eq_zero_of_oneCoordSupport_and_l2Saturation
    (q := q) (R := R) hγ0 hγ1 d i h hsupp hsat

end

end
end UniqueGames
