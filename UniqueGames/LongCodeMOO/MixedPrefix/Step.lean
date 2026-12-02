import UniqueGames.LongCodeMOO.MixedPrefix.Chain

/-!
# One-step decomposition of the mixed-prefix chain

Two consecutive values of the mixed-prefix chain, at steps `k` and `k + 1`, differ only in the
last-coordinate block at coordinate `k`. This file writes out their common part:

* `longCodeMixedPrefixStepBase` is the common part;
* the chain polynomial at step `k` is `base + discreteBlock`;
* the chain polynomial at step `k + 1` is `base + gaussianBlock`.

These identities hold pointwise and are the starting point of the Taylor expansion around the
base.
-/

namespace UniqueGames
section

noncomputable section

/-- The common part of the mixed-prefix chain at step `k`: the mean of `h`, plus the Gaussian
last-coordinate blocks at coordinates `i < k`, plus the smoothed discrete last-coordinate blocks
at coordinates `i > k`; the block at `k` is omitted. -/
def longCodeMixedPrefixStepBase
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R) (x : LongCodePoint q R)
    (z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) : ℝ :=
  longCodeMean h +
    ∑ i : Fin R,
      if i.1 < k then
        longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z
      else if i = ⟨k, hk⟩ then
        0
      else
        Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)

/-- The chain polynomial at step `k` is the step base plus the discrete block at `k`. -/
theorem longCodeMixedPrefixPoly_eq_stepBase_add_discrete
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R) (x : LongCodePoint q R)
    (z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) :
    longCodeMixedPrefixPoly (q := q) (R := R) γ d h k x z =
      longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z +
        Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d ⟨k, hk⟩ h x) := by
  have hrest :
      Finset.sum ((Finset.univ : Finset (Fin R)).erase ⟨k, hk⟩) (fun i =>
        if i.1 < k then
          longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z
        else
          Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x))
      =
      Finset.sum ((Finset.univ : Finset (Fin R)).erase ⟨k, hk⟩) (fun i =>
        if i.1 < k then
          longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z
        else if i = ⟨k, hk⟩ then
          0
        else
          Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hine : i ≠ ⟨k, hk⟩ := (Finset.mem_erase.mp hi).1
    by_cases hik : i.1 < k
    · simp [hik]
    · simp [hik, hine]
  calc
    longCodeMixedPrefixPoly (q := q) (R := R) γ d h k x z
        = longCodeMean h +
        ((∑ i ∈ Finset.univ.erase ⟨k, hk⟩,
            if i.1 < k then
              longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z
            else
              Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)) +
          Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d ⟨k, hk⟩ h x)) := by
            unfold longCodeMixedPrefixPoly
            rw [Finset.sum_eq_sum_sdiff_singleton_add
              (s := (Finset.univ : Finset (Fin R)))
              (i := (⟨k, hk⟩ : Fin R))
              (by simp : (⟨k, hk⟩ : Fin R) ∈ Finset.univ)]
            simp
    _ =
      longCodeMean h +
        ((∑ i ∈ Finset.univ.erase ⟨k, hk⟩,
            if i.1 < k then
              longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z
            else if i = ⟨k, hk⟩ then
              0
            else
              Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)) +
          Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d ⟨k, hk⟩ h x)) := by
            rw [hrest]
    _ = (longCodeMean h +
          ((∑ i ∈ Finset.univ.erase ⟨k, hk⟩,
              if i.1 < k then
                longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z
              else if i = ⟨k, hk⟩ then
                0
              else
                Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)) +
            (if (⟨k, hk⟩ : Fin R).1 < k then
              longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d ⟨k, hk⟩ h z
            else if (⟨k, hk⟩ : Fin R) = ⟨k, hk⟩ then
              0
            else
              Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC
                (q := q) (R := R) γ d ⟨k, hk⟩ h x)))) +
          Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC
            (q := q) (R := R) γ d ⟨k, hk⟩ h x) := by
            simp [add_assoc]
    _ = (longCodeMean h +
          ∑ i : Fin R,
            if i.1 < k then
              longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z
            else if i = ⟨k, hk⟩ then
              0
            else
              Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)) +
        Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC
          (q := q) (R := R) γ d ⟨k, hk⟩ h x) := by
            simp [add_assoc]

/-- The chain polynomial at step `k + 1` is the step base plus the Gaussian block at `k`. -/
theorem longCodeMixedPrefixPoly_succ_eq_stepBase_add_gaussian
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R) (x : LongCodePoint q R)
    (z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) :
    longCodeMixedPrefixPoly (q := q) (R := R) γ d h (k + 1) x z =
      longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z +
        longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d ⟨k, hk⟩ h z := by
  have hklt : (⟨k, hk⟩ : Fin R).1 < k + 1 := Nat.lt_succ_self k
  have hrest :
      Finset.sum ((Finset.univ : Finset (Fin R)).erase ⟨k, hk⟩) (fun i =>
        if i.1 < k + 1 then
          longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z
        else
          Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x))
      =
      Finset.sum ((Finset.univ : Finset (Fin R)).erase ⟨k, hk⟩) (fun i =>
        if i.1 < k then
          longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z
        else if i = ⟨k, hk⟩ then
          0
        else
          Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hine : i ≠ ⟨k, hk⟩ := (Finset.mem_erase.mp hi).1
    have hiff : i.1 < k + 1 ↔ i.1 < k := by
      constructor
      · intro hi1
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi1 with hlt | heq
        · exact hlt
        · exact False.elim (hine (Fin.ext heq))
      · intro hik
        exact Nat.lt_trans hik hklt
    by_cases hik : i.1 < k
    · simp [hik, hiff.mpr hik]
    · have hnot : ¬ i.1 < k + 1 := by
        simpa [hiff] using hik
      simp [hik, hnot, hine]
  calc
    longCodeMixedPrefixPoly (q := q) (R := R) γ d h (k + 1) x z
        = longCodeMean h +
        ((∑ i ∈ Finset.univ.erase ⟨k, hk⟩,
            if i.1 < k + 1 then
              longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z
            else
              Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)) +
          longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d ⟨k, hk⟩ h z) := by
            unfold longCodeMixedPrefixPoly
            rw [Finset.sum_eq_sum_sdiff_singleton_add
              (s := (Finset.univ : Finset (Fin R)))
              (i := (⟨k, hk⟩ : Fin R))
              (by simp : (⟨k, hk⟩ : Fin R) ∈ Finset.univ)]
            simp [hklt]
    _ =
      longCodeMean h +
        ((∑ i ∈ Finset.univ.erase ⟨k, hk⟩,
            if i.1 < k then
              longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z
            else if i = ⟨k, hk⟩ then
              0
            else
              Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)) +
          longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d ⟨k, hk⟩ h z) := by
            rw [hrest]
    _ = (longCodeMean h +
          ((∑ i ∈ Finset.univ.erase ⟨k, hk⟩,
              if i.1 < k then
                longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z
              else if i = ⟨k, hk⟩ then
                0
              else
                Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)) +
            (if (⟨k, hk⟩ : Fin R).1 < k then
              longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d ⟨k, hk⟩ h z
            else if (⟨k, hk⟩ : Fin R) = ⟨k, hk⟩ then
              0
            else
              Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC
                (q := q) (R := R) γ d ⟨k, hk⟩ h x)))) +
          longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d ⟨k, hk⟩ h z := by
            simp [add_assoc]
    _ = (longCodeMean h +
          ∑ i : Fin R,
            if i.1 < k then
              longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z
            else if i = ⟨k, hk⟩ then
              0
            else
              Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)) +
        longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d ⟨k, hk⟩ h z := by
            simp [add_assoc]

end

end
end UniqueGames
