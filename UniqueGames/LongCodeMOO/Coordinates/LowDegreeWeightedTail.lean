import UniqueGames.LongCodeMOO.Coordinates.LowDegreeProjection

/-!
# Weighted high-degree tail bounds

`longCodeInner_le_lowDegreeWeightedFourierMass_add_expTail` proves the tail estimate for the
smoothing parameter `ρ = 1 - γ`. This file proves the same decomposition for an arbitrary noise
parameter `ρ ∈ [0, 1]`:
`⟨h, T_ρ h⟩ ≤ ∑_{|α| ≤ d} ρ^{|α|} |ĥ(α)|² + ρ^{d+1} Var h`. It relates the low-degree weighted mass,
which a low-degree Gaussian realization matches exactly, to the full noise stability
`longCodeInner h (longCodeNoise ρ h)`.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

theorem longCodeInner_eq_lowDegreeWeightedFourierMass_add_highDegreeWeightedFourierMass_of_nonneg
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    :
    longCodeInner (q := q) (R := R) h (longCodeNoise (q := q) (R := R) ρ h)
      =
    longCodeLowDegreeWeightedFourierMass (q := q) (R := R) ρ d h +
      longCodeHighDegreeWeightedFourierMass (q := q) (R := R) ρ d h := by
  unfold longCodeLowDegreeWeightedFourierMass longCodeHighDegreeWeightedFourierMass
  rw [longCodeInner_eq_realFourierWeightedSum (q := q) (R := R) (ρ := ρ) h]
  rw [← Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ)
      (p := fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d)]
  simp

theorem longCodeHighDegreeWeightedFourierMass_le_pow_mul_variance
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    longCodeHighDegreeWeightedFourierMass (q := q) (R := R) ρ d h
      ≤ ρ ^ (d + 1) * longCodeVariance h := by
  calc
    longCodeHighDegreeWeightedFourierMass (q := q) (R := R) ρ d h
      ≤
    Finset.sum
      (Finset.univ.filter fun α : LongCodePoint q R => d < longCodeDegree (q := q) α)
      (fun α =>
        ρ ^ (d + 1) *
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
        unfold longCodeHighDegreeWeightedFourierMass
        exact Finset.sum_le_sum (fun α hα => by
          have hαdeg : d < longCodeDegree (q := q) α := by
            simpa using hα
          have hpow :
              ρ ^ longCodeDegree (q := q) α ≤ ρ ^ (d + 1) := by
            have hle : d + 1 ≤ longCodeDegree (q := q) α := Nat.succ_le_of_lt hαdeg
            simpa using pow_le_pow_of_le_one hρ0 hρ1 hle
          exact mul_le_mul_of_nonneg_right hpow (Complex.normSq_nonneg _))
    _ = ρ ^ (d + 1) * longCodeHighDegreeFourierMass (q := q) (R := R) d h := by
        unfold longCodeHighDegreeFourierMass
        rw [← Finset.mul_sum]
    _ ≤ ρ ^ (d + 1) * longCodeVariance h := by
        gcongr
        exact longCodeHighDegreeFourierMass_le_variance (q := q) (R := R) d h

/-- For `ρ ∈ [0, 1]`, `⟨h, T_ρ h⟩ ≤ ∑_{|α| ≤ d} ρ^{|α|} |ĥ(α)|² + ρ^{d+1} Var h`. -/
theorem longCodeInner_le_lowDegreeWeightedFourierMass_add_powTail
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    longCodeInner (q := q) (R := R) h (longCodeNoise (q := q) (R := R) ρ h)
      ≤
    longCodeLowDegreeWeightedFourierMass (q := q) (R := R) ρ d h +
      ρ ^ (d + 1) * longCodeVariance h := by
  rw [longCodeInner_eq_lowDegreeWeightedFourierMass_add_highDegreeWeightedFourierMass_of_nonneg
      (q := q) (R := R) ρ d h]
  gcongr
  exact longCodeHighDegreeWeightedFourierMass_le_pow_mul_variance
    (q := q) (R := R) ρ d h hρ0 hρ1

end

end
end UniqueGames
