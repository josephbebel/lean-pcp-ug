import UniqueGames.LongCode.Influence

/-!
# Weighted low-degree influence

The low-degree influence of coordinate `i` with each Fourier mass weighted by `ρ^{|α|}`, used for
the smoothed low-degree part both on the discrete cube and in its Gaussian realization, and the
bound by the unweighted low-degree influence for `ρ ∈ [0, 1]`.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The weighted low-degree influence `∑_{α i ≠ 0, |α| ≤ d} ρ^{|α|} |ĥ(α)|²` of coordinate `i`. -/
def longCodeLowDegreeWeightedInfluence
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ)
    (h : LongCodeRealFunc q R) (i : Fin R) : ℝ :=
  Finset.sum
    (Finset.univ.filter
      (fun β : LongCodePoint q R => β i ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
    (fun β =>
      ρ ^ longCodeDegree (q := q) β *
        Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h β))

/-- Weighted low-degree influence is bounded by ordinary low-degree influence for `ρ ∈ [0,1]`. -/
theorem longCodeLowDegreeWeightedInfluence_le_lowDegreeInfluence
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    longCodeLowDegreeWeightedInfluence (q := q) (R := R) ρ d h i
      ≤
    longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
  unfold longCodeLowDegreeWeightedInfluence longCodeLowDegreeInfluence
  refine Finset.sum_le_sum ?_
  intro α _hα
  have hpow : ρ ^ longCodeDegree (q := q) α ≤ 1 := by
    exact pow_le_one₀ (n := longCodeDegree (q := q) α) hρ0 hρ1
  have hnonneg : 0 ≤ Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) :=
    Complex.normSq_nonneg _
  simpa using mul_le_mul_of_nonneg_right hpow hnonneg

end

end
end UniqueGames
