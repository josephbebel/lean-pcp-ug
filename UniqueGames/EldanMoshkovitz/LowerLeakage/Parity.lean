import UniqueGames.EldanMoshkovitz.FixedDegree.Four

/-!
# Parity of the lower levels of a level defect

The restriction `(f^{= k})|_V` of a source Hermite level of degree `k` is an even function when
`k` is even and an odd function when `k` is odd.  Its target Hermite component at level `r`
therefore vanishes when `k` and `r` have opposite parity
(`levelProjL2_zero_restrictPoly_levelTruncMv_of_opposite_parity`).  Consequently, in the sum of
the squared norms of the lower components (`r < k`) of the level-`k` defect, only the levels `r`
with `k + r` even contribute (`norm_sq_lower_levelDefect_eq_filter_even_add`).
-/

open scoped BigOperators InnerProductSpace
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian.Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-! ## Projection vanishing -/

/-- A restricted source level has no target Hermite component of opposite parity. -/
lemma levelProjL2_zero_restrictPoly_levelTruncMv_of_opposite_parity
    {m n k r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ)
    (hparity : (Even k ∧ Odd r) ∨ (Odd k ∧ Even r)) :
    levelProjL2 (n := m) r
        (mvL2 (restrictPoly A (levelTruncMv (n := n) k f))) = 0 := by
  rw [levelProjL2_apply]
  apply Finset.sum_eq_zero
  intro α hα
  have hdeg : Gaussian.multiDegree (n := m) α = r :=
    mem_levelMultiIndexFinset_iff.1 hα
  have hcoeff :
      Gaussian.hermiteCoeff (n := m)
        (mvEval (restrictPoly A (levelTruncMv (n := n) k f))) α = 0 := by
    rcases hparity with ⟨hk, hr⟩ | ⟨hk, hr⟩
    · apply hermiteCoeff_zero_of_even_function
        (mvEval (restrictPoly A (levelTruncMv (n := n) k f)))
        (memLp_mvEval (restrictPoly A (levelTruncMv (n := n) k f)))
      · exact mvEval_restrictPoly_levelTruncMv_even A f hk
      · rw [hdeg]
        exact hr
    · apply hermiteCoeff_eq_zero_of_even_of_antisymm
        (mvEval (restrictPoly A (levelTruncMv (n := n) k f)))
        (memLp_mvEval (restrictPoly A (levelTruncMv (n := n) k f)))
      · exact Filter.Eventually.of_forall (mvEval_restrictPoly_levelTruncMv_neg_of_odd A f hk)
      · rw [hdeg]
        exact hr
  have hinner :
      ⟪Gaussian.hermiteL2 (n := m) α,
        mvL2 (restrictPoly A (levelTruncMv (n := n) k f))⟫_ℝ = 0 := by
    calc
      _ = Gaussian.hermiteCoeff (n := m)
          (mvEval (restrictPoly A (levelTruncMv (n := n) k f))) α := by
        symm
        exact hermiteCoeff_eq_inner_hermiteL2_toLp
          (mvEval (restrictPoly A (levelTruncMv (n := n) k f)))
          (memLp_mvEval (restrictPoly A (levelTruncMv (n := n) k f))) α
      _ = 0 := hcoeff
  simp [hinner]

/-! ## The surviving lower levels -/

/-- The squared norms of the lower components (`r < k`) of the level-`k` defect sum to the same
total over the levels `r < k` with `k + r` even: the components of opposite parity vanish. -/
lemma norm_sq_lower_levelDefect_eq_filter_even_add
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ)
    (hres : MemLp (restrictFun A f) 2 (gaussianPi m)) :
    ∑ r ∈ Finset.range k,
        ‖levelProjL2 (n := m) r (levelDefect k f A hres)‖ ^ 2 =
      ∑ r ∈ (Finset.range k).filter (fun r => Even (k + r)),
        ‖levelProjL2 (n := m) r (levelDefect k f A hres)‖ ^ 2 := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases he : Even (k + r)
  · simp [he]
  · have hparity : (Even k ∧ Odd r) ∨ (Odd k ∧ Even r) := by
      rcases Nat.even_or_odd k with hk | hk
      · rcases Nat.even_or_odd r with hr' | hr'
        · exact (he (Nat.even_add.2 ⟨fun _ => hr', fun _ => hk⟩)).elim
        · exact Or.inl ⟨hk, hr'⟩
      · rcases Nat.even_or_odd r with hr' | hr'
        · exact Or.inr ⟨hk, hr'⟩
        · have hke : ¬Even k := Nat.not_even_iff_odd.2 hk
          have hre : ¬Even r := Nat.not_even_iff_odd.2 hr'
          have hsum : Even (k + r) := Nat.even_add.2
            ⟨fun h => (hke h).elim, fun h => (hre h).elim⟩
          exact (he hsum).elim
    have hzero : levelProjL2 (n := m) r
        (mvL2 (restrictPoly A (levelTruncMv (n := n) k f))) = 0 :=
      levelProjL2_zero_restrictPoly_levelTruncMv_of_opposite_parity A f hparity
    have hdefect : levelProjL2 (n := m) r (levelDefect k f A hres) = 0 := by
      rw [levelProjL2_levelDefect_of_lt (Finset.mem_range.1 hr) f A hres, hzero]
      simp
    simp [he, hdefect]

end
end UniqueGames.EldanMoshkovitz
