import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Choice of the truncation height

For `a, b > 0`, the expression `a M + b / M` takes the value `2 √(ab)` at `M = √(b/a)`
(`exists_pos_mul_add_div_eq_two_mul_sqrt_mul`); for `b ≥ 0` some `M > 0` gives
`a M + b / M ≤ a + 2 √(ab)` (`exists_pos_mul_add_div_le_add_two_mul_sqrt_mul`). This is how the
truncation height is chosen in the Lipschitz invariance bounds of Filmus–Kindler–Mossel–Wimmer.
-/

namespace Invariance.FKMW

open Real

/-- For `a, b > 0` there is `M > 0` (namely `√(b/a)`) with `a M + b / M = 2 √(ab)`. -/
lemma exists_pos_mul_add_div_eq_two_mul_sqrt_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ M : ℝ, 0 < M ∧ a * M + b / M = 2 * Real.sqrt (a * b) := by
  have hbda_pos : 0 < b / a := div_pos hb ha
  refine ⟨Real.sqrt (b / a), Real.sqrt_pos.2 hbda_pos, ?_⟩
  set M : ℝ := Real.sqrt (b / a)
  have hMpos : 0 < M := by simpa [M] using Real.sqrt_pos.2 hbda_pos
  have hMne : M ≠ 0 := ne_of_gt hMpos

  have h1 : a * M = Real.sqrt (a * b) := by
    -- Square both sides and use nonnegativity.
    have hsq :
        (a * M) ^ 2 = (Real.sqrt (a * b)) ^ 2 := by
      have hM2 : M ^ 2 = b / a := by
        have : 0 ≤ b / a := le_of_lt hbda_pos
        simpa [M] using (Real.sq_sqrt this)
      -- `(a*M)^2 = a^2 * (b/a) = a*b`
      calc
        (a * M) ^ 2 = a ^ 2 * M ^ 2 := by ring
        _ = a ^ 2 * (b / a) := by simp [hM2]
        _ = a * b := by
              field_simp [ha.ne']
        _ = (Real.sqrt (a * b)) ^ 2 := by
              have : 0 ≤ a * b := le_of_lt (mul_pos ha hb)
              simpa using (Real.sq_sqrt this).symm
    have hnonnegL : 0 ≤ a * M := mul_nonneg (le_of_lt ha) (le_of_lt hMpos)
    have hnonnegR : 0 ≤ Real.sqrt (a * b) := Real.sqrt_nonneg _
    rcases (sq_eq_sq_iff_eq_or_eq_neg).1 hsq with h | h
    · exact h
    · exfalso
      have hsqrt_pos : 0 < Real.sqrt (a * b) := Real.sqrt_pos.2 (mul_pos ha hb)
      have : a * M < 0 := by
        rw [h]
        simpa using neg_neg_iff_pos.mpr hsqrt_pos
      exact (not_lt_of_ge hnonnegL) this

  have h2 : b / M = Real.sqrt (a * b) := by
    -- Same squaring trick.
    have hsq :
        (b / M) ^ 2 = (Real.sqrt (a * b)) ^ 2 := by
      have hM2 : M ^ 2 = b / a := by
        have : 0 ≤ b / a := le_of_lt hbda_pos
        simpa [M] using (Real.sq_sqrt this)
      calc
        (b / M) ^ 2 = b ^ 2 / (M ^ 2) := by
              simp [pow_two, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
        _ = b ^ 2 / (b / a) := by simp [hM2]
        _ = a * b := by
              field_simp [ha.ne', hb.ne']
        _ = (Real.sqrt (a * b)) ^ 2 := by
              have : 0 ≤ a * b := le_of_lt (mul_pos ha hb)
              simpa using (Real.sq_sqrt this).symm
    have hnonnegL : 0 ≤ b / M := div_nonneg (le_of_lt hb) (le_of_lt hMpos)
    rcases (sq_eq_sq_iff_eq_or_eq_neg).1 hsq with h | h
    · exact h
    · exfalso
      have hsqrt_pos : 0 < Real.sqrt (a * b) := Real.sqrt_pos.2 (mul_pos ha hb)
      have : b / M < 0 := by
        rw [h]
        simpa using neg_neg_iff_pos.mpr hsqrt_pos
      exact (not_lt_of_ge hnonnegL) this

  calc
    a * M + b / M = Real.sqrt (a * b) + Real.sqrt (a * b) := by simp [h1, h2]
    _ = 2 * Real.sqrt (a * b) := by ring

/-- For `a > 0` and `b ≥ 0` there is `M > 0` with `a M + b / M ≤ a + 2 √(ab)`; the extra `a`
covers the case `b = 0`. -/
lemma exists_pos_mul_add_div_le_add_two_mul_sqrt_mul {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ M : ℝ, 0 < M ∧ a * M + b / M ≤ a + 2 * Real.sqrt (a * b) := by
  by_cases hb0 : b = 0
  · subst hb0
    refine ⟨1, by norm_num, ?_⟩
    simp
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  rcases exists_pos_mul_add_div_eq_two_mul_sqrt_mul (a := a) (b := b) ha hb_pos with ⟨M, hM, hEq⟩
  refine ⟨M, hM, ?_⟩
  -- Replace by the minimizing value and weaken.
  calc
    a * M + b / M = 2 * Real.sqrt (a * b) := hEq
    _ ≤ a + 2 * Real.sqrt (a * b) := le_add_of_nonneg_left (le_of_lt ha)

end Invariance.FKMW
