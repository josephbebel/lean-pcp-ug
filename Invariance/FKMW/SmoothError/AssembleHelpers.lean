import Invariance.FKMW.Helpers.Arithmetic

/-!
# Termwise monotonicity of four-term sums and guarded expressions

Elementary inequalities used when the four-term bounds on the smooth-invariance error are summed:
termwise monotonicity of a four-term sum (with a common prefactor) and of expressions of the form
`if b = 0 then 0 else x`.
-/

namespace Invariance.FKMW

noncomputable section

section
section

lemma four_term_sum_le
    {a1 a2 a3 a4 b1 b2 b3 b4 : ℝ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) :
    a1 + a2 + a3 + a4 ≤ b1 + b2 + b3 + b4 := by
  exact sum_four_le_sum_four h1 h2 h3 h4

lemma pref_mul_four_sum_le
    {pref a1 a2 a3 a4 b1 b2 b3 b4 : ℝ}
    (h1 : pref * a1 ≤ b1) (h2 : pref * a2 ≤ b2) (h3 : pref * a3 ≤ b3) (h4 : pref * a4 ≤ b4) :
    pref * (a1 + a2 + a3 + a4) ≤ b1 + b2 + b3 + b4 := by
  have hdist : pref * (a1 + a2 + a3 + a4) = pref * a1 + pref * a2 + pref * a3 + pref * a4 := by
    calc
      pref * (a1 + a2 + a3 + a4) = pref * (a1 + a2) + pref * (a3 + a4) := by
        rw [show a1 + a2 + a3 + a4 = (a1 + a2) + (a3 + a4) by ring, mul_add]
      _ = (pref * a1 + pref * a2) + (pref * a3 + pref * a4) := by
        rw [mul_add, mul_add]
      _ = pref * a1 + pref * a2 + pref * a3 + pref * a4 := by
        ring
  rw [hdist]
  exact four_term_sum_le h1 h2 h3 h4

lemma if_eq_zero_mono
    {b x y : ℝ}
    (hxy : x ≤ y) :
    (if b = 0 then 0 else x) ≤ (if b = 0 then 0 else y) := by
  by_cases hb0 : b = 0
  · simp [hb0]
  · simp [hb0, hxy]

lemma add_if_eq_zero_mono
    {left right b x y : ℝ}
    (hxy : (if b = 0 then 0 else x) ≤ (if b = 0 then 0 else y)) :
    left + (if b = 0 then 0 else x) + right ≤
      left + (if b = 0 then 0 else y) + right := by
  have hsum :=
    add_le_add_right
      (add_le_add_left hxy left)
      right
  simpa [add_assoc] using hsum

lemma if_eq_zero_mul_mono
    {b scale x y : ℝ}
    (hscale_nonneg : 0 ≤ scale)
    (hxy : x ≤ y) :
    (if b = 0 then 0 else scale * x) ≤ (if b = 0 then 0 else scale * y) := by
  by_cases hb0 : b = 0
  · simp [hb0]
  ·
    have hmul := mul_le_mul_of_nonneg_left hxy hscale_nonneg
    simp [hb0] at hmul ⊢
    exact hmul

lemma if_eq_zero_mul_add_mono
    {b scale x y tail : ℝ}
    (hscale_nonneg : 0 ≤ scale)
    (hxy : x ≤ y) :
    (if b = 0 then 0 else scale * (x + tail)) ≤
      (if b = 0 then 0 else scale * (y + tail)) := by
  apply if_eq_zero_mul_mono hscale_nonneg
  simpa [add_comm, add_left_comm, add_assoc] using add_le_add_right hxy tail

end
end

end

end Invariance.FKMW
