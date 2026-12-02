import Invariance.FKMW.Applications.KindlerSafra.Core

/-!
# Simplifying the variance bound in the Kindler–Safra proof

The conditional-variance bound `rounding_core` has the form
`max(√k ε/(q0 c), (8Wε/q0)^{1/C_b}, (2W/n)^{1/C_b})`. For `0 ≤ ε ≤ 1` and `n ≥ 1`,
`bound_simplify` bounds it by `K₁ (ε^{1/C} + n^{-1/C})` with `C = max 1 C_b` and `K₁ = ksK1`,
the shape of the conclusion of Theorem 8.5 of Filmus–Kindler–Mossel–Wimmer, *Invariance principle
on the slice*.
-/

namespace Invariance.FKMW

section

namespace Applications

noncomputable section

/-- The constant `K₁ = max(√k/(q0 c), (8W/q0)^{1/C_b}, (2W)^{1/C_b})` of `bound_simplify`. -/
def ksK1 (k : ℕ) (c W q0 Cb : ℝ) : ℝ :=
  max (Real.sqrt k / (q0 * c)) (max ((8 * W / q0) ^ (1 / Cb)) ((2 * W) ^ (1 / Cb)))

lemma ksK1_nonneg (k : ℕ) {c W q0 Cb : ℝ} (hc : 0 < c) (hq0 : 0 < q0) :
    0 ≤ ksK1 k c W q0 Cb :=
  le_max_of_le_left (div_nonneg (Real.sqrt_nonneg _) (by positivity))

/-- For `0 ≤ ε ≤ 1` and `n ≥ 1`, the bound of `rounding_core` is at most
`ksK1 · (ε^{1/C} + n^{-1/C})` with `C = max 1 C_b`. -/
lemma bound_simplify {c W q0 Cb : ℝ} (k : ℕ) (hc : 0 < c) (hW : 0 < W) (hq0 : 0 < q0)
    (hCb : 0 < Cb) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    max (Real.sqrt k * (ε / q0) / c)
        (max ((W * (8 * ε / q0)) ^ (1 / Cb)) ((2 * W / n) ^ (1 / Cb))) ≤
      ksK1 k c W q0 Cb * (ε ^ (1 / max 1 Cb) + (n : ℝ) ^ (-(1 / max 1 Cb))) := by
  set Cks := max 1 Cb with hCks
  have hCks1 : 1 ≤ Cks := le_max_left _ _
  have hCksb : Cb ≤ Cks := le_max_right _ _
  have hCkspos : 0 < Cks := by linarith
  have ha0 : 0 ≤ 1 / Cks := by positivity
  have ha1 : 1 / Cks ≤ 1 := by rw [div_le_one hCkspos]; exact hCks1
  have hab : 1 / Cks ≤ 1 / Cb := one_div_le_one_div_of_le hCb hCksb
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hεa : ε ≤ ε ^ (1 / Cks) := by
    have := Real.rpow_le_rpow_of_exponent_ge' hε0 hε1 ha0 ha1
    rwa [Real.rpow_one] at this
  have hεab : ε ^ (1 / Cb) ≤ ε ^ (1 / Cks) :=
    Real.rpow_le_rpow_of_exponent_ge' hε0 hε1 ha0 hab
  have hnab : (n : ℝ) ^ (-(1 / Cb)) ≤ (n : ℝ) ^ (-(1 / Cks)) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
  have hK0 := ksK1_nonneg k (W := W) (Cb := Cb) hc hq0
  have hεa0 : 0 ≤ ε ^ (1 / Cks) := Real.rpow_nonneg hε0 _
  have hna0 : 0 ≤ (n : ℝ) ^ (-(1 / Cks)) := Real.rpow_nonneg hnpos.le _
  have key : ∀ t : ℝ, t ≤ ksK1 k c W q0 Cb * ε ^ (1 / Cks) →
      t ≤ ksK1 k c W q0 Cb * (ε ^ (1 / Cks) + (n : ℝ) ^ (-(1 / Cks))) := by
    intro t ht
    nlinarith [mul_nonneg hK0 hna0]
  refine max_le (key _ ?_) (max_le (key _ ?_) ?_)
  · have : Real.sqrt k * (ε / q0) / c = (Real.sqrt k / (q0 * c)) * ε := by field_simp
    rw [this]
    calc (Real.sqrt k / (q0 * c)) * ε ≤ ksK1 k c W q0 Cb * ε :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hε0
      _ ≤ ksK1 k c W q0 Cb * ε ^ (1 / Cks) := mul_le_mul_of_nonneg_left hεa hK0
  · have : W * (8 * ε / q0) = (8 * W / q0) * ε := by ring
    rw [this, Real.mul_rpow (by positivity) hε0]
    calc (8 * W / q0) ^ (1 / Cb) * ε ^ (1 / Cb) ≤ ksK1 k c W q0 Cb * ε ^ (1 / Cb) :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _))
            (Real.rpow_nonneg hε0 _)
      _ ≤ ksK1 k c W q0 Cb * ε ^ (1 / Cks) := mul_le_mul_of_nonneg_left hεab hK0
  · have : 2 * W / n = (2 * W) * (n : ℝ)⁻¹ := by ring
    rw [this, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hnpos.le,
      ← Real.rpow_neg hnpos.le]
    calc (2 * W) ^ (1 / Cb) * (n : ℝ) ^ (-(1 / Cb)) ≤
          ksK1 k c W q0 Cb * (n : ℝ) ^ (-(1 / Cb)) :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _))
            (Real.rpow_nonneg hnpos.le _)
      _ ≤ ksK1 k c W q0 Cb * (n : ℝ) ^ (-(1 / Cks)) := mul_le_mul_of_nonneg_left hnab hK0
      _ ≤ ksK1 k c W q0 Cb * (ε ^ (1 / Cks) + (n : ℝ) ^ (-(1 / Cks))) := by
          nlinarith [mul_nonneg hK0 hεa0]

end

end Applications

end

end Invariance.FKMW
