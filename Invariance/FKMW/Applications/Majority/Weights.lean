import Mathlib

/-!
# Scalar weight bounds for Majority is Stablest on the slice

The slice noise operator damps degree `s` by `ρ^{e_s}` with `e_s = s(1 - (s-1)/n)`
(`heatExp n s`).  For `s ≤ n/2`, `s/2 ≤ e_s ≤ s` and `s - e_s ≤ s²/n`.  The lemmas below are the
per-degree inequalities used in the proof of Theorem 6.3 of Filmus, Kindler, Mossel and Wimmer,
*Invariance principle on the slice*.
-/

namespace Invariance.FKMW

section

namespace Applications

namespace Majority

noncomputable section

/-- The exponent `e_s = s(1 - (s-1)/n)` of the slice noise operator `H_ρ`. -/
def heatExp (n s : ℕ) : ℝ := (s : ℝ) * (1 - ((s : ℝ) - 1) / (n : ℝ))

lemma nat_mul_pred_nonneg (s : ℕ) : 0 ≤ (s : ℝ) * ((s : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    nlinarith

lemma sub_heatExp_eq (n s : ℕ) : (s : ℝ) - heatExp n s = (s : ℝ) * ((s : ℝ) - 1) / n := by
  unfold heatExp; ring

lemma heatExp_le (n s : ℕ) : heatExp n s ≤ s := by
  have h := sub_heatExp_eq n s
  have : 0 ≤ (s : ℝ) * ((s : ℝ) - 1) / n := div_nonneg (nat_mul_pred_nonneg s) (Nat.cast_nonneg _)
  linarith

lemma sub_heatExp_le (n s : ℕ) : (s : ℝ) - heatExp n s ≤ (s : ℝ) ^ 2 / n := by
  rw [sub_heatExp_eq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]

lemma half_le_heatExp {n s : ℕ} (hn : 0 < n) (hs : 2 * s ≤ n) : (s : ℝ) / 2 ≤ heatExp n s := by
  unfold heatExp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs' : (2 : ℝ) * s ≤ n := by exact_mod_cast hs
  have h1 : ((s : ℝ) - 1) / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn']; linarith
  have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  nlinarith

lemma heatExp_nonneg {n s : ℕ} (hn : 0 < n) (hs : 2 * s ≤ n) : 0 ≤ heatExp n s :=
  le_trans (by positivity) (half_le_heatExp hn hs)

lemma heatExp_zero (n : ℕ) : heatExp n 0 = 0 := by simp [heatExp]

/-- `s x^s ≤ 1/(1-x)` for `0 ≤ x < 1`. -/
lemma nat_mul_pow_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (s : ℕ) :
    (s : ℝ) * x ^ s ≤ 1 / (1 - x) := by
  have h1 : (s : ℝ) * x ^ s ≤ ∑ k ∈ Finset.range s, x ^ k := by
    have : ∑ k ∈ Finset.range s, x ^ s ≤ ∑ k ∈ Finset.range s, x ^ k :=
      Finset.sum_le_sum fun k hk => pow_le_pow_of_le_one hx0 hx1.le
        (Finset.mem_range.1 hk).le
    simpa using this
  have h2 : ∑ k ∈ Finset.range s, x ^ k ≤ 1 / (1 - x) := by
    rw [geom_sum_eq hx1.ne]
    have e : (x ^ s - 1) / (x - 1) = (1 - x ^ s) / (1 - x) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hx0 s]) (by linarith)
  linarith

/-- Noise-regularization weight (the paper's inequality (1)): with `x = √ρ`, `y = 1-δ` and
`s/2 ≤ e ≤ s`, `x^{2e} - x^{2e} y^{2e} ≤ 2(1-y)/(1-x)`. -/
lemma regularization_weight_le (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (s : ℕ) (e : ℝ) (he1 : (s : ℝ) / 2 ≤ e) (he2 : e ≤ s) :
    (x ^ e) ^ 2 - (x ^ e * y ^ e) ^ 2 ≤ 2 * (1 - y) / (1 - x) := by
  have hye : y ^ (s : ℝ) ≤ y ^ e := Real.rpow_le_rpow_of_exponent_ge hy0 hy1 he2
  rw [Real.rpow_natCast] at hye
  have hys : 1 + ((2 * s : ℕ) : ℝ) * (y - 1) ≤ y ^ (2 * s) := by
    have := one_add_mul_le_pow (a := y - 1) (by linarith) (2 * s)
    simpa using this
  have hye0 : 0 ≤ y ^ e := Real.rpow_nonneg hy0.le e
  have hye1 : y ^ e ≤ 1 := Real.rpow_le_one hy0.le hy1 (by linarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)])
  have hysq : 1 - (y ^ e) ^ 2 ≤ 2 * s * (1 - y) := by
    have : (y ^ s) ^ 2 ≤ (y ^ e) ^ 2 := pow_le_pow_left₀ (pow_nonneg hy0.le s) hye 2
    rw [← pow_mul, mul_comm s 2] at this
    push_cast at hys
    linarith
  have hxe : (x ^ e) ^ 2 ≤ x ^ s := by
    rw [← Real.rpow_natCast (x ^ e) 2, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast x s]
    exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le (by push_cast; linarith)
  have hxe0 : 0 ≤ (x ^ e) ^ 2 := sq_nonneg _
  have h1 : (x ^ e) ^ 2 - (x ^ e * y ^ e) ^ 2 = (x ^ e) ^ 2 * (1 - (y ^ e) ^ 2) := by ring
  have h2 : 0 ≤ 1 - (y ^ e) ^ 2 := by nlinarith
  have hsx := nat_mul_pow_le x hx0.le hx1 s
  have hy1' : 0 ≤ 1 - y := by linarith
  calc (x ^ e) ^ 2 - (x ^ e * y ^ e) ^ 2 = (x ^ e) ^ 2 * (1 - (y ^ e) ^ 2) := h1
    _ ≤ x ^ s * (2 * s * (1 - y)) := mul_le_mul hxe hysq h2 (pow_nonneg hx0.le s)
    _ = 2 * (1 - y) * ((s : ℝ) * x ^ s) := by ring
    _ ≤ 2 * (1 - y) * (1 / (1 - x)) := mul_le_mul_of_nonneg_left hsx (by linarith)
    _ = 2 * (1 - y) / (1 - x) := by ring

/-- `0 ≤ x^e - x^s ≤ (-log x)(s - e)` for `0 < x ≤ 1`, `e ≤ s`. -/
lemma rpow_sub_rpow_le (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) (e s : ℝ) (he0 : 0 ≤ e) (hes : e ≤ s) :
    0 ≤ x ^ e - x ^ s ∧ x ^ e - x ^ s ≤ (-Real.log x) * (s - e) := by
  have hmono : x ^ s ≤ x ^ e := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hes
  refine ⟨by linarith, ?_⟩
  have hsplit : x ^ s = x ^ e * x ^ (s - e) := by
    rw [← Real.rpow_add hx0]; ring_nf
  have hexp : 1 + Real.log x * (s - e) ≤ x ^ (s - e) := by
    rw [Real.rpow_def_of_pos hx0]
    linarith [Real.add_one_le_exp (Real.log x * (s - e))]
  have hxe1 : x ^ e ≤ 1 := Real.rpow_le_one hx0.le hx1 he0
  have hlog : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
  have hse : 0 ≤ s - e := by linarith
  have hxe0 : 0 < x ^ e := Real.rpow_pos_of_pos hx0 e
  have hxse0 : 0 ≤ x ^ (s - e) := (Real.rpow_pos_of_pos hx0 _).le
  have hxse1 : x ^ (s - e) ≤ 1 := Real.rpow_le_one hx0.le hx1 hse
  rw [hsplit]
  have hk : 1 - x ^ (s - e) ≤ (-Real.log x) * (s - e) := by nlinarith
  have h1 : 0 ≤ 1 - x ^ (s - e) := by linarith
  nlinarith

end

end Majority

end Applications

end

end Invariance.FKMW
