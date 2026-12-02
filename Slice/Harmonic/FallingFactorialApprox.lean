import Slice.Harmonic.Extension.Defs
open Finset

namespace Slice

open BigOperators Real MeasureTheory Slice.Fourier

/-!
# Falling-factorial approximation

`falling_factorial_approx`: for `0 < n` and `J² ≤ n`, the falling factorial ratio `n↓J / n^J` is
within `J²/n` of `1`.
-/

/-- Falling factorial approximation: for `0 < n` and `J² ≤ n`,
`|n↓J / n^J - 1| ≤ J²/n`, where n↓J = n(n-1)...(n-J+1).

Proof: n↓J / n^J = ∏_{i<J} (1 - i/n), and 1 - ∏(1 - xᵢ) ≤ ∑ xᵢ for xᵢ ∈ [0,1], with
∑_{i<J} i/n ≤ J²/n. -/
lemma falling_factorial_approx {n J : ℕ} (hn : 0 < n) (hJ : J^2 ≤ n) :
    |((∏ i ∈ Finset.range J, (n - i : ℝ)) / (n : ℝ)^J) - 1| ≤ (J : ℝ)^2 / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  -- First, show J ≤ n (so all factors (n-i) are positive for i < J)
  have hJn : J ≤ n := by
    have : J^2 ≤ n := hJ
    by_cases hJ0 : J = 0
    · simp [hJ0]
    · have hJ_pos : 0 < J := Nat.pos_of_ne_zero hJ0
      have : J ≤ J^2 := Nat.le_self_pow (by omega : 2 ≠ 0) J
      omega
  -- Rewrite ∏(n-i) / n^J = ∏((n-i)/n) = ∏(1 - i/n)
  have h_rewrite : (∏ i ∈ Finset.range J, (n - i : ℝ)) / (n : ℝ)^J =
      ∏ i ∈ Finset.range J, (1 - (i : ℝ) / n) := by
    have h_pow_eq : (n : ℝ)^J = ∏ _i ∈ Finset.range J, (n : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [h_pow_eq, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    field_simp
  rw [h_rewrite]
  -- The product is in [0, 1] since each factor (1 - i/n) ∈ [0, 1] for i < J ≤ n
  have h_factors_le_one : ∀ i ∈ Finset.range J, (1 - (i : ℝ) / n) ≤ 1 := fun i _ => by
    have : 0 ≤ (i : ℝ) / n := div_nonneg (Nat.cast_nonneg i) (le_of_lt hn_pos)
    linarith
  have h_factors_nonneg : ∀ i ∈ Finset.range J, 0 ≤ (1 - (i : ℝ) / n) := fun i hi => by
    have hi_lt_J : i < J := Finset.mem_range.mp hi
    have hi_lt_n : i < n := Nat.lt_of_lt_of_le hi_lt_J hJn
    have : (i : ℝ) / n < 1 := by rw [div_lt_one hn_pos]; exact Nat.cast_lt.mpr hi_lt_n
    linarith
  have h_prod_le_one : ∏ i ∈ Finset.range J, (1 - (i : ℝ) / n) ≤ 1 :=
    Finset.prod_le_one₀ h_factors_nonneg h_factors_le_one
  have h_prod_nonneg : 0 ≤ ∏ i ∈ Finset.range J, (1 - (i : ℝ) / n) :=
    Finset.prod_nonneg h_factors_nonneg
  -- Since prod ∈ [0, 1], we have |prod - 1| = 1 - prod
  rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ 1 - ∏ i ∈ Finset.range J, (1 - (i : ℝ) / n))]
  -- Key inequality: 1 - ∏(1-xᵢ) ≤ ∑xᵢ for xᵢ ∈ [0,1]
  -- Induction on the number of factors.
  have key_ineq : ∀ m : ℕ, m ≤ n →
      1 - ∏ i ∈ Finset.range m, (1 - (i : ℝ) / n) ≤ ∑ i ∈ Finset.range m, (i : ℝ) / n := by
    intro m hmn
    induction m with
    | zero => simp
    | succ k ih =>
      have hkn : k ≤ n := Nat.le_of_succ_le hmn
      rw [Finset.range_add_one, Finset.prod_insert Finset.notMem_range_self,
          Finset.sum_insert Finset.notMem_range_self]
      have h_k_nonneg : 0 ≤ (k : ℝ) / n := div_nonneg (Nat.cast_nonneg k) (le_of_lt hn_pos)
      have h_k_le_one : (k : ℝ) / n ≤ 1 := by rw [div_le_one hn_pos]; exact Nat.cast_le.mpr hkn
      have h_prod_k_nonneg : 0 ≤ ∏ i ∈ Finset.range k, (1 - (i : ℝ) / n) := by
        apply Finset.prod_nonneg; intro i hi
        have hi_lt_k : i < k := Finset.mem_range.mp hi
        have hi_lt_n : i < n := Nat.lt_of_lt_of_le hi_lt_k hkn
        have : (i : ℝ) / n < 1 := by rw [div_lt_one hn_pos]; exact Nat.cast_lt.mpr hi_lt_n
        linarith
      have h_prod_k_le_one : ∏ i ∈ Finset.range k, (1 - (i : ℝ) / n) ≤ 1 := by
        apply Finset.prod_le_one₀
        · intro i hi
          have hi_lt_k : i < k := Finset.mem_range.mp hi
          have hi_lt_n : i < n := Nat.lt_of_lt_of_le hi_lt_k hkn
          have : (i : ℝ) / n < 1 := by rw [div_lt_one hn_pos]; exact Nat.cast_lt.mpr hi_lt_n
          linarith
        · intro i _
          have : 0 ≤ (i : ℝ) / n := div_nonneg (Nat.cast_nonneg i) (le_of_lt hn_pos)
          simp only [sub_le_self_iff]; exact this
      have h_expand : 1 - (1 - (k : ℝ) / n) * ∏ i ∈ Finset.range k, (1 - (i : ℝ) / n) =
          (1 - ∏ i ∈ Finset.range k, (1 - (i : ℝ) / n)) +
          (k : ℝ) / n * ∏ i ∈ Finset.range k, (1 - (i : ℝ) / n) := by ring
      rw [h_expand]
      have h_ih' : 1 - ∏ i ∈ Finset.range k, (1 - (i : ℝ) / n) ≤
          ∑ i ∈ Finset.range k, (i : ℝ) / n := ih hkn
      have h_last : (k : ℝ) / n * ∏ i ∈ Finset.range k, (1 - (i : ℝ) / n) ≤ (k : ℝ) / n :=
        mul_le_of_le_one_right h_k_nonneg h_prod_k_le_one
      linarith
  have h_sum_bound : 1 - ∏ i ∈ Finset.range J, (1 - (i : ℝ) / n) ≤
      ∑ i ∈ Finset.range J, (i : ℝ) / n := key_ineq J hJn
  -- Bound ∑(i/n) = (∑i)/n = (J(J-1)/2)/n ≤ J²/(2n) ≤ J²/n
  have h_sum_div : ∑ i ∈ Finset.range J, (i : ℝ) / n = (∑ i ∈ Finset.range J, (i : ℝ)) / n :=
    (Finset.sum_div (Finset.range J) (fun i => (i : ℝ)) n).symm
  rw [h_sum_div] at h_sum_bound
  -- Arithmetic sum: ∑_{i<J} i = J(J-1)/2 ≤ J²/2 ≤ J²
  have h_arith_bound : (∑ i ∈ Finset.range J, (i : ℝ)) ≤ (J : ℝ)^2 := by
    have h_nat : ∑ i ∈ Finset.range J, i = J * (J - 1) / 2 := Finset.sum_range_id J
    have h_bound_nat : J * (J - 1) / 2 ≤ J * J := by
      calc J * (J - 1) / 2 ≤ J * J / 2 := by
            apply Nat.div_le_div_right
            apply Nat.mul_le_mul_left
            exact Nat.sub_le J 1
        _ ≤ J * J := Nat.div_le_self (J * J) 2
    calc (∑ i ∈ Finset.range J, (i : ℝ))
        = ((∑ i ∈ Finset.range J, i) : ℕ) := by simp only [Nat.cast_sum]
      _ = ((J * (J - 1) / 2) : ℕ) := by rw [h_nat]
      _ ≤ ((J * J) : ℕ) := Nat.cast_le.mpr h_bound_nat
      _ = (J : ℝ)^2 := by simp [sq, Nat.cast_mul]
  calc 1 - ∏ i ∈ Finset.range J, (1 - (i : ℝ) / n)
      ≤ (∑ i ∈ Finset.range J, (i : ℝ)) / n := h_sum_bound
    _ ≤ (J : ℝ)^2 / n := by
        apply div_le_div_of_nonneg_right h_arith_bound (le_of_lt hn_pos)

end Slice
