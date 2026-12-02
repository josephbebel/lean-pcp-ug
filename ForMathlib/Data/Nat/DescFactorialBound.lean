import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Power bounds for squared descending-factorial ratios

The bound `m^q ≤ 2^q (m)_q` for `2q ≤ m + 2`, where `(m)_q = m.descFactorial q`, and its
consequence `n^q (m-1) / ((m)_q)² ≤ 2^{3q} / m^{q-1}` for `1 ≤ q`, `2q ≤ m` and `n ≤ 2m`.
-/

namespace ForMathlib

/-- `m^q ≤ 2^q (m)_q` whenever `2q ≤ m + 2`. -/
theorem pow_le_two_pow_mul_descFactorial {q m : ℕ} (hm : 2*q ≤ m+2) :
    (m : ℝ)^q ≤ (2 : ℝ)^q*(m.descFactorial q : ℝ) := by
  have hbase : m ≤ 2*(m+1-q) := by omega
  have hp := Nat.pow_le_pow_left hbase q
  have hd := Nat.pow_sub_le_descFactorial m q
  have hnat : m^q ≤ 2^q*m.descFactorial q := by
    calc
      _ ≤ (2*(m+1-q))^q := hp
      _ = 2^q*(m+1-q)^q := by rw [mul_pow]
      _ ≤ _ := Nat.mul_le_mul_left _ hd
  exact_mod_cast hnat

/-- If `1 ≤ q`, `2q ≤ m` and `n ≤ 2m`, then
`n^q (m-1) / ((m)_q)² ≤ 2^{3q} / m^{q-1}`, where `(m)_q = m.descFactorial q`. -/
theorem pow_mul_pred_div_descFactorial_sq_le {q m n : ℕ} (hq : 1 ≤ q)
    (hm : 2*q ≤ m) (hn : n ≤ 2*m) :
    ((n : ℝ)^q*((m-1 : ℕ) : ℝ))/(m.descFactorial q : ℝ)^2 ≤
      (2 : ℝ)^(3*q)/(m : ℝ)^(q-1) := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hD : 0 < (m.descFactorial q : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (show q ≤ m by omega)
  have hn2 : (n : ℝ) ≤ 2*(m : ℝ) := by exact_mod_cast hn
  have hm1 : ((m-1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
  have hlow := pow_le_two_pow_mul_descFactorial (by omega : 2*q ≤ m+2)
  have hsq : (m : ℝ)^(2*q) ≤ (2 : ℝ)^(2*q)*(m.descFactorial q : ℝ)^2 := by
    have hh := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (m : ℝ)^q) hlow 2
    convert hh using 1 <;> ring
  apply (div_le_div_iff₀ (sq_pos_of_pos hD) (pow_pos hm0 (q-1))).mpr
  calc
    _ ≤ ((2*(m : ℝ))^q*(m : ℝ))*(m : ℝ)^(q-1) := by gcongr
    _ = (2 : ℝ)^q*(m : ℝ)^(2*q) := by
      rw [mul_pow]
      have heq : q+1+(q-1)=2*q := by omega
      calc
        _ = (2 : ℝ)^q*((m : ℝ)^q*(m : ℝ)*(m : ℝ)^(q-1)) := by ring
        _ = _ := by rw [← pow_succ,← pow_add,heq]
    _ ≤ (2 : ℝ)^q*((2 : ℝ)^(2*q)*(m.descFactorial q : ℝ)^2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by rw [← mul_assoc,← pow_add,show q+2*q=3*q by omega]

end ForMathlib
