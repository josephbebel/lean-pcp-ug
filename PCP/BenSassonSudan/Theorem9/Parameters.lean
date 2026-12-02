import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Field-size arithmetic for Theorem 9

This file proves the power-of-two bound used to turn the size estimate of Theorem 9 of
Ben-Sasson–Sudan into a field-size side condition: if `ℓ ≥ ⌈log n⌉ + ⌈log ⌈log n⌉⌉ + 12`, then
`2000 n ⌈log n⌉ < 2^ℓ`, and so an index set of size at most `20 n ⌈log n⌉` occupies less than
a `1/100` fraction of the field.  The logarithms are represented by `Nat.clog`.
-/

namespace PCP.BenSassonSudan
section

/-- If `2 ≤ n` and `⌈log n⌉ + ⌈log ⌈log n⌉⌉ + 12 ≤ ℓ`, then `2000 n ⌈log n⌉ < 2^ℓ`. -/
theorem theorem9_field_cardinality_bound
    {n ell : ℕ} (hn : 2 ≤ n)
    (hell : Nat.clog 2 n + Nat.clog 2 (Nat.clog 2 n) + 12 ≤ ell) :
    2000 * n * Nat.clog 2 n < 2 ^ ell := by
  let a := Nat.clog 2 n
  let b := Nat.clog 2 a
  have ha_pos : 0 < a := by
    dsimp [a]
    exact Nat.clog_pos (by omega) (by omega)
  have ha : n ≤ 2 ^ a := by
    dsimp [a]
    exact Nat.le_pow_clog (by omega) n
  have hb : a ≤ 2 ^ b := by
    dsimp [b]
    exact Nat.le_pow_clog (by omega) a
  have hprod : n * a ≤ 2 ^ (a + b) := by
    calc
      n * a ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul ha hb
      _ = 2 ^ (a + b) := by rw [← Nat.pow_add]
  have hna_pos : 0 < n * a := Nat.mul_pos (by omega) ha_pos
  have hstrict : 2000 * (n * a) < 2 ^ 11 * 2 ^ (a + b) := by
    have hc : 2000 < 2 ^ 11 := by norm_num
    calc
      2000 * (n * a) < 2 ^ 11 * (n * a) :=
        Nat.mul_lt_mul_of_pos_right hc hna_pos
      _ ≤ 2 ^ 11 * 2 ^ (a + b) := Nat.mul_le_mul_left _ hprod
  have hexp : 11 + (a + b) ≤ ell := by
    dsimp [a, b] at hell ⊢
    omega
  calc
    2000 * n * Nat.clog 2 n = 2000 * (n * a) := by
      simp [a, Nat.mul_assoc]
    _ < 2 ^ 11 * 2 ^ (a + b) := hstrict
    _ = 2 ^ (11 + (a + b)) := by rw [← Nat.pow_add]
    _ ≤ 2 ^ ell := Nat.pow_le_pow_right (by omega) hexp

/-- Under the hypotheses of `theorem9_field_cardinality_bound`, a set of size
`h ≤ 20 n ⌈log n⌉` satisfies `100 h < 2^ℓ`. -/
theorem theorem9_h_cardinality_bound
    {n ell h : ℕ} (hn : 2 ≤ n)
    (hell : Nat.clog 2 n + Nat.clog 2 (Nat.clog 2 n) + 12 ≤ ell)
    (hcard : h ≤ 20 * n * Nat.clog 2 n) :
    100 * h < 2 ^ ell := by
  calc
    100 * h ≤ 100 * (20 * n * Nat.clog 2 n) :=
      Nat.mul_le_mul_left _ hcard
    _ = 2000 * n * Nat.clog 2 n := by ring
    _ < 2 ^ ell := theorem9_field_cardinality_bound hn hell

/-- The real-valued form of `theorem9_h_cardinality_bound`: `h / 2^ℓ < 1/100`. -/
theorem theorem9_h_cardinality_ratio_lt_one_hundredth
    {n ell h : ℕ} (hn : 2 ≤ n)
    (hell : Nat.clog 2 n + Nat.clog 2 (Nat.clog 2 n) + 12 ≤ ell)
    (hcard : h ≤ 20 * n * Nat.clog 2 n) :
    (h : ℝ) / ((2 ^ ell : ℕ) : ℝ) < (1 / 100 : ℝ) := by
  have hNat : 100 * h < 2 ^ ell := theorem9_h_cardinality_bound hn hell hcard
  have hReal : (100 : ℝ) * (h : ℝ) < ((2 ^ ell : ℕ) : ℝ) := by
    exact_mod_cast hNat
  have hpow_pos : (0 : ℝ) < ((2 ^ ell : ℕ) : ℝ) := by
    positivity
  apply (div_lt_iff₀ hpow_pos).2
  nlinarith

end
end PCP.BenSassonSudan
