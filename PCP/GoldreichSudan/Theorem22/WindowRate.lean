import PCP.GoldreichSudan.Codes.BinaryCode
/-!
# Binary output rate across a window of outer dimensions

The rate estimate of Section 3.4 of Goldreich–Sudan (*Locally Testable Codes and PCPs of
Almost-Linear Length*), for every outer dimension `m` with `h² ≤ m ≤ 2h²` at the fixed degree
`d = (h²)^e - 1`. The binomial lower bound `h^(2(e-1)m) ≤ 2^m choose(m + d, m)` used here loses a
factor `2^m`, which is absorbed without changing the rate exponent condition
`(e + 2)/(e - 1) < c` needed for `m = h²`.
-/

namespace PCP.GoldreichSudan
section
open scoped BigOperators
noncomputable section
/-- Let `(e + 2)/(e - 1) < c` and `C > 0`. Eventually in `h`, for every `m ∈ [h², 2h²]` with
`m ≥ 2`, every field size `q` with `8192 (h²)^e ≤ q < 16384 (h²)^e`, and every line count
`n ≤ C q^m log q + 1` (with `C q^m log q ≥ 1`), the binary output length satisfies
`n q^(2eh+1) < choose(m + d, m)^c`, where `d = (h²)^e - 1`. This extends
`eventually_binary_output_rate_corrected_window` from `m = h²` to the whole window. -/
theorem eventually_binary_output_rate_dimension_window
    (c C : ℝ) (hC : 0 < C) (e : ℕ) (he : 1 < e)
    (hmargin : ((e : ℝ) + 2) / ((e : ℝ) - 1) < c) :
    ∀ᶠ h : ℕ in Filter.atTop, ∀ m q n : ℕ,
      h ^ 2 ≤ m → m ≤ 2 * h ^ 2 → 2 ≤ m →
      8192 * (h ^ 2) ^ e ≤ q → q < 16384 * (h ^ 2) ^ e →
      1 ≤ truncLength C q m → (n : ℝ) ≤ truncLength C q m + 1 →
      (n : ℝ) * (q : ℝ) ^ (2 * e * h + 1) <
        (Nat.choose (m + ((h ^ 2) ^ e - 1)) m : ℝ) ^ c := by
  let a := e - 1
  let b := e + 2
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hea : e = a + 1 := by dsimp [a]; omega
  filter_upwards [Filter.eventually_ge_atTop (16384 : ℕ),
    Filter.eventually_ge_atTop (2 ^ b),
    Filter.eventually_ge_atTop (4 * e ^ 2 + 6 * e + 4),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (2 * C)]
    with h hhField hhTwoPow hlarge hCh
  intro m q n hmLower hmUpper hm2 hqLower hqUpper hL hn
  let d := (h ^ 2) ^ e - 1
  let t := 2 * e * h + 1
  let K : ℝ := Nat.choose (m + d) m
  let N : ℝ := (n : ℝ) * (q : ℝ) ^ t
  have hhOne : 1 ≤ h := by omega
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hhOne
  have hmPos : 0 < m := by omega
  have hqPosN : 0 < q := lt_of_lt_of_le (by positivity) hqLower
  have hqPos : (0 : ℝ) < q := by exact_mod_cast hqPosN
  have hdSucc : d + 1 = (h ^ 2) ^ e := by
    dsimp [d]
    exact Nat.sub_add_cancel (one_le_pow₀ (one_le_pow₀ hhOne))
  have hqPower : (q : ℝ) ≤ (h : ℝ) ^ (2 * e + 1) := by
    have hnat : q ≤ h ^ (2 * e + 1) := by
      calc
        q ≤ 16384 * (h ^ 2) ^ e := hqUpper.le
        _ ≤ h * (h ^ 2) ^ e := Nat.mul_le_mul_right _ hhField
        _ = h ^ (2 * e + 1) := by rw [← pow_mul, pow_succ]; ring
    exact_mod_cast hnat
  have hnBound : (n : ℝ) ≤ (2 * C) * (q : ℝ) ^ (m + 1) := by
    have hlog : Real.log (q : ℝ) ≤ (q : ℝ) := by
      have h := Real.log_le_sub_one_of_pos hqPos
      linarith
    have hn2 : (n : ℝ) ≤ 2 * truncLength C q m := by linarith
    calc
      (n : ℝ) ≤ 2 * truncLength C q m := hn2
      _ ≤ (2 * C) * (q : ℝ) ^ (m + 1) := by
        unfold truncLength
        rw [pow_succ]
        nlinarith only [mul_le_mul_of_nonneg_left hlog
          (show 0 ≤ (2 * C) * (q : ℝ) ^ m by positivity)]
  have hExp : 1 + (2 * e + 1) * (m + 1 + t) ≤ (2 * e + 2) * m := by
    have hmul := Nat.mul_le_mul_right h hlarge
    have hsmall := Nat.mul_le_mul_left (6 * e + 4) hhOne
    dsimp [t]
    nlinarith only [hmLower, hmul, hsmall, Nat.zero_le e]
  have hN : N < (h : ℝ) ^ ((2 * e + 2) * m) := by
    calc
      N ≤ (2 * C) * (q : ℝ) ^ (m + 1 + t) := by
        dsimp only [N]
        rw [pow_add (q : ℝ) (m + 1) t, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hnBound (by positivity)
      _ < (h : ℝ) * (q : ℝ) ^ (m + 1 + t) :=
        mul_lt_mul_of_pos_right hCh (by positivity)
      _ ≤ (h : ℝ) * ((h : ℝ) ^ (2 * e + 1)) ^ (m + 1 + t) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hqPos.le hqPower _) (by positivity)
      _ = (h : ℝ) ^ (1 + (2 * e + 1) * (m + 1 + t)) := by
        rw [← pow_mul, pow_add, pow_one]
      _ ≤ (h : ℝ) ^ ((2 * e + 2) * m) := pow_le_pow_right₀ hhR hExp
  have hbase : m * h ^ (2 * a) ≤ 2 * (d + 1) := by
    calc
      m * h ^ (2 * a) ≤ (2 * h ^ 2) * h ^ (2 * a) := Nat.mul_le_mul_right _ hmUpper
      _ = 2 * (d + 1) := by
        rw [hdSucc, ← pow_mul, mul_assoc, ← pow_add]
        congr 2
        omega
  have hchooseNat : h ^ (2 * a * m) ≤ 2 ^ m * Nat.choose (m + d) m := by
    have hdesc := Nat.pow_sub_le_descFactorial (m + d) m
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      show m + d + 1 - m = d + 1 by omega] at hdesc
    have hprod : m ^ m * h ^ (2 * a * m) ≤
        m ^ m * (2 ^ m * Nat.choose (m + d) m) := by
      calc
        m ^ m * h ^ (2 * a * m) = (m * h ^ (2 * a)) ^ m := by
          rw [mul_pow, pow_mul]
        _ ≤ (2 * (d + 1)) ^ m := Nat.pow_le_pow_left hbase m
        _ = 2 ^ m * (d + 1) ^ m := mul_pow _ _ _
        _ ≤ 2 ^ m * (Nat.factorial m * Nat.choose (m + d) m) :=
          Nat.mul_le_mul_left _ hdesc
        _ ≤ 2 ^ m * (m ^ m * Nat.choose (m + d) m) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.factorial_le_pow m))
        _ = m ^ m * (2 ^ m * Nat.choose (m + d) m) := by ring
    exact Nat.le_of_mul_le_mul_left hprod (pow_pos hmPos _)
  have hKlower : (h : ℝ) ^ (2 * a * m) ≤ (2 : ℝ) ^ m * K := by
    dsimp [K]
    exact_mod_cast hchooseNat
  have hNa : N ^ a < (h : ℝ) ^ ((2 * e + 2) * m * a) := by
    have h := pow_lt_pow_left₀ hN (show 0 ≤ N by dsimp [N]; positivity)
      (show a ≠ 0 by omega)
    rw [← pow_mul] at h
    exact h
  have hTwoPow : (2 : ℝ) ^ (m * b) ≤ (h : ℝ) ^ m := by
    calc
      (2 : ℝ) ^ (m * b) = ((2 : ℝ) ^ b) ^ m := by rw [Nat.mul_comm m b, pow_mul]
      _ ≤ (h : ℝ) ^ m := pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast hhTwoPow) m
  have hExpPaid : (2 * e + 2) * m * a + m ≤ 2 * a * m * b := by
    dsimp [b]
    nlinarith only [Nat.mul_le_mul_right m ha]
  have hpaid : N ^ a * (2 : ℝ) ^ (m * b) < (2 : ℝ) ^ (m * b) * K ^ b := by
    calc
      N ^ a * (2 : ℝ) ^ (m * b) <
          (h : ℝ) ^ ((2 * e + 2) * m * a) * (2 : ℝ) ^ (m * b) :=
        mul_lt_mul_of_pos_right hNa (by positivity)
      _ ≤ (h : ℝ) ^ ((2 * e + 2) * m * a) * (h : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left hTwoPow (by positivity)
      _ = (h : ℝ) ^ ((2 * e + 2) * m * a + m) := by rw [pow_add]
      _ ≤ (h : ℝ) ^ (2 * a * m * b) := pow_le_pow_right₀ hhR hExpPaid
      _ = ((h : ℝ) ^ (2 * a * m)) ^ b := by rw [pow_mul]
      _ ≤ ((2 : ℝ) ^ m * K) ^ b := pow_le_pow_left₀ (by positivity) hKlower b
      _ = (2 : ℝ) ^ (m * b) * K ^ b := by rw [mul_pow, ← pow_mul]
  rw [mul_comm ((2 : ℝ) ^ (m * b)) (K ^ b)] at hpaid
  have hNaK : N ^ a < K ^ b := (mul_lt_mul_iff_left₀ (by positivity : (0 : ℝ) <
    (2 : ℝ) ^ (m * b))).mp hpaid
  have hKone : (1 : ℝ) ≤ K := by
    have hone : 1 ≤ Nat.choose (m + d) m := Nat.choose_pos (Nat.le_add_right m d)
    dsimp [K]
    exact_mod_cast hone
  have haPosR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hNnonneg : 0 ≤ N := by dsimp [N]; positivity
  have hNeq : N = (N ^ a) ^ ((a : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNnonneg,
      mul_inv_cancel₀ haPosR.ne', Real.rpow_one]
  have hKeq : (K ^ b) ^ ((a : ℝ)⁻¹) = K ^ ((b : ℝ) / (a : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_trans (by norm_num) hKone)]
    congr 1
  have hRoot : N < K ^ ((b : ℝ) / (a : ℝ)) := by
    calc
      N = (N ^ a) ^ ((a : ℝ)⁻¹) := hNeq
      _ < (K ^ b) ^ ((a : ℝ)⁻¹) :=
        Real.rpow_lt_rpow (by positivity) hNaK (inv_pos.mpr haPosR)
      _ = K ^ ((b : ℝ) / (a : ℝ)) := hKeq
  have hExponent : (b : ℝ) / (a : ℝ) < c := by
    have haCast : (a : ℝ) = (e : ℝ) - 1 := by
      dsimp [a]
      rw [Nat.cast_sub (by omega : 1 ≤ e)]
      norm_num
    have hbCast : (b : ℝ) = (e : ℝ) + 2 := by dsimp [b]; norm_num
    rwa [haCast, hbCast]
  exact hRoot.trans_le (Real.rpow_le_rpow_of_exponent_le hKone hExponent.le)

end
end
end PCP.GoldreichSudan
