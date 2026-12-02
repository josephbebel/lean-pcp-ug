import PCP.GoldreichSudan.Codes.BinaryCode

/-!
# The Lemma 3.1 union bound at larger outer dimensions

In the proof of Lemma 3.1 of Goldreich–Sudan (*Locally Testable Codes and PCPs of Almost-Linear
Length*), the first-stage union bound over all `q^choose(m + d, d)` polynomials of degree `d` is
`q^choose(m + d, d) * exp(-(γ/15) q^m)`. With the field size `q` and the degree `d` fixed, the
polynomial count grows more slowly in `m` than the exponential decay. So a bound at one dimension
persists at all larger ones, and Part 2 of Theorem 2.2 can use one field for a whole window of
dimensions.
-/

namespace PCP.GoldreichSudan
section

/-- If `q^choose(m₀ + d, d) * exp(-(γ/15) q^m₀) ≤ 1/2` and `d + 1 ≤ q`, then the same bound holds at
every dimension `m ≥ m₀`. -/
theorem firstStageBudget_mono_dimension {q d m₀ m : ℕ} (γ : ℝ)
    (hq : d + 1 ≤ q) (hm : m₀ ≤ m)
    (hbase : (q : ℝ) ^ Nat.choose (m₀ + d) d *
      Real.exp (-((1 / 15 : ℝ) * γ * (q : ℝ) ^ m₀)) ≤ 1 / 2) :
    (q : ℝ) ^ Nat.choose (m + d) d *
      Real.exp (-((1 / 15 : ℝ) * γ * (q : ℝ) ^ m)) ≤ 1 / 2 := by
  have hq1 : 1 ≤ q := by omega
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqpos : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq1R
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1R
  have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have htail (k : ℕ) :
      (q : ℝ) ^ Nat.choose (k + d) d *
        Real.exp (-((1 / 15 : ℝ) * γ * (q : ℝ) ^ k)) =
      Real.exp ((Nat.choose (k + d) d : ℝ) * Real.log q -
        (1 / 15 : ℝ) * γ * (q : ℝ) ^ k) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hqpos, ← Real.exp_add]
    congr 1
    ring
  have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [htail m₀, hhalf, Real.exp_le_exp] at hbase
  rw [htail m, hhalf, Real.exp_le_exp]
  induction m, hm using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    have hchoose : Nat.choose (k + 1 + d) d ≤ q * Nat.choose (k + d) d := by
      have hid := Nat.choose_mul_succ_eq (k + d) d
      have hsub : k + d + 1 - d = k + 1 := by omega
      rw [hsub] at hid
      have hindex : k + d + 1 = k + 1 + d := by omega
      rw [hindex] at hid
      have hscale : k + 1 + d ≤ q * (k + 1) := by
        nlinarith
      have hmul := Nat.mul_le_mul_left (Nat.choose (k + d) d) hscale
      rw [hid] at hmul
      nlinarith
    have hchooseR : (Nat.choose (k + 1 + d) d : ℝ) ≤
        (q : ℝ) * Nat.choose (k + d) d := by exact_mod_cast hchoose
    have hcount := mul_le_mul_of_nonneg_right hchooseR hlogq
    have hstep := mul_le_mul_of_nonneg_left ih hqpos.le
    rw [pow_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr hq1R) hlog2]

end
end PCP.GoldreichSudan
