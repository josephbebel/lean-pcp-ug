import Games.FeigeKilian.McKayWormald.TripleLinks.SwitchingRatio

/-!
# McKay--Wormald: the fixed-`(ell, delta)` sum over triple links

This file proves the first aggregation step in Section 5 of McKay--Wormald.  For a fixed loop
count `ell` and double-link count `delta`, the class masses `|C_(ell, delta, t)|` are summed over
the triple-link count `t ≤ T`, relative to `|C_(ell, delta, 0)|`, by telescoping the `t`-switching
ratios.  The result is a two-sided bound by truncated exponential series in the main scale
`(d-1)²(d-2)² / (12 nd)`, and an upper bound by `exp` of that scale plus an explicit rate error.
The file then sums over the loop count as well (the fold of Equation (4) at fixed `delta`), giving
two-sided bounds for `∑_{ell ≤ L} ∑_{t ≤ T} |C_(ell, delta, t)| / |C_(0, delta, 0)|`.  The bounds
are finite; this file does not convert them to the paper's exponential with an
`O(kmax (kmax² + ell + delta) / M)` exponent error.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The smallest residual port count `nd - 2L - 4D - 6T` over the rectangle of classes with at most
`L` loops, `D` double links and `T` triple links. -/
def mckayWormaldFixedRectangleResidualFloor
    (n d L D T : ℕ) : ℕ :=
  n * d - 2 * L - 4 * D - 6 * T

/-- The leading factor `(d-1)²(d-2)² / (12 nd)` of one consecutive `t`-switching ratio, with the
residual port count replaced by `nd`. -/
def mckayWormaldTripleMainScale (n d : ℕ) : ℝ :=
  ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
    (12 * ((n * d : ℕ) : ℝ))

/-- The uniform relative correction on the lower side of the `t`-switching ratios over the
rectangle, with the residual port count replaced by the residual floor. -/
def mckayWormaldFixedRectangleTripleLowerCorrection
    (n d L D T : ℕ) : ℝ :=
  2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
    16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
    (((d : ℝ) - 1) * ((d : ℝ) - 2) *
      (mckayWormaldFixedRectangleResidualFloor n d L D T : ℝ))

/-- The uniform relative correction on the upper side of the `t`-switching ratios over the
rectangle, with the residual port count replaced by the residual floor. -/
def mckayWormaldFixedRectangleTripleUpperCorrection
    (n d L D T : ℕ) : ℝ :=
  ((((2 * (2 * L + 4 * D + 6 * T) +
      mckayWormaldTSwitchingCollisionCoefficient d) *
      mckayWormaldFixedRectangleResidualFloor n d L D T +
      (2 * L + 4 * D + 6 * T) ^ 2 : ℕ) : ℝ)) /
      ((mckayWormaldFixedRectangleResidualFloor n d L D T : ℝ) *
      ((mckayWormaldFixedRectangleResidualFloor n d L D T -
        mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ))

/-- The explicit exponent error in the upper bound of the `t`-sum: the cost of replacing the
residual floor by `nd` in the main scale, plus the main scale at the floor times the upper
correction. -/
def mckayWormaldFixedRectangleTripleUpperRateError
    (n d L D T : ℕ) : ℝ :=
  (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 *
      ((2 * L + 4 * D + 6 * T : ℕ) : ℝ)) /
    (12 * (mckayWormaldFixedRectangleResidualFloor n d L D T : ℝ) *
      ((n * d : ℕ) : ℝ)) +
    (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
      (12 * (mckayWormaldFixedRectangleResidualFloor n d L D T : ℝ))) *
      mckayWormaldFixedRectangleTripleUpperCorrection n d L D T

/-- A truncated exponential series with each `k`-th term multiplied by `(1 + q)^k` is at most
`exp (a (1 + q))`.  Absorbing a constant multiplicative correction into the main term keeps the
truncation length out of the exponent error. -/
theorem mckayWormald_factorial_series_sum_le_exp_mul_one_add
    (a q : ℝ) (m : ℕ)
    (ha : 0 ≤ a) (hq : 0 ≤ q) :
    (∑ k ∈ Finset.range (m + 1),
      a ^ k / (Nat.factorial k : ℝ) *
        (∏ _j ∈ Finset.range k, (1 + q))) ≤
      Real.exp (a * (1 + q)) := by
  have hprod : ∀ k : ℕ,
      (∏ _j ∈ Finset.range k, (1 + q)) = (1 + q) ^ k := by
    intro k
    simp
  have hnonneg : 0 ≤ a * (1 + q) := by
    positivity
  have hsum :=
    Real.sum_le_exp_of_nonneg hnonneg (m + 1)
  calc
    (∑ k ∈ Finset.range (m + 1),
      a ^ k / (Nat.factorial k : ℝ) *
        (∏ j ∈ Finset.range k, (1 + q))) =
      ∑ k ∈ Finset.range (m + 1),
        (a * (1 + q)) ^ k / (Nat.factorial k : ℝ) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hprod]
          rw [mul_pow]
          ring
    _ ≤ Real.exp (a * (1 + q)) := hsum

set_option maxHeartbeats 2400000 in
/-- An elementary bound on the upper correction fraction:
`((2s + c) r + s²) / (r (r - c)) ≤ 6 (2s + c) / m + 12 s² / m²` when `m / 2 ≤ r` and
`m / 6 ≤ r - c`. -/
theorem mckayWormald_upper_correction_fraction_le
    {m s c r : ℝ}
    (hs : 0 ≤ s)
    (hc : 0 ≤ c)
    (hm : 0 < m)
    (hr : m / 2 ≤ r)
    (hrc : m / 6 ≤ r - c) :
    ((2 * s + c) * r + s ^ 2) / (r * (r - c)) ≤
      6 * (2 * s + c) / m + 12 * s ^ 2 / m ^ 2 := by
  have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hrcpos : 0 < r - c := lt_of_lt_of_le (by positivity) hrc
  have hq_split :
      ((2 * s + c) * r + s ^ 2) / (r * (r - c)) =
        (2 * s + c) / (r - c) + s ^ 2 / (r * (r - c)) := by
    field_simp [ne_of_gt hrpos, ne_of_gt hrcpos]
  have hq_first :
      (2 * s + c) / (r - c) ≤ 6 * (2 * s + c) / m := by
    apply (div_le_div_iff₀ hrcpos hm).2
    have hmul :
        (2 * s + c) * (m / 6) ≤ (2 * s + c) * (r - c) :=
      mul_le_mul_of_nonneg_left hrc (by positivity)
    calc
      (2 * s + c) * m = 6 * ((2 * s + c) * (m / 6)) := by ring
      _ ≤ 6 * ((2 * s + c) * (r - c)) :=
        mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = (6 * (2 * s + c)) * (r - c) := by ring
  have hprod : m ^ 2 / 12 ≤ r * (r - c) := by
    have hfirst : (m / 2) * (m / 6) ≤ r * (m / 6) :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    have hsecond : r * (m / 6) ≤ r * (r - c) :=
      mul_le_mul_of_nonneg_left hrc (le_of_lt hrpos)
    calc
      m ^ 2 / 12 = (m / 2) * (m / 6) := by ring
      _ ≤ r * (m / 6) := hfirst
      _ ≤ r * (r - c) := hsecond
  have hq_second :
      s ^ 2 / (r * (r - c)) ≤ 12 * s ^ 2 / m ^ 2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hmul :
        (12 * s ^ 2) * (m ^ 2 / 12) ≤
          (12 * s ^ 2) * (r * (r - c)) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    calc
      s ^ 2 * m ^ 2 = (12 * s ^ 2) * (m ^ 2 / 12) := by ring
      _ ≤ (12 * s ^ 2) * (r * (r - c)) := hmul
  rw [hq_split]
  exact add_le_add hq_first hq_second

set_option maxHeartbeats 2400000 in
/-- The scaled upper correction is at most `60 g² / x`; with `g = d` and `x = n` this is the
`O(d² / n)` rate needed by Lemma 5.1. -/
theorem mckayWormald_upper_correction_scaled_le
    {g x s c : ℝ}
    (hg : 1 ≤ g)
    (hx : 0 < x)
    (hs : 0 ≤ s)
    (hsx : s ≤ x)
    (hcupper : c ≤ 54 * g ^ 2)
    (hdeg : g ^ 2 ≤ x) :
    g ^ 3 / (6 * x) *
        (6 * (2 * s + c) / (x * g) + 12 * s ^ 2 / (x * g) ^ 2) ≤
      60 * g ^ 2 / x := by
  have hgpos : 0 < g := by linarith
  have hrewrite :
      g ^ 3 / (6 * x) *
          (6 * (2 * s + c) / (x * g) + 12 * s ^ 2 / (x * g) ^ 2) =
        g ^ 2 * (2 * s + c) / x ^ 2 + 2 * g * s ^ 2 / x ^ 3 := by
    field_simp [ne_of_gt hx, ne_of_gt hgpos]
    ring
  have hsc : 2 * s + c ≤ 56 * x := by
    nlinarith [hsx, hcupper, hdeg]
  have hsc_mul :
      (g ^ 2 * x) * (2 * s + c) ≤ (g ^ 2 * x) * (56 * x) :=
    mul_le_mul_of_nonneg_left hsc (by positivity)
  have hfirst :
      g ^ 2 * (2 * s + c) / x ^ 2 ≤ 56 * g ^ 2 / x := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc
      g ^ 2 * (2 * s + c) * x =
          (g ^ 2 * x) * (2 * s + c) := by ring
      _ ≤ (g ^ 2 * x) * (56 * x) := hsc_mul
      _ = 56 * g ^ 2 * x ^ 2 := by ring
  have hs_sq : s ^ 2 ≤ x ^ 2 := by
    nlinarith [hsx]
  have hxsq : x ^ 2 ≤ g * x ^ 2 := by
    have hmul : (1 : ℝ) * x ^ 2 ≤ g * x ^ 2 :=
      mul_le_mul_of_nonneg_right hg (sq_nonneg x)
    simpa using hmul
  have hs_g : s ^ 2 ≤ g * x ^ 2 := hs_sq.trans hxsq
  have hs_g_mul :
      (2 * g * x) * s ^ 2 ≤ (2 * g * x) * (g * x ^ 2) :=
    mul_le_mul_of_nonneg_left hs_g (by positivity)
  have hsecond :
      2 * g * s ^ 2 / x ^ 3 ≤ 2 * g ^ 2 / x := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc
      2 * g * s ^ 2 * x = (2 * g * x) * s ^ 2 := by ring
      _ ≤ (2 * g * x) * (g * x ^ 2) := hs_g_mul
      _ = 2 * g ^ 2 * x ^ 3 := by ring
  have hnonneg : 0 ≤ g ^ 2 / x := by positivity
  calc
    g ^ 3 / (6 * x) *
          (6 * (2 * s + c) / (x * g) + 12 * s ^ 2 / (x * g) ^ 2) =
        g ^ 2 * (2 * s + c) / x ^ 2 + 2 * g * s ^ 2 / x ^ 3 := hrewrite
    _ ≤ 56 * g ^ 2 / x + 2 * g ^ 2 / x := add_le_add hfirst hsecond
    _ = 58 * (g ^ 2 / x) := by ring
    _ ≤ 60 * (g ^ 2 / x) := by
      exact mul_le_mul_of_nonneg_right (by norm_num) hnonneg
    _ = 60 * g ^ 2 / x := by ring

set_option maxHeartbeats 2400000 in
/-- Real-variable form of the bound on the rate error: the residual contribution plus the
collision contribution is at most `100 g² / x`. -/
theorem mckayWormald_fixedRectangle_triple_upper_rate_error_le_of_real_scale
    {A g x s c m r : ℝ}
    (hA : 0 ≤ A)
    (hAle : A ≤ g ^ 4)
    (hg : 1 ≤ g)
    (hx : 0 < x)
    (hs : 0 ≤ s)
    (hsx : s ≤ x)
    (hc : 0 ≤ c)
    (hcupper : c ≤ 54 * g ^ 2)
    (hdeg : g ^ 2 ≤ x)
    (hm : m = x * g)
    (hr : m / 2 ≤ r)
    (hrc : m / 6 ≤ r - c) :
    A * s / (12 * r * m) +
          A / (12 * r) * (((2 * s + c) * r + s ^ 2) / (r * (r - c))) ≤
      100 * g ^ 2 / x := by
  have hmpos : 0 < m := by rw [hm]; positivity
  have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hbase : A / (12 * r) ≤ g ^ 3 / (6 * x) := by
    have hden : 6 * x * g ≤ 12 * r := by
      nlinarith [hr]
    have hAprod : A * (6 * x) ≤ g ^ 4 * (6 * x) :=
      mul_le_mul_of_nonneg_right hAle (by positivity)
    have hdenprod : g ^ 3 * (6 * x * g) ≤ g ^ 3 * (12 * r) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc
      A * (6 * x) ≤ g ^ 4 * (6 * x) := hAprod
      _ = g ^ 3 * (6 * x * g) := by ring
      _ ≤ g ^ 3 * (12 * r) := hdenprod
  have hden1 : 6 * m ^ 2 ≤ 12 * r * m := by
    have hden0 : 6 * m ≤ 12 * r := by nlinarith [hr]
    have hden0' := mul_le_mul_of_nonneg_right hden0 (le_of_lt hmpos)
    calc
      6 * m ^ 2 = (6 * m) * m := by ring
      _ ≤ (12 * r) * m := hden0'
      _ = 12 * r * m := by ring
  have hterm1a :
      A * s / (12 * r * m) ≤ A * s / (6 * m ^ 2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    exact mul_le_mul_of_nonneg_left hden1 (mul_nonneg hA hs)
  have hAS : A * s ≤ g ^ 4 * x :=
    mul_le_mul hAle hsx hs (by positivity)
  have hASx : A * s * x ≤ (g ^ 4 * x) * x :=
    mul_le_mul_of_nonneg_right hAS (le_of_lt hx)
  have hterm1b : A * s / (6 * m ^ 2) ≤ 2 * g ^ 2 / x := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc
      A * s * x ≤ (g ^ 4 * x) * x := hASx
      _ = g ^ 4 * x ^ 2 := by ring
      _ ≤ 12 * (g ^ 4 * x ^ 2) := by
        have hnonneg : 0 ≤ g ^ 4 * x ^ 2 := by positivity
        nlinarith
      _ = (2 * g ^ 2) * (6 * m ^ 2) := by rw [hm]; ring
  have hterm1 : A * s / (12 * r * m) ≤ 2 * g ^ 2 / x :=
    hterm1a.trans hterm1b
  have hq :=
    mckayWormald_upper_correction_fraction_le hs hc hmpos hr hrc
  have hrcpos : 0 < r - c := lt_of_lt_of_le (by positivity) hrc
  have hq_nonneg :
      0 ≤ ((2 * s + c) * r + s ^ 2) / (r * (r - c)) := by
    positivity
  have hterm2 :
      A / (12 * r) * (((2 * s + c) * r + s ^ 2) / (r * (r - c))) ≤
        60 * g ^ 2 / x := by
    have hmul := mul_le_mul hbase hq hq_nonneg (by positivity)
    calc
      A / (12 * r) * (((2 * s + c) * r + s ^ 2) / (r * (r - c))) ≤
          (g ^ 3 / (6 * x)) *
            (6 * (2 * s + c) / m + 12 * s ^ 2 / m ^ 2) := hmul
      _ = g ^ 3 / (6 * x) *
          (6 * (2 * s + c) / (x * g) + 12 * s ^ 2 / (x * g) ^ 2) := by
        rw [hm]
      _ ≤ 60 * g ^ 2 / x :=
        mckayWormald_upper_correction_scaled_le hg hx hs hsx hcupper hdeg
  have hnonneg : 0 ≤ g ^ 2 / x := by positivity
  calc
    A * s / (12 * r * m) +
          A / (12 * r) * (((2 * s + c) * r + s ^ 2) / (r * (r - c))) ≤
        2 * g ^ 2 / x + 60 * g ^ 2 / x := add_le_add hterm1 hterm2
    _ = 62 * (g ^ 2 / x) := by ring
    _ ≤ 100 * (g ^ 2 / x) := by
      exact mul_le_mul_of_nonneg_right (by norm_num) hnonneg
    _ = 100 * g ^ 2 / x := by ring

set_option maxHeartbeats 2400000 in
/-- For `4 ≤ d`, `200 (L + D + T + d + 1) ≤ n` and `d² ≤ n`, the rate error of the `t`-sum is at
most `100 d² / n`. -/
theorem mckayWormald_fixedRectangle_triple_upper_rate_error_le
    {n d L D T : ℕ}
    (hd : 4 ≤ d)
    (hscale : 200 * (L + D + T + d + 1) ≤ n)
    (hdegree : d ^ 2 ≤ n)
    (hC : mckayWormaldTSwitchingCollisionCoefficient d <
      mckayWormaldFixedRectangleResidualFloor n d L D T) :
    mckayWormaldFixedRectangleTripleUpperRateError n d L D T ≤
      100 * (d : ℝ) ^ 2 / (n : ℝ) := by
  let sNat : ℕ := 2 * L + 4 * D + 6 * T
  let cNat : ℕ := mckayWormaldTSwitchingCollisionCoefficient d
  let mNat : ℕ := n * d
  let rNat : ℕ := mckayWormaldFixedRectangleResidualFloor n d L D T
  have hS_nat : sNat ≤ n := by
    dsimp [sNat]
    omega
  have h200d_nat : 200 * d ≤ n := by
    omega
  have h2S_nat : 2 * sNat ≤ mNat := by
    have h2S_n : 2 * sNat ≤ 2 * n := Nat.mul_le_mul_left 2 hS_nat
    calc
      2 * sNat ≤ 2 * n := h2S_n
      _ = n * 2 := by omega
      _ ≤ n * d := Nat.mul_le_mul_left n (by omega)
  have hS_m_nat : sNat ≤ mNat := by
    calc
      sNat ≤ n := hS_nat
      _ = n * 1 := by simp
      _ ≤ n * d := Nat.mul_le_mul_left n (by omega)
  have hC_nat : cNat ≤ 54 * d ^ 2 := by
    dsimp [cNat, mckayWormaldTSwitchingCollisionCoefficient]
    have h144 : 144 ≤ 36 * d := by omega
    have hmul := Nat.mul_le_mul_right d h144
    have h144d : 144 * d ≤ 36 * d ^ 2 := by
      simpa [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmul
    calc
      144 * d + 18 * d ^ 2 ≤ 36 * d ^ 2 + 18 * d ^ 2 :=
        Nat.add_le_add_right h144d _
      _ = 54 * d ^ 2 := by ring
  have h3C_nat : 3 * cNat ≤ mNat := by
    have h432 : 432 ≤ 146 * d := by omega
    have hmul := Nat.mul_le_mul_right d h432
    have h432d : 432 * d ≤ 146 * d ^ 2 := by
      simpa [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmul
    have h3C_le : 3 * cNat ≤ 200 * d * d := by
      dsimp [cNat, mckayWormaldTSwitchingCollisionCoefficient]
      calc
        3 * (144 * d + 18 * d ^ 2) = 432 * d + 54 * d ^ 2 := by ring
        _ ≤ 146 * d ^ 2 + 54 * d ^ 2 := Nat.add_le_add_right h432d _
        _ = 200 * d * d := by ring
    have h200dd : 200 * d * d ≤ n * d := Nat.mul_le_mul_right d h200d_nat
    exact h3C_le.trans h200dd
  have hn_nat : 0 < n := by omega
  have hx : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_nat
  have hdreal : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hg : (1 : ℝ) ≤ (d : ℝ) := by linarith
  have hs : 0 ≤ (sNat : ℝ) := by positivity
  have hsx : (sNat : ℝ) ≤ (n : ℝ) := by exact_mod_cast hS_nat
  have hc : 0 ≤ (cNat : ℝ) := by positivity
  have hcupper : (cNat : ℝ) ≤ 54 * (d : ℝ) ^ 2 := by
    exact_mod_cast hC_nat
  have hdegree_real : (d : ℝ) ^ 2 ≤ (n : ℝ) := by
    exact_mod_cast hdegree
  have hA : 0 ≤ ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 := by positivity
  have hsq1 : ((d : ℝ) - 1) ^ 2 ≤ (d : ℝ) ^ 2 := by
    nlinarith [hdreal]
  have hsq2 : ((d : ℝ) - 2) ^ 2 ≤ (d : ℝ) ^ 2 := by
    nlinarith [hdreal]
  have hAle :
      ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 ≤ (d : ℝ) ^ 4 := by
    calc
      ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 ≤
          (d : ℝ) ^ 2 * (d : ℝ) ^ 2 :=
        mul_le_mul hsq1 hsq2 (by positivity) (by positivity)
      _ = (d : ℝ) ^ 4 := by ring
  have hm_eq : (mNat : ℝ) = (n : ℝ) * (d : ℝ) := by
    dsimp [mNat]
    simp
  have hfloor_eq : rNat = mNat - sNat := by
    dsimp [rNat, mNat, sNat, mckayWormaldFixedRectangleResidualFloor]
    omega
  have hfloor_real : (rNat : ℝ) + (sNat : ℝ) = (mNat : ℝ) := by
    rw [hfloor_eq]
    exact_mod_cast (Nat.sub_add_cancel hS_m_nat)
  have h2S_real : 2 * (sNat : ℝ) ≤ (mNat : ℝ) := by
    exact_mod_cast h2S_nat
  have hr : (mNat : ℝ) / 2 ≤ (rNat : ℝ) := by
    nlinarith [hfloor_real, h2S_real]
  have h3C_real : 3 * (cNat : ℝ) ≤ (mNat : ℝ) := by
    exact_mod_cast h3C_nat
  have hrc : (mNat : ℝ) / 6 ≤ (rNat : ℝ) - (cNat : ℝ) := by
    nlinarith [hr, h3C_real]
  have hrate :=
    mckayWormald_fixedRectangle_triple_upper_rate_error_le_of_real_scale
      hA hAle hg hx hs hsx hc hcupper hdegree_real hm_eq hr hrc
  have hRC_cast :
      ((rNat - cNat : ℕ) : ℝ) = (rNat : ℝ) - (cNat : ℝ) := by
    rw [Nat.cast_sub (Nat.le_of_lt hC)]
  dsimp [mckayWormaldFixedRectangleTripleUpperRateError,
    mckayWormaldFixedRectangleTripleUpperCorrection]
  rw [hRC_cast]
  simpa [sNat, cNat, mNat, rNat, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hrate

set_option maxHeartbeats 9600000 in
/-- Two-sided finite bounds for the `t`-sum at fixed `(ell, delta)`: the sum over `t ≤ T` of
`|C_(ell, delta, t)| / |C_(ell, delta, 0)|` is at least `(1 - T·c_low)` times the truncated
exponential series in the main scale, and at most `exp` of the main scale at the residual floor
times `1 + c_up`. -/
theorem mckayWormald_fixedRectangle_t_class_ratio_sum_bounds
    {n d L D T ell delta : ℕ}
    (hd : 3 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hell : ell ≤ L)
    (hdelta : delta ≤ D)
    (hcard : ∀ j ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j)))
    (hrect : ∀ j ≤ T,
      mckayWormaldTSwitchingCollisionCoefficient d <
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j) ∧
        n * d ≤
          2 * mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j))
    (hC : mckayWormaldTSwitchingCollisionCoefficient d <
      mckayWormaldFixedRectangleResidualFloor n d L D T)
    (hlower_factor : ∀ j < T,
      0 ≤ 1 -
        2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
          16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                ell delta (j + 1)) : ℝ)))
    (hlower_correction :
      0 ≤ 1 -
        mckayWormaldFixedRectangleTripleLowerCorrection n d L D T) :
    (1 - (∑ _ ∈ Finset.range T,
        mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) *
        (∑ t ∈ Finset.range (T + 1),
          (mckayWormaldTripleMainScale n d) ^ t /
            (Nat.factorial t : ℝ)) ≤
      ∑ t ∈ Finset.range (T + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta 0)) : ℝ) ∧
      (∑ t ∈ Finset.range (T + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
          (Fintype.card
              (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta 0)) : ℝ)) ≤
        Real.exp
          ((((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
            (12 * (mckayWormaldFixedRectangleResidualFloor n d L D T : ℝ))) *
            (1 + mckayWormaldFixedRectangleTripleUpperCorrection n d L D T)) := by
  let idx : ℕ → mckayWormaldClassIndex n d := fun j =>
    mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j
  let smax : ℕ := 2 * L + 4 * D + 6 * T
  let kmax : ℕ := 6 * smax * d ^ 2 + 16 * d ^ 3 + 4 * d ^ 4
  let rmin : ℕ := mckayWormaldFixedRectangleResidualFloor n d L D T
  let lowerError : ℝ :=
    2 * (kmax : ℝ) /
      (((d : ℝ) - 1) * ((d : ℝ) - 2) * (rmin : ℝ))
  let upperError : ℝ :=
    (((2 * smax + mckayWormaldTSwitchingCollisionCoefficient d) * rmin +
        smax ^ 2 : ℕ) : ℝ) /
      ((rmin : ℝ) *
        ((rmin - mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ))
  let lowerBase : ℝ :=
    ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
      (12 * ((n * d : ℕ) : ℝ))
  let upperBase : ℝ :=
    ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
      (12 * (rmin : ℝ))
  let lowerExact : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
        (12 * ((idx (j + 1)).2.2.1 : ℝ) *
          (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)) *
      (1 - 2 * (kmax : ℝ) /
        (((d : ℝ) - 1) * ((d : ℝ) - 2) *
          (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)))
  let upperExact : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
        (12 * ((idx (j + 1)).2.2.1 : ℝ) *
          (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)) *
      (1 + (((2 * smax +
          mckayWormaldTSwitchingCollisionCoefficient d) *
          mckayWormaldTSwitchingResidual (idx (j + 1)) +
          smax ^ 2 : ℕ) : ℝ) /
        ((mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) *
          ((mckayWormaldTSwitchingResidual (idx (j + 1)) -
            mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ)))
  let lowerUniform : ℕ → ℝ := fun j =>
    lowerBase / ((j + 1 : ℕ) : ℝ) * (1 - lowerError)
  let upperUniform : ℕ → ℝ := fun j =>
    upperBase / ((j + 1 : ℕ) : ℝ) * (1 + upperError)
  have hrmin_pos : 0 < rmin := by
    have hC' := hC
    dsimp [rmin] at hC' ⊢
    exact lt_of_le_of_lt (Nat.zero_le _) hC'
  have hC_floor :
      mckayWormaldTSwitchingCollisionCoefficient d ≤ rmin := by
    omega
  have hdreal : (3 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hrmin_real : (0 : ℝ) < (rmin : ℝ) := by
    exact_mod_cast hrmin_pos
  have hC_real : (0 : ℝ) <
      ((rmin - mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ) := by
    have : 0 < rmin - mckayWormaldTSwitchingCollisionCoefficient d :=
      Nat.sub_pos_of_lt hC
    exact_mod_cast this
  have hnd_real : (0 : ℝ) < ((n * d : ℕ) : ℝ) := by
    have hnd : 0 < n * d := by
      have hrmin_le : rmin ≤ n * d := by
        dsimp [rmin, mckayWormaldFixedRectangleResidualFloor]
        omega
      have hdpos : 0 < d := by omega
      have hrmin_pos' : 0 < rmin := hrmin_pos
      omega
    exact_mod_cast hnd
  have hcoord : ∀ j ≤ T, (idx j).2.2.1 = j := by
    intro j hj
    dsimp [idx, mckayWormaldFixedRectangleClassIndex]
    simp [Nat.min_eq_left hj]
  have hpred : ∀ j < T,
      mckayWormaldClassIndexTriplePred (idx (j + 1)) = idx j := by
    intro j hj
    dsimp [idx]
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldClassIndexTriplePred,
        mckayWormaldFixedRectangleClassIndex]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldClassIndexTriplePred,
          mckayWormaldFixedRectangleClassIndex]
      · apply Fin.ext
        simp [mckayWormaldClassIndexTriplePred,
          mckayWormaldFixedRectangleClassIndex,
          Nat.min_eq_left (show j + 1 ≤ T by omega),
          Nat.min_eq_left (show j ≤ T by omega)]
  have htriple_pos : ∀ j < T, 0 < (idx (j + 1)).2.2.1 := by
    intro j hj
    rw [hcoord (j + 1) (by omega)]
    omega
  have hrect_idx : ∀ j ≤ T,
      (idx j).1.1 ≤ L ∧
        (idx j).2.1.1 ≤ D ∧
        (idx j).2.2.1 ≤ T ∧
        mckayWormaldTSwitchingCollisionCoefficient d <
          mckayWormaldTSwitchingResidual (idx j) ∧
        n * d ≤ 2 * mckayWormaldTSwitchingResidual (idx j) := by
    intro j hj
    rcases hrect j hj with ⟨hres, hN⟩
    have hidx := hcoord j hj
    refine ⟨?_, ?_, hidx.le.trans hj, hres, hN⟩
    · dsimp [idx, mckayWormaldFixedRectangleClassIndex]
      simpa [Nat.min_eq_left hell] using hell
    · dsimp [idx, mckayWormaldFixedRectangleClassIndex]
      simpa [Nat.min_eq_left hdelta] using hdelta
  have hcard_idx : ∀ j ≤ T,
      0 < Fintype.card (mckayWormaldConfigurationClass (idx j)) := by
    intro j hj
    exact hcard j hj
  have hlower_idx : ∀ j < T,
      0 ≤ 1 - 2 * (kmax : ℝ) /
        (((d : ℝ) - 1) * ((d : ℝ) - 2) *
          (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)) := by
    intro j hj
    simpa [idx, kmax, smax] using hlower_factor j hj
  have hratio : ∀ m ≤ T,
      (∏ j ∈ Finset.range m, lowerExact j) ≤
          (Fintype.card (mckayWormaldConfigurationClass (idx m)) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ) ∧
        (Fintype.card (mckayWormaldConfigurationClass (idx m)) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ) ≤
          ∏ j ∈ Finset.range m, upperExact j := by
    intro m hm
    have hchain :=
      mckayWormaldTSwitching_class_ratio_chain_uniform_bounds
        (idx := idx) (t := m) (L := L) (D := D) (T := T) hd
        (fun j hj => hpred j (by omega))
        (fun j hj => htriple_pos j (by omega))
        (fun j hj => hcard_idx j (by omega))
        (fun j hj => hrect_idx j (by omega))
        (fun j hj => hlower_idx j (by omega))
    simpa [lowerExact, upperExact, idx, kmax, smax] using hchain
  have hresidual_floor : ∀ j ≤ T,
      rmin ≤ mckayWormaldTSwitchingResidual (idx j) := by
    intro j hj
    dsimp [rmin, idx, mckayWormaldFixedRectangleClassIndex,
      mckayWormaldFixedRectangleResidualFloor,
      mckayWormaldTSwitchingResidual]
    simp [Nat.min_eq_left hell, Nat.min_eq_left hdelta,
      Nat.min_eq_left hj]
    omega
  have hresidual_upper : ∀ j ≤ T,
      mckayWormaldTSwitchingResidual (idx j) ≤ n * d := by
    intro j hj
    dsimp [idx, mckayWormaldFixedRectangleClassIndex,
      mckayWormaldTSwitchingResidual]
    omega
  have hlower_pointwise : ∀ j < T, lowerUniform j ≤ lowerExact j := by
    intro j hj
    have hcoord_j := hcoord (j + 1) (by omega)
    have hR_floor := hresidual_floor (j + 1) (by omega)
    have hR_upper := hresidual_upper (j + 1) (by omega)
    have hRpos : 0 < mckayWormaldTSwitchingResidual (idx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) (hrect_idx (j + 1) (by omega)).2.2.2.1
    have hRreal : (0 : ℝ) <
        (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) := by
      exact_mod_cast hRpos
    have hjreal : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hcoord_real :
        ((idx (j + 1)).2.2.1 : ℝ) = ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcoord_j
    have hbase_nonneg : (0 : ℝ) ≤
        ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 := by positivity
    have hmain :
        lowerBase / ((j + 1 : ℕ) : ℝ) ≤
          ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
            (12 * ((idx (j + 1)).2.2.1 : ℝ) *
              (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)) := by
      rw [hcoord_real]
      have hden_floor : (0 : ℝ) <
          12 * ((j + 1 : ℕ) : ℝ) * ((n * d : ℕ) : ℝ) := by positivity
      have hden_actual : (0 : ℝ) <
          12 * ((j + 1 : ℕ) : ℝ) *
            (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) := by
        positivity
      have hden_order :
          12 * ((j + 1 : ℕ) : ℝ) *
              (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) ≤
            12 * ((j + 1 : ℕ) : ℝ) * ((n * d : ℕ) : ℝ) := by
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hR_upper)
          (by positivity)
      dsimp [lowerBase]
      calc
        (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
            (12 * ((n * d : ℕ) : ℝ))) /
            ((j + 1 : ℕ) : ℝ) =
          ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
            (12 * ((j + 1 : ℕ) : ℝ) * ((n * d : ℕ) : ℝ)) := by
              field_simp [ne_of_gt hnd_real, ne_of_gt hjreal]
        _ ≤ _ := by
          apply (div_le_div_iff₀ hden_floor hden_actual).2
          exact mul_le_mul_of_nonneg_left hden_order hbase_nonneg
    have hden_floor : (0 : ℝ) <
        ((d : ℝ) - 1) * ((d : ℝ) - 2) * (rmin : ℝ) :=
      mul_pos (mul_pos hd1 hd2) hrmin_real
    have hden_actual : (0 : ℝ) <
        ((d : ℝ) - 1) * ((d : ℝ) - 2) *
          (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) :=
      mul_pos (mul_pos hd1 hd2) hRreal
    have hden_order :
        ((d : ℝ) - 1) * ((d : ℝ) - 2) * (rmin : ℝ) ≤
          ((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) := by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hR_floor)
        (mul_nonneg (le_of_lt hd1) (le_of_lt hd2))
    have hq :
        2 * (kmax : ℝ) /
            (((d : ℝ) - 1) * ((d : ℝ) - 2) *
              (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)) ≤
          lowerError := by
      dsimp [lowerError]
      exact (div_le_div_iff₀ hden_actual hden_floor).2
        (mul_le_mul_of_nonneg_left hden_order (by positivity))
    have hcorr : 1 - lowerError ≤
        1 - 2 * (kmax : ℝ) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)) := by
      linarith
    have hmain_nonneg : (0 : ℝ) ≤
        ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
          (12 * ((idx (j + 1)).2.2.1 : ℝ) *
            (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)) := by
      positivity
    have hcorr_nonneg : 0 ≤ 1 - lowerError := by
      dsimp [lowerError]
      exact hlower_correction
    dsimp [lowerUniform, lowerExact]
    calc
      lowerBase / ((j + 1 : ℕ) : ℝ) * (1 - lowerError) ≤
          (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
            (12 * ((idx (j + 1)).2.2.1 : ℝ) *
              (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ))) *
            (1 - lowerError) :=
        mul_le_mul_of_nonneg_right hmain hcorr_nonneg
      _ ≤ (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
            (12 * ((idx (j + 1)).2.2.1 : ℝ) *
              (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ))) *
            (1 - 2 * (kmax : ℝ) /
              (((d : ℝ) - 1) * ((d : ℝ) - 2) *
                (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ))) :=
        mul_le_mul_of_nonneg_left hcorr hmain_nonneg
  have hupper_pointwise : ∀ j < T, upperExact j ≤ upperUniform j := by
    intro j hj
    have hcoord_j := hcoord (j + 1) (by omega)
    have hR_floor := hresidual_floor (j + 1) (by omega)
    have hRpos : 0 < mckayWormaldTSwitchingResidual (idx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) (hrect_idx (j + 1) (by omega)).2.2.2.1
    have hRreal : (0 : ℝ) <
        (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) := by
      exact_mod_cast hRpos
    have hjreal : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hcoord_real :
        ((idx (j + 1)).2.2.1 : ℝ) = ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcoord_j
    have hbase_nonneg : (0 : ℝ) ≤
        ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 := by positivity
    have hmain :
        ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
            (12 * ((idx (j + 1)).2.2.1 : ℝ) *
              (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)) ≤
          upperBase / ((j + 1 : ℕ) : ℝ) := by
      rw [hcoord_real]
      have hden_floor : (0 : ℝ) <
          12 * ((j + 1 : ℕ) : ℝ) * (rmin : ℝ) := by positivity
      have hden_actual : (0 : ℝ) <
          12 * ((j + 1 : ℕ) : ℝ) *
            (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) := by
        positivity
      have hden_order :
          12 * ((j + 1 : ℕ) : ℝ) * (rmin : ℝ) ≤
            12 * ((j + 1 : ℕ) : ℝ) *
              (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) := by
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hR_floor)
          (by positivity)
      dsimp [upperBase]
      calc
        ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
            (12 * ((j + 1 : ℕ) : ℝ) *
              (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)) ≤
          ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
            (12 * ((j + 1 : ℕ) : ℝ) * (rmin : ℝ)) := by
              apply (div_le_div_iff₀ hden_actual hden_floor).2
              exact mul_le_mul_of_nonneg_left hden_order hbase_nonneg
        _ = _ := by
              field_simp [ne_of_gt hrmin_real, ne_of_gt hjreal]
    have hfrac :=
      mckayWormald_fractional_correction_le_of_residual_floor
        (a := ((2 * smax +
          mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ))
        (b := (smax ^ 2 : ℝ))
        (c := (mckayWormaldTSwitchingCollisionCoefficient d : ℝ))
        (r := (rmin : ℝ))
        (R := (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ))
        (by positivity) (by positivity) hrmin_real
        (by exact_mod_cast hC) (by exact_mod_cast hR_floor)
    have hfrac' :
        (((2 * smax + mckayWormaldTSwitchingCollisionCoefficient d) *
            mckayWormaldTSwitchingResidual (idx (j + 1)) +
            smax ^ 2 : ℕ) : ℝ) /
            ((mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) *
              ((mckayWormaldTSwitchingResidual (idx (j + 1)) -
                mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ)) ≤
          upperError := by
      dsimp [upperError]
      rw [show ((rmin - mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ) =
          (rmin : ℝ) -
            (mckayWormaldTSwitchingCollisionCoefficient d : ℝ) by
        rw [Nat.cast_sub (Nat.le_of_lt hC)] ]
      rw [show ((mckayWormaldTSwitchingResidual (idx (j + 1)) -
          mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ) =
          (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) -
            (mckayWormaldTSwitchingCollisionCoefficient d : ℝ) by
        rw [Nat.cast_sub (Nat.le_of_lt
          (hrect_idx (j + 1) (by omega)).2.2.2.1)] ]
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hfrac
    have hcorr :
        1 + (((2 * smax + mckayWormaldTSwitchingCollisionCoefficient d) *
            mckayWormaldTSwitchingResidual (idx (j + 1)) +
            smax ^ 2 : ℕ) : ℝ) /
            ((mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) *
              ((mckayWormaldTSwitchingResidual (idx (j + 1)) -
                mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ)) ≤
          1 + upperError := by linarith
    have hmain_nonneg : (0 : ℝ) ≤
        ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
          (12 * ((idx (j + 1)).2.2.1 : ℝ) *
            (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)) := by
      positivity
    have hupper_error_nonneg : 0 ≤ upperError := by
      dsimp [upperError]
      positivity
    dsimp [upperExact, upperUniform]
    calc
      _ ≤
          (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
            (12 * ((idx (j + 1)).2.2.1 : ℝ) *
              (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ))) *
            (1 + upperError) :=
        mul_le_mul_of_nonneg_left hcorr hmain_nonneg
      _ ≤ upperBase / ((j + 1 : ℕ) : ℝ) * (1 + upperError) :=
        mul_le_mul_of_nonneg_right hmain
          (by linarith [hupper_error_nonneg])
  have hlower_uniform_nonneg : ∀ j, 0 ≤ lowerUniform j := by
    intro j
    dsimp [lowerUniform]
    exact mul_nonneg (by positivity) hlower_correction
  have hupper_exact_nonneg : ∀ j < T, 0 ≤ upperExact j := by
    intro j hj
    dsimp [upperExact]
    have hR : 0 < mckayWormaldTSwitchingResidual (idx (j + 1)) := by
      exact lt_of_le_of_lt (Nat.zero_le _)
        (hrect_idx (j + 1) (by omega)).2.2.2.1
    have hRC : 0 <
        mckayWormaldTSwitchingResidual (idx (j + 1)) -
          mckayWormaldTSwitchingCollisionCoefficient d :=
      Nat.sub_pos_of_lt (hrect_idx (j + 1) (by omega)).2.2.2.1
    have hRreal : (0 : ℝ) <
        (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) := by
      exact_mod_cast hR
    have hRCreal : (0 : ℝ) <
        ((mckayWormaldTSwitchingResidual (idx (j + 1)) -
          mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ) := by
      exact_mod_cast hRC
    positivity
  have hprod_lower : ∀ m ≤ T,
      (∏ j ∈ Finset.range m, lowerUniform j) ≤
        ∏ j ∈ Finset.range m, lowerExact j := by
    intro m hm
    apply Finset.prod_le_prod₀
    · intro j hj
      exact hlower_uniform_nonneg j
    · intro j hj
      have hjm : j < m := Finset.mem_range.mp hj
      exact hlower_pointwise j (by omega)
  have hprod_upper : ∀ m ≤ T,
      (∏ j ∈ Finset.range m, upperExact j) ≤
        ∏ j ∈ Finset.range m, upperUniform j := by
    intro m hm
    apply Finset.prod_le_prod₀
    · intro j hj
      have hjm : j < m := Finset.mem_range.mp hj
      exact hupper_exact_nonneg j (by omega)
    · intro j hj
      have hjm : j < m := Finset.mem_range.mp hj
      exact hupper_pointwise j (by omega)
  have hsum_lower :
      (∑ m ∈ Finset.range (T + 1), ∏ j ∈ Finset.range m, lowerUniform j) ≤
        ∑ m ∈ Finset.range (T + 1),
          (Fintype.card (mckayWormaldConfigurationClass (idx m)) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ) := by
    apply Finset.sum_le_sum
    intro m hm
    have hm_lt : m < T + 1 := Finset.mem_range.mp hm
    have hm' : m ≤ T := by omega
    exact (hprod_lower m hm').trans (hratio m hm').1
  have hsum_upper :
      (∑ m ∈ Finset.range (T + 1),
          (Fintype.card (mckayWormaldConfigurationClass (idx m)) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ)) ≤
        ∑ m ∈ Finset.range (T + 1), ∏ j ∈ Finset.range m, upperUniform j := by
    apply Finset.sum_le_sum
    intro m hm
    have hm_lt : m < T + 1 := Finset.mem_range.mp hm
    have hm' : m ≤ T := by omega
    exact (hratio m hm').2.trans (hprod_upper m hm')

  have hfactor_lower : ∀ m,
      (∏ j ∈ Finset.range m, lowerUniform j) =
        lowerBase ^ m / (Nat.factorial m : ℝ) *
          ∏ j ∈ Finset.range m, (1 - lowerError) := by
    intro m
    simpa [lowerUniform] using
      (mckayWormald_prod_const_div_succ_mul
        lowerBase (fun _ => 1 - lowerError) m)
  have hfactor_upper : ∀ m,
      (∏ j ∈ Finset.range m, upperUniform j) =
        upperBase ^ m / (Nat.factorial m : ℝ) *
          ∏ j ∈ Finset.range m, (1 + upperError) := by
    intro m
    simpa [upperUniform] using
      (mckayWormald_prod_const_div_succ_mul
        upperBase (fun _ => 1 + upperError) m)
  have hlower_series :=
    mckayWormald_factorial_series_sum_ge_factor_mul_sum
      lowerBase T (fun _ => 1 - lowerError) (fun _ => lowerError)
      (by
        dsimp [lowerBase]
        positivity)
      (fun _ => by
        dsimp [lowerError]
        positivity)
      (fun _ => by
        have hcorrection : 0 ≤ 1 - lowerError := by
          dsimp [lowerError]
          exact hlower_correction
        exact sub_nonneg.mp hcorrection)
      (fun _ => by rfl)
  have hseries_lower :
      (1 - (∑ j ∈ Finset.range T, lowerError)) *
          (∑ m ∈ Finset.range (T + 1),
            lowerBase ^ m / (Nat.factorial m : ℝ)) ≤
        ∑ m ∈ Finset.range (T + 1),
          ∏ j ∈ Finset.range m, lowerUniform j := by
    calc
      _ ≤ ∑ m ∈ Finset.range (T + 1),
          lowerBase ^ m / (Nat.factorial m : ℝ) *
            ∏ j ∈ Finset.range m, (1 - lowerError) := hlower_series
      _ = _ := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [hfactor_lower m]
  have hseries_upper :
      ∑ m ∈ Finset.range (T + 1),
          ∏ j ∈ Finset.range m, upperUniform j ≤
        Real.exp (upperBase * (1 + upperError)) := by
    calc
      _ = ∑ m ∈ Finset.range (T + 1),
          upperBase ^ m / (Nat.factorial m : ℝ) *
            ∏ j ∈ Finset.range m, (1 + upperError) := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [hfactor_upper m]
      _ ≤ _ :=
        mckayWormald_factorial_series_sum_le_exp_mul_one_add
          upperBase upperError T
          (by
            dsimp [upperBase]
            positivity)
          (by
            dsimp [upperError]
            positivity)
  have hlowerBase_eq :
      lowerBase = mckayWormaldTripleMainScale n d := by
    rfl
  have hupperBase_eq :
      upperBase =
        ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
          (12 * (mckayWormaldFixedRectangleResidualFloor n d L D T : ℝ)) := by
    rfl
  have hlowerError_eq :
      lowerError =
        mckayWormaldFixedRectangleTripleLowerCorrection n d L D T := by
    rfl
  have hupperError_eq :
      upperError =
        mckayWormaldFixedRectangleTripleUpperCorrection n d L D T := by
    rfl
  constructor
  · have h := hseries_lower.trans hsum_lower
    simpa [idx, hlowerBase_eq, hlowerError_eq] using h
  · have h := hsum_upper.trans hseries_upper
    simpa [idx, hupperBase_eq, hupperError_eq, mul_add] using h

set_option maxHeartbeats 9600000 in
/-- A sharper lower bound for the `t`-sum: each term of the truncated exponential series is
multiplied by `(1 - c_low)^t` rather than all terms by `1 - T·c_low`, so the `t = 0` term keeps its
exact value `1`. -/
theorem mckayWormald_fixedRectangle_t_class_ratio_sum_ge_factorial_with_inner_correction
    {n d L D T ell delta : ℕ}
    (hd : 3 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hell : ell ≤ L)
    (hdelta : delta ≤ D)
    (hcard : ∀ j ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j)))
    (hrect : ∀ j ≤ T,
      mckayWormaldTSwitchingCollisionCoefficient d <
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j) ∧
        n * d ≤
          2 * mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j))
    (hC : mckayWormaldTSwitchingCollisionCoefficient d <
      mckayWormaldFixedRectangleResidualFloor n d L D T)
    (hlower_factor : ∀ j < T,
      0 ≤ 1 -
        2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
          16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                ell delta (j + 1)) : ℝ)))
    (hlower_correction :
      0 ≤ 1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T) :
    (∑ t ∈ Finset.range (T + 1),
      (mckayWormaldTripleMainScale n d) ^ t /
          (Nat.factorial t : ℝ) *
        (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T) ^ t) ≤
      ∑ t ∈ Finset.range (T + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta 0)) : ℝ) := by
  let idx : ℕ → mckayWormaldClassIndex n d := fun j =>
    mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j
  let smax : ℕ := 2 * L + 4 * D + 6 * T
  let kmax : ℕ := 6 * smax * d ^ 2 + 16 * d ^ 3 + 4 * d ^ 4
  let rmin : ℕ := mckayWormaldFixedRectangleResidualFloor n d L D T
  let lowerError : ℝ :=
    2 * (kmax : ℝ) /
      (((d : ℝ) - 1) * ((d : ℝ) - 2) * (rmin : ℝ))
  let lowerExact : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
        (12 * ((idx (j + 1)).2.2.1 : ℝ) *
          (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)) *
      (1 - 2 * (kmax : ℝ) /
        (((d : ℝ) - 1) * ((d : ℝ) - 2) *
          (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)))
  let lowerUniform : ℕ → ℝ := fun j =>
    mckayWormaldTripleMainScale n d / ((j + 1 : ℕ) : ℝ) *
      (1 - lowerError)
  have hrmin_pos : 0 < rmin := by
    have hC' := hC
    dsimp [rmin] at hC' ⊢
    exact lt_of_le_of_lt (Nat.zero_le _) hC'
  have hnd : 0 < n * d := by
    have hrmin_le : rmin ≤ n * d := by
      dsimp [rmin, mckayWormaldFixedRectangleResidualFloor]
      omega
    have hdpos : 0 < d := by omega
    omega
  have hnd_real : (0 : ℝ) < ((n * d : ℕ) : ℝ) := by
    exact_mod_cast hnd
  have hcoord : ∀ j ≤ T, (idx j).2.2.1 = j := by
    intro j hj
    dsimp [idx, mckayWormaldFixedRectangleClassIndex]
    simp [Nat.min_eq_left hj]
  have hpred : ∀ j < T,
      mckayWormaldClassIndexTriplePred (idx (j + 1)) = idx j := by
    intro j hj
    dsimp [idx]
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldClassIndexTriplePred,
        mckayWormaldFixedRectangleClassIndex]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldClassIndexTriplePred,
          mckayWormaldFixedRectangleClassIndex]
      · apply Fin.ext
        simp [mckayWormaldClassIndexTriplePred,
          mckayWormaldFixedRectangleClassIndex,
          Nat.min_eq_left (show j + 1 ≤ T by omega),
          Nat.min_eq_left (show j ≤ T by omega)]
  have htriple_pos : ∀ j < T, 0 < (idx (j + 1)).2.2.1 := by
    intro j hj
    rw [hcoord (j + 1) (by omega)]
    omega
  have hrect_idx : ∀ j ≤ T,
      (idx j).1.1 ≤ L ∧
        (idx j).2.1.1 ≤ D ∧
        (idx j).2.2.1 ≤ T ∧
        mckayWormaldTSwitchingCollisionCoefficient d <
          mckayWormaldTSwitchingResidual (idx j) ∧
        n * d ≤ 2 * mckayWormaldTSwitchingResidual (idx j) := by
    intro j hj
    rcases hrect j hj with ⟨hres, hN⟩
    have hidx := hcoord j hj
    refine ⟨?_, ?_, hidx.le.trans hj, hres, hN⟩
    · dsimp [idx, mckayWormaldFixedRectangleClassIndex]
      simpa [Nat.min_eq_left hell] using hell
    · dsimp [idx, mckayWormaldFixedRectangleClassIndex]
      simpa [Nat.min_eq_left hdelta] using hdelta
  have hcard_idx : ∀ j ≤ T,
      0 < Fintype.card (mckayWormaldConfigurationClass (idx j)) := by
    intro j hj
    exact hcard j hj
  have hlower_idx : ∀ j < T,
      0 ≤ 1 - 2 * (kmax : ℝ) /
        (((d : ℝ) - 1) * ((d : ℝ) - 2) *
          (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)) := by
    intro j hj
    simpa [idx, kmax, smax] using hlower_factor j hj
  have hratio : ∀ m ≤ T,
      (∏ j ∈ Finset.range m, lowerExact j) ≤
          (Fintype.card (mckayWormaldConfigurationClass (idx m)) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ) := by
    intro m hm
    have hchain :=
      mckayWormaldTSwitching_class_ratio_chain_uniform_bounds
        (idx := idx) (t := m) (L := L) (D := D) (T := T) hd
        (fun j hj => hpred j (by omega))
        (fun j hj => htriple_pos j (by omega))
        (fun j hj => hcard_idx j (by omega))
        (fun j hj => hrect_idx j (by omega))
        (fun j hj => hlower_idx j (by omega))
    simpa [lowerExact, idx, kmax, smax] using hchain.1
  have hresidual_floor : ∀ j ≤ T,
      rmin ≤ mckayWormaldTSwitchingResidual (idx j) := by
    intro j hj
    dsimp [rmin, idx, mckayWormaldFixedRectangleClassIndex,
      mckayWormaldFixedRectangleResidualFloor,
      mckayWormaldTSwitchingResidual]
    simp [Nat.min_eq_left hell, Nat.min_eq_left hdelta,
      Nat.min_eq_left hj]
    omega
  have hresidual_upper : ∀ j ≤ T,
      mckayWormaldTSwitchingResidual (idx j) ≤ n * d := by
    intro j hj
    dsimp [idx, mckayWormaldFixedRectangleClassIndex,
      mckayWormaldTSwitchingResidual]
    omega
  have hlower_pointwise : ∀ j < T, lowerUniform j ≤ lowerExact j := by
    intro j hj
    have hcoord_j := hcoord (j + 1) (by omega)
    have hR_floor := hresidual_floor (j + 1) (by omega)
    have hR_upper := hresidual_upper (j + 1) (by omega)
    have hRpos : 0 < mckayWormaldTSwitchingResidual (idx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) (hrect_idx (j + 1) (by omega)).2.2.2.1
    have hRreal : (0 : ℝ) <
        (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) := by
      exact_mod_cast hRpos
    have hjreal : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hcoord_real :
        ((idx (j + 1)).2.2.1 : ℝ) = ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcoord_j
    have hbase_nonneg : (0 : ℝ) ≤
        ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 := by positivity
    have hmain :
        mckayWormaldTripleMainScale n d / ((j + 1 : ℕ) : ℝ) ≤
          ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
            (12 * ((idx (j + 1)).2.2.1 : ℝ) *
              (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)) := by
      rw [hcoord_real]
      have hden_floor : (0 : ℝ) <
          12 * ((j + 1 : ℕ) : ℝ) * ((n * d : ℕ) : ℝ) := by positivity
      have hden_actual : (0 : ℝ) <
          12 * ((j + 1 : ℕ) : ℝ) *
            (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) := by
        positivity
      have hden_order :
          12 * ((j + 1 : ℕ) : ℝ) *
              (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) ≤
            12 * ((j + 1 : ℕ) : ℝ) * ((n * d : ℕ) : ℝ) := by
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hR_upper)
          (by positivity)
      dsimp [mckayWormaldTripleMainScale]
      calc
        (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
            (12 * ((n * d : ℕ) : ℝ))) /
            ((j + 1 : ℕ) : ℝ) =
          ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
            (12 * ((j + 1 : ℕ) : ℝ) * ((n * d : ℕ) : ℝ)) := by
              field_simp [ne_of_gt hnd_real, ne_of_gt hjreal]
        _ ≤ _ := by
          apply (div_le_div_iff₀ hden_floor hden_actual).2
          exact mul_le_mul_of_nonneg_left hden_order hbase_nonneg
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
      have hdreal : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by
      have hdreal : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hrmin_real : (0 : ℝ) < (rmin : ℝ) := by
      exact_mod_cast hrmin_pos
    have hden_floor : (0 : ℝ) <
        ((d : ℝ) - 1) * ((d : ℝ) - 2) * (rmin : ℝ) :=
      mul_pos (mul_pos hd1 hd2) hrmin_real
    have hden_actual : (0 : ℝ) <
        ((d : ℝ) - 1) * ((d : ℝ) - 2) *
          (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) :=
      mul_pos (mul_pos hd1 hd2) hRreal
    have hden_order :
        ((d : ℝ) - 1) * ((d : ℝ) - 2) * (rmin : ℝ) ≤
          ((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) := by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hR_floor)
        (mul_nonneg (le_of_lt hd1) (le_of_lt hd2))
    have hq :
        2 * (kmax : ℝ) /
            (((d : ℝ) - 1) * ((d : ℝ) - 2) *
              (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)) ≤
          lowerError := by
      dsimp [lowerError]
      exact (div_le_div_iff₀ hden_actual hden_floor).2
        (mul_le_mul_of_nonneg_left hden_order (by positivity))
    have hcorr : 1 - lowerError ≤
        1 - 2 * (kmax : ℝ) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)) := by
      linarith
    have hmain_nonneg : (0 : ℝ) ≤
        ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
          (12 * ((idx (j + 1)).2.2.1 : ℝ) *
            (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)) := by
      positivity
    have hcorr_nonneg : 0 ≤ 1 - lowerError := by
      dsimp [lowerError]
      exact hlower_correction
    dsimp [lowerUniform, lowerExact]
    calc
      mckayWormaldTripleMainScale n d / ((j + 1 : ℕ) : ℝ) *
            (1 - lowerError) ≤
          (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
            (12 * ((idx (j + 1)).2.2.1 : ℝ) *
              (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ))) *
            (1 - lowerError) :=
        mul_le_mul_of_nonneg_right hmain hcorr_nonneg
      _ ≤ (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
            (12 * ((idx (j + 1)).2.2.1 : ℝ) *
              (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ))) *
            (1 - 2 * (kmax : ℝ) /
              (((d : ℝ) - 1) * ((d : ℝ) - 2) *
                (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ))) :=
        mul_le_mul_of_nonneg_left hcorr hmain_nonneg
  have hprod_lower : ∀ m ≤ T,
      (∏ j ∈ Finset.range m, lowerUniform j) ≤
        ∏ j ∈ Finset.range m, lowerExact j := by
    intro m hm
    apply Finset.prod_le_prod₀
    · intro j hj
      have hjm : j < m := Finset.mem_range.mp hj
      dsimp [lowerUniform]
      apply mul_nonneg
      · dsimp [mckayWormaldTripleMainScale]
        positivity
      · dsimp [lowerError]
        exact hlower_correction
    · intro j hj
      have hjm : j < m := Finset.mem_range.mp hj
      exact hlower_pointwise j (by omega)
  have hsum_lower :
      (∑ m ∈ Finset.range (T + 1), ∏ j ∈ Finset.range m, lowerUniform j) ≤
        ∑ m ∈ Finset.range (T + 1),
          (Fintype.card (mckayWormaldConfigurationClass (idx m)) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ) := by
    apply Finset.sum_le_sum
    intro m hm
    have hm' : m ≤ T := by
      have := Finset.mem_range.mp hm
      omega
    exact (hprod_lower m hm').trans (hratio m hm')
  have hfactor : ∀ m,
      (∏ j ∈ Finset.range m, lowerUniform j) =
        (mckayWormaldTripleMainScale n d) ^ m /
            (Nat.factorial m : ℝ) *
          (1 - lowerError) ^ m := by
    intro m
    simpa [lowerUniform] using
      (mckayWormald_prod_const_div_succ_mul
        (mckayWormaldTripleMainScale n d)
        (fun _ => 1 - lowerError) m)
  have hlowerError_eq : lowerError =
      mckayWormaldFixedRectangleTripleLowerCorrection n d L D T := by
    rfl
  calc
    (∑ t ∈ Finset.range (T + 1),
      (mckayWormaldTripleMainScale n d) ^ t /
          (Nat.factorial t : ℝ) *
        (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T) ^ t) =
      ∑ m ∈ Finset.range (T + 1), ∏ j ∈ Finset.range m, lowerUniform j := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [hfactor m]
        rw [hlowerError_eq]
    _ ≤ _ := by
      simpa [idx] using hsum_lower

set_option maxHeartbeats 2400000 in
/-- The lower bound of
`mckayWormald_fixedRectangle_t_class_ratio_sum_ge_factorial_with_inner_correction` evaluated by
the factorial tail estimate: with `a = main scale · (1 - c_low)` and `a / (T + 2) ≤ 1/2`, the
`t`-sum is at least `exp a - 2 a^(T+1) / (T+1)!`. -/
theorem mckayWormald_fixedRectangle_t_class_ratio_sum_ge_exp_inner_correction_sub_tail
    {n d L D T ell delta : ℕ}
    (hd : 3 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hell : ell ≤ L)
    (hdelta : delta ≤ D)
    (hcard : ∀ j ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j)))
    (hrect : ∀ j ≤ T,
      mckayWormaldTSwitchingCollisionCoefficient d <
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j) ∧
        n * d ≤
          2 * mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j))
    (hC : mckayWormaldTSwitchingCollisionCoefficient d <
      mckayWormaldFixedRectangleResidualFloor n d L D T)
    (hlower_factor : ∀ j < T,
      0 ≤ 1 -
        2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
          16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                ell delta (j + 1)) : ℝ)))
    (hlower_correction :
      0 ≤ 1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)
    (hscale :
      (mckayWormaldTripleMainScale n d *
        (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) /
          ((T + 2 : ℕ) : ℝ) ≤ 1 / 2) :
    Real.exp (mckayWormaldTripleMainScale n d *
        (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) -
        2 * (mckayWormaldTripleMainScale n d *
          (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) ^
            (T + 1) /
          (Nat.factorial (T + 1) : ℝ) ≤
      ∑ t ∈ Finset.range (T + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta 0)) : ℝ) := by
  have hbase_nonneg : 0 ≤ mckayWormaldTripleMainScale n d := by
    dsimp [mckayWormaldTripleMainScale]
    positivity
  have hcorrected_nonneg : 0 ≤
      mckayWormaldTripleMainScale n d *
        (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T) :=
    mul_nonneg hbase_nonneg hlower_correction
  have hpartial :=
    mckayWormald_factorial_partial_sum_ge_exp_sub_tail
      (mckayWormaldTripleMainScale n d *
        (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T))
      T hcorrected_nonneg hscale
  have hfinite :=
    mckayWormald_fixedRectangle_t_class_ratio_sum_ge_factorial_with_inner_correction
      hd hL hD hT hell hdelta hcard hrect hC hlower_factor hlower_correction
  calc
    Real.exp (mckayWormaldTripleMainScale n d *
        (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) -
        2 * (mckayWormaldTripleMainScale n d *
          (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) ^
            (T + 1) /
          (Nat.factorial (T + 1) : ℝ) ≤
      ∑ t ∈ Finset.range (T + 1),
        (mckayWormaldTripleMainScale n d *
          (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) ^ t /
          (Nat.factorial t : ℝ) := hpartial
    _ = ∑ t ∈ Finset.range (T + 1),
        (mckayWormaldTripleMainScale n d) ^ t /
            (Nat.factorial t : ℝ) *
          (1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T) ^ t := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [mul_pow]
      ring
    _ ≤ _ := hfinite

set_option maxHeartbeats 2400000 in
/-- Upper bound for the `t`-sum at fixed `(ell, delta)` by `exp` of the main scale plus the
explicit rate error `mckayWormaldFixedRectangleTripleUpperRateError`. -/
theorem mckayWormald_fixedRectangle_t_class_ratio_sum_le_exp_main_add_rate
    {n d L D T ell delta : ℕ}
    (hd : 3 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hell : ell ≤ L)
    (hdelta : delta ≤ D)
    (hcard : ∀ j ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j)))
    (hrect : ∀ j ≤ T,
      mckayWormaldTSwitchingCollisionCoefficient d <
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j) ∧
        n * d ≤
          2 * mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j))
    (hC : mckayWormaldTSwitchingCollisionCoefficient d <
      mckayWormaldFixedRectangleResidualFloor n d L D T)
    (hlower_factor : ∀ j < T,
      0 ≤ 1 -
        2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
          16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                ell delta (j + 1)) : ℝ)))
    (hlower_correction :
      0 ≤ 1 -
        mckayWormaldFixedRectangleTripleLowerCorrection n d L D T) :
    (∑ t ∈ Finset.range (T + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta 0)) : ℝ)) ≤
      Real.exp
        (mckayWormaldTripleMainScale n d +
          mckayWormaldFixedRectangleTripleUpperRateError n d L D T) := by
  have hfloor_pos :
      0 < mckayWormaldFixedRectangleResidualFloor n d L D T := by
    exact lt_of_le_of_lt (Nat.zero_le _) hC
  have hnd : 0 < n * d := by
    dsimp [mckayWormaldFixedRectangleResidualFloor] at hfloor_pos
    omega
  have hfloor_real :
      (mckayWormaldFixedRectangleResidualFloor n d L D T : ℝ) +
          ((2 * L + 4 * D + 6 * T : ℕ) : ℝ) =
        ((n * d : ℕ) : ℝ) := by
    have hsum : 2 * L + 4 * D + 6 * T ≤ n * d := by
      dsimp [mckayWormaldFixedRectangleResidualFloor] at hfloor_pos
      omega
    have hfloor_eq :
        mckayWormaldFixedRectangleResidualFloor n d L D T =
          n * d - (2 * L + 4 * D + 6 * T) := by
      dsimp [mckayWormaldFixedRectangleResidualFloor]
      omega
    rw [hfloor_eq]
    exact_mod_cast (Nat.sub_add_cancel hsum)
  have hfinite :=
    mckayWormald_fixedRectangle_t_class_ratio_sum_bounds
      hd hL hD hT hell hdelta hcard hrect hC hlower_factor hlower_correction
  have hidentity :
      (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
        (12 * (mckayWormaldFixedRectangleResidualFloor n d L D T : ℝ))) *
          (1 + mckayWormaldFixedRectangleTripleUpperCorrection n d L D T) =
        mckayWormaldTripleMainScale n d +
          mckayWormaldFixedRectangleTripleUpperRateError n d L D T := by
    have hfloor_real_pos : (0 : ℝ) <
        (mckayWormaldFixedRectangleResidualFloor n d L D T : ℝ) := by
      exact_mod_cast hfloor_pos
    have hnd_real : (0 : ℝ) < ((n * d : ℕ) : ℝ) := by
      exact_mod_cast hnd
    have hRC : 0 <
        mckayWormaldFixedRectangleResidualFloor n d L D T -
          mckayWormaldTSwitchingCollisionCoefficient d :=
      Nat.sub_pos_of_lt hC
    have hRC_real : (0 : ℝ) <
        ((mckayWormaldFixedRectangleResidualFloor n d L D T -
          mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ) := by
      exact_mod_cast hRC
    dsimp [mckayWormaldTripleMainScale,
      mckayWormaldFixedRectangleTripleUpperRateError,
      mckayWormaldFixedRectangleTripleUpperCorrection]
    rw [show ((mckayWormaldFixedRectangleResidualFloor n d L D T -
        mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ) =
          (mckayWormaldFixedRectangleResidualFloor n d L D T : ℝ) -
            (mckayWormaldTSwitchingCollisionCoefficient d : ℝ) by
      rw [Nat.cast_sub (Nat.le_of_lt hC)]]
    rw [← hfloor_real]
    push_cast
    field_simp [ne_of_gt hfloor_real_pos, ne_of_gt hnd_real, ne_of_gt hRC_real]
    ring
  rw [← hidentity]
  exact hfinite.2

set_option maxHeartbeats 3600000 in
/-- The upper bound of Equation (4) at fixed `delta`: summing first over `t` and then over the
loop count `ell ≤ L`, the sum of `|C_(ell, delta, t)| / |C_(0, delta, 0)|` is at most
`exp (main scale + rate error)` times `exp ((d - 1) / 2)` times an explicit loop correction
factor. -/
theorem mckayWormald_fixedRectangle_ell_t_class_ratio_sum_le_exp_main_add_rate
    {n d L D T delta : ℕ}
    (hd : 3 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hdelta : delta ≤ D)
    (hcard : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)))
    (hrect : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        mckayWormaldDSwitchingCollisionCoefficient d <
          mckayWormaldDSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldDSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        2 * mckayWormaldDSwitchingCollisionCoefficient d ≤
          mckayWormaldDSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        mckayWormaldTSwitchingCollisionCoefficient d <
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))
    (hC : mckayWormaldTSwitchingCollisionCoefficient d <
      mckayWormaldFixedRectangleResidualFloor n d L D T)
    (hlower_factor : ∀ a ≤ L, ∀ j < T,
      0 ≤ 1 -
        2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
          16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                a delta (j + 1)) : ℝ)))
    (hlower_correction :
      0 ≤ 1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)
    (hlower_loop : ∀ j < L,
      0 ≤ 1 -
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
          (mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT
              (j + 1) delta 0) : ℝ)) :
    (∑ ell ∈ Finset.range (L + 1),
      ∑ t ∈ Finset.range (T + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ)) ≤
      Real.exp
          (mckayWormaldTripleMainScale n d +
            mckayWormaldFixedRectangleTripleUpperRateError n d L D T) *
        (Real.exp (((d : ℝ) - 1) / 2) *
          Real.exp ((L : ℝ) *
            (2 * (((2 * L + 4 * D +
              mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
              ((n * d - 2 * L - 4 * D : ℕ) : ℝ)))) := by
  let card : ℕ → ℕ → ℝ := fun a t =>
    (Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT a delta t)) : ℝ)
  let tExp : ℝ := Real.exp
    (mckayWormaldTripleMainScale n d +
      mckayWormaldFixedRectangleTripleUpperRateError n d L D T)
  change (∑ ell ∈ Finset.range (L + 1),
      ∑ t ∈ Finset.range (T + 1), card ell t / card 0 0) ≤
    tExp *
      (Real.exp (((d : ℝ) - 1) / 2) *
        Real.exp ((L : ℝ) *
          (2 * (((2 * L + 4 * D +
            mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
            ((n * d - 2 * L - 4 * D : ℕ) : ℝ))))
  let loopIdx : ℕ → mckayWormaldClassIndex n d := fun j =>
    mckayWormaldFixedRectangleClassIndex hL hD hT j delta 0
  have hd₂ : 2 ≤ d := by omega
  have hRmin : 0 < n * d - 2 * L - 4 * D := by
    dsimp [mckayWormaldFixedRectangleResidualFloor] at hC
    omega
  have hloop_pred : ∀ j < L,
      mckayWormaldClassIndexPred (loopIdx (j + 1)) = loopIdx j := by
    intro j hj
    dsimp [loopIdx]
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldClassIndexPred,
        mckayWormaldFixedRectangleClassIndex,
        Nat.min_eq_left (show j + 1 ≤ L by omega),
        Nat.min_eq_left (show j ≤ L by omega)]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldClassIndexPred,
          mckayWormaldFixedRectangleClassIndex]
      · apply Fin.ext
        simp [mckayWormaldClassIndexPred,
          mckayWormaldFixedRectangleClassIndex]
  have hloop_pos : ∀ j < L, 0 < (loopIdx (j + 1)).1.1 := by
    intro j hj
    dsimp [loopIdx]
    simp [mckayWormaldFixedRectangleClassIndex,
      Nat.min_eq_left (show j + 1 ≤ L by omega)]
  have hloop_zero : ∀ j ≤ L, (loopIdx j).2.2.1 = 0 := by
    intro j hj
    simp [loopIdx, mckayWormaldFixedRectangleClassIndex]
  have hloop_card : ∀ j ≤ L,
      0 < Fintype.card (mckayWormaldConfigurationClass (loopIdx j)) := by
    intro j hj
    simpa [loopIdx] using hcard j hj delta hdelta 0 (by omega)
  have hloop_rect : ∀ j ≤ L,
      (loopIdx j).1.1 ≤ L ∧
        (loopIdx j).2.1.1 ≤ D ∧
        mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual (loopIdx j) ∧
        n * d ≤ 2 * mckayWormaldLSwitchingResidual (loopIdx j) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual (loopIdx j) := by
    intro j hj
    rcases hrect j hj delta hdelta 0 (by omega) with
      ⟨hLres, hLN, hLcap, hDres, hDN, hDcap, hTres, hTN⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp [loopIdx, mckayWormaldFixedRectangleClassIndex]
      simpa [Nat.min_eq_left hj] using hj
    · dsimp [loopIdx, mckayWormaldFixedRectangleClassIndex]
      simpa [Nat.min_eq_left hdelta] using hdelta
    · simpa [loopIdx] using hLres
    · simpa [loopIdx] using hLN
    · simpa [loopIdx] using hLcap
  have hloop_coord : ∀ j ≤ L, (loopIdx j).1.1 = j := by
    intro j hj
    dsimp [loopIdx, mckayWormaldFixedRectangleClassIndex]
    simp [Nat.min_eq_left hj]
  have hloop_lower : ∀ j < L,
      0 ≤ 1 -
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
          (mckayWormaldLSwitchingResidual (loopIdx (j + 1)) : ℝ) := by
    intro j hj
    simpa [loopIdx] using hlower_loop j hj
  have hloop :=
    mckayWormaldLSwitching_class_ratio_sum_le_exp_uniform_correction
      (idx := loopIdx) (hd := hd₂) (hpred := hloop_pred)
      (hloop_pos := hloop_pos) (hzero := hloop_zero)
      (hcard := hloop_card) (hrect := hloop_rect)
      (hlower_factor := hloop_lower) (hcoord := hloop_coord)
      (hRmin := hRmin)
  have hloop' :
      (∑ ell ∈ Finset.range (L + 1), card ell 0 / card 0 0) ≤
        Real.exp (((d : ℝ) - 1) / 2) *
          Real.exp ((L : ℝ) *
            (2 * (((2 * L + 4 * D +
              mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
              ((n * d - 2 * L - 4 * D : ℕ) : ℝ))) := by
    simpa [card, loopIdx] using hloop
  have ht_bound : ∀ a ≤ L,
      (∑ t ∈ Finset.range (T + 1), card a t / card a 0) ≤ tExp := by
    intro a ha
    have hcard_a : ∀ j ≤ T,
        0 < Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT a delta j)) := by
      intro j hj
      exact hcard a ha delta hdelta j hj
    have hrect_a : ∀ j ≤ T,
        mckayWormaldTSwitchingCollisionCoefficient d <
            mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT a delta j) ∧
          n * d ≤ 2 * mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a delta j) := by
      intro j hj
      rcases hrect a ha delta hdelta j hj with
        ⟨_, _, _, _, _, _, hTres, hTN⟩
      exact ⟨hTres, hTN⟩
    have h :=
      mckayWormald_fixedRectangle_t_class_ratio_sum_le_exp_main_add_rate
        hd hL hD hT ha hdelta hcard_a hrect_a hC
          (fun j hj => hlower_factor a ha j hj) hlower_correction
    simpa [card, tExp] using h
  have hterm : ∀ a ≤ L,
      (∑ t ∈ Finset.range (T + 1), card a t / card 0 0) ≤
        tExp * (card a 0 / card 0 0) := by
    intro a ha
    have hcard_zero : 0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT a delta 0)) :=
      hcard a ha delta hdelta 0 (by omega)
    have hzero_real : 0 < card a 0 := by
      dsimp [card]
      exact_mod_cast hcard_zero
    have hfactor : ∀ t, card a t / card 0 0 =
        (card a t / card a 0) * (card a 0 / card 0 0) := by
      intro t
      exact (div_mul_div_cancel₀ (a := card a t) (b := card a 0)
        (c := card 0 0) (ne_of_gt hzero_real)).symm
    calc
      (∑ t ∈ Finset.range (T + 1), card a t / card 0 0) =
          ∑ t ∈ Finset.range (T + 1),
            (card a t / card a 0) * (card a 0 / card 0 0) := by
        apply Finset.sum_congr rfl
        intro t ht
        exact hfactor t
      _ = (∑ t ∈ Finset.range (T + 1), card a t / card a 0) *
            (card a 0 / card 0 0) := by
        rw [Finset.sum_mul]
      _ ≤ tExp * (card a 0 / card 0 0) := by
        have hbase_nat : 0 ≤ Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) :=
          Nat.zero_le _
        have hbase_nonneg : 0 ≤ card 0 0 := by
          dsimp [card]
          exact_mod_cast hbase_nat
        have hzero_nonneg : 0 ≤ card a 0 := le_of_lt hzero_real
        exact mul_le_mul_of_nonneg_right (ht_bound a ha)
          (div_nonneg hzero_nonneg hbase_nonneg)
  have hsum :
      (∑ ell ∈ Finset.range (L + 1),
        ∑ t ∈ Finset.range (T + 1), card ell t / card 0 0) ≤
      ∑ ell ∈ Finset.range (L + 1), tExp * (card ell 0 / card 0 0) := by
    apply Finset.sum_le_sum
    intro ell hell
    have hell' : ell < L + 1 := Finset.mem_range.mp hell
    exact hterm ell (by omega)
  have htExp_nonneg : 0 ≤ tExp := by
    dsimp [tExp]
    exact (Real.exp_pos _).le
  calc
    (∑ ell ∈ Finset.range (L + 1),
        ∑ t ∈ Finset.range (T + 1), card ell t / card 0 0) ≤
        ∑ ell ∈ Finset.range (L + 1), tExp * (card ell 0 / card 0 0) := hsum
    _ = tExp * (∑ ell ∈ Finset.range (L + 1), card ell 0 / card 0 0) := by
      rw [Finset.mul_sum]
    _ ≤ tExp *
        (Real.exp (((d : ℝ) - 1) / 2) *
          Real.exp ((L : ℝ) *
            (2 * (((2 * L + 4 * D +
              mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
              ((n * d - 2 * L - 4 * D : ℕ) : ℝ)))) := by
      exact mul_le_mul_of_nonneg_left hloop' htExp_nonneg
    _ = _ := by
      simp [tExp]

set_option maxHeartbeats 2400000 in
/-- Lower bound for the sum over the loop count: along a chain of classes with no triple links,
obtained from each other by removing one loop, the sum over `ell ≤ L` of
`|C_(idx ell)| / |C_(idx 0)|` is at least the uniform correction factor times
`exp ((d - 1) / 2) - 2 ((d - 1) / 2)^(L+1) / (L+1)!`.  The lower switching products are compared
with the residual-floor products before the factorial series bound is applied. -/
theorem mckayWormaldLSwitching_class_ratio_sum_ge_exp_sub_tail
    {n d L D : ℕ}
    (idx : ℕ → mckayWormaldClassIndex n d)
    (hd : 2 ≤ d)
    (hpred : ∀ j < L,
      mckayWormaldClassIndexPred (idx (j + 1)) = idx j)
    (hloop_pos : ∀ j < L, 0 < (idx (j + 1)).1.1)
    (hzero : ∀ j ≤ L, (idx j).2.2.1 = 0)
    (hcard : ∀ j ≤ L,
      0 < Fintype.card (mckayWormaldConfigurationClass (idx j)))
    (hrect : ∀ j ≤ L,
      (idx j).1.1 ≤ L ∧
        (idx j).2.1.1 ≤ D ∧
        mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual (idx j) ∧
        n * d ≤ 2 * mckayWormaldLSwitchingResidual (idx j) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual (idx j))
    (hlower_factor : ∀ j < L,
      0 ≤ 1 -
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
          (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ))
    (hcoord : ∀ j ≤ L, (idx j).1.1 = j)
    (hRmin : 0 < n * d - 2 * L - 4 * D)
    (hscale :
      (((d : ℝ) - 1) / 2) / ((L + 2 : ℕ) : ℝ) ≤ 1 / 2)
    (hcorrection :
      0 ≤ 1 - (∑ _ ∈ Finset.range L,
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
          ((n * d - 2 * L - 4 * D : ℕ) : ℝ))) :
    (1 - (∑ _ ∈ Finset.range L,
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
          ((n * d - 2 * L - 4 * D : ℕ) : ℝ))) *
        (Real.exp (((d : ℝ) - 1) / 2) -
          2 * (((d : ℝ) - 1) / 2) ^ (L + 1) /
            (Nat.factorial (L + 1) : ℝ)) ≤
      ∑ ell ∈ Finset.range (L + 1),
        (Fintype.card (mckayWormaldConfigurationClass (idx ell)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ) := by
  let rmin : ℕ := n * d - 2 * L - 4 * D
  let q : ℝ :=
    4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
      (rmin : ℝ)
  let base : ℝ := ((d : ℝ) - 1) / 2
  let lowerUniform : ℕ → ℝ := fun j =>
    base / ((j + 1 : ℕ) : ℝ) * (1 - q)
  have hrmin_real : (0 : ℝ) < (rmin : ℝ) := by
    dsimp [rmin]
    exact_mod_cast hRmin
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    positivity
  have hbase_nonneg : 0 ≤ base := by
    dsimp [base]
    have hdreal : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hcorrection_q : 0 ≤ 1 - (∑ _ ∈ Finset.range L, q) := by
    simpa [q, rmin] using hcorrection
  have hq_one : ∀ j < L, q ≤ 1 := by
    intro j hj
    have hLreal : (1 : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (show 1 ≤ L by omega)
    have hsum := hcorrection_q
    simp at hsum
    nlinarith
  have hpoint : ∀ j < L,
      lowerUniform j ≤
        ((d : ℝ) - 1) / (2 * ((idx (j + 1)).1.1 : ℝ)) *
          (1 - 4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
            (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ)) := by
    intro j hj
    have hcoord_j : (idx (j + 1)).1.1 = j + 1 :=
      hcoord (j + 1) (by omega)
    have hRpos : 0 < mckayWormaldLSwitchingResidual (idx (j + 1)) := by
      exact lt_of_le_of_lt (Nat.zero_le _) (hrect (j + 1) (by omega)).2.2.1
    have hRreal : (0 : ℝ) <
        (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ) := by
      exact_mod_cast hRpos
    have hfloor : rmin ≤ mckayWormaldLSwitchingResidual (idx (j + 1)) := by
      dsimp [rmin]
      change n * d - 2 * L - 4 * D ≤
        n * d - 2 * (idx (j + 1)).1.1 - 4 * (idx (j + 1)).2.1.1
      have hfirst : (idx (j + 1)).1.1 ≤ L :=
        (hrect (j + 1) (by omega)).1
      have hdelta : (idx (j + 1)).2.1.1 ≤ D :=
        (hrect (j + 1) (by omega)).2.1
      omega
    have hfloor_real : (rmin : ℝ) ≤
        (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ) := by
      exact_mod_cast hfloor
    have hnum : (0 : ℝ) ≤
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) := by
      positivity
    have hfrac :
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
            (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ) ≤ q := by
      dsimp [q]
      exact div_le_div_of_nonneg_left hnum hrmin_real hfloor_real
    have hcorr :
        1 - q ≤ 1 -
          4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
            (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ) := by
      linarith
    have hlead :
        base / ((j + 1 : ℕ) : ℝ) =
          ((d : ℝ) - 1) / (2 * ((idx (j + 1)).1.1 : ℝ)) := by
      dsimp [base]
      rw [hcoord_j]
      field_simp
    dsimp [lowerUniform]
    rw [hlead]
    have hidx_pos : 0 < (idx (j + 1)).1.1 := hloop_pos j hj
    have hidx_real_pos : (0 : ℝ) < ((idx (j + 1)).1.1 : ℝ) := by
      exact_mod_cast hidx_pos
    have hfactor_nonneg : 0 ≤
        ((d : ℝ) - 1) / (2 * ((idx (j + 1)).1.1 : ℝ)) := by
      apply div_nonneg
      · have hdreal : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      · positivity
    exact mul_le_mul_of_nonneg_left hcorr hfactor_nonneg
  have hlower_nonneg : ∀ j < L, 0 ≤ lowerUniform j := by
    intro j hj
    dsimp [lowerUniform]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hq_one j hj))
  have hprod_lower : ∀ m ≤ L,
      (∏ j ∈ Finset.range m, lowerUniform j) ≤
        ∏ j ∈ Finset.range m,
          ((d : ℝ) - 1) / (2 * ((idx (j + 1)).1.1 : ℝ)) *
            (1 - 4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
              (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ)) := by
    intro m hm
    apply Finset.prod_le_prod₀
    · intro j hj
      exact hlower_nonneg j (by
        have hjm : j < m := Finset.mem_range.mp hj
        omega)
    · intro j hj
      exact hpoint j (by
        have hjm : j < m := Finset.mem_range.mp hj
        omega)
  have hratio_lower : ∀ m ≤ L,
      (∏ j ∈ Finset.range m,
          ((d : ℝ) - 1) / (2 * ((idx (j + 1)).1.1 : ℝ)) *
            (1 - 4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
              (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ))) ≤
        (Fintype.card (mckayWormaldConfigurationClass (idx m)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ) := by
    intro m hm
    have hchain :=
      mckayWormaldLSwitching_class_ratio_chain_uniform_bounds
        (idx := idx) (ell := m) (L := L) (D := D) hd
        (fun j hj => hpred j (by omega))
        (fun j hj => hloop_pos j (by omega))
        (fun j hj => hzero j (by omega))
        (fun j hj => hcard j (by omega))
        (fun j hj => hrect j (by omega))
        (fun j hj => hlower_factor j (by omega))
    exact hchain.1
  have hsum_lower :
      (∑ m ∈ Finset.range (L + 1), ∏ j ∈ Finset.range m, lowerUniform j) ≤
        ∑ m ∈ Finset.range (L + 1),
          (Fintype.card (mckayWormaldConfigurationClass (idx m)) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ) := by
    apply Finset.sum_le_sum
    intro m hm
    have hm' : m < L + 1 := Finset.mem_range.mp hm
    exact (hprod_lower m (by omega)).trans (hratio_lower m (by omega))
  have hfactor : ∀ m,
      (∏ j ∈ Finset.range m, lowerUniform j) =
        base ^ m / (Nat.factorial m : ℝ) *
          ∏ j ∈ Finset.range m, (1 - q) := by
    intro m
    simpa [lowerUniform] using
      (mckayWormald_prod_const_div_succ_mul base (fun _ => 1 - q) m)
  let qfun : ℕ → ℝ := fun j => if j < L then q else 0
  let errfun : ℕ → ℝ := fun j => 1 - qfun j
  have hqfun_nonneg : ∀ j, 0 ≤ qfun j := by
    intro j
    dsimp [qfun]
    split <;> positivity
  have hqfun_one : ∀ j, qfun j ≤ 1 := by
    intro j
    by_cases hj : j < L
    · rw [show qfun j = q by simp [qfun, hj]]
      exact hq_one j hj
    · simp [qfun, hj]
  have herrfun_ge : ∀ j, 1 - qfun j ≤ errfun j := by
    intro j
    rfl
  have hqfun_sum :
      (∑ j ∈ Finset.range L, qfun j) = ∑ j ∈ Finset.range L, q := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjL : j < L := Finset.mem_range.mp hj
    simp [qfun, hjL]
  have hcorrection_qfun : 0 ≤ 1 - (∑ j ∈ Finset.range L, qfun j) := by
    rw [hqfun_sum]
    exact hcorrection_q
  have herrfun_prod : ∀ m ≤ L,
      (∏ j ∈ Finset.range m, errfun j) =
        ∏ j ∈ Finset.range m, (1 - q) := by
    intro m hm
    apply Finset.prod_congr rfl
    intro j hj
    have hjL : j < L := by
      have hjm : j < m := Finset.mem_range.mp hj
      omega
    simp [errfun, qfun, hjL]
  have hseries :=
    mckayWormald_factorial_series_sum_ge_factor_exp_sub_tail
      base L errfun qfun hbase_nonneg hqfun_nonneg hqfun_one herrfun_ge
      (by simpa [base] using hscale) hcorrection_qfun
  rw [hqfun_sum] at hseries
  calc
    (1 - (∑ _ ∈ Finset.range L,
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
          ((n * d - 2 * L - 4 * D : ℕ) : ℝ))) *
        (Real.exp (((d : ℝ) - 1) / 2) -
          2 * (((d : ℝ) - 1) / 2) ^ (L + 1) /
            (Nat.factorial (L + 1) : ℝ)) =
      (1 - (∑ _ ∈ Finset.range L, q)) *
        (Real.exp base - 2 * base ^ (L + 1) /
          (Nat.factorial (L + 1) : ℝ)) := by
        simp [q, rmin, base]
    _ ≤ ∑ m ∈ Finset.range (L + 1),
        base ^ m / (Nat.factorial m : ℝ) *
          ∏ j ∈ Finset.range m, errfun j := hseries
    _ = ∑ m ∈ Finset.range (L + 1),
        base ^ m / (Nat.factorial m : ℝ) *
          ∏ j ∈ Finset.range m, (1 - q) := by
      apply Finset.sum_congr rfl
      intro m hm
      congr 1
      exact herrfun_prod m (by
        have hm' : m < L + 1 := Finset.mem_range.mp hm
        omega)
    _ = ∑ m ∈ Finset.range (L + 1), ∏ j ∈ Finset.range m, lowerUniform j := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [hfactor m]
    _ ≤ _ := hsum_lower

set_option maxHeartbeats 2400000 in
/-- `mckayWormaldLSwitching_class_ratio_sum_ge_exp_sub_tail` along the loop chain
`(ell, delta, 0)`, `ell ≤ L`, of the fixed rectangle, with the denominator `|C_(0, delta, 0)|`. -/
theorem mckayWormald_fixedRectangle_loop_ratio_sum_ge_exp_sub_tail
    {n d L D T delta : ℕ}
    (hd : 3 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hdelta : delta ≤ D)
    (hcard : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)))
    (hrect : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        mckayWormaldDSwitchingCollisionCoefficient d <
          mckayWormaldDSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldDSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        2 * mckayWormaldDSwitchingCollisionCoefficient d ≤
          mckayWormaldDSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        mckayWormaldTSwitchingCollisionCoefficient d <
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))
    (hC : mckayWormaldTSwitchingCollisionCoefficient d <
      mckayWormaldFixedRectangleResidualFloor n d L D T)
    (hlower_loop : ∀ j < L,
      0 ≤ 1 -
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
          (mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT
              (j + 1) delta 0) : ℝ))
    (hscale_loop :
      (((d : ℝ) - 1) / 2) / ((L + 2 : ℕ) : ℝ) ≤ 1 / 2)
    (hcorrection_loop :
      0 ≤ 1 - (∑ _ ∈ Finset.range L,
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
          ((n * d - 2 * L - 4 * D : ℕ) : ℝ))) :
    (1 - (∑ _ ∈ Finset.range L,
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
          ((n * d - 2 * L - 4 * D : ℕ) : ℝ))) *
        (Real.exp (((d : ℝ) - 1) / 2) -
          2 * (((d : ℝ) - 1) / 2) ^ (L + 1) /
            (Nat.factorial (L + 1) : ℝ)) ≤
      ∑ ell ∈ Finset.range (L + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta 0)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) := by
  let loopIdx : ℕ → mckayWormaldClassIndex n d := fun j =>
    mckayWormaldFixedRectangleClassIndex hL hD hT j delta 0
  have hd₂ : 2 ≤ d := by omega
  have hRmin : 0 < n * d - 2 * L - 4 * D := by
    dsimp [mckayWormaldFixedRectangleResidualFloor] at hC
    omega
  have hloop_pred : ∀ j < L,
      mckayWormaldClassIndexPred (loopIdx (j + 1)) = loopIdx j := by
    intro j hj
    dsimp [loopIdx]
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldClassIndexPred,
        mckayWormaldFixedRectangleClassIndex,
        Nat.min_eq_left (show j + 1 ≤ L by omega),
        Nat.min_eq_left (show j ≤ L by omega)]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldClassIndexPred,
          mckayWormaldFixedRectangleClassIndex]
      · apply Fin.ext
        simp [mckayWormaldClassIndexPred,
          mckayWormaldFixedRectangleClassIndex]
  have hloop_pos : ∀ j < L, 0 < (loopIdx (j + 1)).1.1 := by
    intro j hj
    dsimp [loopIdx]
    simp [mckayWormaldFixedRectangleClassIndex,
      Nat.min_eq_left (show j + 1 ≤ L by omega)]
  have hloop_zero : ∀ j ≤ L, (loopIdx j).2.2.1 = 0 := by
    intro j hj
    simp [loopIdx, mckayWormaldFixedRectangleClassIndex]
  have hloop_card : ∀ j ≤ L,
      0 < Fintype.card (mckayWormaldConfigurationClass (loopIdx j)) := by
    intro j hj
    simpa [loopIdx] using hcard j hj delta hdelta 0 (by omega)
  have hloop_rect : ∀ j ≤ L,
      (loopIdx j).1.1 ≤ L ∧
        (loopIdx j).2.1.1 ≤ D ∧
        mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual (loopIdx j) ∧
        n * d ≤ 2 * mckayWormaldLSwitchingResidual (loopIdx j) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual (loopIdx j) := by
    intro j hj
    rcases hrect j hj delta hdelta 0 (by omega) with
      ⟨hLres, hLN, hLcap, hDres, hDN, hDcap, hTres, hTN⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp [loopIdx, mckayWormaldFixedRectangleClassIndex]
      simpa [Nat.min_eq_left hj] using hj
    · dsimp [loopIdx, mckayWormaldFixedRectangleClassIndex]
      simpa [Nat.min_eq_left hdelta] using hdelta
    · simpa [loopIdx] using hLres
    · simpa [loopIdx] using hLN
    · simpa [loopIdx] using hLcap
  have hloop_coord : ∀ j ≤ L, (loopIdx j).1.1 = j := by
    intro j hj
    dsimp [loopIdx, mckayWormaldFixedRectangleClassIndex]
    simp [Nat.min_eq_left hj]
  have hloop_lower' : ∀ j < L,
      0 ≤ 1 -
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
          (mckayWormaldLSwitchingResidual (loopIdx (j + 1)) : ℝ) := by
    intro j hj
    simpa [loopIdx] using hlower_loop j hj
  have hloop :=
    mckayWormaldLSwitching_class_ratio_sum_ge_exp_sub_tail
      (idx := loopIdx) (hd := hd₂) (hpred := hloop_pred)
      (hloop_pos := hloop_pos) (hzero := hloop_zero)
      (hcard := hloop_card) (hrect := hloop_rect)
      (hlower_factor := hloop_lower') (hcoord := hloop_coord)
      (hRmin := hRmin) (hscale := hscale_loop)
      (hcorrection := hcorrection_loop)
  simpa [loopIdx] using hloop

set_option maxHeartbeats 2400000 in
/-- Lower bound for the `t`-sum at fixed `(ell, delta)` by
`(1 - T·c_low) (exp a - 2 a^(T+1) / (T+1)!)`, with `a` the main scale, from the truncated
exponential series of `mckayWormald_fixedRectangle_t_class_ratio_sum_bounds`. -/
theorem mckayWormald_fixedRectangle_t_class_ratio_sum_ge_exp_sub_tail
    {n d L D T ell delta : ℕ}
    (hd : 3 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hell : ell ≤ L)
    (hdelta : delta ≤ D)
    (hcard : ∀ j ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j)))
    (hrect : ∀ j ≤ T,
      mckayWormaldTSwitchingCollisionCoefficient d <
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j) ∧
        n * d ≤
          2 * mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j))
    (hC : mckayWormaldTSwitchingCollisionCoefficient d <
      mckayWormaldFixedRectangleResidualFloor n d L D T)
    (hlower_factor : ∀ j < T,
      0 ≤ 1 -
        2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
          16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                ell delta (j + 1)) : ℝ)))
    (hlower_correction :
      0 ≤ 1 -
        mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)
    (hscale :
      mckayWormaldTripleMainScale n d / ((T + 2 : ℕ) : ℝ) ≤ 1 / 2)
    (hcorrection :
      0 ≤ 1 - (∑ _ ∈ Finset.range T,
        mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) :
    (1 - (∑ _ ∈ Finset.range T,
        mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) *
        (Real.exp (mckayWormaldTripleMainScale n d) -
          2 * (mckayWormaldTripleMainScale n d) ^ (T + 1) /
            (Nat.factorial (T + 1) : ℝ)) ≤
      ∑ t ∈ Finset.range (T + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta 0)) : ℝ) := by
  have hnd : 0 < n * d := by
    have hr : 0 < mckayWormaldFixedRectangleResidualFloor n d L D T := by
      exact lt_of_le_of_lt (Nat.zero_le _) hC
    dsimp [mckayWormaldFixedRectangleResidualFloor] at hr
    omega
  have hnd_real : (0 : ℝ) < ((n * d : ℕ) : ℝ) := by
    exact_mod_cast hnd
  have hbase_nonneg : 0 ≤ mckayWormaldTripleMainScale n d := by
    dsimp [mckayWormaldTripleMainScale]
    positivity
  have hpartial :=
    mckayWormald_factorial_partial_sum_ge_exp_sub_tail
      (mckayWormaldTripleMainScale n d) T hbase_nonneg hscale
  have hscaled := mul_le_mul_of_nonneg_left hpartial hcorrection
  have hfinite :=
    mckayWormald_fixedRectangle_t_class_ratio_sum_bounds
      hd hL hD hT hell hdelta hcard hrect hC hlower_factor hlower_correction
  exact hscaled.trans hfinite.1

/-- For `0 ≤ a` and `a / (m + 2) ≤ 1/2`, the exponential-minus-tail term
`exp a - 2 a^(m+1) / (m+1)!` is nonnegative, so two such lower bounds can be multiplied. -/
theorem mckayWormald_factorial_exp_tail_nonneg
    (a : ℝ) (m : ℕ) (ha : 0 ≤ a)
    (hscale : a / ((m + 2 : ℕ) : ℝ) ≤ 1 / 2) :
    0 ≤ Real.exp a - 2 * a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
  have hden_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hscale_den_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have ha_bound : a ≤ ((m + 2 : ℕ) : ℝ) / 2 := by
    have h := (div_le_iff₀ hscale_den_pos).mp hscale
    nlinarith
  have hden_bound : ((m + 2 : ℕ) : ℝ) / 2 ≤ ((m + 1 : ℕ) : ℝ) := by
    have hmreal : (0 : ℝ) ≤ (m : ℝ) := by positivity
    norm_num
    linarith
  have hratio : a / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hden_pos).2
    nlinarith
  have hterm_eq :
      a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) =
        (a ^ m / (Nat.factorial m : ℝ)) *
          (a / ((m + 1 : ℕ) : ℝ)) := by
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    field_simp
  have hterm_nonneg : 0 ≤ a ^ m / (Nat.factorial m : ℝ) := by positivity
  have hterm_le :
      a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) ≤
        a ^ m / (Nat.factorial m : ℝ) := by
    rw [hterm_eq]
    have h := mul_le_mul_of_nonneg_left hratio hterm_nonneg
    simpa using h
  have hsubset : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (m + 2) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp
  have hsum_subset :
      (∑ j ∈ ({m, m + 1} : Finset ℕ), a ^ j / (Nat.factorial j : ℝ)) ≤
        ∑ j ∈ Finset.range (m + 2), a ^ j / (Nat.factorial j : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
    intro j hj hnot
    positivity
  have hpair :
      2 * (a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) ≤
        a ^ m / (Nat.factorial m : ℝ) +
          a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
    linarith
  have hpair_sum :
      2 * (a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) ≤
        ∑ j ∈ Finset.range (m + 2), a ^ j / (Nat.factorial j : ℝ) := by
    calc
      2 * (a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) ≤
          a ^ m / (Nat.factorial m : ℝ) +
            a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := hpair
      _ = ∑ j ∈ ({m, m + 1} : Finset ℕ), a ^ j / (Nat.factorial j : ℝ) := by
        simp
      _ ≤ _ := hsum_subset
  have hsum_exp :=
    Real.sum_le_exp_of_nonneg ha (m + 2)
  have htail_le :
      2 * a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) ≤ Real.exp a := by
    calc
      2 * a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) =
          2 * (a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by ring
      _ ≤ _ := hpair_sum.trans hsum_exp
  exact sub_nonneg.mpr htail_le

set_option maxHeartbeats 3600000 in
/-- The lower bound of Equation (4) at fixed `delta`: the sum over `ell ≤ L` and `t ≤ T` of
`|C_(ell, delta, t)| / |C_(0, delta, 0)|` is at least the product of the lower bound for the
`t`-sum and the lower bound for the loop sum. -/
theorem mckayWormald_fixedRectangle_ell_t_class_ratio_sum_ge_exp_sub_tail
    {n d L D T delta : ℕ}
    (hd : 3 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hdelta : delta ≤ D)
    (hcard : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)))
    (hrect : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        mckayWormaldDSwitchingCollisionCoefficient d <
          mckayWormaldDSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldDSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        2 * mckayWormaldDSwitchingCollisionCoefficient d ≤
          mckayWormaldDSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        mckayWormaldTSwitchingCollisionCoefficient d <
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))
    (hC : mckayWormaldTSwitchingCollisionCoefficient d <
      mckayWormaldFixedRectangleResidualFloor n d L D T)
    (hlower_factor : ∀ a ≤ L, ∀ j < T,
      0 ≤ 1 -
        2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
          16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                a delta (j + 1)) : ℝ)))
    (hlower_correction :
      0 ≤ 1 - mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)
    (hscale_t :
      mckayWormaldTripleMainScale n d / ((T + 2 : ℕ) : ℝ) ≤ 1 / 2)
    (hcorrection_t :
      0 ≤ 1 - (∑ _ ∈ Finset.range T,
        mckayWormaldFixedRectangleTripleLowerCorrection n d L D T))
    (hlower_loop : ∀ j < L,
      0 ≤ 1 -
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
          (mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT
              (j + 1) delta 0) : ℝ))
    (hscale_loop :
      (((d : ℝ) - 1) / 2) / ((L + 2 : ℕ) : ℝ) ≤ 1 / 2)
    (hcorrection_loop :
      0 ≤ 1 - (∑ _ ∈ Finset.range L,
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
          ((n * d - 2 * L - 4 * D : ℕ) : ℝ))) :
    ((1 - (∑ _ ∈ Finset.range T,
        mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) *
        (Real.exp (mckayWormaldTripleMainScale n d) -
          2 * (mckayWormaldTripleMainScale n d) ^ (T + 1) /
            (Nat.factorial (T + 1) : ℝ))) *
        ((1 - (∑ _ ∈ Finset.range L,
          4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
            ((n * d - 2 * L - 4 * D : ℕ) : ℝ))) *
          (Real.exp (((d : ℝ) - 1) / 2) -
            2 * (((d : ℝ) - 1) / 2) ^ (L + 1) /
              (Nat.factorial (L + 1) : ℝ))) ≤
      ∑ ell ∈ Finset.range (L + 1),
        ∑ t ∈ Finset.range (T + 1),
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) := by
  let card : ℕ → ℕ → ℝ := fun a t =>
    (Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT a delta t)) : ℝ)
  let tLower : ℝ :=
    (1 - (∑ _ ∈ Finset.range T,
      mckayWormaldFixedRectangleTripleLowerCorrection n d L D T)) *
      (Real.exp (mckayWormaldTripleMainScale n d) -
        2 * (mckayWormaldTripleMainScale n d) ^ (T + 1) /
          (Nat.factorial (T + 1) : ℝ))
  let loopLower : ℝ :=
    (1 - (∑ _ ∈ Finset.range L,
      4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
        ((n * d - 2 * L - 4 * D : ℕ) : ℝ))) *
      (Real.exp (((d : ℝ) - 1) / 2) -
        2 * (((d : ℝ) - 1) / 2) ^ (L + 1) /
          (Nat.factorial (L + 1) : ℝ))
  have hfloor_pos :
      0 < mckayWormaldFixedRectangleResidualFloor n d L D T := by
    exact lt_of_le_of_lt (Nat.zero_le _) hC
  have hnd : 0 < n * d := by
    dsimp [mckayWormaldFixedRectangleResidualFloor] at hfloor_pos
    omega
  have hloop :=
    mckayWormald_fixedRectangle_loop_ratio_sum_ge_exp_sub_tail
      hd hL hD hT hdelta hcard hrect hC hlower_loop hscale_loop
      hcorrection_loop
  have hloop_bound : loopLower ≤
      ∑ ell ∈ Finset.range (L + 1), card ell 0 / card 0 0 := by
    simpa [loopLower, card] using hloop
  have htriple_nonneg : 0 ≤ mckayWormaldTripleMainScale n d := by
    dsimp [mckayWormaldTripleMainScale]
    positivity
  have ht_bound : ∀ a ≤ L,
      tLower ≤ ∑ t ∈ Finset.range (T + 1), card a t / card a 0 := by
    intro a ha
    have hcard_a : ∀ j ≤ T,
        0 < Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT a delta j)) := by
      intro j hj
      exact hcard a ha delta hdelta j hj
    have hrect_a : ∀ j ≤ T,
        mckayWormaldTSwitchingCollisionCoefficient d <
            mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT a delta j) ∧
          n * d ≤ 2 * mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a delta j) := by
      intro j hj
      rcases hrect a ha delta hdelta j hj with
        ⟨_, _, _, _, _, _, hTres, hTN⟩
      exact ⟨hTres, hTN⟩
    have h :=
      mckayWormald_fixedRectangle_t_class_ratio_sum_ge_exp_sub_tail
        hd hL hD hT ha hdelta hcard_a hrect_a hC
          (fun j hj => hlower_factor a ha j hj) hlower_correction hscale_t
          hcorrection_t
    simpa [card, tLower] using h
  have hterm : ∀ a ≤ L,
      tLower * (card a 0 / card 0 0) ≤
        ∑ t ∈ Finset.range (T + 1), card a t / card 0 0 := by
    intro a ha
    have hcard_zero : 0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT a delta 0)) :=
      hcard a ha delta hdelta 0 (by omega)
    have hzero_real : 0 < card a 0 := by
      dsimp [card]
      exact_mod_cast hcard_zero
    have hbase_nonneg : 0 ≤ card 0 0 := by
      dsimp [card]
      exact_mod_cast (Nat.zero_le _)
    have hfactor : ∀ t, card a t / card 0 0 =
        (card a t / card a 0) * (card a 0 / card 0 0) := by
      intro t
      exact (div_mul_div_cancel₀ (a := card a t) (b := card a 0)
        (c := card 0 0) (ne_of_gt hzero_real)).symm
    calc
      tLower * (card a 0 / card 0 0) ≤
          (∑ t ∈ Finset.range (T + 1), card a t / card a 0) *
            (card a 0 / card 0 0) := by
        exact mul_le_mul_of_nonneg_right (ht_bound a ha)
          (div_nonneg (le_of_lt hzero_real) hbase_nonneg)
      _ = ∑ t ∈ Finset.range (T + 1),
          (card a t / card a 0) * (card a 0 / card 0 0) := by
        rw [Finset.sum_mul]
      _ = ∑ t ∈ Finset.range (T + 1), card a t / card 0 0 := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [hfactor t]
  have hsum :
      tLower * (∑ ell ∈ Finset.range (L + 1), card ell 0 / card 0 0) ≤
        ∑ ell ∈ Finset.range (L + 1),
          ∑ t ∈ Finset.range (T + 1), card ell t / card 0 0 := by
    calc
      tLower * (∑ ell ∈ Finset.range (L + 1), card ell 0 / card 0 0) =
          ∑ ell ∈ Finset.range (L + 1),
            tLower * (card ell 0 / card 0 0) := by
        rw [Finset.mul_sum]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro ell hell
        have hell' : ell < L + 1 := Finset.mem_range.mp hell
        exact hterm ell (by omega)
  have ht_endpoint_nonneg :
      0 ≤ Real.exp (mckayWormaldTripleMainScale n d) -
        2 * (mckayWormaldTripleMainScale n d) ^ (T + 1) /
          (Nat.factorial (T + 1) : ℝ) :=
    mckayWormald_factorial_exp_tail_nonneg
      (mckayWormaldTripleMainScale n d) T htriple_nonneg hscale_t
  have htLower_nonneg : 0 ≤ tLower := by
    dsimp [tLower]
    exact mul_nonneg hcorrection_t ht_endpoint_nonneg
  have hfinal : tLower * loopLower ≤
      ∑ ell ∈ Finset.range (L + 1),
        ∑ t ∈ Finset.range (T + 1), card ell t / card 0 0 := by
    calc
      tLower * loopLower ≤
          tLower * (∑ ell ∈ Finset.range (L + 1), card ell 0 / card 0 0) :=
        mul_le_mul_of_nonneg_left hloop_bound htLower_nonneg
      _ ≤ _ := hsum
  simpa [card, tLower, loopLower] using hfinal

end
end
end Games.FeigeKilian
