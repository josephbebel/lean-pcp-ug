import Boolean.Cube.BernoulliParam
import ForMathlib.Data.Nat.ChooseDescFactorial
import ForMathlib.Algebra.Order.WeightedDeviation
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic
open Finset

namespace Slice
open Boolean ForMathlib

open BigOperators Real

/-!
# Weights for character norm computations

For `|S| = d`, the square of the `p`-biased cube character `ω_S` at a set `T` depends only on
`t = |S ∩ T|`: it is `((1-p)/p)^t (p/(1-p))^(d-t)` (`powerRatioTerm`). The slice average of
`ω_S²` is therefore a sum over `t` weighted by the hypergeometric distribution
(`hypergeomWeight`). This file defines these terms, the factorization of each summand for
`p = r/n` into a binomial weight (`characterBinomialWeight`) times a correction factor
(`characterCorrectionFactor`), and proves their bounds and normalization identities: the
binomial and hypergeometric weights each sum to `1`, and the correction factor is within an
explicit `O(d²/r + d²/(n-r) + d²/n)` of `1` (`characterCorrectionFactor_deviation`).
-/

/-! ### Power ratio terms -/

/-- The power ratio `((1-p)/p)^t · (p/(1-p))^(d-t)`: the value of `ω_S²` at a point `x` with
`|S| = d` and `t` coordinates of `S` equal to `1`. -/
noncomputable def powerRatioTerm (p : ℝ) (t d : ℕ) : ℝ :=
  ((1 - p) / p) ^ t * (p / (1 - p)) ^ (d - t)

/-- The power ratio term is positive for `0 < p < 1`. -/
lemma powerRatioTerm_pos (p : ℝ) (hp : BernoulliPData p) (t d : ℕ) :
    0 < powerRatioTerm p t d := by
  unfold powerRatioTerm
  exact mul_pos
    (pow_pos hp.one_sub_div_self_pos _)
    (pow_pos hp.self_div_one_sub_pos _)

/-- The ratio `(1-p)/p` is bounded by `3` when `1/4 ≤ p`. -/
lemma ratio_oneminus_over_le_three {p : ℝ} (hp_lb : 1 / 4 ≤ p) :
    (1 - p) / p ≤ 3 := by
  have hp_pos : 0 < p := by linarith
  rw [div_le_iff₀ hp_pos]
  linarith

/-- The ratio `(1-p)/p` is at least `1/3` when `1/4 ≤ p ≤ 3/4`. -/
lemma ratio_oneminus_over_ge_third {p : ℝ} (hp_lb : 1 / 4 ≤ p) (hp_ub : p ≤ 3 / 4) :
    1 / 3 ≤ (1 - p) / p := by
  have hp_pos : 0 < p := by linarith
  rw [le_div_iff₀ hp_pos]
  linarith

/-- The ratio `(1-p)/p` is positive when `0 < p < 1`. -/
lemma ratio_oneminus_over_pos {p : ℝ} (hp : BernoulliPData p) :
    0 < (1 - p) / p := hp.one_sub_div_self_pos

/-- For `p, q ≥ 1/4`, `|(1-p)/p - (1-q)/q| ≤ 16 |p - q|`. -/
lemma ratio_diff_bound {p q : ℝ} (hp_lb : 1 / 4 ≤ p) (hq_lb : 1 / 4 ≤ q) :
    |(1 - p) / p - (1 - q) / q| ≤ 16 * |p - q| := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have hpq_pos : 0 < p * q := mul_pos hp_pos hq_pos
  have hpq_ge : 1 / 16 ≤ p * q := by nlinarith
  have h : (1 - p) / p - (1 - q) / q = (q - p) / (p * q) := by
    field_simp
    ring
  rw [h, abs_div, abs_mul]
  have habs_pq : |p| * |q| = p * q := by rw [abs_of_pos hp_pos, abs_of_pos hq_pos]
  rw [habs_pq, abs_sub_comm]
  rw [div_le_iff₀ hpq_pos]
  calc
    |p - q| = |p - q| * 1 := by ring
    _ ≤ |p - q| * (16 * (p * q)) := by nlinarith [abs_nonneg (p - q)]
    _ = 16 * |p - q| * (p * q) := by ring

/-- For `p, q ≤ 3/4`, `|p/(1-p) - q/(1-q)| ≤ 16 |p - q|`. -/
lemma ratio_inv_diff_bound {p q : ℝ} (hp_ub : p ≤ 3 / 4) (hq_ub : q ≤ 3 / 4) :
    |p / (1 - p) - q / (1 - q)| ≤ 16 * |p - q| := by
  have hp_lt_one : p < 1 := by linarith
  have hq_lt_one : q < 1 := by linarith
  have h1mp_pos : 0 < 1 - p := by linarith
  have h1mq_pos : 0 < 1 - q := by linarith
  have hprod_pos : 0 < (1 - p) * (1 - q) := mul_pos h1mp_pos h1mq_pos
  have hprod_ge : 1 / 16 ≤ (1 - p) * (1 - q) := by nlinarith
  have h : p / (1 - p) - q / (1 - q) = (p - q) / ((1 - p) * (1 - q)) := by
    field_simp
    ring
  rw [h, abs_div, abs_mul]
  have habs_prod : |1 - p| * |1 - q| = (1 - p) * (1 - q) := by
    rw [abs_of_pos h1mp_pos, abs_of_pos h1mq_pos]
  rw [habs_prod]
  rw [div_le_iff₀ hprod_pos]
  calc
    |p - q| = |p - q| * 1 := by ring
    _ ≤ |p - q| * (16 * ((1 - p) * (1 - q))) := by nlinarith [abs_nonneg (p - q)]
    _ = 16 * |p - q| * ((1 - p) * (1 - q)) := by ring

/-- The ratio `p/(1-p)` is bounded by `3` when `p ≤ 3/4`. -/
lemma ratio_over_oneminus_le_three {p : ℝ} (hp_ub : p ≤ 3 / 4) :
    p / (1 - p) ≤ 3 := by
  have h1mp_pos : 0 < 1 - p := by linarith
  rw [div_le_iff₀ h1mp_pos]
  linarith

/-- Product difference bound: `|ab - cd| ≤ |a| |b-d| + |d| |a-c|`. -/
lemma abs_mul_sub_mul_le (a b c d : ℝ) :
    |a * b - c * d| ≤ |a| * |b - d| + |d| * |a - c| := by
  have h : a * b - c * d = a * (b - d) + d * (a - c) := by ring
  calc
    |a * b - c * d| = |a * (b - d) + d * (a - c)| := by rw [h]
    _ ≤ |a * (b - d)| + |d * (a - c)| := abs_add_le _ _
    _ = |a| * |b - d| + |d| * |a - c| := by rw [abs_mul, abs_mul]

/-- For `p, q ∈ [1/4, 3/4]` and `t ≤ d`, the power ratio terms satisfy
`|powerRatioTerm p t d - powerRatioTerm q t d| ≤ 32 d |p - q| 3^d`. -/
lemma powerRatioTerm_diff_bound {p q : ℝ}
    (hp : BernoulliPData p) (hq : BernoulliPData q)
    (hp_lb : 1 / 4 ≤ p) (hp_ub : p ≤ 3 / 4)
    (hq_lb : 1 / 4 ≤ q) (hq_ub : q ≤ 3 / 4)
    (t d : ℕ) (ht : t ≤ d) :
    |powerRatioTerm p t d - powerRatioTerm q t d| ≤
      (32 : ℝ) * d * |p - q| * (3 : ℝ) ^ d := by
  unfold powerRatioTerm
  set rp := (1 - p) / p with hrp_def
  set rq := (1 - q) / q with hrq_def
  set sp := p / (1 - p) with hsp_def
  set sq := q / (1 - q) with hsq_def
  have hrp_pos : 0 < rp := ratio_oneminus_over_pos hp
  have hrq_pos : 0 < rq := ratio_oneminus_over_pos hq
  have hsp_pos : 0 < sp := hp.self_div_one_sub_pos
  have hsq_pos : 0 < sq := hq.self_div_one_sub_pos
  have hrp_le : rp ≤ 3 := ratio_oneminus_over_le_three hp_lb
  have hrq_le : rq ≤ 3 := ratio_oneminus_over_le_three hq_lb
  have hsp_le : sp ≤ 3 := ratio_over_oneminus_le_three hp_ub
  have hsq_le : sq ≤ 3 := ratio_over_oneminus_le_three hq_ub
  have abs_rp : |rp| = rp := abs_of_pos hrp_pos
  have abs_rq : |rq| = rq := abs_of_pos hrq_pos
  have abs_sp : |sp| = sp := abs_of_pos hsp_pos
  have abs_sq : |sq| = sq := abs_of_pos hsq_pos
  have hmax_sp_sq : max sp sq ≤ 3 := max_le hsp_le hsq_le
  have hmax_rp_rq : max rp rq ≤ 3 := max_le hrp_le hrq_le
  have hmax_sp_sq_nonneg : 0 ≤ max sp sq := le_max_of_le_left (le_of_lt hsp_pos)
  have hmax_rp_rq_nonneg : 0 ≤ max rp rq := le_max_of_le_left (le_of_lt hrp_pos)
  have hmax_sp_sq_pow : max sp sq ^ (d - t - 1) ≤ 3 ^ (d - t - 1) :=
    pow_le_pow_left₀ hmax_sp_sq_nonneg hmax_sp_sq _
  have hmax_rp_rq_pow : max rp rq ^ (t - 1) ≤ 3 ^ (t - 1) :=
    pow_le_pow_left₀ hmax_rp_rq_nonneg hmax_rp_rq _
  have hrp_pow : rp ^ t ≤ 3 ^ t := pow_le_pow_left₀ (le_of_lt hrp_pos) hrp_le _
  have hsq_pow : sq ^ (d - t) ≤ 3 ^ (d - t) :=
    pow_le_pow_left₀ (le_of_lt hsq_pos) hsq_le _
  have h1 : |sp - sq| ≤ 16 * |p - q| := ratio_inv_diff_bound hp_ub hq_ub
  have h2 : |rp - rq| ≤ 16 * |p - q| := ratio_diff_bound hp_lb hq_lb
  have hpow_sp_sq :
      |sp ^ (d - t) - sq ^ (d - t)| ≤
        |sp - sq| * ((d - t : ℕ) : ℝ) * max |sp| |sq| ^ (d - t - 1) :=
    abs_pow_sub_pow_le sp sq (d - t)
  have hpow_rp_rq :
      |rp ^ t - rq ^ t| ≤ |rp - rq| * t * max |rp| |rq| ^ (t - 1) :=
    abs_pow_sub_pow_le rp rq t
  rw [abs_sp, abs_sq] at hpow_sp_sq
  rw [abs_rp, abs_rq] at hpow_rp_rq
  have habs_pq_nonneg : 0 ≤ |p - q| := abs_nonneg _
  have hterm1_nonneg :
      0 ≤ |sp - sq| * ((d - t : ℕ) : ℝ) * max sp sq ^ (d - t - 1) := by
    exact mul_nonneg
      (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      (pow_nonneg hmax_sp_sq_nonneg _)
  have hterm2_nonneg : 0 ≤ |rp - rq| * t * max rp rq ^ (t - 1) := by
    exact mul_nonneg
      (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      (pow_nonneg hmax_rp_rq_nonneg _)
  have step1 :
      |rp ^ t * sp ^ (d - t) - rq ^ t * sq ^ (d - t)| ≤
        rp ^ t * (|sp - sq| * ((d - t : ℕ) : ℝ) * max sp sq ^ (d - t - 1)) +
          sq ^ (d - t) * (|rp - rq| * t * max rp rq ^ (t - 1)) := by
    calc
      |rp ^ t * sp ^ (d - t) - rq ^ t * sq ^ (d - t)|
          ≤ |rp ^ t| * |sp ^ (d - t) - sq ^ (d - t)| +
              |sq ^ (d - t)| * |rp ^ t - rq ^ t| := abs_mul_sub_mul_le _ _ _ _
      _ = rp ^ t * |sp ^ (d - t) - sq ^ (d - t)| +
            sq ^ (d - t) * |rp ^ t - rq ^ t| := by
          rw [abs_pow, abs_pow, abs_rp, abs_sq]
      _ ≤ rp ^ t * (|sp - sq| * ((d - t : ℕ) : ℝ) * max sp sq ^ (d - t - 1)) +
            sq ^ (d - t) * (|rp - rq| * t * max rp rq ^ (t - 1)) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hpow_sp_sq (pow_nonneg (le_of_lt hrp_pos) _)
          · exact mul_le_mul_of_nonneg_left hpow_rp_rq (pow_nonneg (le_of_lt hsq_pos) _)
  have step2 :
      rp ^ t * (|sp - sq| * ((d - t : ℕ) : ℝ) * max sp sq ^ (d - t - 1)) +
          sq ^ (d - t) * (|rp - rq| * t * max rp rq ^ (t - 1))
        ≤
      3 ^ t * (16 * |p - q| * ((d - t : ℕ) : ℝ) * 3 ^ (d - t - 1)) +
        3 ^ (d - t) * (16 * |p - q| * t * 3 ^ (t - 1)) := by
    apply add_le_add
    · apply mul_le_mul hrp_pow _ hterm1_nonneg (pow_nonneg (by norm_num) _)
      apply mul_le_mul _ hmax_sp_sq_pow (pow_nonneg hmax_sp_sq_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) habs_pq_nonneg) (Nat.cast_nonneg _))
      apply mul_le_mul h1 (le_refl _) (Nat.cast_nonneg _)
        (mul_nonneg (by norm_num) habs_pq_nonneg)
    · apply mul_le_mul hsq_pow _ hterm2_nonneg (pow_nonneg (by norm_num) _)
      apply mul_le_mul _ hmax_rp_rq_pow (pow_nonneg hmax_rp_rq_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) habs_pq_nonneg) (Nat.cast_nonneg _))
      apply mul_le_mul h2 (le_refl _) (Nat.cast_nonneg _)
        (mul_nonneg (by norm_num) habs_pq_nonneg)
  have h3_pos : (0 : ℝ) < 3 := by norm_num
  have h3_ge_1 : (1 : ℝ) ≤ 3 := by norm_num
  calc
    |rp ^ t * sp ^ (d - t) - rq ^ t * sq ^ (d - t)|
        ≤ 3 ^ t * (16 * |p - q| * ((d - t : ℕ) : ℝ) * 3 ^ (d - t - 1)) +
            3 ^ (d - t) * (16 * |p - q| * t * 3 ^ (t - 1)) := le_trans step1 step2
    _ = 16 * |p - q| *
          (3 ^ t * ((d - t : ℕ) : ℝ) * 3 ^ (d - t - 1) +
            3 ^ (d - t) * t * 3 ^ (t - 1)) := by ring
    _ ≤ 16 * |p - q| * (3 ^ t * d * 3 ^ (d - t - 1) +
          3 ^ (d - t) * d * 3 ^ (t - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) habs_pq_nonneg)
        apply add_le_add
        · apply mul_le_mul_of_nonneg_right _ (pow_nonneg (le_of_lt h3_pos) _)
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (le_of_lt h3_pos) _)
          exact Nat.cast_le.mpr (Nat.sub_le d t)
        · apply mul_le_mul_of_nonneg_right _ (pow_nonneg (le_of_lt h3_pos) _)
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (le_of_lt h3_pos) _)
          exact Nat.cast_le.mpr ht
    _ ≤ 16 * |p - q| * (3 ^ t * d * 3 ^ (d - t) +
          3 ^ (d - t) * d * 3 ^ t) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) habs_pq_nonneg)
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _
            (mul_nonneg (pow_nonneg (le_of_lt h3_pos) _) (Nat.cast_nonneg _))
          exact pow_le_pow_right₀ h3_ge_1 (Nat.sub_le (d - t) 1)
        · apply mul_le_mul_of_nonneg_left _
            (mul_nonneg (pow_nonneg (le_of_lt h3_pos) _) (Nat.cast_nonneg _))
          exact pow_le_pow_right₀ h3_ge_1 (Nat.sub_le t 1)
    _ = 16 * |p - q| * (2 * d * 3 ^ t * 3 ^ (d - t)) := by ring
    _ = 16 * |p - q| * (2 * d * (3 ^ t * 3 ^ (d - t))) := by ring
    _ = 16 * |p - q| * (2 * d * 3 ^ (t + (d - t))) := by rw [pow_add]
    _ = 16 * |p - q| * (2 * d * 3 ^ d) := by rw [Nat.add_sub_cancel' ht]
    _ = 32 * d * |p - q| * 3 ^ d := by ring

/-! ### Character summand weights -/

/-- The binomial weight `C(d,t) (n-r)^t r^(d-t) / n^d`, i.e. the probability of `t` successes in
`d` trials with success probability `(n-r)/n`. It is the binomial part of the slice
character-square summand for `p = r/n`. -/
noncomputable def characterBinomialWeight (n r d : ℕ) (t : Fin (d + 1)) : ℝ :=
  (Nat.choose d t.1 : ℝ) *
    ((((n - r : ℕ) : ℝ) ^ t.1) * ((r : ℝ) ^ (d - t.1)) / ((n : ℝ) ^ d))

/-- The correction factor `((r)_t / r^t) · ((n-r)_(d-t) / (n-r)^(d-t)) · (n^d / (n)_d)`, which
turns `characterBinomialWeight` into the hypergeometric weight; `(m)_k` is the descending
factorial. -/
noncomputable def characterCorrectionFactor (n r d : ℕ) (t : Fin (d + 1)) : ℝ :=
  ((r.descFactorial t.1 : ℝ) / (r : ℝ) ^ t.1) *
    (((n - r).descFactorial (d - t.1) : ℝ) /
        ((n - r : ℕ) : ℝ) ^ (d - t.1)) *
      ((n : ℝ) ^ d / (n.descFactorial d : ℝ))

/-- The slice character-square summand for `p = r/n`, written as
`characterBinomialWeight · characterCorrectionFactor`. -/
noncomputable def characterWeightedCorrection (n r d : ℕ) (t : Fin (d + 1)) : ℝ :=
  characterBinomialWeight n r d t * characterCorrectionFactor n r d t

/-- The hypergeometric weight `C(d,t) (ℓ)_t (n-ℓ)_(d-t) / (n)_d = C(ℓ,t) C(n-ℓ,d-t) / C(n,d)`
(`hypergeomWeight_eq_choose_ratio`): the probability that a fixed `d`-set meets a uniformly
random `ℓ`-subset of `[n]` in exactly `t` elements. -/
noncomputable def hypergeomWeight (n ℓ d t : ℕ) : ℝ :=
  (Nat.choose d t : ℝ) * (ℓ.descFactorial t : ℝ) *
      ((n - ℓ).descFactorial (d - t) : ℝ) /
    (n.descFactorial d : ℝ)

/-- The summand `hypergeomWeight · powerRatioTerm` of the slice average of `ω_S²` over an
`ℓ`-slice. -/
noncomputable def characterHypergeomPowerWeight (n ℓ d : ℕ) (p : ℝ) (t : Fin (d + 1)) : ℝ :=
  hypergeomWeight n ℓ d t.1 * powerRatioTerm p t.1 d

/-- The descending-factorial summand of `avg_cubeCharacter_sq_slice_simplify_descFactorial`, with
the ratios `(1-p)/p` and `p/(1-p)` replaced by their values `(n-r)/r` and `r/(n-r)` at `p = r/n`,
equals `characterWeightedCorrection n r d t`. -/
lemma descFactorial_summand_eq_characterWeightedCorrection {n r d : ℕ}
    (t : Fin (d + 1)) (hn : 0 < n) :
    (Nat.choose d t.1 : ℝ) *
        (r.descFactorial t.1 : ℝ) *
          ((n - r).descFactorial (d - t.1) : ℝ) /
            (n.descFactorial d : ℝ) *
        ((((n - r : ℕ) : ℝ) / (r : ℝ)) ^ t.1) *
          (((r : ℝ) / ((n - r : ℕ) : ℝ)) ^ (d - t.1))
      = characterWeightedCorrection n r d t := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hnd_ne : ((n : ℝ) ^ d) ≠ 0 := by
    exact pow_ne_zero _ hn_ne
  simp [characterWeightedCorrection, characterBinomialWeight, characterCorrectionFactor,
    div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, mul_pow, inv_pow, hnd_ne]

/-- The binomial weights sum to `1` (binomial theorem for `((n-r) + r)^d = n^d`). -/
lemma characterBinomialWeight_sum_eq_one {n r d : ℕ} (hn : 0 < n) (hrn : r ≤ n) :
    (∑ t : Fin (d + 1), characterBinomialWeight n r d t) = 1 := by
  classical
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hnd_ne : ((n : ℝ) ^ d) ≠ 0 := pow_ne_zero _ hn_ne
  let a : ℝ := ((n - r : ℕ) : ℝ)
  let b : ℝ := (r : ℝ)
  have hab : a + b = (n : ℝ) := by
    have ha : a = (n : ℝ) - (r : ℝ) := by
      simpa [a] using (Nat.cast_sub hrn : ((n - r : ℕ) : ℝ) = _)
    simp [a, b, ha, add_comm]
  have hpull :
      (∑ t : Fin (d + 1),
            (Nat.choose d t.1 : ℝ) * ((a ^ t.1) * (b ^ (d - t.1)) / ((n : ℝ) ^ d))) =
        (∑ t : Fin (d + 1), (Nat.choose d t.1 : ℝ) * (a ^ t.1) * (b ^ (d - t.1))) /
          ((n : ℝ) ^ d) := by
    classical
    let f : Fin (d + 1) → ℝ :=
      fun t => (Nat.choose d t.1 : ℝ) * (a ^ t.1) * (b ^ (d - t.1))
    have hsum :
        (∑ t : Fin (d + 1), f t * ((n : ℝ) ^ d)⁻¹) =
          (∑ t : Fin (d + 1), f t) * ((n : ℝ) ^ d)⁻¹ := by
      simpa using
        (Finset.sum_mul (s := (Finset.univ : Finset (Fin (d + 1)))) (f := f)
          (a := ((n : ℝ) ^ d)⁻¹)).symm
    simpa [f, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hsum
  have hnum :
      (∑ t : Fin (d + 1), (Nat.choose d t.1 : ℝ) * (a ^ t.1) * (b ^ (d - t.1))) =
        (a + b) ^ d := by
    have hFin :
        (∑ t : Fin (d + 1), (Nat.choose d t.1 : ℝ) * (a ^ t.1) * (b ^ (d - t.1))) =
          Finset.sum (Finset.range (d + 1))
            (fun k => (Nat.choose d k : ℝ) * (a ^ k) * (b ^ (d - k))) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (Fin.sum_univ_eq_sum_range (n := d + 1)
          (fun k : ℕ => (Nat.choose d k : ℝ) * (a ^ k) * (b ^ (d - k))))
    have hbino :
        (a + b) ^ d =
          Finset.sum (Finset.range (d + 1))
            (fun k => (a ^ k) * (b ^ (d - k)) * (Nat.choose d k : ℝ)) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using (add_pow a b d)
    have hswap :
        Finset.sum (Finset.range (d + 1))
            (fun k => (Nat.choose d k : ℝ) * (a ^ k) * (b ^ (d - k))) =
          Finset.sum (Finset.range (d + 1))
            (fun k => (a ^ k) * (b ^ (d - k)) * (Nat.choose d k : ℝ)) := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      simp [mul_assoc, mul_comm]
    rw [hFin, hswap]
    simpa using hbino.symm
  calc
    (∑ t : Fin (d + 1), characterBinomialWeight n r d t)
        =
      (∑ t : Fin (d + 1), (Nat.choose d t.1 : ℝ) * (a ^ t.1) * (b ^ (d - t.1))) /
          ((n : ℝ) ^ d) := by
        simpa [characterBinomialWeight, a, b] using hpull
    _ = ((a + b) ^ d) / ((n : ℝ) ^ d) := by
        rw [hnum]
    _ = 1 := by
        rw [hab]
        field_simp [hnd_ne]

/-- For `0 < r < n`, `d² ≤ min(r, n-r)` and `d²/n ≤ 1/2`, the correction factor satisfies
`|characterCorrectionFactor n r d t - 1| ≤ a + b + a b`, with
`a = d²/r + d²/(n-r) + (d²/r)(d²/(n-r))` and `b = 2d²/n`. This is the estimate in the
character norm comparison of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*. -/
lemma characterCorrectionFactor_deviation {n r d : ℕ} (t : Fin (d + 1))
    (hn : 0 < n) (hr : 0 < r) (hnr : 0 < n - r)
    (hd_sq_r : d ^ 2 ≤ r) (hd_sq_nr : d ^ 2 ≤ n - r) (hd_sq_n : d ^ 2 ≤ n)
    (hε_small : (d : ℝ) ^ 2 / n ≤ 1/2) :
    |characterCorrectionFactor n r d t - 1| ≤
      ((d : ℝ) ^ 2 / r) + ((d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ)) +
        ((d : ℝ) ^ 2 / r) * ((d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ)) +
        (2 * (d : ℝ) ^ 2 / n) +
          (((d : ℝ) ^ 2 / r) + ((d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ)) +
              ((d : ℝ) ^ 2 / r) * ((d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ))) *
            (2 * (d : ℝ) ^ 2 / n) := by
  classical
  let x : ℝ := (r.descFactorial t.1 : ℝ) / (r : ℝ) ^ t.1
  let y : ℝ :=
    ((n - r).descFactorial (d - t.1) : ℝ) / ((n - r : ℕ) : ℝ) ^ (d - t.1)
  let z : ℝ := (n : ℝ) ^ d / (n.descFactorial d : ℝ)
  have hcorr_eq : characterCorrectionFactor n r d t = x * y * z := by
    simp [characterCorrectionFactor, x, y, z, mul_assoc]
  have ht : t.1 ≤ d := Nat.lt_succ_iff.mp t.2
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hnr_pos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr hnr
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hεr_nonneg : 0 ≤ (d : ℝ) ^ 2 / r := div_nonneg (sq_nonneg _) (le_of_lt hr_pos)
  have hεnr_nonneg : 0 ≤ (d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ) :=
    div_nonneg (sq_nonneg _) (le_of_lt hnr_pos)
  have hεn_nonneg : 0 ≤ (2 * (d : ℝ) ^ 2 / n) := by
    have hnum : 0 ≤ (2 : ℝ) * (d : ℝ) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    exact div_nonneg hnum (le_of_lt hn_pos)

  have ht_sq : t.1 ^ 2 ≤ d ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul ht ht
  have ht_sq_r : t.1 ^ 2 ≤ r := le_trans ht_sq hd_sq_r
  have hx_t : |x - 1| ≤ (t.1 : ℝ) ^ 2 / r := by
    simpa [x] using (falling_factorial_ratio_deviation (k := r) (d := t.1) hr ht_sq_r)
  have hx : |x - 1| ≤ (d : ℝ) ^ 2 / r := by
    have ht_sq_cast : (t.1 : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by exact_mod_cast ht_sq
    have : (t.1 : ℝ) ^ 2 / r ≤ (d : ℝ) ^ 2 / r :=
      div_le_div_of_nonneg_right ht_sq_cast (le_of_lt hr_pos)
    exact le_trans hx_t this

  have hdt_le : d - t.1 ≤ d := Nat.sub_le _ _
  have hdt_sq : (d - t.1) ^ 2 ≤ d ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul hdt_le hdt_le
  have hdt_sq_nr : (d - t.1) ^ 2 ≤ n - r := le_trans hdt_sq hd_sq_nr
  have hy_dt : |y - 1| ≤ ((d - t.1 : ℕ) : ℝ) ^ 2 / ((n - r : ℕ) : ℝ) := by
    simpa [y] using
      (falling_factorial_ratio_deviation (k := n - r) (d := d - t.1) hnr hdt_sq_nr)
  have hy : |y - 1| ≤ (d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ) := by
    have hdt_sq_cast : ((d - t.1 : ℕ) : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
      exact_mod_cast hdt_sq
    have :
        ((d - t.1 : ℕ) : ℝ) ^ 2 / ((n - r : ℕ) : ℝ) ≤
          (d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hdt_sq_cast (le_of_lt hnr_pos)
    exact le_trans hy_dt this

  have hz : |z - 1| ≤ 2 * (d : ℝ) ^ 2 / n := by
    simpa [z, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using
      (inverse_falling_factorial_ratio_deviation (n := n) (d := d) hn hd_sq_n hε_small)

  have hxy :
      |x * y - 1| ≤
        (d : ℝ) ^ 2 / r + (d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ) +
          ((d : ℝ) ^ 2 / r) * ((d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ)) := by
    simpa [add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using
      (near_one_mul_bound (x := x) (y := y)
        (ε₁ := (d : ℝ) ^ 2 / r) (ε₂ := (d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ))
        hx hy hεr_nonneg)
  have hεxy_nonneg :
      0 ≤ (d : ℝ) ^ 2 / r + (d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ) +
        ((d : ℝ) ^ 2 / r) * ((d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ)) := by
    have : 0 ≤ ((d : ℝ) ^ 2 / r) * ((d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ)) :=
      mul_nonneg hεr_nonneg hεnr_nonneg
    nlinarith [hεr_nonneg, hεnr_nonneg, this]

  have hxyz :
      |(x * y) * z - 1| ≤
        ((d : ℝ) ^ 2 / r + (d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ) +
            ((d : ℝ) ^ 2 / r) * ((d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ))) +
          (2 * (d : ℝ) ^ 2 / n) +
            (((d : ℝ) ^ 2 / r + (d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ) +
                  ((d : ℝ) ^ 2 / r) * ((d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ))) *
              (2 * (d : ℝ) ^ 2 / n)) := by
    simpa [mul_assoc] using
      (near_one_mul_bound (x := x * y) (y := z)
        (ε₁ :=
          (d : ℝ) ^ 2 / r + (d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ) +
            ((d : ℝ) ^ 2 / r) * ((d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ)))
        (ε₂ := 2 * (d : ℝ) ^ 2 / n) hxy hz hεxy_nonneg)
  simpa [hcorr_eq, mul_assoc] using hxyz

/-- Binomial weights are nonnegative. -/
lemma characterBinomialWeight_nonneg (n r d : ℕ) (t : Fin (d + 1)) :
    0 ≤ characterBinomialWeight n r d t := by
  unfold characterBinomialWeight
  exact mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg
      (mul_nonneg
        (pow_nonneg (Nat.cast_nonneg _) _)
        (pow_nonneg (Nat.cast_nonneg _) _))
      (pow_nonneg (Nat.cast_nonneg _) _))

/-- Hypergeometric weights are nonnegative. -/
lemma hypergeomWeight_nonneg (n ℓ d t : ℕ) : 0 ≤ hypergeomWeight n ℓ d t := by
  unfold hypergeomWeight
  exact div_nonneg
    (mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

/-- Vandermonde's identity indexed by `Fin (d + 1)`:
`∑_t C(ℓ,t) C(n-ℓ,d-t) = C(n,d)` for `ℓ ≤ n`. -/
lemma vandermonde_sum_fin (n ℓ d : ℕ) (hℓn : ℓ ≤ n) :
    ∑ t : Fin (d + 1), ℓ.choose t.1 * (n - ℓ).choose (d - t.1) = n.choose d := by
  have hVand := Nat.add_choose_eq ℓ (n - ℓ) d
  have hsum : ℓ + (n - ℓ) = n := Nat.add_sub_cancel' hℓn
  rw [hsum] at hVand
  rw [hVand]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k m => ℓ.choose k * (n - ℓ).choose m) d]
  exact Fin.sum_univ_eq_sum_range (fun k => ℓ.choose k * (n - ℓ).choose (d - k)) (d + 1)

/-- `C(d,t) · t! · (d-t)! = d!` for `t ≤ d`. -/
lemma hypergeom_factorial_cancel (d t : ℕ) (ht : t ≤ d) :
    d.choose t * t.factorial * (d - t).factorial = d.factorial :=
  Nat.choose_mul_factorial_mul_factorial ht

/-- Each hypergeometric weight equals `C(ℓ,t) C(n-ℓ,d-t) / C(n,d)`. -/
lemma hypergeomWeight_eq_choose_ratio (n ℓ d t : ℕ) (ht : t ≤ d) (hdn : d ≤ n) :
    hypergeomWeight n ℓ d t = (ℓ.choose t * (n - ℓ).choose (d - t) : ℝ) / n.choose d := by
  unfold hypergeomWeight
  rw [Nat.descFactorial_eq_factorial_mul_choose ℓ t,
      Nat.descFactorial_eq_factorial_mul_choose (n - ℓ) (d - t),
      Nat.descFactorial_eq_factorial_mul_choose n d]
  have hfact_cancel : d.choose t * t.factorial * (d - t).factorial = d.factorial :=
    hypergeom_factorial_cancel d t ht
  have hfact_cast : (d.choose t : ℝ) * t.factorial * (d - t).factorial = d.factorial := by
    exact_mod_cast hfact_cancel
  simp only [Nat.cast_mul]
  have hdfact_pos : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hnchoose_pos : (0 : ℝ) < n.choose d := Nat.cast_pos.mpr (Nat.choose_pos hdn)
  rw [div_eq_div_iff (ne_of_gt (mul_pos hdfact_pos hnchoose_pos)) (ne_of_gt hnchoose_pos)]
  calc
    (d.choose t : ℝ) * (t.factorial * ℓ.choose t) *
          ((d - t).factorial * (n - ℓ).choose (d - t)) * n.choose d
        = (d.choose t * t.factorial * (d - t).factorial) *
            (ℓ.choose t * (n - ℓ).choose (d - t) * n.choose d) := by ring
    _ = d.factorial * (ℓ.choose t * (n - ℓ).choose (d - t) * n.choose d) := by
          rw [hfact_cast]
    _ = ℓ.choose t * (n - ℓ).choose (d - t) * (d.factorial * n.choose d) := by ring

/-- For `d ≤ ℓ ≤ n`, the hypergeometric weights sum to one. -/
lemma hypergeomWeight_sum_eq_one (n ℓ d : ℕ) (hd : d ≤ ℓ) (hℓn : ℓ ≤ n) :
    ∑ t : Fin (d + 1), hypergeomWeight n ℓ d t.1 = 1 := by
  have hdn : d ≤ n := Nat.le_trans hd hℓn
  have hchoose_pos : (0 : ℝ) < n.choose d := Nat.cast_pos.mpr (Nat.choose_pos hdn)
  have hterm : ∀ t : Fin (d + 1),
      hypergeomWeight n ℓ d t.1 =
        (ℓ.choose t.1 * (n - ℓ).choose (d - t.1) : ℝ) / n.choose d := by
    intro t
    exact hypergeomWeight_eq_choose_ratio n ℓ d t.1 (Nat.lt_succ_iff.mp t.2) hdn
  simp only [hterm]
  rw [← Finset.sum_div]
  simp_rw [← Nat.cast_mul]
  rw [← Nat.cast_sum, vandermonde_sum_fin n ℓ d hℓn]
  exact div_self (ne_of_gt hchoose_pos)

end Slice
