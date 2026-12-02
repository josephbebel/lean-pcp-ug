import Invariance.FKMW.L2Invariance.StepC
import Invariance.FKMW.L2Invariance.ScalarChiAB
import Slice.Harmonic.NormComparison
import Slice.Harmonic.CharacterNorm.PLike
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
open Finset

/-!
# Binomial-ratio bounds for p-like slice sizes (Lemma 5.2)

These are elementary estimates for the degree scalars of the ℓ-slice quadratic form in the proof
of Lemma 5.2 of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*. By
`sliceL2Scalar_eq_choose_ratio_div_choose_ratio_of_chiAB`, the scalar `sliceL2Scalar … s` of
`Q_ℓ(f) = E_{T∼ν_ℓ}[(harmonicExtension f)(1_T)²]` on `Edeg s` is a quotient of two ratios
`sliceChooseRatio n ℓ s = C(n-2s, ℓ-s) / C(n, ℓ)`. This file proves:

* `alpha_le_alpha_of_isPLikeSlice` and `qMulOneSub_q_pow_le_pMulOneSub_p_pow_of_isPLikeSlice`:
  for `ℓ` `p`-like (`|ℓ/n - p| ≤ √(p(1-p)/n)`) and `q = ℓ/n`,
  `(q(1-q))^d ≤ (p(1-p))^d (1 + d δ (e - 1))` with `δ = √(p(1-p)/n) / (p(1-p))`, provided `d δ ≤ 1`;
  this is an explicit form of the paper's `(2q(1-q))^d = (2p(1-p))^d (1 ± O_p(d/√n))`;
* `sliceChooseRatio_le_one_add_mul_qMulOneSub_q_pow`:
  `sliceChooseRatio n ℓ d ≤ (1 + 4d²/n) (q(1-q))^d` when `(2d)² ≤ n`;
* `sliceL2Scalar_eq_choose_ratio_div_choose_ratio`: the formula for `sliceL2Scalar … s` for every
  `s ≤ min r (n-r)` with `s ≤ ℓ`.
-/

namespace Invariance.FKMW
open Boolean Slice ForMathlib

open BigOperators Real

/-! ## Elementary exp/convexity bound -/

/-- Convexity of `exp` on `[0,1]`: `exp x ≤ 1 + x (e - 1)` for `x ∈ [0,1]`. -/
lemma exp_le_one_add_mul_exp_one_sub_one_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp x ≤ 1 + x * (Real.exp 1 - 1) := by
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  -- Convexity of `exp` gives a linear upper bound on `[0,1]` by interpolation between `0` and `1`.
  have hconv := (convexOn_exp : ConvexOn ℝ Set.univ Real.exp).2
  have h :=
    hconv (x := (0 : ℝ)) (by simp) (y := (1 : ℝ)) (by simp)
      (a := 1 - x) (b := x) (by linarith) hx0 (by ring)
  simpa [Real.exp_zero, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm,
    mul_comm, one_mul, mul_one, two_mul, add_mul, mul_add] using h

/-- `(1 + x)^d ≤ exp(d x)` for `x ≥ 0`. -/
lemma pow_one_add_le_exp_nat_mul {x : ℝ} {d : ℕ} (hx : 0 ≤ x) :
    (1 + x) ^ d ≤ Real.exp ((d : ℝ) * x) := by
  induction d with
  | zero =>
      simp
  | succ d ih =>
      have h1 : 1 + x ≤ Real.exp x := by
        simpa [add_comm] using (Real.add_one_le_exp x)
      have hnonneg : 0 ≤ 1 + x := by linarith
      calc
        (1 + x) ^ (d + 1) = (1 + x) ^ d * (1 + x) := by simp [pow_succ]
        _ ≤ Real.exp ((d : ℝ) * x) * Real.exp x := by
              exact mul_le_mul ih h1 hnonneg (Real.exp_nonneg _)
        _ = Real.exp (((d : ℝ) * x) + x) := by
              simp [Real.exp_add]
        _ = Real.exp (((d + 1 : ℕ) : ℝ) * x) := by
              simp [Nat.cast_add, Nat.cast_one, add_mul]

/-- `(1 + x)^d ≤ 1 + d x (e - 1)` for `x ≥ 0` with `d x ≤ 1`. -/
lemma pow_one_add_le_one_add_mul_exp_one_sub_one_mul
    {x : ℝ} {d : ℕ} (hx : 0 ≤ x) (hdx : (d : ℝ) * x ≤ 1) :
    (1 + x) ^ d ≤ 1 + ((d : ℝ) * x) * (Real.exp 1 - 1) := by
  have hle : (1 + x) ^ d ≤ Real.exp ((d : ℝ) * x) := pow_one_add_le_exp_nat_mul (d := d) hx
  have hxIcc : ((d : ℝ) * x) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨?_, hdx⟩
    exact mul_nonneg (by exact_mod_cast (Nat.zero_le d)) hx
  have hexp :
      Real.exp ((d : ℝ) * x) ≤ 1 + ((d : ℝ) * x) * (Real.exp 1 - 1) := by
    simpa using exp_le_one_add_mul_exp_one_sub_one_of_mem_Icc hxIcc
  exact le_trans hle hexp

/-! ## `p`-like comparison for `alpha(q) = (2*q*(1-q))^d` -/

/-- `|q(1-q) - p(1-p)| ≤ |q - p|` for `p, q ∈ [0,1]`. -/
lemma abs_mul_one_sub_sub_mul_one_sub_le_abs_sub
    {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    |q * (1 - q) - p * (1 - p)| ≤ |q - p| := by
  -- `q(1-q) - p(1-p) = (q-p) * (1 - (p+q))`, and `|1-(p+q)| ≤ 1` on `[0,1]`.
  have hrewrite : q * (1 - q) - p * (1 - p) = (q - p) * (1 - (p + q)) := by ring
  rw [hrewrite, abs_mul]
  have hbound : |1 - (p + q)| ≤ 1 := by
    have hpq : p + q ∈ Set.Icc (0 : ℝ) 2 := by
      refine ⟨?_, ?_⟩
      · have := add_nonneg hp.1 hq.1
        simpa using this
      · have := add_le_add hp.2 hq.2
        linarith
    -- `p+q ∈ [0,2]` implies `1-(p+q) ∈ [-1,1]`.
    have h' : (1 - (p + q)) ∈ Set.Icc (-1 : ℝ) 1 := by
      refine ⟨?_, ?_⟩ <;> linarith [hpq.1, hpq.2]
    exact abs_le.2 h'
  calc
    |q - p| * |1 - (p + q)| ≤ |q - p| * 1 := by
      exact mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
    _ = |q - p| := by ring

/-- For `0 < ℓ < n` with `ℓ` `p`-like and `d δ ≤ 1`, where `δ = √(p(1-p)/n) / (p(1-p))`:
`(2 (ℓ/n) (1 - ℓ/n))^d ≤ (2p(1-p))^d (1 + d δ (e - 1))`. -/
lemma alpha_le_alpha_of_isPLikeSlice
    {n ℓ d : ℕ} (p : ℝ)
    (hp : BernoulliPData p)
    (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < n)
    (hplike : isPLikeSlice n ℓ p)
    (hdx : (d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p))) ≤ 1) :
    (2 * ((ℓ : ℝ) / n) * (1 - (ℓ : ℝ) / n)) ^ d ≤
      (2 * p * (1 - p)) ^ d *
        (1 + ((d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) * (Real.exp 1 - 1)) := by
  classical
  have hn_pos : (0 : ℝ) < n := by
    have : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ_pos
    have : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le this (Nat.cast_le.mpr (Nat.le_of_lt hℓ_lt))
    simpa using this
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  set q : ℝ := (ℓ : ℝ) / n
  have hq0 : 0 ≤ q := by
    have : 0 ≤ (ℓ : ℝ) := Nat.cast_nonneg _
    exact div_nonneg this (le_of_lt hn_pos)
  have hq1 : q ≤ 1 := by
    have hℓ_le : (ℓ : ℝ) ≤ n := by exact Nat.cast_le.mpr (Nat.le_of_lt hℓ_lt)
    simpa [q] using (div_le_one hn_pos).2 hℓ_le
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := hp.mem_Icc
  have hqIcc : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq0, hq1⟩

  have hqp : |q - p| ≤ Real.sqrt (p * (1 - p) / n) := by
    -- `isPLikeSlice` is stated with `|(ℓ/n) - p|`.
    simpa [isPLikeSlice, q, abs_sub_comm, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hplike

  have hb_pos : 0 < p * (1 - p) := hp.prod_pos
  have hb_ne : (p * (1 - p)) ≠ 0 := hp.prod_ne_zero
  have habs :
      |q * (1 - q) - p * (1 - p)| ≤ Real.sqrt (p * (1 - p) / n) := by
    have hL : |q * (1 - q) - p * (1 - p)| ≤ |q - p| :=
      abs_mul_one_sub_sub_mul_one_sub_le_abs_sub (p := p) (q := q) hpIcc hqIcc
    exact le_trans hL hqp
  -- Relative bound: `q(1-q) ≤ p(1-p) * (1 + δ)` with δ = sqrt(b/n)/b.
  have hrel :
      q * (1 - q) ≤ p * (1 - p) *
        (1 + Real.sqrt (p * (1 - p) / n) / (p * (1 - p))) := by
    have : q * (1 - q) ≤ p * (1 - p) + Real.sqrt (p * (1 - p) / n) := by
      -- `a ≤ b + |a-b|`.
      have := le_trans (le_abs_self (q * (1 - q) - p * (1 - p))) habs
      linarith
    -- Factor out `p(1-p)` using `b*(1+s/b) = b+s`.
    have hEq :
        p * (1 - p) * (1 + Real.sqrt (p * (1 - p) / n) / (p * (1 - p))) =
          p * (1 - p) + Real.sqrt (p * (1 - p) / n) := by
      have hdiv : Real.sqrt (p * (1 - p) / n) / (p * (1 - p)) * (p * (1 - p)) =
          Real.sqrt (p * (1 - p) / n) := div_mul_cancel₀ _ hb_ne
      calc p * (1 - p) * (1 + Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))
          = p * (1 - p) * 1 + p * (1 - p) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p))) := by ring
        _ = p * (1 - p) + (Real.sqrt (p * (1 - p) / n) / (p * (1 - p))) * (p * (1 - p)) := by ring
        _ = p * (1 - p) + Real.sqrt (p * (1 - p) / n) := by rw [hdiv]
    linarith [hEq]
  -- Multiply by 2 and raise to power.
  have hrel2 :
      2 * q * (1 - q) ≤ (2 * (p * (1 - p))) *
        (1 + Real.sqrt (p * (1 - p) / n) / (p * (1 - p))) := by
    nlinarith [hrel]
  have hpos : 0 ≤ 2 * (p * (1 - p)) := by nlinarith [le_of_lt hb_pos]
  have hpow :=
    pow_le_pow_left₀ (by nlinarith [hq0, hq1]) hrel2 d
  -- Split the RHS into `alpha(p) * (1 + δ)^d` and bound `(1+δ)^d` linearly.
  have hsplit :
      (2 * (p * (1 - p)) * (1 + Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) ^ d =
        (2 * p * (1 - p)) ^ d *
          (1 + Real.sqrt (p * (1 - p) / n) / (p * (1 - p))) ^ d := by
    have hassoc : 2 * (p * (1 - p)) = 2 * p * (1 - p) := by ring
    rw [hassoc, mul_pow]
  have hδ_nonneg : 0 ≤ Real.sqrt (p * (1 - p) / n) / (p * (1 - p)) := by
    have hroot : 0 ≤ Real.sqrt (p * (1 - p) / n) := Real.sqrt_nonneg _
    exact div_nonneg hroot (le_of_lt hb_pos)
  have hpow1 :
      (1 + Real.sqrt (p * (1 - p) / n) / (p * (1 - p))) ^ d ≤
        1 + ((d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) * (Real.exp 1 - 1) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (pow_one_add_le_one_add_mul_exp_one_sub_one_mul
        (x := Real.sqrt (p * (1 - p) / n) / (p * (1 - p))) (d := d) hδ_nonneg hdx)
  calc
    (2 * q * (1 - q)) ^ d ≤
        (2 * (p * (1 - p)) * (1 + Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) ^ d := hpow
    _ = (2 * p * (1 - p)) ^ d *
          (1 + Real.sqrt (p * (1 - p) / n) / (p * (1 - p))) ^ d := by
          simpa [q, mul_assoc, mul_left_comm, mul_comm] using hsplit
    _ ≤ (2 * p * (1 - p)) ^ d *
          (1 + ((d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) * (Real.exp 1 - 1)) := by
          have h2pp_pos : 0 < 2 * p * (1 - p) := by nlinarith [hp.prod_pos]
          exact mul_le_mul_of_nonneg_left hpow1 (pow_nonneg (le_of_lt h2pp_pos) d)
    _ = (2 * p * (1 - p)) ^ d *
          (1 + ((d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) * (Real.exp 1 - 1)) := rfl

/-! ## Choose-ratio bounds for p-like slice sizes -/

/-- The binomial ratio `C(n-2d, ℓ-d) / C(n, ℓ)` appearing in the degree scalars of the ℓ-slice
quadratic form. -/
noncomputable def sliceChooseRatio (n ℓ d : ℕ) : ℝ :=
  (Nat.choose (n - 2 * d) (ℓ - d) : ℝ) / (Nat.choose n ℓ : ℝ)

/-- `sliceChooseRatio n ℓ d = ℓ^{(d)} (n-ℓ)^{(d)} / n^{(2d)}` in falling factorials, for
`d ≤ ℓ ≤ n` and `d ≤ n - ℓ`. -/
lemma sliceChooseRatio_eq_descFactorial_ratio {n ℓ d : ℕ}
    (hℓn : ℓ ≤ n) (hd : d ≤ ℓ) (hd' : d ≤ n - ℓ) :
    sliceChooseRatio n ℓ d =
      ((ℓ.descFactorial d : ℝ) * ((n - ℓ).descFactorial d : ℝ)) / (n.descFactorial (2 * d) : ℝ) := by
  simpa [sliceChooseRatio] using
    (choose_ratio_eq_descFactorial_ratio (n := n) (r := ℓ) (d := d) hℓn hd hd')

lemma q_mul_one_sub_q_pow_eq_chooseForm {n ℓ d : ℕ}
    (hn : (n : ℝ) ≠ 0) (hℓn : ℓ ≤ n) :
    let q : ℝ := (ℓ : ℝ) / n
    (q * (1 - q)) ^ d =
      ((ℓ : ℝ) ^ d * ((n - ℓ : ℕ) : ℝ) ^ d) / (n : ℝ) ^ (2 * d) := by
  intro q
  -- Rewrite `1 - q = (n-ℓ)/n`.
  have h1 : 1 - q = ((n - ℓ : ℕ) : ℝ) / n := by
    have hrewrite : 1 - (ℓ : ℝ) / n = ((n : ℝ) - (ℓ : ℝ)) / n := by
      field_simp [hn]
    have hsub : (n : ℝ) - (ℓ : ℝ) = ((n - ℓ : ℕ) : ℝ) := by
      simp [Nat.cast_sub hℓn]
    simp only [q, hrewrite, hsub]
  have h2d : (2 * d : ℕ) = d + d := by omega
  simp only [q, h1, mul_pow, div_pow]
  rw [h2d, pow_add]
  field_simp [hn]

/-- For `0 < ℓ ≤ n`, `d ≤ min ℓ (n-ℓ)` and `(2d)² ≤ n`, with `q = ℓ/n`:
`sliceChooseRatio n ℓ d ≤ (1 + 4d²/n) (q(1-q))^d`. -/
lemma sliceChooseRatio_le_one_add_mul_qMulOneSub_q_pow {n ℓ d : ℕ}
    (hn : 0 < n) (hℓ_pos : 0 < ℓ) (hℓn : ℓ ≤ n)
    (hd : d ≤ ℓ) (hd' : d ≤ n - ℓ)
    (hd_sq_n : (2 * d) ^ 2 ≤ n) :
    let q : ℝ := (ℓ : ℝ) / n
    sliceChooseRatio n ℓ d ≤
      (1 + 4 * (d : ℝ) ^ 2 / n) * (q * (1 - q)) ^ d := by
  intro q
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have h2d_le_n : 2 * d ≤ n := by
    -- From `(2d)^2 ≤ n` derive `2d ≤ n`.
    by_cases hd0 : d = 0
    · subst hd0; simp
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      have h2d_pos : 0 < 2 * d := Nat.mul_pos (by norm_num : 0 < 2) hd_pos
      have h_sq : 2 * d ≤ (2 * d) ^ 2 := Nat.le_self_pow (by norm_num : 2 ≠ 0) (2 * d)
      exact Nat.le_trans h_sq hd_sq_n
  have hdesc_pos : 0 < n.descFactorial (2 * d) := Nat.descFactorial_pos.mpr h2d_le_n
  have hdesc_posR : (0 : ℝ) < (n.descFactorial (2 * d) : ℝ) := Nat.cast_pos.mpr hdesc_pos

  have hEq := sliceChooseRatio_eq_descFactorial_ratio (n := n) (ℓ := ℓ) (d := d) hℓn hd hd'
  -- Upper-bound the numerator descFactorials by powers.
  have hℓ_df_le : (ℓ.descFactorial d : ℝ) ≤ (ℓ : ℝ) ^ d := by
    exact_mod_cast (Nat.descFactorial_le_pow ℓ d)
  have hnr_df_le : ((n - ℓ).descFactorial d : ℝ) ≤ ((n - ℓ : ℕ) : ℝ) ^ d := by
    exact_mod_cast (Nat.descFactorial_le_pow (n - ℓ) d)
  have hnum_le :
      (ℓ.descFactorial d : ℝ) * ((n - ℓ).descFactorial d : ℝ) ≤
        (ℓ : ℝ) ^ d * ((n - ℓ : ℕ) : ℝ) ^ d := by
    have hℓ_nonneg : 0 ≤ (ℓ.descFactorial d : ℝ) := by positivity
    exact mul_le_mul hℓ_df_le hnr_df_le (by positivity) (by positivity)
  -- Divide by the positive denominator.
  have hratio_le :
      sliceChooseRatio n ℓ d ≤
        ((ℓ : ℝ) ^ d * ((n - ℓ : ℕ) : ℝ) ^ d) / (n.descFactorial (2 * d) : ℝ) := by
    rw [hEq]
    exact div_le_div_of_nonneg_right hnum_le (le_of_lt hdesc_posR)

  -- Bound the inverse falling-factorial ratio by `1 + 4 d^2 / n`.
  have hInv_abs :=
    inverse_falling_factorial_deviation (n := n) (d := d) hn hd_sq_n
  have hInv_ge_one :
      1 ≤ (n : ℝ) ^ (2 * d) / (n.descFactorial (2 * d) : ℝ) := by
    have hden_pos : (0 : ℝ) < (n.descFactorial (2 * d) : ℝ) := hdesc_posR
    rw [one_le_div hden_pos]
    have h := Nat.descFactorial_le_pow n (2 * d)
    calc (n.descFactorial (2 * d) : ℝ) ≤ ((n ^ (2 * d) : ℕ) : ℝ) := by exact_mod_cast h
      _ = (n : ℝ) ^ (2 * d) := by simp [Nat.cast_pow]
  have hInv_le :
      (n : ℝ) ^ (2 * d) / (n.descFactorial (2 * d) : ℝ) ≤ 1 + 4 * (d : ℝ) ^ 2 / n := by
    have hsub := (abs_le.mp hInv_abs).2
    -- `abs` inequality yields `ratio - 1 ≤ 4 d^2 / n`.
    have hsub' :
        (n : ℝ) ^ (2 * d) / (n.descFactorial (2 * d) : ℝ) - 1 ≤ 4 * (d : ℝ) ^ 2 / n := by
      have hnonneg : 0 ≤ (n : ℝ) ^ (2 * d) / (n.descFactorial (2 * d) : ℝ) - 1 := by
        linarith [hInv_ge_one]
      exact hsub
    linarith

  have hq_pow :
      (q * (1 - q)) ^ d =
        ((ℓ : ℝ) ^ d * ((n - ℓ : ℕ) : ℝ) ^ d) / (n : ℝ) ^ (2 * d) := by
    simpa [q] using (q_mul_one_sub_q_pow_eq_chooseForm (n := n) (ℓ := ℓ) (d := d) hn_ne hℓn)

  -- Combine: `((ℓ^d * (n-ℓ)^d)/desc) = (n^(2d)/desc) * ((ℓ^d*(n-ℓ)^d)/n^(2d))`.
  have hn2d_ne : (n : ℝ) ^ (2 * d) ≠ 0 := by
    exact pow_ne_zero _ hn_ne
  have hsplit :
      ((ℓ : ℝ) ^ d * ((n - ℓ : ℕ) : ℝ) ^ d) / (n.descFactorial (2 * d) : ℝ) =
        ((n : ℝ) ^ (2 * d) / (n.descFactorial (2 * d) : ℝ)) *
          (((ℓ : ℝ) ^ d * ((n - ℓ : ℕ) : ℝ) ^ d) / (n : ℝ) ^ (2 * d)) := by
    field_simp [hn2d_ne]
  calc
    sliceChooseRatio n ℓ d
        ≤ ((ℓ : ℝ) ^ d * ((n - ℓ : ℕ) : ℝ) ^ d) / (n.descFactorial (2 * d) : ℝ) := hratio_le
    _ = ((n : ℝ) ^ (2 * d) / (n.descFactorial (2 * d) : ℝ)) *
          (((ℓ : ℝ) ^ d * ((n - ℓ : ℕ) : ℝ) ^ d) / (n : ℝ) ^ (2 * d)) := hsplit
    _ ≤ (1 + 4 * (d : ℝ) ^ 2 / n) *
          (((ℓ : ℝ) ^ d * ((n - ℓ : ℕ) : ℝ) ^ d) / (n : ℝ) ^ (2 * d)) := by
          exact mul_le_mul_of_nonneg_right hInv_le (by positivity)
    _ = (1 + 4 * (d : ℝ) ^ 2 / n) * (q * (1 - q)) ^ d := by
          simp only [hq_pow]

/-- `alpha_le_alpha_of_isPLikeSlice` without the factor `2^d`: for `ℓ` `p`-like and `d δ ≤ 1`,
`(q(1-q))^d ≤ (p(1-p))^d (1 + d δ (e - 1))` with `q = ℓ/n`. -/
lemma qMulOneSub_q_pow_le_pMulOneSub_p_pow_of_isPLikeSlice
    {n ℓ d : ℕ} (p : ℝ)
    (hp : BernoulliPData p)
    (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < n)
    (hplike : isPLikeSlice n ℓ p)
    (hdx : (d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p))) ≤ 1) :
    let q : ℝ := (ℓ : ℝ) / n
    (q * (1 - q)) ^ d ≤
      (p * (1 - p)) ^ d *
        (1 + ((d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) * (Real.exp 1 - 1)) := by
  intro q
  have h :=
    alpha_le_alpha_of_isPLikeSlice (n := n) (ℓ := ℓ) (d := d) p hp hℓ_pos hℓ_lt
      hplike hdx
  have h2pos : 0 < (2 : ℝ) ^ d := pow_pos (by norm_num : (0 : ℝ) < 2) d
  have h2ne : (2 : ℝ) ^ d ≠ 0 := ne_of_gt h2pos
  -- Rewrite `(2 * q * (1-q))^d` as `2^d * (q(1-q))^d`.
  have hleft : (2 * q * (1 - q)) ^ d = (2 : ℝ) ^ d * (q * (1 - q)) ^ d := by
    rw [show 2 * q * (1 - q) = 2 * (q * (1 - q)) by ring, mul_pow]
  have hright : (2 * p * (1 - p)) ^ d = (2 : ℝ) ^ d * (p * (1 - p)) ^ d := by
    rw [show 2 * p * (1 - p) = 2 * (p * (1 - p)) by ring, mul_pow]
  have h2 : (2 : ℝ) ^ d * (q * (1 - q)) ^ d ≤
      (2 : ℝ) ^ d * (p * (1 - p)) ^ d *
        (1 + ((d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) * (Real.exp 1 - 1)) := by
    rw [← hleft, ← hright]; exact h
  have hinv_pos : 0 < ((2 : ℝ) ^ d)⁻¹ := inv_pos.2 h2pos
  have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hinv_pos)
  simp only [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul] at h3
  exact h3

/-! ## The degree scalars in closed form -/

/-- The degree scalar of the ℓ-slice quadratic form on `Edeg s`, for `s ≤ min r (n-r)` and
`s ≤ ℓ`: `c_ℓ(s) = (C(n-2s, ℓ-s)/C(n, ℓ)) / (C(n-2s, r-s)/C(n, r))`. The proof evaluates on
`chiAB A B` for disjoint `A`, `B` of size `s`. -/
lemma sliceL2Scalar_eq_choose_ratio_div_choose_ratio
    {n r ℓ s : ℕ} [DecidableEq (Fin n)] [Nonempty (Slice n r)]
    (hr : 0 < r) (hrn : r < n) (hℓn : ℓ ≤ n)
    (hsdeg : s ≤ min r (n - r)) (hsℓ : s ≤ ℓ) :
    sliceL2Scalar (n := n) (r := r) (ℓ := ℓ) hr hrn hℓn s =
      (((Nat.choose (n - 2 * s) (ℓ - s) : ℝ) / (Nat.choose n ℓ : ℝ)) /
        ((Nat.choose (n - 2 * s) (r - s) : ℝ) / (Nat.choose n r : ℝ))) := by
  classical
  have hrn_le : r ≤ n := le_of_lt hrn
  have hs_le_r : s ≤ r := le_trans hsdeg (Nat.min_le_left _ _)
  have hs_le_nr : s ≤ n - r := le_trans hsdeg (Nat.min_le_right _ _)
  have h2s_le_n : 2 * s ≤ n := by
    have h := Nat.add_le_add hs_le_r hs_le_nr
    have h' : s + s ≤ n := by
      simpa [Nat.add_sub_cancel' hrn_le] using h
    simpa [Nat.two_mul] using h'
  rcases YoungBasis.exists_disjoint_finsets_card_eq_of_two_mul_le (n := n) (s := s) h2s_le_n with
    ⟨A, B, hAcard, hBcard, hdisj⟩
  have hcardAB : A.card = B.card := by simp [hAcard, hBcard]
  have hdegAB : A.card ≤ min r (n - r) := by simpa [hAcard] using hsdeg
  have hAleℓ : A.card ≤ ℓ := by simpa [hAcard] using hsℓ
  simpa [hAcard] using
    (sliceL2Scalar_eq_choose_ratio_div_choose_ratio_of_chiAB (n := n) (r := r) (ℓ := ℓ)
      (hr := hr) (hrn := hrn) (hℓn := hℓn) (A := A) (B := B) hcardAB hdisj hdegAB hAleℓ)

end Invariance.FKMW
