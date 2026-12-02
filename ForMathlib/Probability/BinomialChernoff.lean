import Mathlib

/-!
# A lower-tail Chernoff bound for the binomial distribution

For `0 ≤ p ≤ 1`, `μ = w p` and `0 ≤ s ≤ μ`,
`P(Bin(w,p) < s) = ∑_{m < s} C(w,m) p^m (1-p)^(w-m) ≤ exp(-(μ - s)² / (2μ))`
(`binom_lowerTail_chernoff`), and in the multiplicative form
`P(Bin(w,p) < (1-δ) w p) ≤ exp(-δ² w p / 2)` for `0 ≤ δ ≤ 1` (`binom_lowerTail_chernoff_mul`).

Proof: the moment generating function identity
`∑_m C(w,m) p^m (1-p)^(w-m) e^{-λm} = (1 - p + p e^{-λ})^w` (binomial theorem), Markov's
inequality on the finite sum, `1 + x ≤ eˣ`, and `e^{-λ} ≤ 1 - λ + λ²/2` (`λ ≥ 0`), at
`λ = (μ - s)/μ`.

The weights are written out explicitly (they are `Boolean.Friedgut.binomW`), so this file depends
on Mathlib only.
-/

open Finset Real

namespace ForMathlib

/-- `e^{-x} ≤ 1 - x + x²/2` for `x ≥ 0`. -/
theorem exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
  norm_num at h
  have hpos : 0 < 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  have hprod : 1 ≤ (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6) := by
    nlinarith [pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5]
  have hexp : 1 ≤ (1 - x + x ^ 2 / 2) * exp x := by
    refine hprod.trans (mul_le_mul_of_nonneg_left ?_ hpos.le)
    linarith
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (exp_pos x)]
  linarith

/-- The binomial moment generating function: `E[e^{-λ X}] = (1 - p + p e^{-λ})^w` for
`X ~ Bin(w,p)`. -/
theorem sum_binom_mul_exp (w : ℕ) (p l : ℝ) :
    ∑ m ∈ range (w + 1), (w.choose m : ℝ) * p ^ m * (1 - p) ^ (w - m) * exp (-l * m) =
      (1 - p + p * exp (-l)) ^ w := by
  rw [show 1 - p + p * exp (-l) = p * exp (-l) + (1 - p) by ring, add_pow]
  refine sum_congr rfl fun m _ => ?_
  rw [show -l * (m : ℝ) = m * (-l) by ring, Real.exp_nat_mul, mul_pow]
  ring

/-- **Chernoff lower tail.** For `0 ≤ p ≤ 1` and `0 ≤ s ≤ wp`,
`P(Bin(w,p) < s) ≤ exp(-(wp - s)² / (2wp))`. -/
theorem binom_lowerTail_chernoff {w : ℕ} {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s)
    (hs : s ≤ w * p) :
    ∑ m ∈ (range (w + 1)).filter (fun m : ℕ => (m : ℝ) < s),
        (w.choose m : ℝ) * p ^ m * (1 - p) ^ (w - m) ≤
      exp (-(w * p - s) ^ 2 / (2 * (w * p))) := by
  set μ := (w : ℝ) * p with hμ
  have hq : 0 ≤ 1 - p := by linarith
  have hb : ∀ m, 0 ≤ (w.choose m : ℝ) * p ^ m * (1 - p) ^ (w - m) := fun m => by positivity
  rcases (show 0 ≤ μ by positivity).eq_or_lt with hμ0 | hμ0
  · -- `μ = 0` forces `s = 0`: the sum is empty
    have hs' : s = 0 := le_antisymm (hμ0 ▸ hs) hs0
    have : (range (w + 1)).filter (fun m : ℕ => (m : ℝ) < s) = ∅ := by
      ext m; simp [hs']
    rw [this, sum_empty]
    exact (exp_pos _).le
  set l := (μ - s) / μ with hl
  have hl0 : 0 ≤ l := div_nonneg (by linarith) hμ0.le
  -- Markov: on `m < s`, `1 ≤ e^{λ s} e^{-λ m}`
  have hmarkov : ∑ m ∈ (range (w + 1)).filter (fun m : ℕ => (m : ℝ) < s),
      (w.choose m : ℝ) * p ^ m * (1 - p) ^ (w - m) ≤
      exp (l * s) * (1 - p + p * exp (-l)) ^ w := by
    rw [← sum_binom_mul_exp, mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun m : ℕ => (m : ℝ) < s) _) fun m _ _ => ?_)
    · refine sum_le_sum fun m hm => ?_
      have hms : (m : ℝ) < s := (mem_filter.mp hm).2
      have h1 : 1 ≤ exp (l * s) * exp (-l * m) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      have := mul_le_mul_of_nonneg_left h1 (hb m)
      linarith
    · have := hb m; positivity
  -- `1 - p + p e^{-λ} ≤ exp(p (e^{-λ} - 1))`
  have hbase0 : 0 ≤ 1 - p + p * exp (-l) := by positivity
  have hbase : 1 - p + p * exp (-l) ≤ exp (p * (exp (-l) - 1)) := by
    have := Real.add_one_le_exp (p * (exp (-l) - 1)); linarith
  have hpow : (1 - p + p * exp (-l)) ^ w ≤ exp (μ * (exp (-l) - 1)) := by
    refine (pow_le_pow_left₀ hbase0 hbase w).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul, hμ]; ring_nf
  have hq2 := exp_neg_le_quadratic hl0
  have hexp : l * s + μ * (exp (-l) - 1) ≤ -(μ - s) ^ 2 / (2 * μ) := by
    have h1 : μ * (exp (-l) - 1) ≤ μ * (-l + l ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hμ0.le
    have h2 : l * s + μ * (-l + l ^ 2 / 2) = -(μ - s) ^ 2 / (2 * μ) := by
      rw [hl]; field_simp; ring
    linarith
  calc _ ≤ exp (l * s) * (1 - p + p * exp (-l)) ^ w := hmarkov
    _ ≤ exp (l * s) * exp (μ * (exp (-l) - 1)) :=
        mul_le_mul_of_nonneg_left hpow (exp_pos _).le
    _ = exp (l * s + μ * (exp (-l) - 1)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hexp

/-- **Chernoff lower tail, multiplicative form.** For `0 ≤ p ≤ 1` and `0 ≤ δ ≤ 1`,
`P(Bin(w,p) < (1-δ) w p) ≤ exp(-δ² w p / 2)`. -/
theorem binom_lowerTail_chernoff_mul {w : ℕ} {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∑ m ∈ (range (w + 1)).filter (fun m : ℕ => (m : ℝ) < (1 - δ) * (w * p)),
        (w.choose m : ℝ) * p ^ m * (1 - p) ^ (w - m) ≤
      exp (-(δ ^ 2 * (w * p)) / 2) := by
  have hμ : 0 ≤ (w : ℝ) * p := by positivity
  refine (binom_lowerTail_chernoff hp0 hp1 (by nlinarith) (by nlinarith)).trans ?_
  rcases hμ.eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · apply le_of_eq; congr 1; field_simp; ring

end ForMathlib
