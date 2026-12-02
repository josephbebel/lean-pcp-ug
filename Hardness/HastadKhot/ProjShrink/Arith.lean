import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# The two numerical inputs of Håstad's Lemma 6.9

Reference: Johan Håstad, *Some optimal inapproximability results*, JACM 48 (2001), Appendix A.

Håstad's Appendix A runs a supermartingale argument whose two quantitative ingredients are
proved here.  Both are real arithmetic; the combinatorial part of the argument is in
`Hardness.HastadKhot.ProjShrink.Core`.

* `rpow_add_seven_mul_le` is the paper's per-group weight inequality.  A group of `d` distinct
  projections splits into eight classes; if the largest two have `l ≥ m` elements then
  `d ≤ l + 7m`, and the exponent `c = 1/35` is exactly what makes
  `(l + 7m)^c ≤ l^c + m^c/5` hold.
* `chord3` is the paper's averaging step, its
  `(2/3)w⁻¹ + (1/3)(w+b)⁻¹ ≤ (w + b/5)⁻¹`, in the unnormalised form used here.

**The two constants are tied to each other.**  Writing `λ` for the coefficient of `m^c` in the
first inequality, `chord3` forces `λ(3W + 2B) ≤ W` for all `0 ≤ B ≤ W`, i.e. `λ ≤ 1/5`; and the
Bernoulli proof of the first inequality forces `7c ≤ λ`, i.e. `c ≤ 1/35`.  Both bounds are
attained.
-/

namespace Hardness.HastadKhot

open scoped BigOperators

/-- **The per-group weight inequality of Håstad's Appendix A**, at `ε = 1`.

If a group of `l + 7m` elements has largest class of size `l` and second largest of size `m`,
then splitting it always retains weight `l^c`, and a split that separates the two largest classes
retains `l^c + m^c`; this inequality says the `1/5` share of the latter that the averaging step
`chord3` can collect already pays for the whole group.

The exponent `1/35` enters here: Bernoulli gives `(1 + 7t)^c ≤ 1 + 7ct`, and `7c ≤ 1/5` is what is
needed. -/
theorem rpow_add_seven_mul_le {l m : ℝ} (hm : 0 ≤ m) (hml : m ≤ l) (hl : 1 ≤ l) :
    (l + 7 * m) ^ ((1 : ℝ) / 35) ≤ l ^ ((1 : ℝ) / 35) + m ^ ((1 : ℝ) / 35) / 5 := by
  have hl0 : (0 : ℝ) < l := lt_of_lt_of_le zero_lt_one hl
  set t : ℝ := m / l with ht
  have ht0 : 0 ≤ t := div_nonneg hm hl0.le
  have ht1 : t ≤ 1 := (div_le_one hl0).2 hml
  have hmt : m = l * t := by rw [ht]; field_simp
  have h1 : l + 7 * m = l * (1 + 7 * t) := by rw [hmt]; ring
  have hb : (1 + 7 * t) ^ ((1 : ℝ) / 35) ≤ 1 + ((1 : ℝ) / 35) * (7 * t) :=
    rpow_one_add_le_one_add_mul_self (by linarith) (by norm_num) (by norm_num)
  have hlc : (0 : ℝ) < l ^ ((1 : ℝ) / 35) := Real.rpow_pos_of_pos hl0 _
  have hstep : (l + 7 * m) ^ ((1 : ℝ) / 35)
      ≤ l ^ ((1 : ℝ) / 35) * (1 + ((1 : ℝ) / 35) * (7 * t)) := by
    rw [h1, Real.mul_rpow hl0.le (by linarith)]
    exact mul_le_mul_of_nonneg_left hb hlc.le
  have hkey : l ^ ((1 : ℝ) / 35) * t ≤ m ^ ((1 : ℝ) / 35) := by
    have h2 : m ^ ((1 : ℝ) / 35) = l ^ ((1 : ℝ) / 35) * t ^ ((1 : ℝ) / 35) := by
      rw [hmt, Real.mul_rpow hl0.le ht0]
    rw [h2]
    exact mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one ht0 ht1 (by norm_num)) hlc.le
  nlinarith [hstep, hkey]

/-- **The averaging step of Håstad's Appendix A.**

`Y p` is the weight retained when the position `p` is read in the current block.  It is always at
least `W` (the split always keeps the largest class of every group) and at most `W + B` (each
group contributes its bonus for exactly one `p`), and the three values sum to at least `3W + B`.
Since `z ↦ z⁻¹` is convex, the chord over `[W, W + B]` bounds `∑ p, (Y p)⁻¹` by
`2W⁻¹ + (W + B)⁻¹`, which is at most `3(W + B/5)⁻¹` when `B ≤ W`.

The paper phrases this as choosing the worst distribution supported on the two endpoints; the
chord bound is the same estimate without having to name that distribution. -/
theorem chord3 {W B : ℝ} {Y : Fin 3 → ℝ} (hW : 0 < W) (hB0 : 0 ≤ B) (hBW : B ≤ W)
    (hlb : ∀ p, W ≤ Y p) (hub : ∀ p, Y p ≤ W + B) (hsum : 3 * W + B ≤ ∑ p, Y p) :
    ∑ p : Fin 3, (Y p)⁻¹ ≤ 3 * (W + B / 5)⁻¹ := by
  have hWB : 0 < W + B := by linarith
  have key : ∀ p, (Y p)⁻¹ ≤ W⁻¹ - (Y p - W) / (W * (W + B)) := by
    intro p
    have h1 := hlb p
    have h2 := hub p
    have hY : 0 < Y p := lt_of_lt_of_le hW h1
    rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ (ne_of_gt hW) (by positivity),
      div_le_div_iff₀ hY (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  have hs : ∑ p : Fin 3, (Y p)⁻¹ ≤ ∑ p : Fin 3, (W⁻¹ - (Y p - W) / (W * (W + B))) :=
    Finset.sum_le_sum fun p _ => key p
  simp only [Fin.sum_univ_three] at hs hsum ⊢
  have hden : (0 : ℝ) < W + B / 5 := by linarith
  have hfin : W⁻¹ - (Y 0 - W) / (W * (W + B)) + (W⁻¹ - (Y 1 - W) / (W * (W + B)))
      + (W⁻¹ - (Y 2 - W) / (W * (W + B))) ≤ 3 * (W + B / 5)⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div, ← sub_nonneg]
    have expand : 3 * (1 / (W + B / 5)) - (1 / W - (Y 0 - W) / (W * (W + B))
        + (1 / W - (Y 1 - W) / (W * (W + B))) + (1 / W - (Y 2 - W) / (W * (W + B))))
        = ((Y 0 + Y 1 + Y 2) - (3 * W + B)) / (W * (W + B))
          + (3 * (1 / (W + B / 5)) - (3 * W + 2 * B) / (W * (W + B))) := by
      field_simp
      ring
    rw [expand]
    have t1 : 0 ≤ ((Y 0 + Y 1 + Y 2) - (3 * W + B)) / (W * (W + B)) :=
      div_nonneg (by linarith) (by positivity)
    have t2 : 0 ≤ 3 * (1 / (W + B / 5)) - (3 * W + 2 * B) / (W * (W + B)) := by
      rw [sub_nonneg, mul_one_div, div_le_div_iff₀ (by positivity) hden]
      nlinarith [mul_nonneg hB0 (sub_nonneg.2 hBW)]
    linarith
  linarith

end Hardness.HastadKhot
