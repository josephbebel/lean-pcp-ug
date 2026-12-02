import Slice.Harmonic.CharacterNorm.Hypergeometric
import Slice.Harmonic.CharacterNorm.CorrectionFactor
import Slice.Harmonic.CharacterNorm.ErrorTerm
import Slice.Harmonic.CharacterNorm.Weights
open Slice.MultilinearPoly
open Finset

/-!
# Character norms on p-like slices

This file extends `avg_cubeCharacter_sq_slice_near_one` from the exact slice `ℓ = pn` to other
slice sizes. Write `χ_S(p)` for the `p`-biased cube character `cubeCharacter n p S` and `ν_ℓ`
for the uniform measure on `Slice n ℓ`. For `p` and `q = ℓ/n` in `[1/4, 3/4]`,
`characterNorm_plike_from_exact` bounds `|E_{ν_ℓ}[χ_S(p)²] - 1|` by
`cubeCharacterSqSliceErrorTerm n ℓ d + 32 d |p - q| 3^d`. On a p-like slice
(`isPLikeSlice`: `|ℓ/n - p| ≤ √(p(1-p)/n)`) the second term is `O(d 3^d / √n)`.

The proof has three steps.

1. **Exact slice bound**: `avg_cubeCharacter_sq_slice_near_one` bounds
   `|E_{ν_ℓ}[χ_S(q)²] - 1|` by `cubeCharacterSqSliceErrorTerm n ℓ d`.
2. **Perturbation bound** (`cubeCharacter_sq_slice_perturbation`): in the explicit formula
   `avg_cubeCharacter_sq_slice_simplify_descFactorial` only the power terms `((1-p)/p)^t` and
   `(p/(1-p))^(d-t)` depend on `p`, which gives
   `|E_{ν_ℓ}[χ_S(p)²] - E_{ν_ℓ}[χ_S(q)²]| ≤ 32 d |p - q| 3^d`.
3. **Triangle inequality.**

## References

* Filmus, Kindler, Mossel, Wimmer, *Invariance principle on the slice* (CCC 2016),
  Lemma 5.2 and Corollary 4.4
-/

namespace Slice
open Boolean Probability

open BigOperators Boolean.MultilinearPoly Real Boolean.MultilinearPoly

variable {n : ℕ}

/-! ### p-like slice condition -/

/-- A slice of size `ℓ` is p-like if its density `ℓ/n` is within `√(p(1-p)/n)` of `p`.

`Invariance.FKMW.isPLike` states the same condition for a parameter `q`. -/
def isPLikeSlice (n ℓ : ℕ) (p : ℝ) : Prop :=
  |(ℓ : ℝ) / n - p| ≤ Real.sqrt (p * (1 - p) / n)

/-- The slice of size `r` is p-like for `p = r/n`. -/
lemma isPLikeSlice_self (n r : ℕ) (p : ℝ) (hp : p = r / n) :
    isPLikeSlice n r p := by
  unfold isPLikeSlice
  simp only [hp, sub_self, abs_zero]
  apply Real.sqrt_nonneg

/-- If `|ℓ - pn| ≤ √(p(1-p)n)`, the slice of size `ℓ` is p-like. The hypothesis
`n ≥ 4/(p(1-p))` is used only to get `n > 0`; `isPLikeSlice_of_close_of_pos` assumes that
directly. -/
lemma isPLikeSlice_of_close (n ℓ : ℕ) (p : ℝ) (hp : BernoulliPData p)
    (hn : n ≥ 4 / (p * (1 - p)))
    (hℓ_close : |(ℓ : ℝ) - p * n| ≤ Real.sqrt (p * (1 - p) * n)) :
    isPLikeSlice n ℓ p := by
  unfold isPLikeSlice
  -- Divide `|ℓ - pn| ≤ √(p(1-p)n)` by `n`.
  have hp_prod : 0 < p * (1 - p) := hp.prod_pos
  have hn_pos : (0 : ℝ) < n := by
    have h : (4 : ℝ) / (p * (1 - p)) > 0 := div_pos (by norm_num) hp_prod
    linarith [hn]
  have hn_nonneg : (0 : ℝ) ≤ n := le_of_lt hn_pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  -- Rewrite ℓ/n - p as (ℓ - pn)/n
  have eq1 : (ℓ : ℝ) / n - p = ((ℓ : ℝ) - p * n) / n := by field_simp
  rw [eq1, abs_div, abs_of_nonneg hn_nonneg]
  -- `√(p(1-p)/n) = √(p(1-p)n)/n` for `n > 0`.
  have eq2 : Real.sqrt (p * (1 - p) / n) = Real.sqrt (p * (1 - p) * n) / n := by
    have h1 : Real.sqrt (p * (1 - p) / n) = Real.sqrt (p * (1 - p)) / Real.sqrt n :=
      Real.sqrt_div (le_of_lt hp_prod) n
    have h2 : Real.sqrt (p * (1 - p) * n) / n = Real.sqrt (p * (1 - p)) * Real.sqrt n / n := by
      rw [Real.sqrt_mul (le_of_lt hp_prod)]
    rw [h1, h2]
    have hsqrt_pos : Real.sqrt n > 0 := Real.sqrt_pos.mpr hn_pos
    have hsqrt_sq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_nonneg
    field_simp
    exact hsqrt_sq.symm
  rw [eq2]
  exact div_le_div_of_nonneg_right hℓ_close hn_nonneg

/-- If `0 < n` and `|ℓ - pn| ≤ √(p(1-p)n)`, the slice of size `ℓ` is p-like. -/
lemma isPLikeSlice_of_close_of_pos (n ℓ : ℕ) (p : ℝ) (hp : BernoulliPData p)
    (hn_pos_nat : 0 < n)
    (hℓ_close : |(ℓ : ℝ) - p * n| ≤ Real.sqrt (p * (1 - p) * n)) :
    isPLikeSlice n ℓ p := by
  unfold isPLikeSlice
  have hp_prod : 0 < p * (1 - p) := hp.prod_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
  have hn_nonneg : (0 : ℝ) ≤ n := le_of_lt hn_pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  -- Rewrite ℓ/n - p as (ℓ - pn)/n
  have eq1 : (ℓ : ℝ) / n - p = ((ℓ : ℝ) - p * n) / n := by field_simp
  rw [eq1, abs_div, abs_of_nonneg hn_nonneg]
  -- `√(p(1-p)/n) = √(p(1-p)n)/n` for `n > 0`.
  have eq2 : Real.sqrt (p * (1 - p) / n) = Real.sqrt (p * (1 - p) * n) / n := by
    have h1 : Real.sqrt (p * (1 - p) / n) = Real.sqrt (p * (1 - p)) / Real.sqrt n :=
      Real.sqrt_div (le_of_lt hp_prod) n
    have h2 : Real.sqrt (p * (1 - p) * n) / n = Real.sqrt (p * (1 - p)) * Real.sqrt n / n := by
      rw [Real.sqrt_mul (le_of_lt hp_prod)]
    rw [h1, h2]
    have hsqrt_pos : Real.sqrt n > 0 := Real.sqrt_pos.mpr hn_pos
    have hsqrt_sq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_nonneg
    field_simp
    exact hsqrt_sq.symm
  rw [eq2]
  exact div_le_div_of_nonneg_right hℓ_close hn_nonneg

/-! ### Main perturbation lemma

By `avg_cubeCharacter_sq_slice_simplify_descFactorial`,
  E_{ν_ℓ}[χ_S(p)²] = ∑_t hypergeomWeight(n,ℓ,d,t) × powerRatioTerm(p,t,d),

so changing `p` to `q` changes the average by
  ∑_t hypergeomWeight(n,ℓ,d,t) × (powerRatioTerm(p,t,d) - powerRatioTerm(q,t,d)).

The weights are nonnegative and sum to 1, so a termwise bound on the power ratios
(`powerRatioTerm_diff_bound`) bounds the difference. -/

/-- For `d ≤ ℓ`, `d ≤ n - ℓ` and `0 < p < 1`, the slice average of `χ_S(p)²` over `ℓ`-slices
equals `∑_t characterHypergeomPowerWeight n ℓ d p t`
(a restatement of `avg_cubeCharacter_sq_slice_simplify_descFactorial`). -/
lemma characterNorm_eq_weighted_sum {n ℓ d : ℕ} [DecidableEq (Fin n)]
    (hℓn : ℓ ≤ n) (hd : d ≤ ℓ) (hd' : d ≤ n - ℓ)
    (p : ℝ) (hp : BernoulliPData p)
    (S : Finset (Fin n)) (hS : S.card = d) :
    avg (fun T : Slice n ℓ => (cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2) =
      ∑ t : Fin (d + 1), characterHypergeomPowerWeight n ℓ d p t := by
  have h := avg_cubeCharacter_sq_slice_simplify_descFactorial (n := n) (r := ℓ) (d := d)
    hℓn hd hd' p hp.pos hp.lt_one S hS
  rw [h]
  apply Fintype.sum_congr
  intro t
  unfold characterHypergeomPowerWeight hypergeomWeight powerRatioTerm
  ring

/-- The slice character norm changes little when `p` changes: for `p, q ∈ [1/4, 3/4]`,
`|E_{ν_ℓ}[χ_S(p)²] - E_{ν_ℓ}[χ_S(q)²]| ≤ 32 d |p - q| 3^d`. -/
lemma cubeCharacter_sq_slice_perturbation {n ℓ d : ℕ} [DecidableEq (Fin n)]
    (hℓn : ℓ ≤ n) (hd : d ≤ ℓ) (hd' : d ≤ n - ℓ)
    (p q : ℝ) (hp : BernoulliPData p) (hq : BernoulliPData q)
    (hp_lb : 1/4 ≤ p) (hp_ub : p ≤ 3/4)
    (hq_lb : 1/4 ≤ q) (hq_ub : q ≤ 3/4)
    (S : Finset (Fin n)) (hS : S.card = d) :
    |avg (fun T : Slice n ℓ => (cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2) -
     avg (fun T : Slice n ℓ => (cubeCharacter n q S (fun i => i ∈ T.1)) ^ 2)| ≤
      (32 : ℝ) * d * |p - q| * (3 : ℝ) ^ d := by
  have hp_sum := characterNorm_eq_weighted_sum hℓn hd hd' p hp S hS
  have hq_sum := characterNorm_eq_weighted_sum hℓn hd hd' q hq S hS
  rw [hp_sum, hq_sum]
  -- The difference is `∑_t weight_t (R(p,t,d) - R(q,t,d))`.
  have hdiff : (∑ t : Fin (d + 1), characterHypergeomPowerWeight n ℓ d p t) -
               (∑ t : Fin (d + 1), characterHypergeomPowerWeight n ℓ d q t) =
               ∑ t : Fin (d + 1), hypergeomWeight n ℓ d t.1 *
                 (powerRatioTerm p t.1 d - powerRatioTerm q t.1 d) := by
    simp [characterHypergeomPowerWeight, ← Finset.sum_sub_distrib, mul_sub]
  rw [hdiff]
  calc |∑ t : Fin (d + 1), hypergeomWeight n ℓ d t.1 *
          (powerRatioTerm p t.1 d - powerRatioTerm q t.1 d)|
      ≤ ∑ t : Fin (d + 1), |hypergeomWeight n ℓ d t.1 *
          (powerRatioTerm p t.1 d - powerRatioTerm q t.1 d)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t : Fin (d + 1), hypergeomWeight n ℓ d t.1 *
          |powerRatioTerm p t.1 d - powerRatioTerm q t.1 d| := by
        apply Finset.sum_congr rfl
        intro t _
        rw [abs_mul, abs_of_nonneg (hypergeomWeight_nonneg n ℓ d t.1)]
    _ ≤ ∑ t : Fin (d + 1), hypergeomWeight n ℓ d t.1 *
          ((32 : ℝ) * d * |p - q| * (3 : ℝ) ^ d) := by
        apply Finset.sum_le_sum
        intro t _
        apply mul_le_mul_of_nonneg_left
        · exact powerRatioTerm_diff_bound hp hq hp_lb hp_ub hq_lb hq_ub
            t.1 d (Nat.lt_succ_iff.mp t.2)
        · exact hypergeomWeight_nonneg n ℓ d t.1
    _ = (∑ t : Fin (d + 1), hypergeomWeight n ℓ d t.1) *
          ((32 : ℝ) * d * |p - q| * (3 : ℝ) ^ d) := by
        rw [Finset.sum_mul]
    _ = 1 * ((32 : ℝ) * d * |p - q| * (3 : ℝ) ^ d) := by
        rw [hypergeomWeight_sum_eq_one n ℓ d hd hℓn]
    _ = (32 : ℝ) * d * |p - q| * (3 : ℝ) ^ d := by ring

/-! ### Combined bound for p-like slices -/

/-- Slice norm of a cube character away from the exact slice: for `q = ℓ/n` and `p` in
`[1/4, 3/4]`, `0 < ℓ < n`, `d² ≤ min(ℓ, n - ℓ)` and `d²/n ≤ 1/2`,

`|E_{ν_ℓ}[χ_S(p)²] - 1| ≤ cubeCharacterSqSliceErrorTerm n ℓ d + 32 d |p - q| 3^d`.

This combines the exact bound for `q` (`avg_cubeCharacter_sq_slice_near_one`) with the
perturbation bound `cubeCharacter_sq_slice_perturbation`. The p-like condition is not assumed;
it enters only through the size of `|p - q|`. -/
theorem characterNorm_plike_from_exact {n ℓ d : ℕ} [DecidableEq (Fin n)]
    (hn_pos : 0 < n) (hℓ_pos : 0 < ℓ) (hℓn : ℓ ≤ n) (hd_le : d ≤ ℓ)
    (hd' : d ≤ n - ℓ) (hnℓ : 0 < n - ℓ)
    (hd_sq_ℓ : d ^ 2 ≤ ℓ) (hd_sq_nℓ : d ^ 2 ≤ n - ℓ) (hd_sq_n : d ^ 2 ≤ n)
    (hε_small : (d : ℝ) ^ 2 / n ≤ 1/2)
    (p : ℝ) (hp : BernoulliPData p)
    (hp_lb : 1/4 ≤ p) (hp_ub : p ≤ 3/4)
    (hq_lb : 1/4 ≤ (ℓ : ℝ) / n) (hq_ub : (ℓ : ℝ) / n ≤ 3/4)  -- q = ℓ/n bounds
    (S : Finset (Fin n)) (hS : S.card = d) :
    let q : ℝ := ℓ / n
    let exactError := cubeCharacterSqSliceErrorTerm n ℓ d
    let perturbError := (32 : ℝ) * d * |p - q| * (3 : ℝ) ^ d
    |avg (fun T : Slice n ℓ => (cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2) - 1| ≤
      exactError + perturbError := by
  intro q exactError perturbError
  have hn_pos_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hq_pos : 0 < q := div_pos (Nat.cast_pos.mpr hℓ_pos) hn_pos_real
  have hq_lt_one : q < 1 := by
    have hℓ_lt : (ℓ : ℝ) < n := by
      have h1 : n - ℓ > 0 := hnℓ
      have h2 : ℓ < n := Nat.sub_pos_iff_lt.mp h1
      exact Nat.cast_lt.mpr h2
    exact (div_lt_one hn_pos_real).mpr hℓ_lt
  have hqData : BernoulliPData q := ⟨hq_pos, hq_lt_one⟩
  have hq_def : q = ℓ / n := rfl

  have hq_lb' : 1/4 ≤ q := hq_lb
  have hq_ub' : q ≤ 3/4 := hq_ub

  have hexact := avg_cubeCharacter_sq_slice_near_one (n := n) (r := ℓ) (d := d)
    hn_pos hℓn hd_le hd' hℓ_pos hnℓ hd_sq_ℓ hd_sq_nℓ hd_sq_n hε_small q hq_def S hS

  have hperturb := cubeCharacter_sq_slice_perturbation (n := n) (ℓ := ℓ) (d := d)
    hℓn hd_le hd' p q hp hqData
    hp_lb hp_ub hq_lb' hq_ub' S hS

  -- Triangle inequality `|a - 1| ≤ |a - b| + |b - 1|`.
  have htri : ∀ a b : ℝ, |a - 1| ≤ |a - b| + |b - 1| := by
    intros a b
    calc |a - 1| = |(a - b) + (b - 1)| := by ring_nf
      _ ≤ |a - b| + |b - 1| := abs_add_le (a - b) (b - 1)
  calc |avg (fun T : Slice n ℓ => (cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2) - 1|
      ≤ |avg (fun T : Slice n ℓ => (cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2) -
         avg (fun T : Slice n ℓ => (cubeCharacter n q S (fun i => i ∈ T.1)) ^ 2)| +
        |avg (fun T : Slice n ℓ => (cubeCharacter n q S (fun i => i ∈ T.1)) ^ 2) - 1| := htri _ _
    _ ≤ perturbError + exactError := add_le_add hperturb hexact
    _ = exactError + perturbError := add_comm _ _

end Slice
