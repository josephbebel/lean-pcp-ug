import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Stirling estimate behind Lemma A.4 of Braverman–Khot–Minzer

Reference: M. Braverman, S. Khot, D. Minzer, *On Rich 2-to-1 Games* (ECCC TR19-141), Appendix A.

In `UniqueGames.RichGames.Analytic`, Lemma 4.2 (the pull-back distribution on roughly balanced
points) is reduced to one arithmetic estimate, `factorialRatio_le_of_balanced`: for multiplicities
`b_s` summing to `n`,

`n! ∏_s (2b_s)! / ((2n)! ∏_s b_s!) ≤ C(K, m) m^{-n}`.

This file proves the two analytic ingredients of that estimate: Stirling's formula (the paper's
Fact A.1) and the entropy bound of Lemma A.2, in the equivalent form
`∏_s (m b_s / n)^{b_s} ≤ exp((m/n) ∑_s (b_s - n/m)²)`.

Mathlib supplies an effective two-sided Stirling bound: `Stirling.le_factorial_stirling` gives
`√(2πk) (k/e)^k ≤ k!` for every `k`, and `Stirling.stirlingSeq'_antitone` (a sequence decreasing
to `√π`) gives `k! ≤ e √k (k/e)^k` for `k ≥ 1`. Both come with explicit constants, so every bound
below holds for all `n`, not only for large `n`.

The two halves are

* `factorialRatio_le_prod` — Stirling:
  `n! ∏ (2b_i)! / ((2n)! ∏ b_i!) ≤ e^{m+1} 2^m ∏ b_i^{b_i}/n^n`;
* `prod_pow_le_exp` — the entropy/convexity step:
  `(∏ b_i^{b_i}) m^n / n^n ≤ exp((m/n) ∑ (b_i - n/m)²)`.
-/

namespace UniqueGames.RichGames

open Finset Real
open scoped Nat BigOperators

noncomputable section

/-! ## Two-sided Stirling bounds with explicit constants -/

/-- **Stirling, upper bound**, valid for every `k ≥ 1`: `k! ≤ e · √k · (k/e)^k`. -/
theorem factorial_le_stirling {k : ℕ} (hk : 1 ≤ k) :
    (k ! : ℝ) ≤ Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hpos : (0 : ℝ) <
      Real.sqrt (2 * ((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) : ℝ) / Real.exp 1) ^ (j + 1) := by
    apply mul_pos
    · exact Real.sqrt_pos.2 (by positivity)
    · positivity
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le j)
  simp only [Function.comp_apply, Stirling.stirlingSeq_one] at h
  rw [Stirling.stirlingSeq] at h
  rw [div_le_iff₀ hpos] at h
  refine h.trans_eq ?_
  have h2 : Real.sqrt (2 * ((j + 1 : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt ((j + 1 : ℕ) : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  have h3 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  rw [h2]
  field_simp
  try ring

/-- **Stirling, lower bound**, in the weakened form used below (`√(2π) ≥ 1` is dropped):
`√k · (k/e)^k ≤ k!`. -/
theorem sqrt_mul_pow_le_factorial (k : ℕ) :
    Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k ≤ (k ! : ℝ) := by
  have h := Stirling.le_factorial_stirling k
  have heq : Real.sqrt (2 * π * k) = Real.sqrt (2 * π) * Real.sqrt k := by
    rw [show (2 : ℝ) * π * k = (2 * π) * k by ring,
      Real.sqrt_mul (show (0 : ℝ) ≤ 2 * π by positivity) ((k : ℕ) : ℝ)]
  rw [heq] at h
  refine le_trans ?_ h
  have h1 : (1 : ℝ) ≤ Real.sqrt (2 * π) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  have h2 : (0 : ℝ) ≤ Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k := by positivity
  nlinarith [h2]

/-! ## The Stirling half of Lemma A.4 -/

variable {ι : Type*} [Fintype ι]

/-- Stirling applied to the numerator `n! ∏ (2b_i)!`. -/
theorem numerator_le (b : ι → ℕ) (n : ℕ) (hn : 1 ≤ n) (hb : ∀ i, 1 ≤ b i) :
    ((n ! : ℝ) * ∏ i : ι, ((2 * b i)! : ℝ))
      ≤ (Real.exp 1 ^ (Fintype.card ι + 1) * 2 ^ Fintype.card ι)
        * (Real.sqrt (2 * (n : ℝ)) * ∏ i : ι, Real.sqrt (b i))
        * (((n : ℝ) / Real.exp 1) ^ n
            * ∏ i : ι, (2 * (b i : ℝ) / Real.exp 1) ^ (2 * b i)) := by
  have hsq : Real.sqrt (n : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n])
  have h1 : (n ! : ℝ) ≤ Real.exp 1 * Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
    refine (factorial_le_stirling hn).trans ?_
    gcongr
  have h2 : ∀ i : ι, ((2 * b i)! : ℝ)
      ≤ (Real.exp 1 * (2 * Real.sqrt (b i))) * (2 * (b i : ℝ) / Real.exp 1) ^ (2 * b i) := by
    intro i
    refine (factorial_le_stirling (by have := hb i; omega)).trans ?_
    have hcast : (((2 * b i : ℕ)) : ℝ) = 2 * (b i : ℝ) := by push_cast; ring
    rw [hcast]
    have hs : Real.sqrt (2 * (b i : ℝ)) ≤ 2 * Real.sqrt (b i) := by
      rw [Real.sqrt_mul (by norm_num) ((b i : ℕ) : ℝ)]
      have : Real.sqrt 2 ≤ 2 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg ((b i : ℕ) : ℝ)]
    gcongr
  have hprod : (∏ i : ι, ((2 * b i)! : ℝ))
      ≤ (Real.exp 1 ^ Fintype.card ι * 2 ^ Fintype.card ι * ∏ i : ι, Real.sqrt (b i))
        * ∏ i : ι, (2 * (b i : ℝ) / Real.exp 1) ^ (2 * b i) := by
    refine (Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => h2 i)).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.prod_const, Finset.card_univ]
    ring
  have hn0 : (0 : ℝ) ≤ (n ! : ℝ) := by positivity
  calc (n ! : ℝ) * ∏ i : ι, ((2 * b i)! : ℝ)
      ≤ (Real.exp 1 * Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n)
        * ((Real.exp 1 ^ Fintype.card ι * 2 ^ Fintype.card ι * ∏ i : ι, Real.sqrt (b i))
          * ∏ i : ι, (2 * (b i : ℝ) / Real.exp 1) ^ (2 * b i)) :=
        mul_le_mul h1 hprod (by positivity) (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- Stirling applied to the denominator `(2n)! ∏ b_i!`. -/
theorem denominator_ge (b : ι → ℕ) (n : ℕ) :
    (Real.sqrt (2 * (n : ℝ)) * ∏ i : ι, Real.sqrt (b i))
        * ((2 * (n : ℝ) / Real.exp 1) ^ (2 * n)
          * ∏ i : ι, ((b i : ℝ) / Real.exp 1) ^ (b i))
      ≤ ((2 * n)! : ℝ) * ∏ i : ι, ((b i)! : ℝ) := by
  have h1 : Real.sqrt (2 * (n : ℝ)) * (2 * (n : ℝ) / Real.exp 1) ^ (2 * n)
      ≤ ((2 * n)! : ℝ) := by
    have h := sqrt_mul_pow_le_factorial (2 * n)
    have hcast : (((2 * n : ℕ)) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
    rwa [hcast] at h
  have h2 : ∀ i : ι, Real.sqrt (b i) * ((b i : ℝ) / Real.exp 1) ^ (b i) ≤ ((b i)! : ℝ) :=
    fun i => sqrt_mul_pow_le_factorial (b i)
  have hp : (∏ i : ι, Real.sqrt (b i)) * (∏ i : ι, ((b i : ℝ) / Real.exp 1) ^ (b i))
      ≤ ∏ i : ι, ((b i)! : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => h2 i)
  calc (Real.sqrt (2 * (n : ℝ)) * ∏ i : ι, Real.sqrt (b i))
        * ((2 * (n : ℝ) / Real.exp 1) ^ (2 * n)
          * ∏ i : ι, ((b i : ℝ) / Real.exp 1) ^ (b i))
      = (Real.sqrt (2 * (n : ℝ)) * (2 * (n : ℝ) / Real.exp 1) ^ (2 * n))
        * ((∏ i : ι, Real.sqrt (b i)) * ∏ i : ι, ((b i : ℝ) / Real.exp 1) ^ (b i)) := by ring
    _ ≤ ((2 * n)! : ℝ) * ∏ i : ι, ((b i)! : ℝ) :=
        mul_le_mul h1 hp (by positivity) (by positivity)

/-! ### The two product identities -/

theorem prod_div_exp_pow (b : ι → ℕ) (n : ℕ) (hsum : ∑ i : ι, b i = n) :
    (∏ i : ι, ((b i : ℝ) / Real.exp 1) ^ (b i))
      = (∏ i : ι, (b i : ℝ) ^ (b i)) / Real.exp 1 ^ n := by
  simp only [div_pow]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hsum]

theorem prod_two_mul_div_exp_pow (b : ι → ℕ) (n : ℕ) (hsum : ∑ i : ι, b i = n) :
    (∏ i : ι, (2 * (b i : ℝ) / Real.exp 1) ^ (2 * b i))
      = 2 ^ (2 * n) * (∏ i : ι, (b i : ℝ) ^ (b i)) ^ 2 / Real.exp 1 ^ (2 * n) := by
  have hsum2 : ∑ i : ι, 2 * b i = 2 * n := by rw [← Finset.mul_sum, hsum]
  simp only [div_pow, mul_pow]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, hsum2]
  congr 2
  rw [show (fun i : ι => (b i : ℝ) ^ (2 * b i)) = fun i : ι => ((b i : ℝ) ^ (b i)) ^ 2 from
    funext fun i => by rw [pow_mul']]
  rw [Finset.prod_pow]

/-- The exact cancellation at the heart of Lemma A.4. -/
theorem stirling_main_identity (b : ι → ℕ) (n : ℕ) (hsum : ∑ i : ι, b i = n) :
    (((n : ℝ) / Real.exp 1) ^ n * ∏ i : ι, (2 * (b i : ℝ) / Real.exp 1) ^ (2 * b i))
        * (n : ℝ) ^ n
      = ((2 * (n : ℝ) / Real.exp 1) ^ (2 * n) * ∏ i : ι, ((b i : ℝ) / Real.exp 1) ^ (b i))
        * ∏ i : ι, (b i : ℝ) ^ (b i) := by
  rw [prod_div_exp_pow b n hsum, prod_two_mul_div_exp_pow b n hsum]
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  simp only [div_pow, mul_pow]
  field_simp
  ring

/-- **The Stirling half of Lemma A.4.** For `n ≥ 1` and multiplicities `b_i ≥ 1` summing to `n`
over `m` symbols, `n! ∏ (2b_i)! / ((2n)! ∏ b_i!) ≤ e^{m+1} 2^m ∏ b_i^{b_i} / n^n`. -/
theorem factorialRatio_le_prod (b : ι → ℕ) (n : ℕ) (hn : 1 ≤ n) (hb : ∀ i, 1 ≤ b i)
    (hsum : ∑ i : ι, b i = n) :
    ((n ! : ℝ) * ∏ i : ι, ((2 * b i)! : ℝ)) / (((2 * n)! : ℝ) * ∏ i : ι, ((b i)! : ℝ))
      ≤ (Real.exp 1 ^ (Fintype.card ι + 1) * 2 ^ Fintype.card ι)
          * (∏ i : ι, (b i : ℝ) ^ (b i)) / (n : ℝ) ^ n := by
  have hden : (0 : ℝ) < ((2 * n)! : ℝ) * ∏ i : ι, ((b i)! : ℝ) := by
    have h1 : (0 : ℝ) < ((2 * n)! : ℝ) := by exact_mod_cast (2 * n).factorial_pos
    have h2 : (0 : ℝ) < ∏ i : ι, ((b i)! : ℝ) :=
      Finset.prod_pos fun i _ => by exact_mod_cast (b i).factorial_pos
    positivity
  have hnn : (0 : ℝ) < (n : ℝ) ^ n := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  rw [div_le_div_iff₀ hden hnn]
  calc ((n ! : ℝ) * ∏ i : ι, ((2 * b i)! : ℝ)) * (n : ℝ) ^ n
      ≤ ((Real.exp 1 ^ (Fintype.card ι + 1) * 2 ^ Fintype.card ι)
          * (Real.sqrt (2 * (n : ℝ)) * ∏ i : ι, Real.sqrt (b i))
          * (((n : ℝ) / Real.exp 1) ^ n
              * ∏ i : ι, (2 * (b i : ℝ) / Real.exp 1) ^ (2 * b i))) * (n : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (numerator_le b n hn hb) (by positivity)
    _ = (Real.exp 1 ^ (Fintype.card ι + 1) * 2 ^ Fintype.card ι)
          * (Real.sqrt (2 * (n : ℝ)) * ∏ i : ι, Real.sqrt (b i))
          * ((((n : ℝ) / Real.exp 1) ^ n
              * ∏ i : ι, (2 * (b i : ℝ) / Real.exp 1) ^ (2 * b i)) * (n : ℝ) ^ n) := by ring
    _ = (Real.exp 1 ^ (Fintype.card ι + 1) * 2 ^ Fintype.card ι)
          * (Real.sqrt (2 * (n : ℝ)) * ∏ i : ι, Real.sqrt (b i))
          * (((2 * (n : ℝ) / Real.exp 1) ^ (2 * n)
              * ∏ i : ι, ((b i : ℝ) / Real.exp 1) ^ (b i)) * ∏ i : ι, (b i : ℝ) ^ (b i)) := by
        rw [stirling_main_identity b n hsum]
    _ = ((Real.exp 1 ^ (Fintype.card ι + 1) * 2 ^ Fintype.card ι)
          * ∏ i : ι, (b i : ℝ) ^ (b i))
          * ((Real.sqrt (2 * (n : ℝ)) * ∏ i : ι, Real.sqrt (b i))
            * ((2 * (n : ℝ) / Real.exp 1) ^ (2 * n)
              * ∏ i : ι, ((b i : ℝ) / Real.exp 1) ^ (b i))) := by ring
    _ ≤ ((Real.exp 1 ^ (Fintype.card ι + 1) * 2 ^ Fintype.card ι)
          * ∏ i : ι, (b i : ℝ) ^ (b i)) * (((2 * n)! : ℝ) * ∏ i : ι, ((b i)! : ℝ)) :=
        mul_le_mul_of_nonneg_left (denominator_ge b n) (by positivity)

/-! ## The entropy half of Lemma A.4 -/

/-- **The convexity step** (Lemma A.2 of Braverman–Khot–Minzer, in multiplicative form): for
`n ≥ 1` and multiplicities `b_i` summing to `n`,
`(∏ b_i^{b_i}) m^n / n^n ≤ exp((m/n) ∑ (b_i - n/m)²)`, where `m` is the number of symbols. -/
theorem prod_pow_le_exp [Nonempty ι] (b : ι → ℕ) (n : ℕ) (hn : 1 ≤ n)
    (hsum : ∑ i : ι, b i = n) :
    (∏ i : ι, (b i : ℝ) ^ (b i)) * (Fintype.card ι : ℝ) ^ n / (n : ℝ) ^ n
      ≤ Real.exp (((Fintype.card ι : ℝ) / (n : ℝ))
          * ∑ i : ι, ((b i : ℝ) - (n : ℝ) / (Fintype.card ι : ℝ)) ^ 2) := by
  have hm : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    have : 0 < Fintype.card ι := Fintype.card_pos
    exact_mod_cast this
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set m : ℝ := (Fintype.card ι : ℝ) with hmdef
  -- rewrite the left-hand side as a single product
  have hLHS : (∏ i : ι, (b i : ℝ) ^ (b i)) * m ^ n / (n : ℝ) ^ n
      = ∏ i : ι, (m * (b i : ℝ) / (n : ℝ)) ^ (b i) := by
    have : ∏ i : ι, (m * (b i : ℝ) / (n : ℝ)) ^ (b i)
        = (∏ i : ι, (m / (n : ℝ)) ^ (b i)) * ∏ i : ι, (b i : ℝ) ^ (b i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [← mul_pow]
        congr 1
        field_simp
    rw [this, Finset.prod_pow_eq_pow_sum, hsum, div_pow]
    field_simp
  rw [hLHS]
  -- each factor is at most `exp (b_i (m b_i / n - 1))`
  have hfac : ∀ i : ι, (m * (b i : ℝ) / (n : ℝ)) ^ (b i)
      ≤ Real.exp ((b i : ℝ) * (m * (b i : ℝ) / (n : ℝ) - 1)) := by
    intro i
    have ht : (0 : ℝ) ≤ m * (b i : ℝ) / (n : ℝ) := by positivity
    have h1 : m * (b i : ℝ) / (n : ℝ) ≤ Real.exp (m * (b i : ℝ) / (n : ℝ) - 1) := by
      have := Real.add_one_le_exp (m * (b i : ℝ) / (n : ℝ) - 1)
      linarith
    calc (m * (b i : ℝ) / (n : ℝ)) ^ (b i)
        ≤ (Real.exp (m * (b i : ℝ) / (n : ℝ) - 1)) ^ (b i) := by
          exact pow_le_pow_left₀ ht h1 (b i)
      _ = Real.exp ((b i : ℝ) * (m * (b i : ℝ) / (n : ℝ) - 1)) := by
          rw [← Real.exp_nat_mul]
  have hprod : (∏ i : ι, (m * (b i : ℝ) / (n : ℝ)) ^ (b i))
      ≤ ∏ i : ι, Real.exp ((b i : ℝ) * (m * (b i : ℝ) / (n : ℝ) - 1)) :=
    Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hfac i)
  refine hprod.trans ?_
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.2 (le_of_eq ?_)
  -- the two exponents agree
  have hsumR : ∑ i : ι, (b i : ℝ) = (n : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast congrArg (fun k : ℕ => (k : ℝ)) hsum
  have hexpand : ∑ i : ι, ((b i : ℝ) - (n : ℝ) / m) ^ 2
      = (∑ i : ι, (b i : ℝ) ^ 2) - (n : ℝ) ^ 2 / m := by
    have h1 : ∀ i : ι, ((b i : ℝ) - (n : ℝ) / m) ^ 2
        = (b i : ℝ) ^ 2 - 2 * ((n : ℝ) / m) * (b i : ℝ) + ((n : ℝ) / m) ^ 2 := by
      intro i; ring
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumR,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hmdef]
    field_simp
    try ring
  rw [hexpand]
  have h2 : ∑ i : ι, (b i : ℝ) * (m * (b i : ℝ) / (n : ℝ) - 1)
      = (m / (n : ℝ)) * (∑ i : ι, (b i : ℝ) ^ 2) - (n : ℝ) := by
    have h1 : ∀ i : ι, (b i : ℝ) * (m * (b i : ℝ) / (n : ℝ) - 1)
        = (m / (n : ℝ)) * (b i : ℝ) ^ 2 - (b i : ℝ) := by
      intro i
      field_simp
      try ring
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumR]
  rw [h2]
  field_simp

end

end UniqueGames.RichGames
