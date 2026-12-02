import Mathlib

/-!
# An explicit finite field with prescribed 2-adic valuation of `q - 1`

This file constructs the finite field used to instantiate the fiber-power expander of
`PCP.DinurReingold.Codes.Assembly`, whose spectral bound is a Gauss-sum estimate: given `t ≥ 1`,
we need a prime power `q` such that `K := 8 ^ t` divides `q - 1` with an *odd* quotient
`d := (q - 1) / K`.

## The construction

Set `a = 2 ^ (3 * t - 2)` and `q = 3 ^ a`. By the "lifting the exponent" (LTE) identity for
`p = 2` (in Mathlib as `padicValNat.pow_two_sub_one`), for `a` even and `x = 3` odd:
```
padicValNat 2 (3 ^ a - 1) + 1 = padicValNat 2 (3 + 1) + padicValNat 2 (3 - 1) + padicValNat 2 a
                               = 2 + 1 + padicValNat 2 a
```
so `padicValNat 2 (3 ^ a - 1) = padicValNat 2 a + 2`. Since `a` is itself a power of two,
`padicValNat 2 a = 3 * t - 2`, giving `padicValNat 2 (3 ^ a - 1) = 3 * t` exactly. Hence
`2 ^ (3 * t) ∣ q - 1` (with `K = 8 ^ t = 2 ^ (3 * t)`) and the quotient `(q - 1) / 2 ^ (3 * t)`
is odd.

Mathlib's `Mathlib.NumberTheory.Multiplicity` contains the `p = 2` case of the
lifting-the-exponent lemma in the form needed:

* `padicValNat.pow_two_sub_one {x n : ℕ} (h1x : 1 < x) (hx : ¬ 2 ∣ x) (hn : n ≠ 0)
    (hneven : Even n) :
    padicValNat 2 (x ^ n - 1) + 1 = padicValNat 2 (x + 1) + padicValNat 2 (x - 1) +
      padicValNat 2 n`

## Main results

* `padicValNat_three_pow_sub_one`: the valuation identity
  `padicValNat 2 (3 ^ a - 1) = padicValNat 2 a + 2` for even `a ≠ 0`.
* `exists_field_with_valuation`: for `t ≥ 1`, the field size
  `q = 3 ^ (2 ^ (3 * t - 2))` satisfies `2 ^ (3 * t) ∣ q - 1` with `(q - 1) / 2 ^ (3 * t)` odd.
* `theta0_pow9_lt`, `theta0_pow19_lt`: the numeral bounds `θ₀ ^ 9 < 0.33` and `θ₀ ^ 19 < 0.096`
  for `θ₀ = 5 * √2 / 8`, the normalized spectral bound of the Margulis–Gabber–Galil expander
  (`PCP.DinurReingold.MGG.Fourier`).
* `gaussError_tendsto_zero`: the Gauss-sum error term
  `μ(K, q) = (1 + (K - 1) * √q) / (q - 1)` tends to `0` as the field size `q → ∞` for fixed `K`.
-/

noncomputable section

namespace PCP.DinurReingold
section
namespace FiberFieldChoice

/-! ## Step 1: the core 2-adic valuation identity -/

/-- **Lifting the exponent at `p = 2`, specialized to `x = 3`.**

For `a` even and nonzero, `padicValNat 2 (3 ^ a - 1) = padicValNat 2 a + 2`.

This directly specializes Mathlib's `padicValNat.pow_two_sub_one` (the `p = 2` case of LTE)
with `x = 3`: `padicValNat 2 4 = 2` and `padicValNat 2 2 = 1` supply the two base valuations. -/
theorem padicValNat_three_pow_sub_one {a : ℕ} (ha0 : a ≠ 0) (ha : Even a) :
    padicValNat 2 (3 ^ a - 1) = padicValNat 2 a + 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Nat.multiplicity_pow_two_sub_one (x := 3) (n := a)
    (by norm_num) (by norm_num) ha0 ha
  have h4 : multiplicity (2 : ℕ) 4 = 2 := by
    have h4' : (4 : ℕ) = 2 ^ 2 := by norm_num
    exact h4' ▸ Nat.multiplicity_prime_pow (p := 2) 2
  have h2 : multiplicity (2 : ℕ) 2 = 1 := Nat.Prime.multiplicity_self
  simp only [show (3 : ℕ) + 1 = 4 from rfl, show (3 : ℕ) - 1 = 2 from rfl, h4, h2] at h
  simp only [Nat.padicValNat_def]
  omega

/-- `padicValNat 2 (2 ^ k) = k`. -/
theorem padicValNat_two_pow (k : ℕ) : padicValNat 2 (2 ^ k) = k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.padicValNat_def, Nat.multiplicity_prime_pow]

/-- With `a := 2 ^ (3 * t - 2)` (which is even and nonzero for `t ≥ 1`),
`padicValNat 2 (3 ^ a - 1) = 3 * t` exactly. -/
theorem padicValNat_three_pow_two_pow_sub_one {t : ℕ} (ht : 1 ≤ t) :
    padicValNat 2 (3 ^ (2 ^ (3 * t - 2)) - 1) = 3 * t := by
  set k := 3 * t - 2 with hk
  have hk1 : 1 ≤ k := by omega
  have ha0 : (2 : ℕ) ^ k ≠ 0 := by positivity
  have ha : Even ((2 : ℕ) ^ k) := by
    rw [Nat.even_pow]
    exact ⟨by norm_num, by omega⟩
  have heq := padicValNat_three_pow_sub_one ha0 ha
  rw [padicValNat_two_pow] at heq
  omega

/-! ## Step 2: the existence theorem -/

/-- **The explicit finite field.** For every `t ≥ 1`, setting `q = 3 ^ (2 ^ (3 * t - 2))`
gives a prime power `q` such that `K := 2 ^ (3 * t) = 8 ^ t` divides `q - 1`, with an *odd*
quotient `(q - 1) / K`. -/
theorem exists_field_with_valuation (t : ℕ) (ht : 1 ≤ t) :
    ∃ q : ℕ, Nat.Prime 3 ∧ q = 3 ^ (2 ^ (3 * t - 2)) ∧
      (2 ^ (3 * t) ∣ q - 1) ∧ Odd ((q - 1) / 2 ^ (3 * t)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval : multiplicity (2 : ℕ) (3 ^ (2 ^ (3 * t - 2)) - 1) = 3 * t := by
    simpa only [Nat.padicValNat_def] using padicValNat_three_pow_two_pow_sub_one ht
  have hdvd : (2 : ℕ) ^ (3 * t) ∣ 3 ^ (2 ^ (3 * t - 2)) - 1 := by
    have hd := pow_multiplicity_dvd 2 (3 ^ (2 ^ (3 * t - 2)) - 1)
    rwa [hval] at hd
  have hq1 : 1 < (3 : ℕ) ^ (2 ^ (3 * t - 2)) :=
    one_lt_pow₀ (by norm_num) (by positivity)
  have hqpos : 0 < 3 ^ (2 ^ (3 * t - 2)) - 1 := by omega
  have hquot_pos : 0 < (3 ^ (2 ^ (3 * t - 2)) - 1) / 2 ^ (3 * t) :=
    Nat.div_pos (Nat.le_of_dvd hqpos hdvd) (by positivity)
  have hvalquot : multiplicity (2 : ℕ) ((3 ^ (2 ^ (3 * t - 2)) - 1) / 2 ^ (3 * t)) = 0 := by
    rw [Nat.multiplicity_div_pow hdvd, hval, Nat.sub_self]
  have hndvd : ¬ (2 ∣ (3 ^ (2 ^ (3 * t - 2)) - 1) / 2 ^ (3 * t)) := by
    rw [dvd_iff_multiplicity_ne_zero hquot_pos.ne', hvalquot]
    simp
  exact ⟨3 ^ (2 ^ (3 * t - 2)), Nat.prime_three, rfl, hdvd,
    Nat.not_even_iff_odd.mp (fun he => hndvd (even_iff_two_dvd.mp he))⟩

/-! ## Step 3: numeral corollaries -/

/-- `√2 < 1.414214`, a rational upper bound tight enough for the numeral bounds below. -/
theorem sqrt_two_lt : Real.sqrt 2 < 1.414214 := by
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1.414214)]
  norm_num

/-- `θ₀ := 5 * √2 / 8` is bounded above by an explicit rational. -/
theorem theta0_lt : 5 * Real.sqrt 2 / 8 < 0.88388375 := by
  have h := sqrt_two_lt
  linarith

/-- The `t = 9` numeral bound: `θ₀ ^ 9 < 0.33`. -/
theorem theta0_pow9_lt : (5 * Real.sqrt 2 / 8 : ℝ) ^ 9 < 0.33 := by
  have hnonneg : (0 : ℝ) ≤ 5 * Real.sqrt 2 / 8 := by positivity
  have hlt := theta0_lt
  calc (5 * Real.sqrt 2 / 8 : ℝ) ^ 9 < (0.88388375 : ℝ) ^ 9 :=
        pow_lt_pow_left₀ hlt hnonneg (by norm_num)
    _ < 0.33 := by norm_num

/-- The `t = 19` numeral bound (the word length used in `PCP.DinurReingold.Codes.Assembly`):
`θ₀ ^ 19 < 0.096`. -/
theorem theta0_pow19_lt : (5 * Real.sqrt 2 / 8 : ℝ) ^ 19 < 0.096 := by
  have hnonneg : (0 : ℝ) ≤ 5 * Real.sqrt 2 / 8 := by positivity
  have hlt := theta0_lt
  calc (5 * Real.sqrt 2 / 8 : ℝ) ^ 19 < (0.88388375 : ℝ) ^ 19 :=
        pow_lt_pow_left₀ hlt hnonneg (by norm_num)
    _ < 0.096 := by norm_num

/-- The Gauss-sum error term `μ(K, q) = (1 + (K - 1) * √q) / (q - 1)` tends to `0` as the field
size `q → ∞`, for any fixed `K ≥ 1` (in particular for `K = 8 ^ t`). The proof squeezes it
between `0` and `2 * K / √q`. -/
theorem gaussError_tendsto_zero (K : ℝ) (hK : 1 ≤ K) :
    Filter.Tendsto (fun q : ℝ => (1 + (K - 1) * Real.sqrt q) / (q - 1))
      Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun q : ℝ => 2 * K / Real.sqrt q) Filter.atTop (nhds 0) :=
    Real.tendsto_sqrt_atTop.const_div_atTop (2 * K)
  refine squeeze_zero' ?_ ?_ hlim
  · -- eventually nonnegative
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with q hq
    have hqpos : (0:ℝ) < q := by linarith
    have hs : (0:ℝ) ≤ Real.sqrt q := Real.sqrt_nonneg q
    have hnum : (0:ℝ) ≤ 1 + (K - 1) * Real.sqrt q := by nlinarith
    have hden : (0:ℝ) < q - 1 := by linarith
    positivity
  · -- eventually bounded by `2 * K / √q`
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with q hq
    have hqpos : (0:ℝ) < q := by linarith
    have hspos : (0:ℝ) < Real.sqrt q := Real.sqrt_pos.mpr hqpos
    have hs1 : (1:ℝ) ≤ Real.sqrt q := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith)
    have hs2 : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hqpos.le
    have hden : (0:ℝ) < q - 1 := by linarith
    rw [div_le_div_iff₀ hden hspos]
    nlinarith [sq_nonneg (Real.sqrt q - 1), mul_nonneg (sub_nonneg.mpr hs1) (by linarith : (0:ℝ) ≤ K - 1)]

end FiberFieldChoice
end
end PCP.DinurReingold
