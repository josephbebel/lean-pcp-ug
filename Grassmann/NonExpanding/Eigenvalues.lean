import Grassmann.NonExpanding.GaussianBinomial
import Mathlib.Tactic.FieldSimp

/-!
# The Grassmann graph eigenvalues `λ_i(k, ℓ)`: Definition 2.13, Facts 2.14 and 2.15

This file treats the eigenvalues of §2.3 of Dinur–Khot–Kindler–Minzer–Safra, *On
Non-Optimally Expanding Sets in Grassmann Graphs*.  Definition 2.13 is piecewise:

* for `0 ≤ i ≤ ℓ-1`,
  `λ_i = [ℓ-1 i]/[ℓ i] - ([ℓ 1] - [i-1 1])([ℓ i] - [ℓ-1 i]) / ([ℓ i]([k 1] - [ℓ 1]))`;
* `λ_ℓ = -1 / ([k-ℓ+1 1] - 1)`.

The proof of Fact 2.15 observes that both cases are values of the single closed form

`λ_i = (2^{k-i+1} + 2^i - 2^{k-ℓ+1} - 2^{ℓ+1} + 1) / ((2^ℓ - 1)(2^{k-ℓ+1} - 2))`,

which makes Facts 2.14 and 2.15 pure real arithmetic.  We take that closed form as
`lambdaClosed`, prove the two Facts about it (`lambdaClosed_le`, `le_lambdaClosed`,
`lambdaClosed_strictAnti`), and prove the identification with the printed Definition 2.13 as
`lambdaEig_eq_lambdaClosed`.  The file ends with `lambdaClosed_mul_denom`, the identity showing
that the neighbour count of Lemma 2.20 produces `lambdaClosed`.

At `i = 0` the numerator equals the denominator, so `λ_0 = 1`; at `i = ℓ` the numerator is
`-(2^ℓ - 1)`, giving the printed `λ_ℓ`.
-/

noncomputable section

namespace Grassmann.NonExpanding

/-! ## Definition 2.13 -/

/-- The eigenvalue `λ_i(k, ℓ)` of Definition 2.13 of the paper, exactly as printed (two cases,
`i = ℓ` and `i ≠ ℓ`). -/
def lambdaEig (k ell i : ℕ) : ℝ :=
  if i = ell then
    -1 / ((gauss2 (k - ell + 1) 1 : ℝ) - 1)
  else
    (gauss2 (ell - 1) i : ℝ) / (gauss2 ell i : ℝ)
      - ((gauss2 ell 1 : ℝ) - (gauss2 (i - 1) 1 : ℝ))
          * ((gauss2 ell i : ℝ) - (gauss2 (ell - 1) i : ℝ))
        / ((gauss2 ell i : ℝ) * ((gauss2 k 1 : ℝ) - (gauss2 ell 1 : ℝ)))

/-- The closed form of `λ_i(k, ℓ)` from the proof of Fact 2.15,
`(2^{k-i+1} + 2^i - 2^{k-ℓ+1} - 2^{ℓ+1} + 1) / ((2^ℓ - 1)(2^{k-ℓ+1} - 2))`, which agrees with
`lambdaEig` for every `0 ≤ i ≤ ℓ` (`lambdaEig_eq_lambdaClosed`). -/
def lambdaClosed (k ell i : ℕ) : ℝ :=
  ((2 : ℝ) ^ (k - i + 1) + (2 : ℝ) ^ i - (2 : ℝ) ^ (k - ell + 1) - (2 : ℝ) ^ (ell + 1) + 1)
    / (((2 : ℝ) ^ ell - 1) * ((2 : ℝ) ^ (k - ell + 1) - 2))

/-! ## The `A, B, C` normal form

Every statement in this section is an inequality between the three quantities
`A = 2^i`, `B = 2^ℓ` and `C = 2^{k-ℓ}`, subject to `1 ≤ A ≤ B ≤ C` and `4 ≤ B` (the last
from `ℓ ≥ 2`; `B ≤ C` is `k ≥ 2ℓ`).  Proving the facts about `lambdaAbc` first and then
transporting keeps the natural-subtraction bookkeeping in one place.
-/

/-- `lambdaClosed` in the variables `A = 2^i`, `B = 2^ℓ`, `C = 2^{k-ℓ}`. -/
def lambdaAbc (A B C : ℝ) : ℝ :=
  (2 * B * C / A + A - 2 * C - 2 * B + 1) / (2 * (B - 1) * (C - 1))

/-- `lambdaAbc`'s denominator is positive in the regime `4 ≤ B ≤ C`, i.e. `ℓ ≥ 2` and
`k ≥ 2ℓ`.  Every division below is discharged by this. -/
theorem lambdaAbc_denom_pos {B C : ℝ} (hB : 4 ≤ B) (hC : B ≤ C) :
    0 < 2 * (B - 1) * (C - 1) := by
  have h1 : (0 : ℝ) < B - 1 := by linarith
  have h2 : (0 : ℝ) < C - 1 := by linarith
  positivity

/-- `λ_0 = 1` in normal form. -/
theorem lambdaAbc_one_left {B C : ℝ} (hB : 4 ≤ B) (hC : B ≤ C) :
    lambdaAbc 1 B C = 1 := by
  have hD := lambdaAbc_denom_pos hB hC
  unfold lambdaAbc
  rw [div_eq_one_iff_eq hD.ne']
  ring

/-- Fact 2.14, upper half, in normal form. -/
theorem lambdaAbc_le {A B C : ℝ} (hA : 1 ≤ A) (hAB : A ≤ B) (hB : 4 ≤ B) (hC : B ≤ C) :
    lambdaAbc A B C ≤ 1 / A := by
  have hA0 : (0 : ℝ) < A := by linarith
  have hD := lambdaAbc_denom_pos hB hC
  unfold lambdaAbc
  rw [div_le_div_iff₀ hD (by linarith)]
  have key : (A - 1) * (2 * (B + C) - (A + 2)) ≥ 0 := by
    have h1 : (0 : ℝ) ≤ A - 1 := by linarith
    have h2 : (0 : ℝ) ≤ 2 * (B + C) - (A + 2) := by linarith
    positivity
  have hAdiv : 2 * B * C / A * A = 2 * B * C := div_mul_cancel₀ _ hA0.ne'
  nlinarith [key, hAdiv, hA0]

/-- Fact 2.14, lower half, in normal form. -/
theorem le_lambdaAbc {A B C : ℝ} (hA : 1 ≤ A) (hAB : A ≤ B) (hB : 4 ≤ B) (hC : B ≤ C) :
    1 / A - 4 / B ≤ lambdaAbc A B C := by
  have hA0 : (0 : ℝ) < A := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have hC0 : (0 : ℝ) < C := by linarith
  have hD := lambdaAbc_denom_pos hB hC
  unfold lambdaAbc
  rw [div_sub_div _ _ hA0.ne' hB0.ne', div_le_div_iff₀ (by positivity) hD]
  -- Clear the `2BC/A` from the numerator, then it is polynomial in `A, B, C`.
  have hclear : (2 * B * C / A + A - 2 * C - 2 * B + 1) * (A * B)
      = 2 * B * C * B + (A - 2 * C - 2 * B + 1) * (A * B) := by
    field_simp
    ring
  rw [hclear]
  nlinarith [mul_nonneg (mul_nonneg hA0.le hB0.le) (sub_nonneg.mpr hC),
    mul_nonneg (mul_nonneg hA0.le hC0.le) (by linarith : (0 : ℝ) ≤ B - 4),
    mul_nonneg (mul_nonneg hA0.le hB0.le) (sub_nonneg.mpr hA),
    mul_nonneg hB0.le (by linarith : (0 : ℝ) ≤ B - 1),
    mul_nonneg hA0.le (sub_nonneg.mpr hC),
    mul_nonneg hB0.le (sub_nonneg.mpr hC)]

/-- Fact 2.15 in normal form: `lambdaAbc` is strictly decreasing in `A` on `[1, B]`. -/
theorem lambdaAbc_lt {A₁ A₂ B C : ℝ} (h12 : A₁ < A₂) (hA : 1 ≤ A₁) (hAB : A₂ ≤ B)
    (hB : 4 ≤ B) (hC : B ≤ C) :
    lambdaAbc A₂ B C < lambdaAbc A₁ B C := by
  have hA1 : (0 : ℝ) < A₁ := by linarith
  have hA2 : (0 : ℝ) < A₂ := by linarith
  have hD := lambdaAbc_denom_pos hB hC
  unfold lambdaAbc
  rw [div_lt_div_iff_of_pos_right hD]
  -- `2BC/A₂ + A₂ < 2BC/A₁ + A₁` because `A₁A₂ < 2BC`.
  have hnum : 2 * B * C / A₂ - 2 * B * C / A₁ = 2 * B * C * (A₁ - A₂) / (A₁ * A₂) := by
    field_simp
  have hlt : A₁ * A₂ < 2 * B * C := by nlinarith [hA1, hA2]
  have hdiff : 2 * B * C * (A₁ - A₂) / (A₁ * A₂) < A₁ - A₂ := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hlt, sub_neg.mpr h12]
  have hdiff2 : 2 * B * C / A₂ - 2 * B * C / A₁ < A₁ - A₂ := by
    rw [hnum]; exact hdiff
  linarith

/-! ## Transport to `lambdaClosed` -/

/-- `lambdaClosed k ℓ i = lambdaAbc (2^i) (2^ℓ) (2^{k-ℓ})`. -/
theorem lambdaClosed_eq_lambdaAbc {k ell i : ℕ} (hi : i ≤ ell) (hk : 2 * ell ≤ k) :
    lambdaClosed k ell i = lambdaAbc ((2 : ℝ) ^ i) ((2 : ℝ) ^ ell) ((2 : ℝ) ^ (k - ell)) := by
  have hik : i ≤ k := by omega
  have hpow : (2 : ℝ) ^ (k - i + 1)
      = 2 * ((2 : ℝ) ^ ell * (2 : ℝ) ^ (k - ell)) / (2 : ℝ) ^ i := by
    rw [eq_div_iff (by positivity : ((2 : ℝ) ^ i) ≠ 0)]
    rw [show (2 : ℝ) * ((2 : ℝ) ^ ell * (2 : ℝ) ^ (k - ell))
        = (2 : ℝ) ^ (ell + (k - ell) + 1) from by rw [pow_succ, pow_add]; ring]
    rw [← pow_add]
    congr 1
    omega
  have hpow2 : (2 : ℝ) ^ (k - ell + 1) = 2 * (2 : ℝ) ^ (k - ell) := by
    rw [pow_succ]; ring
  have hpow3 : (2 : ℝ) ^ (ell + 1) = 2 * (2 : ℝ) ^ ell := by
    rw [pow_succ]; ring
  unfold lambdaClosed lambdaAbc
  rw [hpow, hpow2, hpow3]
  ring_nf

/-- Monotonicity of `2^·` over `ℝ`, in the `ℕ`-exponent form the eigenvalue bounds use. -/
theorem two_pow_le_two_pow_of_le {m n : ℕ} (h : m ≤ n) : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n :=
  pow_le_pow_right₀ (by norm_num) h

/-- `1 ≤ 2^n`. -/
theorem one_le_two_pow (n : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ n :=
  one_le_pow₀ (by norm_num)

/-- `4 ≤ 2^n` for `n ≥ 2`, which is `ℓ ≥ 2` in the variables of `lambdaAbc`. -/
theorem four_le_two_pow {n : ℕ} (h : 2 ≤ n) : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
  have := two_pow_le_two_pow_of_le (m := 2) (n := n) h
  norm_num at this
  linarith

/-- The `i = ℓ` branch of Definition 2.13. -/
theorem lambdaEig_self (k ell : ℕ) :
    lambdaEig k ell ell = -1 / ((gauss2 (k - ell + 1) 1 : ℝ) - 1) := by
  unfold lambdaEig
  simp

/-- The `i ≠ ℓ` branch of Definition 2.13. -/
theorem lambdaEig_of_ne {k ell i : ℕ} (h : i ≠ ell) :
    lambdaEig k ell i
      = (gauss2 (ell - 1) i : ℝ) / (gauss2 ell i : ℝ)
        - ((gauss2 ell 1 : ℝ) - (gauss2 (i - 1) 1 : ℝ))
            * ((gauss2 ell i : ℝ) - (gauss2 (ell - 1) i : ℝ))
          / ((gauss2 ell i : ℝ) * ((gauss2 k 1 : ℝ) - (gauss2 ell 1 : ℝ))) := by
  unfold lambdaEig
  rw [ite_eq_right h]

/-! ### The algebraic core of the identification

In the `A, B, C` variables of `lambdaAbc`, Definition 2.13 reads

`λ_i = r - (B - D)(1 - r) / (BC - B)`,  `r = (B/A - 1)/(B - 1)`,  `D = 2^{i-1}`,

and the only property of `D` that is used is `2D(A - 1) = A(A - 1)` — true for `i ≥ 1`,
where `2D = A`, and for `i = 0`, where `A = 1` makes both sides `0`.  That is what lets the
two readings of the natural-subtraction `i - 1` be handled uniformly.
-/

theorem lambdaEig_abc_r {A B C D r : ℝ} (hA : 1 ≤ A) (hB : 4 ≤ B)
    (hC : B ≤ C) (hD : 2 * D * (A - 1) = A * (A - 1))
    (hr : r = (B / A - 1) / (B - 1)) :
    r - (B - D) * (1 - r) / (B * C - B) = lambdaAbc A B C := by
  have hA0 : (0 : ℝ) < A := by linarith
  have hB1 : (0 : ℝ) < B - 1 := by linarith
  have hC1 : (0 : ℝ) < C - 1 := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have hrv : r = (B - A) / (A * (B - 1)) := by
    rw [hr]
    field_simp
  have h1r : 1 - r = B * (A - 1) / (A * (B - 1)) := by
    rw [hrv]
    field_simp
    ring
  have hBC : B * C - B = B * (C - 1) := by ring
  rw [h1r, hrv, hBC]
  unfold lambdaAbc
  field_simp
  linear_combination hD

/-- **The eigenvalue identity in the `A, B, C` variables.**  The Grassmann eigenvalue
`P/Q - (B-1-(D-1))(Q-P)/(Q(BC-B))` collapses to `lambdaAbc A B C`.  Stating it over
abstract reals keeps the natural-subtraction bookkeeping out of the algebra; `lambdaEig_abc_r`
is the same identity with `D` eliminated. -/
theorem lambdaEig_abc {A B C D P Q : ℝ} (hA : 1 ≤ A) (hB : 4 ≤ B)
    (hC : B ≤ C) (hD : 2 * D * (A - 1) = A * (A - 1)) (hQ : 0 < Q)
    (hP : P / Q = (B / A - 1) / (B - 1)) :
    P / Q - (B - 1 - (D - 1)) * (Q - P) / (Q * (B * C - B)) = lambdaAbc A B C := by
  have hB0 : (0 : ℝ) < B := by linarith
  have hC1 : (0 : ℝ) < C - 1 := by linarith
  have hZ : (0 : ℝ) < B * C - B := by nlinarith
  have h1 : (B - 1 - (D - 1)) * (Q - P) / (Q * (B * C - B))
      = (B - D) * (1 - P / Q) / (B * C - B) := by
    field_simp
    ring
  rw [h1]
  exact lambdaEig_abc_r hA hB hC hD hP

/-- **Fact 2.15's computation at the top level**, `i = ℓ`.

This case needs only `ℓ ≥ 1`, whereas the general identification below assumes `ℓ ≥ 2`: the
closed form's numerator collapses to `2^ℓ - 2·2^ℓ + 1 = -(2^ℓ - 1)`, which cancels the
`(2^ℓ - 1)` in the denominator and leaves the printed `λ_ℓ = -1/([k-ℓ+1 1] - 1)`.  Lemma 2.21
uses this case, including at `ℓ = 1`. -/
theorem lambdaEig_self_eq_lambdaClosed {k ell : ℕ} (hk : 2 * ell ≤ k) (hell : 1 ≤ ell) :
    lambdaEig k ell ell = lambdaClosed k ell ell := by
  have hBpos : (0 : ℝ) < (2 : ℝ) ^ ell - 1 := by
    have h := pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) hell
    norm_num at h
    linarith
  have hden : (0 : ℝ) < (2 : ℝ) ^ (k - ell + 1) - 2 := by
    have h2 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (k - ell + 1) :=
      two_pow_le_two_pow_of_le (by omega)
    norm_num at h2
    linarith
  have hd1 : ((2 : ℝ) ^ (k - ell + 1) - 1) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hd2 : ((2 : ℝ) ^ ell - 1) * ((2 : ℝ) ^ (k - ell + 1) - 2) ≠ 0 :=
    ne_of_gt (mul_pos hBpos hden)
  rw [lambdaEig_self, gauss2_one_real, lambdaClosed,
    show (2 : ℝ) ^ (ell + 1) = 2 * (2 : ℝ) ^ ell from by rw [pow_succ]; ring,
    div_eq_div_iff hd1 hd2]
  ring

/-- **Fact 2.15 of the paper, the displayed computation.**  Definition 2.13 agrees with the
closed form on the whole range `0 ≤ i ≤ ℓ`, including `i = ℓ`, when `2 ≤ ℓ` and `2ℓ ≤ k`. -/
theorem lambdaEig_eq_lambdaClosed {k ell i : ℕ} (hi : i ≤ ell) (hk : 2 * ell ≤ k)
    (hell : 2 ≤ ell) :
    lambdaEig k ell i = lambdaClosed k ell i := by
  rcases eq_or_lt_of_le hi with rfl | hlt
  · exact lambdaEig_self_eq_lambdaClosed hk (by omega)
  · -- `i < ℓ`.
    have hine : i ≠ ell := Nat.ne_of_lt hlt
    obtain ⟨e, rfl⟩ : ∃ e, ell = e + 1 := ⟨ell - 1, by omega⟩
    have hQ : (0 : ℝ) < (gauss2 (e + 1) i : ℝ) := by exact_mod_cast gauss2_pos hi
    have hApow : (2 : ℝ) ^ (e + 1 - i) = (2 : ℝ) ^ (e + 1) / (2 : ℝ) ^ i := by
      rw [eq_div_iff (by positivity), ← pow_add]
      congr 1
      omega
    have hP : (gauss2 e i : ℝ) / (gauss2 (e + 1) i : ℝ)
        = ((2 : ℝ) ^ (e + 1) / (2 : ℝ) ^ i - 1) / ((2 : ℝ) ^ (e + 1) - 1) := by
      rw [gauss2_ratio e i hi, hApow]
    have hkpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (e + 1) * (2 : ℝ) ^ (k - (e + 1)) := by
      rw [← pow_add]
      congr 1
      omega
    have hZ : ((2 : ℝ) ^ k - 1) - ((2 : ℝ) ^ (e + 1) - 1)
        = (2 : ℝ) ^ (e + 1) * (2 : ℝ) ^ (k - (e + 1)) - (2 : ℝ) ^ (e + 1) := by
      rw [hkpow]; ring
    have hD : 2 * ((2 : ℝ) ^ (i - 1)) * ((2 : ℝ) ^ i - 1)
        = (2 : ℝ) ^ i * ((2 : ℝ) ^ i - 1) := by
      match i with
      | 0 => norm_num
      | (j + 1) =>
        rw [show j + 1 - 1 = j from by omega, show (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j from by
          rw [pow_succ]; ring]
    rw [lambdaEig_of_ne hine, Nat.add_sub_cancel, gauss2_one_real, gauss2_one_real,
      gauss2_one_real, hZ, lambdaClosed_eq_lambdaAbc hi hk]
    exact lambdaEig_abc (one_le_two_pow i) (four_le_two_pow hell)
      (two_pow_le_two_pow_of_le (by omega)) hD hQ hP

/-- `λ_0 = 1` straight from the printed Definition 2.13, with no need for the closed form:
the factor `[ℓ 0] - [ℓ-1 0] = 1 - 1` kills the correction term. -/
theorem lambdaEig_zero {k ell : ℕ} (hell : ell ≠ 0) : lambdaEig k ell 0 = 1 := by
  unfold lambdaEig
  rw [ite_eq_right (by omega)]
  simp

/-! ## `λ_0 = 1` -/

/-- `λ_0 = 1`: constant functions are fixed by the random walk (§1.5.1 of the paper). -/
theorem lambdaClosed_zero {k ell : ℕ} (hk : 2 * ell ≤ k) (hell : 2 ≤ ell) :
    lambdaClosed k ell 0 = 1 := by
  rw [lambdaClosed_eq_lambdaAbc (by omega) hk, pow_zero]
  exact lambdaAbc_one_left (four_le_two_pow hell)
    (two_pow_le_two_pow_of_le (by omega))

/-! ## Fact 2.14

The paper writes the sandwich as `2^{-i} - 2^{2-ℓ} ≤ λ_i ≤ 2^{-i}`; we write the two bounds
as `1/2^i` and `4/2^ℓ`, which are the same numbers with no `zpow` in the way.
-/

/-- **Fact 2.14 of the paper**, upper half: `λ_i ≤ 2^{-i}`. -/
theorem lambdaClosed_le {k ell i : ℕ} (hi : i ≤ ell) (hk : 2 * ell ≤ k) (hell : 2 ≤ ell) :
    lambdaClosed k ell i ≤ 1 / (2 : ℝ) ^ i := by
  rw [lambdaClosed_eq_lambdaAbc hi hk]
  exact lambdaAbc_le (one_le_two_pow i) (two_pow_le_two_pow_of_le hi)
    (four_le_two_pow hell) (two_pow_le_two_pow_of_le (by omega))

/-- **Fact 2.14 of the paper**, lower half: `2^{-i} - 2^{2-ℓ} ≤ λ_i`. -/
theorem le_lambdaClosed {k ell i : ℕ} (hi : i ≤ ell) (hk : 2 * ell ≤ k) (hell : 2 ≤ ell) :
    1 / (2 : ℝ) ^ i - 4 / (2 : ℝ) ^ ell ≤ lambdaClosed k ell i := by
  rw [lambdaClosed_eq_lambdaAbc hi hk]
  exact le_lambdaAbc (one_le_two_pow i) (two_pow_le_two_pow_of_le hi)
    (four_le_two_pow hell) (two_pow_le_two_pow_of_le (by omega))

/-- `λ_1 ≤ 1/2`, the case of Fact 2.14 used in the proof of Fact D.1. -/
theorem lambdaClosed_one_le {k ell : ℕ} (hell : 2 ≤ ell) (hk : 2 * ell ≤ k) :
    lambdaClosed k ell 1 ≤ 1 / 2 := by
  have h := lambdaClosed_le (k := k) (ell := ell) (i := 1) (by omega) hk hell
  norm_num at h
  linarith

/-! ## Fact 2.15 -/

/-- **Fact 2.15 of the paper.**  `λ_0 > λ_1 > … > λ_ℓ` when `k ≥ 2ℓ`: for `i < j ≤ ℓ`,
`λ_j < λ_i`.

Only the numerator depends on `i`, and it is strictly decreasing as long as
`k - i + 1 > i`, which holds throughout `i ≤ ℓ ≤ k/2`. -/
theorem lambdaClosed_strictAnti {k ell i j : ℕ} (hij : i < j) (hj : j ≤ ell)
    (hk : 2 * ell ≤ k) (hell : 2 ≤ ell) :
    lambdaClosed k ell j < lambdaClosed k ell i := by
  rw [lambdaClosed_eq_lambdaAbc (i := j) hj hk,
    lambdaClosed_eq_lambdaAbc (i := i) (by omega) hk]
  exact lambdaAbc_lt (pow_lt_pow_right₀ (by norm_num) hij) (one_le_two_pow i)
    (two_pow_le_two_pow_of_le hj) (four_le_two_pow hell)
    (two_pow_le_two_pow_of_le (by omega))

/-- Fact 2.15 in the non-strict form used in the proof of Fact D.1: every `λ_i` with `i ≥ 1` is
at most `λ_1`. -/
theorem lambdaClosed_le_one {k ell i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ ell) (hk : 2 * ell ≤ k)
    (hell : 2 ≤ ell) :
    lambdaClosed k ell i ≤ lambdaClosed k ell 1 := by
  rcases Nat.eq_or_lt_of_le hi1 with h | h
  · rw [← h]
  · exact le_of_lt (lambdaClosed_strictAnti h hi hk hell)

/-- On level `i ≥ t`, `λ_i ≤ 2^{-t}`.  This is how Facts 2.14 and 2.15 are used when the
levels above a threshold are bounded uniformly (§3.1 and the proof of Fact D.1). -/
theorem lambdaEig_le_of_le {k ell i t : ℕ} (ht : t ≤ i) (hi : i ≤ ell) (hkl : 2 * ell ≤ k)
    (hell : 2 ≤ ell) :
    lambdaEig k ell i ≤ 1 / (2 : ℝ) ^ t := by
  rw [lambdaEig_eq_lambdaClosed hi hkl hell]
  calc lambdaClosed k ell i ≤ 1 / (2 : ℝ) ^ i := lambdaClosed_le hi hkl hell
    _ ≤ 1 / (2 : ℝ) ^ t :=
        one_div_le_one_div_of_le (by positivity) (two_pow_le_two_pow_of_le ht)

/-! ## The form Lemma 2.20 produces

Lemma 2.20's neighbour sum, after clearing `2^{ℓ-1}`, produces the numerator

`(2^{tA} - 1)(2^{k} - 2^ℓ) - 2^{ℓ-1}(2^{tB} - 1)(2^i - 1)`,  `tA = ℓ - i`, `tB = tA + 1`,

over the denominator `deg·2^{ℓ-1} = (2^ℓ - 1)(2^k - 2^ℓ)`.  The lemma below says that this ratio
is `lambdaClosed`.

Writing `A = 2^i`, `B = 2^{tA}`, `C = 2^m` (so `2^ℓ = AB`, `2^k = ABC`, `2^{ℓ-1} = AB/2`) both
sides are `(AB/2)(2BC + A - 2C - 2AB + 1)`.
-/

/-- **The eigenvalue identity behind Lemma 2.20.**  The ratio the neighbour count produces is
`lambdaClosed`. -/
theorem lambdaClosed_mul_denom {ell i tA tB m : ℕ} (hell : 1 ≤ ell)
    (htA : ell = i + tA) (htB : tB = tA + 1) (hm : 1 ≤ m) :
    lambdaClosed (ell + m) ell i
        * (((2 : ℝ) ^ ell - 1) * ((2 : ℝ) ^ (ell + m) - (2 : ℝ) ^ ell))
      = ((2 : ℝ) ^ tA - 1) * ((2 : ℝ) ^ (ell + m) - (2 : ℝ) ^ ell)
        - (2 : ℝ) ^ (ell - 1) * ((2 : ℝ) ^ tB - 1) * ((2 : ℝ) ^ i - 1) := by
  have hApos : (0 : ℝ) < 2 ^ i := by positivity
  have hBpos : (0 : ℝ) < 2 ^ tA := by positivity
  have hCpos : (0 : ℝ) < 2 ^ m := by positivity
  -- Express every power in terms of `2^i`, `2^{tA}`, `2^m`.
  have hell_pow : (2 : ℝ) ^ ell = 2 ^ i * 2 ^ tA := by rw [htA, pow_add]
  have hk_pow : (2 : ℝ) ^ (ell + m) = 2 ^ i * 2 ^ tA * 2 ^ m := by
    rw [pow_add, hell_pow]
  have hhalf : (2 : ℝ) ^ ell = 2 * (2 : ℝ) ^ (ell - 1) := by
    conv_lhs => rw [show ell = (ell - 1) + 1 from by omega]
    rw [pow_succ]
    ring
  have htB_pow : (2 : ℝ) ^ tB = 2 * (2 : ℝ) ^ tA := by rw [htB, pow_succ]; ring
  -- The two rewritten exponents inside `lambdaClosed`.
  have h1 : ell + m - i + 1 = tA + m + 1 := by omega
  have h2 : ell + m - ell + 1 = m + 1 := by omega
  have hEpos : (0 : ℝ) < (2 : ℝ) ^ (ell - 1) := by positivity
  have hbig : (2 : ℝ) ≤ (2 : ℝ) ^ ell := by
    have h := pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) hell
    norm_num at h
    linarith
  have hmpow : (4 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
    have h := pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) (by omega : 2 ≤ m + 1)
    norm_num at h
    linarith
  have hd1 : ((2 : ℝ) ^ ell - 1) ≠ 0 := by linarith
  have hd2 : ((2 : ℝ) ^ (m + 1) - 2) ≠ 0 := by linarith
  rw [lambdaClosed, h1, h2, div_mul_eq_mul_div, div_eq_iff (by
    exact mul_ne_zero hd1 hd2)]
  rw [show (2 : ℝ) ^ (tA + m + 1) = 2 * (2 ^ tA * 2 ^ m) from by
      rw [pow_add, pow_add]; ring,
    show (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m from by rw [pow_succ]; ring,
    show (2 : ℝ) ^ (ell + 1) = 2 * (2 : ℝ) ^ ell from by rw [pow_succ]; ring,
    htB_pow, hk_pow, hell_pow]
  -- Replace `2^{ℓ-1}` by `2^i·2^{tA}/2`.
  have hE : (2 : ℝ) ^ (ell - 1) = 2 ^ i * 2 ^ tA / 2 := by
    rw [← hell_pow, hhalf]; ring
  rw [hE]
  ring

/-! ## Examples

The hypotheses `i ≤ ℓ`, `2ℓ ≤ k` and `2 ≤ ℓ` shared by Facts 2.14 and 2.15 hold for `ℓ = 2`,
`k = 4`, with `i` ranging over `0, 1, 2`.
-/

example : lambdaClosed 4 2 0 = 1 := lambdaClosed_zero (by omega) (by omega)

example : lambdaClosed 4 2 2 < lambdaClosed 4 2 1 :=
  lambdaClosed_strictAnti (by omega) (by omega) (by omega) (by omega)

example : lambdaClosed 4 2 1 ≤ 1 / (2 : ℝ) ^ 1 :=
  lambdaClosed_le (by omega) (by omega) (by omega)

example : 1 / (2 : ℝ) ^ 1 - 4 / (2 : ℝ) ^ 2 ≤ lambdaClosed 4 2 1 :=
  le_lambdaClosed (by omega) (by omega) (by omega)

end Grassmann.NonExpanding
