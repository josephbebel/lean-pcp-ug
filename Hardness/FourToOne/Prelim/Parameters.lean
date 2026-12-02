import Mathlib

/-!
# TR26-179 Section 3.3: the parameter relations of Condition 3.9 (Table 1)

Condition 3.9 of TR26-179 fixes, once and for all, the relations between the parameters of the
three-layer PCP:

```
| Parameter               | Requirement                            | First appears in |
|-------------------------|----------------------------------------|------------------|
| δ ∈ (0,1)               |                                        | inner PCP        |
| q₀ ∈ ℕ⁺                 | q₀ ≥ C log₂(1/δ)                       | inner PCP        |
| τ_{2q₀} ∈ (0,1)         | τ_{2q₀} ≤ exp(-q₀^C)                   | inner PCP        |
| τ_{2q₀-1}, …, τ₀ ∈ (0,1)| τ_{i-1} ≤ C⁻¹ τ_i^C, ∀ i ∈ [2q₀]      | inner PCP        |
| ℓ₁ ∈ ℕ⁺                 | ℓ₁ ≥ C log₂(1/τ₀)                      | inner PCP        |
| s ∈ ℕ⁺                  | s = 3ℓ₁                                | inner PCP        |
| q₁ ∈ ℕ⁺                 | q₁ = 2^{2ℓ₁-q₀} s                      | outer PCP        |
| q₂ ∈ ℕ⁺                 | q₂ ≥ C ℓ₁²                             | outer PCP        |
| ℓ₂ ∈ ℕ⁺                 | ℓ₂ ≥ C q₂²                             | middle PCP       |
| r ∈ ℕ⁺                  | r = 2q₂ + 1                            | outer PCP        |
| ε ∈ (0,1)               | ε ≤ exp(-exp(exp(C r)))                | outer PCP        |
| k ∈ ℕ⁺                  | k ≥ ε^{-C} exp(exp(ℓ₂))                | outer PCP        |
| β ∈ (0,1)               | β = k^{-3/4}                           | outer PCP        |
| t ∈ ℕ⁺                  | t ≥ exp(C k⁴)                          | middle PCP       |
```

This is a hypothesis bundle — the paper's "Assume Condition 3.9" — so it is a
`structure` whose fields are exactly the rows of Table 1.  The "sufficiently large constant
`C > 0`" is a parameter of the structure rather than a field, so that a theorem needing a larger
`C` can quantify over it; the bundle itself records only `40 ≤ C`, the smallest largeness the
downstream list-decoding bounds (Lemma 3.6) need.

The only addition to Table 1 is `q₀_le`, `q₀ ≤ 2ℓ₁`, which pins the truncated natural
subtraction in the row `q₁ = 2^{2ℓ₁-q₀} s`; it is implicit in the paper, where `ℓ₁` is chosen
after (and far larger than) `q₀`.
-/

namespace Hardness.FourToOne

open scoped BigOperators

noncomputable section

/-- **Condition 3.9** of TR26-179, with Table 1 transcribed row by row.  `C` is the paper's
"sufficiently large constant". -/
structure Condition39 (C : ℝ) where
  /-- The inner-PCP soundness parameter `δ ∈ (0,1)`. -/
  δ : ℝ
  /-- The inner-PCP zoom-in dimension `q₀`. -/
  q₀ : ℕ
  /-- The list-decoding thresholds `τ⃗ = (τ₀, …, τ_{2q₀})`, as a function on `ℕ`; only the values
  at indices `≤ 2q₀` are constrained, and only those are ever used. -/
  τ : ℕ → ℝ
  /-- The inner-PCP Grassmann dimension `ℓ₁`. -/
  ell₁ : ℕ
  /-- The sunflower codimension budget `s`. -/
  s : ℕ
  /-- The outer-PCP parameter `q₁`. -/
  q₁ : ℕ
  /-- The middle-PCP zoom-in dimension `q₂`. -/
  q₂ : ℕ
  /-- The middle-PCP Grassmann dimension `ℓ₂`. -/
  ell₂ : ℕ
  /-- The outer-PCP codimension parameter `r`. -/
  r : ℕ
  /-- The outer-PCP soundness parameter `ε ∈ (0,1)`. -/
  ε : ℝ
  /-- The outer-PCP repetition parameter `k`. -/
  k : ℕ
  /-- The outer-PCP thinness parameter `β ∈ (0,1)`. -/
  β : ℝ
  /-- The middle-PCP lazy-repetition parameter `t`. -/
  t : ℕ
  /-- `C` is a sufficiently large constant; `40 ≤ C` is what Lemma 3.6 needs. -/
  hC : 40 ≤ C
  -- positivity of the integer parameters ("let `k, q₀, q₁, q₂, t, r, ℓ, s` be positive
  -- integers")
  /-- `q₀` is a positive integer. -/
  q₀_pos : 0 < q₀
  /-- `q₁` is a positive integer. -/
  q₁_pos : 0 < q₁
  /-- `q₂` is a positive integer. -/
  q₂_pos : 0 < q₂
  /-- `ℓ₁` is a positive integer. -/
  ell₁_pos : 0 < ell₁
  /-- `ℓ₂` is a positive integer. -/
  ell₂_pos : 0 < ell₂
  /-- `s` is a positive integer. -/
  s_pos : 0 < s
  /-- `r` is a positive integer. -/
  r_pos : 0 < r
  /-- `k` is a positive integer. -/
  k_pos : 0 < k
  /-- `t` is a positive integer. -/
  t_pos : 0 < t
  -- Table 1, row by row
  /-- Table 1: `δ ∈ (0,1)`. -/
  δ_pos : 0 < δ
  /-- Table 1: `δ ∈ (0,1)`. -/
  δ_lt_one : δ < 1
  /-- Table 1: `q₀ ≥ C log₂(1/δ)`. -/
  q₀_ge : C * Real.logb 2 (1 / δ) ≤ q₀
  /-- Table 1: `τ_i ∈ (0,1)` for every `i ≤ 2q₀`. -/
  τ_pos : ∀ i ≤ 2 * q₀, 0 < τ i
  /-- Table 1: `τ_i ∈ (0,1)` for every `i ≤ 2q₀`. -/
  τ_lt_one : ∀ i ≤ 2 * q₀, τ i < 1
  /-- Table 1: `τ_{2q₀} ≤ exp(-q₀^C)`. -/
  τ_top_le : τ (2 * q₀) ≤ Real.exp (-((q₀ : ℝ) ^ C))
  /-- Table 1: `τ_{i-1} ≤ C⁻¹ τ_i^C` for each `i ∈ [2q₀]`. -/
  τ_rec : ∀ i, 1 ≤ i → i ≤ 2 * q₀ → τ (i - 1) ≤ C⁻¹ * τ i ^ C
  /-- Table 1: `ℓ₁ ≥ C log₂(1/τ₀)`. -/
  ell₁_ge : C * Real.logb 2 (1 / τ 0) ≤ ell₁
  /-- Table 1: `s = 3ℓ₁`. -/
  s_eq : s = 3 * ell₁
  /-- Pins the truncated subtraction in `q₁ = 2^{2ℓ₁-q₀} s`; implicit in the paper. -/
  q₀_le : q₀ ≤ 2 * ell₁
  /-- Table 1: `q₁ = 2^{2ℓ₁-q₀} s`. -/
  q₁_eq : q₁ = 2 ^ (2 * ell₁ - q₀) * s
  /-- Table 1: `q₂ ≥ C ℓ₁²`. -/
  q₂_ge : C * (ell₁ : ℝ) ^ 2 ≤ q₂
  /-- Table 1: `ℓ₂ ≥ C q₂²`. -/
  ell₂_ge : C * (q₂ : ℝ) ^ 2 ≤ ell₂
  /-- Table 1: `r = 2q₂ + 1`. -/
  r_eq : r = 2 * q₂ + 1
  /-- Table 1: `ε ∈ (0,1)`. -/
  ε_pos : 0 < ε
  /-- Table 1: `ε ∈ (0,1)`. -/
  ε_lt_one : ε < 1
  /-- Table 1: `ε ≤ exp(-exp(exp(C r)))`. -/
  ε_le : ε ≤ Real.exp (-Real.exp (Real.exp (C * r)))
  /-- Table 1: `k ≥ ε^{-C} exp(exp(ℓ₂))`. -/
  k_ge : ε ^ (-C) * Real.exp (Real.exp (ell₂ : ℝ)) ≤ k
  /-- Table 1: `β = k^{-3/4}`. -/
  β_eq : β = (k : ℝ) ^ (-(3 : ℝ) / 4)
  /-- Table 1: `t ≥ exp(C k⁴)`. -/
  t_ge : Real.exp (C * (k : ℝ) ^ 4) ≤ t

namespace Condition39

variable {C : ℝ}

/-! ## Basic consequences of Condition 3.9 -/

/-- `C` is positive (indeed `C ≥ 40`). -/
theorem C_pos (P : Condition39 C) : 0 < C := lt_of_lt_of_le (by norm_num) P.hC

/-- `C` is at least one. -/
theorem one_le_C (P : Condition39 C) : (1 : ℝ) ≤ C := le_trans (by norm_num) P.hC

variable (P : Condition39 C)

/-- `τ_i ≤ 1` for every index of `τ⃗`. -/
theorem τ_le_one {i : ℕ} (hi : i ≤ 2 * P.q₀) : P.τ i ≤ 1 :=
  (P.τ_lt_one i hi).le

/-- The thresholds are nondecreasing: `τ_{i-1} ≤ τ_i` for `i ∈ [2q₀]`.  Indeed
`τ_{i-1} ≤ C⁻¹ τ_i^C ≤ τ_i`, since `τ_i ≤ 1` and `C ≥ 1`. -/
theorem τ_mono {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ 2 * P.q₀) : P.τ (i - 1) ≤ P.τ i := by
  have hpos : 0 < P.τ i := P.τ_pos i hi
  have hle1 : P.τ i ≤ 1 := P.τ_le_one hi
  have hCpos : 0 < C := P.C_pos
  have hpow : P.τ i ^ C ≤ P.τ i := by
    have := Real.rpow_le_rpow_of_exponent_ge hpos hle1 (P.one_le_C)
    simpa using this
  calc P.τ (i - 1) ≤ C⁻¹ * P.τ i ^ C := P.τ_rec i h1 hi
    _ ≤ 1 * P.τ i := by
        refine mul_le_mul ?_ hpow (Real.rpow_nonneg hpos.le _) zero_le_one
        rw [inv_le_one_iff₀]
        exact Or.inr P.one_le_C
    _ = P.τ i := one_mul _

/-- `τ₀` is the smallest threshold: `τ₀ ≤ τ_i` for every `i ≤ 2q₀`. -/
theorem τ_zero_le {i : ℕ} (hi : i ≤ 2 * P.q₀) : P.τ 0 ≤ P.τ i := by
  induction i with
  | zero => exact le_refl _
  | succ j ih =>
      have hj : j ≤ 2 * P.q₀ := Nat.le_of_succ_le hi
      refine le_trans (ih hj) ?_
      have := P.τ_mono (i := j + 1) (Nat.le_add_left 1 j) hi
      simpa using this

/-- `β ∈ (0,1)`: positivity. -/
theorem β_pos : 0 < P.β := by
  rw [P.β_eq]
  have : (0 : ℝ) < (P.k : ℝ) := by exact_mod_cast P.k_pos
  positivity

/-- `k ≥ 1`, as a real number. -/
theorem one_le_k : (1 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast P.k_pos

/-- `β ≤ 1`. -/
theorem β_le_one : P.β ≤ 1 := by
  rw [P.β_eq]
  refine Real.rpow_le_one_of_one_le_of_nonpos P.one_le_k ?_
  norm_num

/-- `ℓ₂ ≥ q₂`: the middle-PCP Grassmann dimension dominates its zoom-in dimension. -/
theorem q₂_le_ell₂ : (P.q₂ : ℝ) ≤ (P.ell₂ : ℝ) := by
  have hq : (1 : ℝ) ≤ (P.q₂ : ℝ) := by exact_mod_cast P.q₂_pos
  have h1 : (P.q₂ : ℝ) ≤ C * (P.q₂ : ℝ) ^ 2 := by
    nlinarith [P.one_le_C, hq]
  exact le_trans h1 P.ell₂_ge

/-- `q₂ ≥ ℓ₁`: the middle-PCP zoom-in dimension dominates the inner-PCP Grassmann dimension. -/
theorem ell₁_le_q₂ : (P.ell₁ : ℝ) ≤ (P.q₂ : ℝ) := by
  have hl : (1 : ℝ) ≤ (P.ell₁ : ℝ) := by exact_mod_cast P.ell₁_pos
  have h1 : (P.ell₁ : ℝ) ≤ C * (P.ell₁ : ℝ) ^ 2 := by
    nlinarith [P.one_le_C, hl]
  exact le_trans h1 P.q₂_ge

/-- `r = 2q₂ + 1 ≥ 3`. -/
theorem three_le_r : 3 ≤ P.r := by
  have h := P.r_eq
  have := P.q₂_pos
  omega

end Condition39

/-! ## Condition 3.9 is satisfiable

Table 1 is *triangular*: every row lower-bounds a parameter that occurs in no earlier row, so the
parameters can be chosen one at a time, each as the ceiling of the bound the row demands.  This
section carries that choice out explicitly and assembles `condition39Witness : Condition39 40`.

The witness shows that the lemmas of §§4-6 that take `Condition39 C` as a hypothesis (Lemmas
4.21, 4.25, 5.15, 5.16, 5.19, 6.31 and everything downstream) are not vacuously true.

The order of choice is `δ`, `q₀`, `τ⃗` (downwards from `τ_{2q₀}`), `ℓ₁`, `s`, `q₁`, `q₂`, `ℓ₂`,
`r`, `ε`, `k`, `β`, `t`.  Only the `τ` row needs an argument: the recursion
`τ_{i-1} ≤ C⁻¹ τ_i^C` is satisfied by a doubly exponential tower `τ_i = exp(-D^{2q₀+1-i})` with
`D = 40^40`, because the step reduces to the real inequality `D^{m+1} ≥ 40 D^m + log 40`, which
`D ≥ 41` and `D^m ≥ D ≥ 1600 ≥ log 40` give at once. -/

namespace Witness

/-- The base of the tower of thresholds, `D = 40^40 = q₀^C`. -/
def D : ℝ := (40 : ℝ) ^ (40 : ℕ)

theorem le_D : (1600 : ℝ) ≤ D := by
  have h : (40 : ℝ) ^ (2 : ℕ) ≤ (40 : ℝ) ^ (40 : ℕ) := by
    apply pow_le_pow_right₀ <;> norm_num
  calc (1600 : ℝ) = (40 : ℝ) ^ (2 : ℕ) := by norm_num
    _ ≤ D := h

theorem one_le_D : (1 : ℝ) ≤ D := le_trans (by norm_num) le_D

theorem D_pos : 0 < D := lt_of_lt_of_le (by norm_num) one_le_D

theorem le_D_pow {m : ℕ} (hm : 1 ≤ m) : (1600 : ℝ) ≤ D ^ m :=
  le_trans le_D (le_self_pow₀ one_le_D (by omega))

/-- The thresholds `τ_i = exp(-D^{2q₀+1-i})` at `q₀ = 40`, so `2q₀ + 1 = 81`.  Only the values at
indices `i ≤ 80` are constrained by Table 1. -/
def tau (i : ℕ) : ℝ := Real.exp (-(D ^ (81 - i)))

/-- Table 1: `τ_i > 0`. -/
theorem tau_pos (i : ℕ) : 0 < tau i := Real.exp_pos _

/-- Table 1: `τ_i < 1`. -/
theorem tau_lt_one (i : ℕ) : tau i < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (pow_pos D_pos _))

/-- The analytic content of the `τ` row: `exp(-D^{m+1}) ≤ 40⁻¹ exp(-D^m)^{40}`.  Taking logarithms
this is `D^{m+1} ≥ 40 D^m + log 40`, and `D^{m+1} = D·D^m ≥ 41 D^m = 40 D^m + D^m` with
`D^m ≥ 1600 ≥ 39 ≥ log 40`. -/
theorem tau_rec_core {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (-(D ^ (m + 1))) ≤ (40 : ℝ)⁻¹ * Real.exp (-(D ^ m)) ^ (40 : ℝ) := by
  have hDm : (1600 : ℝ) ≤ D ^ m := le_D_pow hm
  have hlog : Real.log 40 ≤ 39 := by
    have := Real.log_le_sub_one_of_pos (x := (40 : ℝ)) (by norm_num)
    linarith
  have hstep : (41 : ℝ) * D ^ m ≤ D * D ^ m := by
    have hD : (41 : ℝ) ≤ D := le_trans (by norm_num) le_D
    nlinarith [hDm]
  have key : 40 * D ^ m + Real.log 40 ≤ D ^ (m + 1) := by
    have hpow : D ^ (m + 1) = D * D ^ m := by rw [pow_succ]; ring
    rw [hpow]; linarith
  have h40 : (40 : ℝ)⁻¹ = Real.exp (-Real.log 40) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 40)]
  rw [← Real.exp_mul, h40, ← Real.exp_add, Real.exp_le_exp]
  linarith

/-- Table 1: `τ_{i-1} ≤ C⁻¹ τ_i^C` for `i ∈ [2q₀] = [80]`.  With `m = 81 - i ≥ 1` the exponent on
the left is `81 - (i-1) = m + 1`. -/
theorem tau_rec (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 80) :
    tau (i - 1) ≤ (40 : ℝ)⁻¹ * tau i ^ (40 : ℝ) := by
  have he : 81 - (i - 1) = 81 - i + 1 := by omega
  have hm : 1 ≤ 81 - i := by omega
  simp only [tau, he]
  exact tau_rec_core hm

/-- Table 1: `τ_{2q₀} ≤ exp(-q₀^C)` holds with equality, both sides being `exp(-40^40)`. -/
theorem tau_top : tau 80 = Real.exp (-((40 : ℕ) : ℝ) ^ (40 : ℝ)) := by
  have h : ((40 : ℕ) : ℝ) ^ ((40 : ℝ)) = D := by norm_num [D]
  rw [h, tau]; norm_num

theorem logb_tau_zero : Real.logb 2 (1 / tau 0) = D ^ 81 / Real.log 2 := by
  rw [Real.logb, tau, one_div, Real.log_inv, Real.log_exp]; norm_num

/-- `C log₂(1/τ₀) ≥ 20`, which is what makes the chosen `ℓ₁` large enough for `q₀ ≤ 2ℓ₁`.  It is
of course an enormous overestimate: `log₂(1/τ₀) = D^81 / log 2`. -/
theorem twenty_le_logb : (20 : ℝ) ≤ 40 * Real.logb 2 (1 / tau 0) := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
    linarith
  have hD81 : (1600 : ℝ) ≤ D ^ 81 := le_D_pow (by omega)
  have hkey : (1600 : ℝ) ≤ D ^ 81 / Real.log 2 := by
    rw [le_div_iff₀ hl2]; nlinarith
  rw [logb_tau_zero]; linarith

/-- `ℓ₁ = ⌈C log₂(1/τ₀)⌉`. -/
def ell₁ : ℕ := ⌈(40 : ℝ) * Real.logb 2 (1 / tau 0)⌉₊

/-- `ℓ₁ ≥ 20`, hence `q₀ = 40 ≤ 2ℓ₁`. -/
theorem twenty_le_ell₁ : 20 ≤ ell₁ := by
  have h := Nat.ceil_mono twenty_le_logb
  simpa [ell₁] using h

theorem ell₁_pos : 0 < ell₁ := lt_of_lt_of_le (by norm_num) twenty_le_ell₁

/-- `s = 3ℓ₁`. -/
def s : ℕ := 3 * ell₁

/-- `q₁ = 2^{2ℓ₁-q₀} s`. -/
def q₁ : ℕ := 2 ^ (2 * ell₁ - 40) * s

/-- `q₂ = ⌈C ℓ₁²⌉`. -/
def q₂ : ℕ := ⌈(40 : ℝ) * (ell₁ : ℝ) ^ 2⌉₊

theorem q₂_pos : 0 < q₂ := by
  refine Nat.ceil_pos.mpr ?_
  have : (0 : ℝ) < (ell₁ : ℝ) := by exact_mod_cast ell₁_pos
  positivity

/-- `ℓ₂ = ⌈C q₂²⌉`. -/
def ell₂ : ℕ := ⌈(40 : ℝ) * (q₂ : ℝ) ^ 2⌉₊

theorem ell₂_pos : 0 < ell₂ := by
  refine Nat.ceil_pos.mpr ?_
  have : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast q₂_pos
  positivity

/-- `r = 2q₂ + 1`. -/
def r : ℕ := 2 * q₂ + 1

/-- `ε = exp(-exp(exp(C r)))`, meeting its row with equality. -/
def ε : ℝ := Real.exp (-Real.exp (Real.exp (40 * (r : ℝ))))

theorem ε_pos : 0 < ε := Real.exp_pos _

/-- `k = ⌈ε^{-C} exp(exp(ℓ₂))⌉`. -/
def k : ℕ := ⌈ε ^ (-(40 : ℝ)) * Real.exp (Real.exp (ell₂ : ℝ))⌉₊

theorem k_pos : 0 < k :=
  Nat.ceil_pos.mpr (mul_pos (Real.rpow_pos_of_pos ε_pos _) (Real.exp_pos _))

/-- `β = k^{-3/4}`. -/
def β : ℝ := (k : ℝ) ^ (-(3 : ℝ) / 4)

/-- `t = ⌈exp(C k⁴)⌉`. -/
def t : ℕ := ⌈Real.exp (40 * (k : ℝ) ^ 4)⌉₊

theorem t_pos : 0 < t := Nat.ceil_pos.mpr (Real.exp_pos _)

end Witness

/-- **Condition 3.9 is satisfiable**: an explicit choice of parameters meeting every row of
Table 1, at the smallest admissible constant `C = 40`.  It shows that lemmas carrying a
`Condition39 40` hypothesis are not vacuous.

The choice is `δ = 1/2`, `q₀ = 40` (so the row `q₀ ≥ C log₂(1/δ)` is an equality),
`τ_i = exp(-(40^40)^{81-i})`, and then the ceiling of each remaining row's bound in turn. -/
def condition39Witness : Condition39 40 where
  δ := 1 / 2
  q₀ := 40
  τ := Witness.tau
  ell₁ := Witness.ell₁
  s := Witness.s
  q₁ := Witness.q₁
  q₂ := Witness.q₂
  ell₂ := Witness.ell₂
  r := Witness.r
  ε := Witness.ε
  k := Witness.k
  β := Witness.β
  t := Witness.t
  hC := le_refl _
  q₀_pos := by norm_num
  q₁_pos := by
    have := Witness.ell₁_pos
    simp only [Witness.q₁, Witness.s]
    positivity
  q₂_pos := Witness.q₂_pos
  ell₁_pos := Witness.ell₁_pos
  ell₂_pos := Witness.ell₂_pos
  s_pos := by have := Witness.ell₁_pos; simp only [Witness.s]; omega
  r_pos := by simp only [Witness.r]; omega
  k_pos := Witness.k_pos
  t_pos := Witness.t_pos
  δ_pos := by norm_num
  δ_lt_one := by norm_num
  q₀_ge := by norm_num [Real.logb_self_eq_one]
  τ_pos := fun i _ => Witness.tau_pos i
  τ_lt_one := fun i _ => Witness.tau_lt_one i
  τ_top_le := by rw [show (2 * 40 : ℕ) = 80 from rfl, Witness.tau_top]
  τ_rec := fun i h1 h2 => Witness.tau_rec i h1 (by omega)
  ell₁_ge := Nat.le_ceil _
  s_eq := rfl
  q₀_le := by have := Witness.twenty_le_ell₁; omega
  q₁_eq := rfl
  q₂_ge := Nat.le_ceil _
  ell₂_ge := Nat.le_ceil _
  r_eq := rfl
  ε_pos := Witness.ε_pos
  ε_lt_one := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _))
  ε_le := le_refl _
  k_ge := Nat.le_ceil _
  β_eq := rfl
  t_ge := Nat.le_ceil _

/-- Condition 3.9 has an inhabitant, so no theorem with a `Condition39 40` hypothesis is
vacuous. -/
theorem nonempty_condition39 : Nonempty (Condition39 40) := ⟨condition39Witness⟩

/-! ## Witnesses with an arbitrarily large `ℓ₂`

Lemma 5.16 (`Hardness.FourToOne.Middle.prob_goodForms_nonempty_cond_ge`) carries the hypothesis
`q₂ + 8 + 2 C₃ q₂² < ℓ₂`, where `C₃` is Theorem 3.3's absolute constant — the explicit form of the
paper's "`C` sufficiently large", which Table 1's `ℓ₂ ≥ C q₂²` does not supply on its own
(`Hardness/FourToOne/ERRATA.md` E88).  A witness realising it is needed, or that hypothesis would
make Lemma 5.16 and everything downstream vacuous.

One exists: `ℓ₂` occurs in Table 1 only through the *lower* bounds `ℓ₂ ≥ C q₂²` and
`k ≥ ε^{-C} exp(exp ℓ₂)`, and `k` (hence `β` and `t`) is chosen as a ceiling downstream of `ℓ₂`.
So raising `ℓ₂` costs nothing, and `condition39WitnessLarge B` below meets every row of Table 1
with `ℓ₂ ≥ B` for an arbitrary `B`. -/

namespace WitnessLarge

open Witness

variable (B : ℕ)

/-- `ℓ₂ = max ⌈C q₂²⌉ B`: Table 1's bound, raised to at least `B`. -/
def ell₂ : ℕ := max Witness.ell₂ B

theorem le_ell₂ : B ≤ ell₂ B := le_max_right _ _

theorem ell₂_ge : (40 : ℝ) * (Witness.q₂ : ℝ) ^ 2 ≤ (ell₂ B : ℝ) := by
  have h1 : (40 : ℝ) * (Witness.q₂ : ℝ) ^ 2 ≤ (Witness.ell₂ : ℝ) := Nat.le_ceil _
  have h2 : (Witness.ell₂ : ℝ) ≤ (ell₂ B : ℝ) := by
    exact_mod_cast Nat.cast_le.2 (le_max_left Witness.ell₂ B)
  linarith

theorem ell₂_pos : 0 < ell₂ B := lt_of_lt_of_le Witness.ell₂_pos (le_max_left _ _)

/-- `k = ⌈ε^{-C} exp(exp(ℓ₂))⌉`, for the raised `ℓ₂`. -/
def k : ℕ := ⌈Witness.ε ^ (-(40 : ℝ)) * Real.exp (Real.exp (ell₂ B : ℝ))⌉₊

theorem k_pos : 0 < k B :=
  Nat.ceil_pos.mpr (mul_pos (Real.rpow_pos_of_pos Witness.ε_pos _) (Real.exp_pos _))

/-- `β = k^{-3/4}`. -/
def β : ℝ := (k B : ℝ) ^ (-(3 : ℝ) / 4)

/-- `t = ⌈exp(C k⁴)⌉`. -/
def t : ℕ := ⌈Real.exp (40 * (k B : ℝ) ^ 4)⌉₊

theorem t_pos : 0 < t B := Nat.ceil_pos.mpr (Real.exp_pos _)

end WitnessLarge

/-- **Condition 3.9 is satisfiable with `ℓ₂` as large as one likes.**  Same choice as
`condition39Witness` through `r` and `ε` (none of which mentions `ℓ₂`), then
`ℓ₂ = max ⌈C q₂²⌉ B` and the ceilings of the remaining rows. -/
def condition39WitnessLarge (B : ℕ) : Condition39 40 :=
  { condition39Witness with
    ell₂ := WitnessLarge.ell₂ B
    k := WitnessLarge.k B
    β := WitnessLarge.β B
    t := WitnessLarge.t B
    ell₂_pos := WitnessLarge.ell₂_pos B
    k_pos := WitnessLarge.k_pos B
    t_pos := WitnessLarge.t_pos B
    ell₂_ge := WitnessLarge.ell₂_ge B
    k_ge := Nat.le_ceil _
    β_eq := rfl
    t_ge := Nat.le_ceil _ }

@[simp] theorem condition39WitnessLarge_q₂ (B : ℕ) :
    (condition39WitnessLarge B).q₂ = Witness.q₂ := rfl

theorem le_condition39WitnessLarge_ell₂ (B : ℕ) : B ≤ (condition39WitnessLarge B).ell₂ :=
  WitnessLarge.le_ell₂ B

/-- For every bound `b` there is a `Condition39 40` whose `ℓ₂` exceeds it.

**This is not by itself enough to show Lemma 5.16's hypothesis is satisfiable**, because the
existential hides `P`, and that hypothesis constrains `ℓ₂` *relative to* `P.q₂`.  Use
`exists_condition39_param_gap` below, which pins `q₂` at the same time. -/
theorem exists_condition39_ell₂_gt (b : ℝ) :
    ∃ P : Condition39 40, b < (P.ell₂ : ℝ) := by
  refine ⟨condition39WitnessLarge (⌈b⌉₊ + 1), ?_⟩
  have h1 : b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
  have h2 : ((⌈b⌉₊ + 1 : ℕ) : ℝ) ≤ ((condition39WitnessLarge (⌈b⌉₊ + 1)).ell₂ : ℝ) := by
    exact_mod_cast Nat.cast_le.2 (le_condition39WitnessLarge_ell₂ (⌈b⌉₊ + 1))
  push_cast at h2
  linarith

/-- **Lemma 5.16's parameter hypothesis is satisfiable, for every constant `C₃`.**

`Hardness.FourToOne.Middle.prob_goodForms_nonempty_cond_ge` takes `q₂ + 8 + 2 C₃ q₂² < ℓ₂`, linking
Theorem 3.3's absolute constant to Condition 3.9's parameters.  Since Theorem 3.3 gives only
`∃ C₃` — the property is upward closed in `C₃`, so nothing bounds it from *above* — that
hypothesis would be worthless if no `Condition39` witness satisfied it at large `C₃`.

It does, because `condition39WitnessLarge` pins `q₂` (`condition39WitnessLarge_q₂`) while letting
`ℓ₂` grow without bound: Table 1 constrains `ℓ₂` only from below.  So the gap can be opened as
wide as any `C₃` demands.  The hypothesis `0 < C₃` is not needed.

So the hypothesis added to Lemma 5.16 (`Hardness/FourToOne/ERRATA.md` E88) does not make that
lemma, or Lemmas 5.19 and 5.22 downstream, vacuously true. -/
theorem exists_condition39_param_gap (C₃ : ℝ) :
    ∃ P : Condition39 40, (P.q₂ : ℝ) + 8 + 2 * C₃ * (P.q₂ : ℝ) ^ 2 < (P.ell₂ : ℝ) := by
  set b : ℝ := (Witness.q₂ : ℝ) + 8 + 2 * C₃ * (Witness.q₂ : ℝ) ^ 2 with hb
  refine ⟨condition39WitnessLarge (⌈b⌉₊ + 1), ?_⟩
  rw [condition39WitnessLarge_q₂]
  have h1 : b < ((⌈b⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact lt_of_le_of_lt (Nat.le_ceil b) (by linarith)
  have h2 : ((⌈b⌉₊ + 1 : ℕ) : ℝ) ≤ ((condition39WitnessLarge (⌈b⌉₊ + 1)).ell₂ : ℝ) :=
    Nat.cast_le.2 (le_condition39WitnessLarge_ell₂ _)
  linarith

/-! ## Condition 3.9 at *every* `C ≥ 40`

`condition39Witness` inhabits `Condition39 40` only.  Two later places need a strictly larger
constant:

* §6.5's closing estimate compares `exp(-30 ℓ₁²) · exp(-3 C q₀² ℓ₁)` with `2^{-q₂/4}` where
  `q₂ ≥ C ℓ₁²`, and closes only for `C > 4·30 / log 2 ≈ 173`;
* Lemma 6.60 uses `m ≥ exp(1000 k⁴)` packets with *distinct* critical indices drawn from
  `[t]`, so it is non-vacuous only when `t ≥ exp(1000 k⁴)`; §6.6 applies it inside a set of size
  `exp(C k⁴/4)`, which wants `C ≥ 4001`.

At `C = 40` those hypotheses are unsatisfiable, so the sections using them would be *vacuously*
true.  Hence the witness below, at an arbitrary `C ≥ 40`.

Every row of Table 1 is a lower bound, so the triangular construction of `Witness` goes through
verbatim; only the numerals become functions of `C`.  Two choices differ from the `C = 40` case:

* `q₀ = ⌈C⌉₊` rather than the literal `40` (the row `q₀ ≥ C log₂(1/δ)` is `q₀ ≥ C` at `δ = 1/2`);
* the tower base is `D = q₀^C + C + 1` rather than `40^40`.  The two summands are exactly the two
  demands on `D`: `D ≥ q₀^C` is the row `τ_{2q₀} ≤ exp(-q₀^C)`, and `D ≥ C + 1` is what makes the
  recursion step `D^{m+1} ≥ C D^m + log C` go through (`(D - C) D^m ≥ D^m ≥ C + 1 ≥ log C`).
  Adding them, rather than taking a `max`, avoids having to compare them.

`ℓ₁ ≥ q₀` — which pins the truncated subtraction in `q₁ = 2^{2ℓ₁-q₀} s` — is again proved
from `logb 2 (1/τ₀) = D^{2q₀+1} / log 2 ≥ D ≥ C + 1 ≥ ⌈C⌉₊`. -/

namespace WitnessAt

/-- `q₀ = ⌈C⌉₊`: the row `q₀ ≥ C log₂(1/δ)` at `δ = 1/2` reads `q₀ ≥ C`. -/
def q₀ (C : ℝ) : ℕ := ⌈C⌉₊

theorem forty_le_q₀ {C : ℝ} (hC : 40 ≤ C) : 40 ≤ q₀ C := by
  have h : (40 : ℝ) ≤ ((q₀ C : ℕ) : ℝ) := le_trans hC (Nat.le_ceil C)
  exact_mod_cast h

theorem q₀_pos {C : ℝ} (hC : 40 ≤ C) : 0 < q₀ C :=
  lt_of_lt_of_le (by norm_num) (forty_le_q₀ hC)

/-- The base of the tower of thresholds, `D = q₀^C + C + 1`.  The first summand carries the row
`τ_{2q₀} ≤ exp(-q₀^C)`, the rest carries the recursion step. -/
def D (C : ℝ) : ℝ := ((q₀ C : ℝ)) ^ C + C + 1

theorem rpow_nonneg_q₀ (C : ℝ) : (0 : ℝ) ≤ ((q₀ C : ℝ)) ^ C :=
  Real.rpow_nonneg (Nat.cast_nonneg _) C

theorem C_add_one_le_D (C : ℝ) : C + 1 ≤ D C := by
  have := rpow_nonneg_q₀ C
  simp only [D]; linarith

theorem rpow_q₀_le_D {C : ℝ} (hC : 40 ≤ C) : ((q₀ C : ℝ)) ^ C ≤ D C := by
  simp only [D]; linarith

theorem one_le_D {C : ℝ} (hC : 40 ≤ C) : (1 : ℝ) ≤ D C :=
  le_trans (by linarith) (C_add_one_le_D C)

theorem D_pos {C : ℝ} (hC : 40 ≤ C) : 0 < D C := lt_of_lt_of_le zero_lt_one (one_le_D hC)

theorem le_D_pow {C : ℝ} (hC : 40 ≤ C) {m : ℕ} (hm : 1 ≤ m) : C + 1 ≤ D C ^ m :=
  le_trans (C_add_one_le_D C) (le_self_pow₀ (one_le_D hC) (by omega))

/-- The thresholds `τ_i = exp(-D^{2q₀+1-i})`.  Only the values at indices `i ≤ 2q₀` are
constrained by Table 1. -/
def tau (C : ℝ) (i : ℕ) : ℝ := Real.exp (-(D C ^ (2 * q₀ C + 1 - i)))

/-- Table 1: `τ_i > 0`. -/
theorem tau_pos (C : ℝ) (i : ℕ) : 0 < tau C i := Real.exp_pos _

/-- Table 1: `τ_i < 1`. -/
theorem tau_lt_one {C : ℝ} (hC : 40 ≤ C) (i : ℕ) : tau C i < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (pow_pos (D_pos hC) _))

/-- The analytic content of the `τ` row at a general `C`: `exp(-D^{m+1}) ≤ C⁻¹ exp(-D^m)^C`.
Taking logarithms this is `D^{m+1} ≥ C D^m + log C`, and `D^{m+1} = D·D^m ≥ (C+1) D^m
= C D^m + D^m` with `D^m ≥ C + 1 ≥ C - 1 ≥ log C`. -/
theorem tau_rec_core {C : ℝ} (hC : 40 ≤ C) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (-(D C ^ (m + 1))) ≤ C⁻¹ * Real.exp (-(D C ^ m)) ^ C := by
  have hCpos : (0 : ℝ) < C := by linarith
  have hDm : C + 1 ≤ D C ^ m := le_D_pow hC hm
  have hDm0 : (0 : ℝ) ≤ D C ^ m := by linarith
  have hlog : Real.log C ≤ C - 1 := by
    have := Real.log_le_sub_one_of_pos hCpos
    linarith
  have hstep : (C + 1) * D C ^ m ≤ D C * D C ^ m :=
    mul_le_mul_of_nonneg_right (C_add_one_le_D C) hDm0
  have hexpand : (C + 1) * D C ^ m = C * D C ^ m + D C ^ m := by ring
  have key : C * D C ^ m + Real.log C ≤ D C ^ (m + 1) := by
    have hpow : D C ^ (m + 1) = D C * D C ^ m := by rw [pow_succ]; ring
    rw [hpow]; linarith
  have hCinv : C⁻¹ = Real.exp (-Real.log C) := by
    rw [Real.exp_neg, Real.exp_log hCpos]
  rw [← Real.exp_mul, hCinv, ← Real.exp_add, Real.exp_le_exp]
  linarith

/-- Table 1: `τ_{i-1} ≤ C⁻¹ τ_i^C` for `i ∈ [2q₀]`. -/
theorem tau_rec {C : ℝ} (hC : 40 ≤ C) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 2 * q₀ C) :
    tau C (i - 1) ≤ C⁻¹ * tau C i ^ C := by
  have he : 2 * q₀ C + 1 - (i - 1) = (2 * q₀ C + 1 - i) + 1 := by omega
  have hm : 1 ≤ 2 * q₀ C + 1 - i := by omega
  simp only [tau, he]
  exact tau_rec_core hC hm

theorem tau_top (C : ℝ) : tau C (2 * q₀ C) = Real.exp (-(D C)) := by
  have he : 2 * q₀ C + 1 - 2 * q₀ C = 1 := by omega
  simp only [tau, he, pow_one]

/-- Table 1: `τ_{2q₀} ≤ exp(-q₀^C)`, by `D ≥ q₀^C`. -/
theorem tau_top_le {C : ℝ} (hC : 40 ≤ C) :
    tau C (2 * q₀ C) ≤ Real.exp (-(((q₀ C : ℝ)) ^ C)) := by
  rw [tau_top]
  exact Real.exp_le_exp.mpr (by have := rpow_q₀_le_D hC; linarith)

theorem logb_tau_zero (C : ℝ) :
    Real.logb 2 (1 / tau C 0) = D C ^ (2 * q₀ C + 1) / Real.log 2 := by
  rw [Real.logb, tau, one_div, Real.log_inv, Real.log_exp]
  norm_num

/-- `q₀ ≤ C log₂(1/τ₀)`, which is what makes the chosen `ℓ₁` large enough for `q₀ ≤ 2ℓ₁`.
An enormous overestimate: `log₂(1/τ₀) = D^{2q₀+1} / log 2`. -/
theorem q₀_le_logb_mul {C : ℝ} (hC : 40 ≤ C) :
    ((q₀ C : ℝ)) ≤ C * Real.logb 2 (1 / tau C 0) := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
    linarith
  have hD : C + 1 ≤ D C ^ (2 * q₀ C + 1) := le_D_pow hC (by omega)
  have hkey : C + 1 ≤ D C ^ (2 * q₀ C + 1) / Real.log 2 := by
    rw [le_div_iff₀ hl2]; nlinarith
  have hceil : ((q₀ C : ℝ)) ≤ C + 1 := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ C by linarith)
    simp only [q₀]; linarith
  rw [logb_tau_zero]
  nlinarith [hkey, hceil]

/-- `ℓ₁ = ⌈C log₂(1/τ₀)⌉`. -/
def ell₁ (C : ℝ) : ℕ := ⌈C * Real.logb 2 (1 / tau C 0)⌉₊

/-- `ℓ₁ ≥ q₀`, hence `q₀ ≤ 2ℓ₁`. -/
theorem q₀_le_ell₁ {C : ℝ} (hC : 40 ≤ C) : q₀ C ≤ ell₁ C := by
  have h := Nat.ceil_mono (q₀_le_logb_mul hC)
  simpa [ell₁] using h

theorem ell₁_pos {C : ℝ} (hC : 40 ≤ C) : 0 < ell₁ C :=
  lt_of_lt_of_le (q₀_pos hC) (q₀_le_ell₁ hC)

/-- `s = 3ℓ₁`. -/
def s (C : ℝ) : ℕ := 3 * ell₁ C

/-- `q₁ = 2^{2ℓ₁-q₀} s`. -/
def q₁ (C : ℝ) : ℕ := 2 ^ (2 * ell₁ C - q₀ C) * s C

/-- `q₂ = ⌈C ℓ₁²⌉`. -/
def q₂ (C : ℝ) : ℕ := ⌈C * (ell₁ C : ℝ) ^ 2⌉₊

theorem q₂_pos {C : ℝ} (hC : 40 ≤ C) : 0 < q₂ C := by
  refine Nat.ceil_pos.mpr ?_
  have h1 : (0 : ℝ) < (ell₁ C : ℝ) := by exact_mod_cast ell₁_pos hC
  have h2 : (0 : ℝ) < C := by linarith
  positivity

/-- `ℓ₂ = ⌈C q₂²⌉`. -/
def ell₂ (C : ℝ) : ℕ := ⌈C * (q₂ C : ℝ) ^ 2⌉₊

theorem ell₂_pos {C : ℝ} (hC : 40 ≤ C) : 0 < ell₂ C := by
  refine Nat.ceil_pos.mpr ?_
  have h1 : (0 : ℝ) < (q₂ C : ℝ) := by exact_mod_cast q₂_pos hC
  have h2 : (0 : ℝ) < C := by linarith
  positivity

/-- `r = 2q₂ + 1`. -/
def r (C : ℝ) : ℕ := 2 * q₂ C + 1

/-- `ε = exp(-exp(exp(C r)))`, meeting its row with equality. -/
def ε (C : ℝ) : ℝ := Real.exp (-Real.exp (Real.exp (C * (r C : ℝ))))

theorem ε_pos (C : ℝ) : 0 < ε C := Real.exp_pos _

/-- `k = ⌈ε^{-C} exp(exp(ℓ₂))⌉`. -/
def k (C : ℝ) : ℕ := ⌈ε C ^ (-C) * Real.exp (Real.exp (ell₂ C : ℝ))⌉₊

theorem k_pos (C : ℝ) : 0 < k C :=
  Nat.ceil_pos.mpr (mul_pos (Real.rpow_pos_of_pos (ε_pos C) _) (Real.exp_pos _))

/-- `β = k^{-3/4}`. -/
def β (C : ℝ) : ℝ := (k C : ℝ) ^ (-(3 : ℝ) / 4)

/-- `t = ⌈exp(C k⁴)⌉`. -/
def t (C : ℝ) : ℕ := ⌈Real.exp (C * (k C : ℝ) ^ 4)⌉₊

theorem t_pos (C : ℝ) : 0 < t C := Nat.ceil_pos.mpr (Real.exp_pos _)

end WitnessAt

/-- **Condition 3.9 is satisfiable at every `C ≥ 40`**, not just at `C = 40`.

The choice is `δ = 1/2`, `q₀ = ⌈C⌉₊` (so the row `q₀ ≥ C log₂(1/δ)` is `Nat.le_ceil`),
`τ_i = exp(-D^{2q₀+1-i})` with `D = q₀^C + C + 1`, and then the ceiling of each remaining row's
bound in turn.  `condition39Witness` is the case `C = 40`. -/
def condition39WitnessAt (C : ℝ) (hC : 40 ≤ C) : Condition39 C where
  δ := 1 / 2
  q₀ := WitnessAt.q₀ C
  τ := WitnessAt.tau C
  ell₁ := WitnessAt.ell₁ C
  s := WitnessAt.s C
  q₁ := WitnessAt.q₁ C
  q₂ := WitnessAt.q₂ C
  ell₂ := WitnessAt.ell₂ C
  r := WitnessAt.r C
  ε := WitnessAt.ε C
  k := WitnessAt.k C
  β := WitnessAt.β C
  t := WitnessAt.t C
  hC := hC
  q₀_pos := WitnessAt.q₀_pos hC
  q₁_pos := by
    have := WitnessAt.ell₁_pos hC
    simp only [WitnessAt.q₁, WitnessAt.s]
    positivity
  q₂_pos := WitnessAt.q₂_pos hC
  ell₁_pos := WitnessAt.ell₁_pos hC
  ell₂_pos := WitnessAt.ell₂_pos hC
  s_pos := by have := WitnessAt.ell₁_pos hC; simp only [WitnessAt.s]; omega
  r_pos := by simp only [WitnessAt.r]; omega
  k_pos := WitnessAt.k_pos C
  t_pos := WitnessAt.t_pos C
  δ_pos := by norm_num
  δ_lt_one := by norm_num
  q₀_ge := by
    have h : Real.logb 2 (1 / (1 / 2 : ℝ)) = 1 := by
      norm_num [Real.logb_self_eq_one]
    rw [h, mul_one]
    exact Nat.le_ceil C
  τ_pos := fun i _ => WitnessAt.tau_pos C i
  τ_lt_one := fun i _ => WitnessAt.tau_lt_one hC i
  τ_top_le := WitnessAt.tau_top_le hC
  τ_rec := fun i h1 h2 => WitnessAt.tau_rec hC i h1 h2
  ell₁_ge := Nat.le_ceil _
  s_eq := rfl
  q₀_le := by have := WitnessAt.q₀_le_ell₁ hC; omega
  q₁_eq := rfl
  q₂_ge := Nat.le_ceil _
  ell₂_ge := Nat.le_ceil _
  r_eq := rfl
  ε_pos := WitnessAt.ε_pos C
  ε_lt_one := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _))
  ε_le := le_refl _
  k_ge := Nat.le_ceil _
  β_eq := rfl
  t_ge := Nat.le_ceil _

/-- Condition 3.9 has an inhabitant at *every* `C ≥ 40`, so no theorem with a `Condition39 C`
hypothesis is vacuous for that reason, however large a `C` its proof demands. -/
theorem nonempty_condition39_of_le {C : ℝ} (hC : 40 ≤ C) : Nonempty (Condition39 C) :=
  ⟨condition39WitnessAt C hC⟩

/-! ## Arbitrary `C ≥ 40` *and* arbitrarily large `ℓ₂`

`exists_condition39_param_gap` certifies Lemma 5.16's constant-linkage hypothesis at `C = 40`
only.  §§6.4-6.7 need a larger `C`, so the two freedoms have to be available simultaneously; as at
`C = 40`, `ℓ₂` occurs in Table 1 only through lower bounds, with `k, β, t` chosen downstream of
it, so raising it costs nothing. -/

namespace WitnessAtLarge

/-- `ℓ₂ = max ⌈C q₂²⌉ B`: Table 1's bound, raised to at least `B`. -/
def ell₂ (C : ℝ) (B : ℕ) : ℕ := max (WitnessAt.ell₂ C) B

theorem le_ell₂ (C : ℝ) (B : ℕ) : B ≤ ell₂ C B := le_max_right _ _

theorem ell₂_ge (C : ℝ) (B : ℕ) : C * (WitnessAt.q₂ C : ℝ) ^ 2 ≤ (ell₂ C B : ℝ) := by
  have h1 : C * (WitnessAt.q₂ C : ℝ) ^ 2 ≤ (WitnessAt.ell₂ C : ℝ) := Nat.le_ceil _
  have h2 : ((WitnessAt.ell₂ C : ℕ) : ℝ) ≤ (ell₂ C B : ℝ) :=
    Nat.cast_le.2 (le_max_left (WitnessAt.ell₂ C) B)
  linarith

theorem ell₂_pos {C : ℝ} (hC : 40 ≤ C) (B : ℕ) : 0 < ell₂ C B :=
  lt_of_lt_of_le (WitnessAt.ell₂_pos hC) (le_max_left _ _)

/-- `k = ⌈ε^{-C} exp(exp(ℓ₂))⌉`, for the raised `ℓ₂`. -/
def k (C : ℝ) (B : ℕ) : ℕ := ⌈WitnessAt.ε C ^ (-C) * Real.exp (Real.exp (ell₂ C B : ℝ))⌉₊

theorem k_pos (C : ℝ) (B : ℕ) : 0 < k C B :=
  Nat.ceil_pos.mpr (mul_pos (Real.rpow_pos_of_pos (WitnessAt.ε_pos C) _) (Real.exp_pos _))

/-- `β = k^{-3/4}`. -/
def β (C : ℝ) (B : ℕ) : ℝ := (k C B : ℝ) ^ (-(3 : ℝ) / 4)

/-- `t = ⌈exp(C k⁴)⌉`. -/
def t (C : ℝ) (B : ℕ) : ℕ := ⌈Real.exp (C * (k C B : ℝ) ^ 4)⌉₊

theorem t_pos (C : ℝ) (B : ℕ) : 0 < t C B := Nat.ceil_pos.mpr (Real.exp_pos _)

end WitnessAtLarge

/-- **Condition 3.9 is satisfiable at every `C ≥ 40` with `ℓ₂` as large as one likes.**  Same
choice as `condition39WitnessAt C hC` through `r` and `ε` (none of which mentions `ℓ₂`), then
`ℓ₂ = max ⌈C q₂²⌉ B` and the ceilings of the remaining rows. -/
def condition39WitnessAtLarge (C : ℝ) (hC : 40 ≤ C) (B : ℕ) : Condition39 C :=
  { condition39WitnessAt C hC with
    ell₂ := WitnessAtLarge.ell₂ C B
    k := WitnessAtLarge.k C B
    β := WitnessAtLarge.β C B
    t := WitnessAtLarge.t C B
    ell₂_pos := WitnessAtLarge.ell₂_pos hC B
    k_pos := WitnessAtLarge.k_pos C B
    t_pos := WitnessAtLarge.t_pos C B
    ell₂_ge := WitnessAtLarge.ell₂_ge C B
    k_ge := Nat.le_ceil _
    β_eq := rfl
    t_ge := Nat.le_ceil _ }

@[simp] theorem condition39WitnessAtLarge_q₂ (C : ℝ) (hC : 40 ≤ C) (B : ℕ) :
    (condition39WitnessAtLarge C hC B).q₂ = WitnessAt.q₂ C := rfl

theorem le_condition39WitnessAtLarge_ell₂ (C : ℝ) (hC : 40 ≤ C) (B : ℕ) :
    B ≤ (condition39WitnessAtLarge C hC B).ell₂ :=
  WitnessAtLarge.le_ell₂ C B

/-- **Lemma 5.16's parameter hypothesis is satisfiable at every `C ≥ 40` and every `C₃`.**  The
`C = 40` case is `exists_condition39_param_gap`; §§6.4-6.7 need a larger `C` (see the note above
`WitnessAt`), so both freedoms are needed at once. -/
theorem exists_condition39_param_gap_of_le {C : ℝ} (hC : 40 ≤ C) (C₃ : ℝ) :
    ∃ P : Condition39 C, (P.q₂ : ℝ) + 8 + 2 * C₃ * (P.q₂ : ℝ) ^ 2 < (P.ell₂ : ℝ) := by
  set b : ℝ := (WitnessAt.q₂ C : ℝ) + 8 + 2 * C₃ * (WitnessAt.q₂ C : ℝ) ^ 2 with hb
  refine ⟨condition39WitnessAtLarge C hC (⌈b⌉₊ + 1), ?_⟩
  rw [condition39WitnessAtLarge_q₂]
  have h1 : b < ((⌈b⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact lt_of_le_of_lt (Nat.le_ceil b) (by linarith)
  have h2 : ((⌈b⌉₊ + 1 : ℕ) : ℝ) ≤ ((condition39WitnessAtLarge C hC (⌈b⌉₊ + 1)).ell₂ : ℝ) :=
    Nat.cast_le.2 (le_condition39WitnessAtLarge_ell₂ C hC (⌈b⌉₊ + 1))
  linarith

/-- For every bound `b` and every `C ≥ 40` there is a `Condition39 C` whose `ℓ₂` exceeds it. -/
theorem exists_condition39_ell₂_gt_of_le {C : ℝ} (hC : 40 ≤ C) (b : ℝ) :
    ∃ P : Condition39 C, b < (P.ell₂ : ℝ) := by
  refine ⟨condition39WitnessAtLarge C hC (⌈b⌉₊ + 1), ?_⟩
  have h1 : b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
  have h2 : ((⌈b⌉₊ + 1 : ℕ) : ℝ) ≤ ((condition39WitnessAtLarge C hC (⌈b⌉₊ + 1)).ell₂ : ℝ) :=
    Nat.cast_le.2 (le_condition39WitnessAtLarge_ell₂ C hC (⌈b⌉₊ + 1))
  push_cast at h2
  linarith

end

end Hardness.FourToOne
