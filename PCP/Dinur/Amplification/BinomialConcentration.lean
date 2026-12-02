import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Dinur Lemma 6.4: similar binomial distributions

This module proves Lemma 6.4 of Dinur, *The PCP theorem by gap amplification* (stated in
Section 6.1, proved in Appendix A), a statement about the real binomial pmf alone:

```
binomPMF n p k = (n.choose k) · p^k · (1-p)^(n-k).
```

The paper statement (Appendix A):

> **Lemma 6.4.** For every `p ∈ (0,1)` and `c > 0` there exists some `0 < τ < 1`
> and `n₀` such that if `n₀ < n - √n ≤ m < n + √n`, then
> `∀ k, |k - p·n| ≤ c·√n  ⟹  τ ≤ Pr[B_{n,p}=k] / Pr[B_{m,p}=k] ≤ 1/τ`.

In Section 6.1 it is used with `p = 1 - 1/d` and `ℓ₁ = t/2`, `ℓ₂ = ℓ` to
show that a length-`ℓ` walk reaches each value with probability comparable to
the length-`t/2` walk, which yields `p_u, p_v > τ/(2|Σ|)`.

The file also proves the variance of the binomial distribution and Chebyshev tail bounds, used
where two binomial mixtures are compared only on the window `|k - p·n| ≤ c·√n`.

## Main results

* `binomPMF`                          — the real binomial pmf.
* `binomPMF_nonneg`                   — nonnegativity (for `0 ≤ p ≤ 1`).
* `binomPMF_zero_of_lt`               — vanishes for `k > n`.
* `sum_binomPMF`                      — sums to `1` over `range (n+1)` (binomial theorem).
* `binomPMF_succ_ratio`               — the pointwise pmf recurrence in `n`.
* `binomPMF_pos`                      — strict positivity for `0<p<1`, `k≤n`.
* `cast_succ_mul_choose`              — real-cast absorption `(k+1)C(N+1,k+1)=(N+1)C(N,k)`.
* `binomPMF_mean`                     — the mean identity `∑ k·C(n,k)p^k(1-p)^{n-k} = n·p`.
* `lemma_6_4`                         — the ratio statement above: the algebraic reduction
  `B_{n,p}(k) = X · B_{m,p}(k)` plus the analytic bound on the correction product `X` by
  constants independent of `n`.
* `binomPMF_variance`, `binomPMF_tail_le` — the variance `n·p·(1-p)` and the Chebyshev tail
  bound.
* `binomPMF_shifted_tail_le`          — the tail of `B_{m₂,p}` at distance `> c·√n` from `p·n`,
  for `n ≤ m₂ < n + √n`, is at most `2·p(1-p)/(c-p)²`.

The bound on the correction product `X` uses the helper lemmas `dev_num_abs_le`,
`dev_den_ge`, `dev_abs_le_B_div`, `sqrt_gt_of_sq_lt`, and `ratio_core_le`.
-/

namespace PCP.Dinur
section
namespace Binomial

open scoped BigOperators
open Finset

/-- The real-valued binomial pmf `Pr[B_{n,p}=k] = C(n,k)·p^k·(1-p)^{n-k}`. -/
noncomputable def binomPMF (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- The binomial pmf is nonnegative for `0 ≤ p ≤ 1`. -/
theorem binomPMF_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ binomPMF n p k := by
  unfold binomPMF
  have h1 : (0 : ℝ) ≤ 1 - p := by linarith
  positivity

/-- For `k > n` the binomial coefficient vanishes, hence so does the pmf. -/
theorem binomPMF_zero_of_lt {n : ℕ} {p : ℝ} {k : ℕ} (hk : n < k) :
    binomPMF n p k = 0 := by
  unfold binomPMF
  rw [Nat.choose_eq_zero_of_lt hk]
  simp

/-- **Binomial theorem.** `∑_{k≤n} C(n,k) p^k (1-p)^{n-k} = (p + (1-p))^n = 1`,
i.e. the binomial pmf sums to `1` over `range (n+1)`. -/
theorem sum_binomPMF (n : ℕ) (p : ℝ) :
    (∑ k ∈ Finset.range (n + 1), binomPMF n p k) = 1 := by
  have h := add_pow p (1 - p) n
  have hsum : p + (1 - p) = 1 := by ring
  rw [hsum, one_pow] at h
  rw [eq_comm] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro k _
  unfold binomPMF
  ring

/-- The pmf is strictly positive for `0 < p < 1` and `k ≤ n`. -/
theorem binomPMF_pos {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ}
    (hk : k ≤ n) : 0 < binomPMF n p k := by
  unfold binomPMF
  have hc : 0 < (n.choose k : ℝ) := by
    have : 0 < n.choose k := Nat.choose_pos hk
    exact_mod_cast this
  have h1 : (0 : ℝ) < 1 - p := by linarith
  positivity

/-! ## Mean of the binomial distribution

The expectation `∑_{k≤n} k · binomPMF n p k = n·p`, via the absorption identity
`(k+1)·C(n+1,k+1) = (n+1)·C(n,k)` and a `range`-shift reindexing.
-/

/-- Real-cast absorption identity `(k+1)·C(N+1,k+1) = (N+1)·C(N,k)`. -/
theorem cast_succ_mul_choose (N k : ℕ) :
    ((k : ℝ) + 1) * ((N + 1).choose (k + 1) : ℝ) = ((N : ℝ) + 1) * (N.choose k : ℝ) := by
  have h := Nat.add_one_mul_choose_eq N k
  have hc : ((N : ℝ) + 1) * (N.choose k : ℝ)
      = ((N + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast h
  rw [hc]; ring

/-- **Mean of the binomial.** `∑_{k≤n} k · C(n,k) p^k (1-p)^{n-k} = n·p`. -/
theorem binomPMF_mean (n : ℕ) (p : ℝ) :
    (∑ k ∈ Finset.range (n + 1), (k : ℝ) * binomPMF n p k) = (n : ℝ) * p := by
  cases n with
  | zero => simp [binomPMF]
  | succ N =>
    -- the k = 0 term vanishes; reindex k = j+1 over range (N+1)
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_succ]
    -- each summand: (j+1) · C(N+1, j+1) p^{j+1} (1-p)^{(N+1)-(j+1)}
    --            = (N+1)·p · C(N,j) p^j (1-p)^{N-j} = (N+1)·p · binomPMF N p j
    have hkey : ∀ j ∈ Finset.range (N + 1),
        ((j : ℝ) + 1) * binomPMF (N + 1) p (j + 1)
          = ((N : ℝ) + 1) * p * binomPMF N p j := by
      intro j _
      unfold binomPMF
      have hsub : (N + 1 - (j + 1) : ℕ) = N - j := by omega
      rw [hsub]
      have hab := cast_succ_mul_choose N j
      rw [pow_succ]
      -- rearrange and substitute the absorption identity
      linear_combination (p ^ j * p * (1 - p) ^ (N - j)) * hab
    rw [Finset.sum_congr rfl hkey, ← Finset.mul_sum, sum_binomPMF N, mul_one]

/-! ## The ratio identity (Appendix A core computation)

Following Appendix A, write `n = m + r`.  Then
`binomPMF n p k = X · binomPMF m p k`, where
`X = (1-p)^r · ∏_{a=1}^{r} (m+a)/(m+a-k)`.
The single-step version `r = 1` is the clean building block. -/

/-- One-step ratio in `n`: relating `B_{m+1,p}` and `B_{m,p}` at the same `k`,
for `k ≤ m`.  This is the `r = 1` instance of the Appendix A telescoping
identity, with correction factor `(1-p) · (m+1)/(m+1-k)`. -/
theorem binomPMF_succ_ratio {m k : ℕ} {p : ℝ} (hk : k ≤ m) :
    binomPMF (m + 1) p k =
      (1 - p) * ((m + 1 : ℝ) / (m + 1 - k)) * binomPMF m p k := by
  have hmk : (m + 1 - k : ℕ) = (m - k) + 1 := by omega
  have hkm1 : k ≤ m + 1 := by omega
  have hcastsub : ((m + 1 - k : ℕ) : ℝ) = (m : ℝ) + 1 - k := by
    rw [Nat.cast_sub hkm1]; push_cast; ring
  have hden : (m + 1 - (k : ℝ)) ≠ 0 := by
    have h1 : (k : ℝ) ≤ m := by exact_mod_cast hk
    have h2 : (k : ℝ) < m + 1 := by linarith
    linarith
  -- pull out the choose recurrence: C(m,k)*(m+1) = C(m+1,k)*(m+1-k)
  have hchoose : (m.choose k : ℝ) * ((m : ℝ) + 1)
      = ((m + 1).choose k : ℝ) * ((m : ℝ) + 1 - k) := by
    have h := Nat.choose_mul_succ_eq m k
    have hcast : (m.choose k : ℝ) * ((m : ℝ) + 1)
        = ((m + 1).choose k : ℝ) * ((m + 1 - k : ℕ) : ℝ) := by exact_mod_cast h
    rw [hcast, hcastsub]
  unfold binomPMF
  rw [hmk, pow_succ]
  field_simp
  linear_combination (-(p ^ k * ((1 - p) ^ (m - k) * (1 - p)))) * hchoose

/-- One factor of the telescoping correction product, `(1-p)·(N+1)/(N+1-k)`. -/
noncomputable def ratioFactor (p : ℝ) (k N : ℕ) : ℝ :=
  (1 - p) * (((N : ℝ) + 1) / ((N : ℝ) + 1 - k))

/-- The factor is positive when `k ≤ N` and `p < 1`. -/
theorem ratioFactor_pos {p : ℝ} (hp1 : p < 1) {k N : ℕ} (hk : k ≤ N) :
    0 < ratioFactor p k N := by
  unfold ratioFactor
  have h1 : (0 : ℝ) < 1 - p := by linarith
  have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk
  have hden : (0 : ℝ) < (N : ℝ) + 1 - k := by linarith
  have hnum : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  positivity

/-- **Per-factor additive form.**  Each correction factor is `1 + x` with the
deviation `x = (k - p·(N+1)) / (N+1-k)`.  When `k ≈ p·N` this deviation is
`O(1/N)` per factor.  Valid for `k ≤ N` (so the denominator is positive). -/
theorem ratioFactor_eq_one_add {p : ℝ} {k N : ℕ} (hk : k ≤ N) :
    ratioFactor p k N = 1 + ((k : ℝ) - p * ((N : ℝ) + 1)) / ((N : ℝ) + 1 - k) := by
  unfold ratioFactor
  have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk
  have hden : (0 : ℝ) < (N : ℝ) + 1 - k := by linarith
  field_simp
  ring

/-- **Telescoping product form** (Appendix A).  For `k ≤ m`, iterating the
one-step ratio gives
`binomPMF (m+r) p k = (∏_{a<r} ratioFactor p k (m+a)) · binomPMF m p k`. -/
theorem binomPMF_add_eq_prod_mul {m k : ℕ} {p : ℝ} (hk : k ≤ m) (r : ℕ) :
    binomPMF (m + r) p k =
      (∏ a ∈ Finset.range r, ratioFactor p k (m + a)) * binomPMF m p k := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hkmr : k ≤ m + r := le_trans hk (Nat.le_add_right _ _)
    rw [Finset.prod_range_succ]
    -- binomPMF (m + (r+1)) = binomPMF ((m+r)+1)
    have hassoc : m + (r + 1) = (m + r) + 1 := by ring
    rw [hassoc, binomPMF_succ_ratio hkmr, ih]
    unfold ratioFactor
    push_cast
    ring

/-! ## General product bounds via `exp`

The correction product `∏ (1 + x_a)` is controlled by exponentials on both sides. The upper
bound is the elementary `1 + x ≤ exp x`. For the lower bound, when every `x_a ≥ -b` with
`0 ≤ b ≤ 1/2`, each factor is at least `1 - b ≥ exp(-2b)`. -/

/-- Elementary estimate `exp(-2b) ≤ 1 - b` for `0 ≤ b ≤ 1/2`.  Proof: from
`exp(2b) ≥ 1 + 2b` we get `exp(-2b) ≤ 1/(1+2b)`, and `1/(1+2b) ≤ 1-b`
since `(1-b)(1+2b) = 1 + b(1-2b) ≥ 1`. -/
theorem exp_neg_two_mul_le_one_sub {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    Real.exp (-(2 * b)) ≤ 1 - b := by
  have hpos : (0 : ℝ) < 1 + 2 * b := by linarith
  have hexp : 1 + 2 * b ≤ Real.exp (2 * b) := by
    have := Real.add_one_le_exp (2 * b); linarith
  -- exp(-2b) = 1/exp(2b) ≤ 1/(1+2b)
  have h1 : Real.exp (-(2 * b)) = 1 / Real.exp (2 * b) := by
    rw [Real.exp_neg]; ring
  have h2 : Real.exp (-(2 * b)) ≤ 1 / (1 + 2 * b) := by
    rw [h1]
    apply one_div_le_one_div_of_le hpos hexp
  have h3 : 1 / (1 + 2 * b) ≤ 1 - b := by
    rw [div_le_iff₀ hpos]
    nlinarith [hb0, hb1]
  linarith

/-- **Upper product bound.**  For factors `f a = 1 + x a` with `1 + x a ≥ 0`,
`∏ f a ≤ exp(∑ x a)`.  (Pure `1 + x ≤ exp x` plus monotonicity of products.) -/
theorem prod_one_add_le_exp_sum_general {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hnn : ∀ i ∈ s, 0 ≤ 1 + x i) :
    ∏ i ∈ s, (1 + x i) ≤ Real.exp (∑ i ∈ s, x i) := by
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ hnn ?_
  intro i _
  have := Real.add_one_le_exp (x i)
  linarith

/-- **Lower product bound.**  For factors `f a = 1 + x a` with each `x a ≥ -b`
where `0 ≤ b ≤ 1/2`, the product is at least `exp(-2 b · |s|)`, since each factor is at least
`1 - b ≥ exp(-2 b)` (`exp_neg_two_mul_le_one_sub`). -/
theorem prod_one_add_ge_of_ge {ι : Type*} (s : Finset ι) (x : ι → ℝ) {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) (hx : ∀ i ∈ s, -b ≤ x i) :
    Real.exp (-(2 * b) * s.card) ≤ ∏ i ∈ s, (1 + x i) := by
  -- Each factor 1 + x i ≥ 1 - b ≥ exp(-2b); take products.
  have hfac : ∀ i ∈ s, Real.exp (-(2 * b)) ≤ 1 + x i := by
    intro i hi
    have h1 : Real.exp (-(2 * b)) ≤ 1 - b := exp_neg_two_mul_le_one_sub hb0 hb1
    have h2 : -b ≤ x i := hx i hi
    linarith
  calc Real.exp (-(2 * b) * s.card)
      = Real.exp (∑ _i ∈ s, -(2 * b)) := by
        rw [Finset.sum_const]; ring_nf
    _ = ∏ _i ∈ s, Real.exp (-(2 * b)) := Real.exp_sum _ _
    _ ≤ ∏ i ∈ s, (1 + x i) := by
        refine Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) hfac

/-- **One-directional ratio bound.**  Suppose `k ≤ m`, `n = m + r`, and the
per-factor deviations `x_a` (where `ratioFactor p k (m+a) = 1 + x_a`) satisfy a
uniform two-sided bound `-b ≤ x_a ≤ b` with `0 ≤ b ≤ 1/2`.  Then the ratio
`binomPMF n / binomPMF m = ∏ (1 + x_a)` is sandwiched:
`exp(-2 b r) ≤ binomPMF n p k / binomPMF m p k ≤ exp(b r)`.

This combines the telescoping identity with the general `exp` product bounds;
Lemma 6.4 then needs only the analytic verification of the
hypothesis `hbound` (that each deviation is `O(1/√n)`), done separately below. -/
theorem ratio_bounds_of_factor_bounds {m k r : ℕ} {p : ℝ}
    (hk : k ≤ m) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2)
    (hbound : ∀ a ∈ Finset.range r,
      -b ≤ ((k : ℝ) - p * ((m : ℝ) + a + 1)) / ((m : ℝ) + a + 1 - k) ∧
        ((k : ℝ) - p * ((m : ℝ) + a + 1)) / ((m : ℝ) + a + 1 - k) ≤ b)
    (hbm : 0 < binomPMF m p k) :
    Real.exp (-(2 * b) * r) ≤ binomPMF (m + r) p k / binomPMF m p k ∧
      binomPMF (m + r) p k / binomPMF m p k ≤ Real.exp (b * r) := by
  set x : ℕ → ℝ := fun a => ((k : ℝ) - p * ((m : ℝ) + a + 1)) / ((m : ℝ) + a + 1 - k) with hxdef
  -- each ratioFactor equals 1 + x a
  have hfeq : ∀ a ∈ Finset.range r, ratioFactor p k (m + a) = 1 + x a := by
    intro a _
    have hkma : k ≤ m + a := le_trans hk (Nat.le_add_right _ _)
    rw [ratioFactor_eq_one_add hkma]
    simp only [hxdef]
    push_cast
    ring
  -- the ratio equals the product of (1 + x a)
  have hratio : binomPMF (m + r) p k / binomPMF m p k
      = ∏ a ∈ Finset.range r, (1 + x a) := by
    rw [binomPMF_add_eq_prod_mul hk r, mul_div_assoc, div_self (ne_of_gt hbm), mul_one]
    exact Finset.prod_congr rfl hfeq
  rw [hratio]
  -- nonnegativity of each factor
  have hnn : ∀ a ∈ Finset.range r, 0 ≤ 1 + x a := by
    intro a ha
    have := (hbound a ha).1
    linarith
  have hcard : (Finset.range r).card = r := Finset.card_range r
  refine ⟨?_, ?_⟩
  · -- lower bound
    have hlow := prod_one_add_ge_of_ge (Finset.range r) x hb0 hb1
      (fun a ha => (hbound a ha).1)
    rw [hcard] at hlow
    exact hlow
  · -- upper bound: ∏ ≤ exp(∑ x) ≤ exp(b r)
    have hub := prod_one_add_le_exp_sum_general (Finset.range r) x hnn
    have hsum : (∑ a ∈ Finset.range r, x a) ≤ b * r := by
      calc (∑ a ∈ Finset.range r, x a)
          ≤ ∑ _a ∈ Finset.range r, b := by
            apply Finset.sum_le_sum
            intro a ha; exact (hbound a ha).2
        _ = b * r := by rw [Finset.sum_const, hcard]; ring
    calc ∏ a ∈ Finset.range r, (1 + x a)
        ≤ Real.exp (∑ a ∈ Finset.range r, x a) := hub
      _ ≤ Real.exp (b * r) := Real.exp_le_exp.mpr hsum

/-! ## Analytic instantiation of the per-factor bound (Appendix A)

We now carry out the analytic estimates of Appendix A.  Write `s = √n`.  The key
deviation `x = (k - p·N₁)/(N₁ - k)` (with `N₁ = m + a + 1`) is bounded by
`B/s` with `B = 2(c+p)/(1-p)`, provided `N₁` lies in `[n - s, n]`, `k` lies in
`[p·n - c·s, p·n + c·s]`, and `s` is large enough.  These are pure real
inequalities, factored into small lemmas. -/

/-- **Numerator bound.**  With `k ∈ [pn - cs, pn + cs]` and `N₁ ∈ [n - s, n]`
(and `0 ≤ p ≤ 1`, `0 ≤ s`), the absolute deviation of the numerator satisfies
`|k - p·N₁| ≤ (c + p)·s`. -/
theorem dev_num_abs_le {p s n k N1 c : ℝ}
    (hp0 : 0 ≤ p) (hs0 : 0 ≤ s)
    (hkU : k ≤ p * n + c * s) (hkL : p * n - c * s ≤ k)
    (hNU : N1 ≤ n) (hNL : n - s ≤ N1) :
    |k - p * N1| ≤ (c + p) * s := by
  rw [abs_le]
  constructor
  · -- lower: k - p N1 ≥ -(c+p) s
    nlinarith [mul_nonneg hp0 hs0]
  · -- upper: k - p N1 ≤ (c+p) s
    nlinarith [mul_nonneg hp0 hs0]

/-- **Denominator lower bound.**  If `k ≤ pn + cs`, `n - s ≤ N₁` and `2(c+1)s ≤ (1-p)n`
(which holds when `n = s²` and `s ≥ 2(c+1)/(1-p)`), then the denominator `N₁ - k` is at least
`(1-p)·n/2`. -/
theorem dev_den_ge {p s n k N1 c : ℝ}
    (hkU : k ≤ p * n + c * s) (hNL : n - s ≤ N1)
    (hbig : 2 * (c + 1) * s ≤ (1 - p) * n) :
    (1 - p) * n / 2 ≤ N1 - k := by
  -- N1 - k ≥ (n - s) - (pn + cs) = (1-p)n - (c+1)s ≥ (1-p)n - (1-p)n/2 = (1-p)n/2
  nlinarith [hkU, hNL, hbig]

/-- **Per-factor deviation bound.**  If `p < 1`, `0 < s`, `|k - p·N₁| ≤ (c+p)·s` and
`N₁ - k ≥ (1-p)·s²/2`, then the deviation `x = (k - p·N₁)/(N₁ - k)` satisfies `|x| ≤ B/s` with
`B = 2(c+p)/(1-p)`. -/
theorem dev_abs_le_B_div {p s k N1 c : ℝ}
    (hp1 : p < 1) (hs0 : 0 < s)
    (hnum : |k - p * N1| ≤ (c + p) * s)
    (hden : (1 - p) * (s * s) / 2 ≤ N1 - k) :
    |(k - p * N1) / (N1 - k)| ≤ (2 * (c + p) / (1 - p)) / s := by
  have h1p : 0 < 1 - p := by linarith
  have hdenpos : 0 < N1 - k := by
    have : 0 < (1 - p) * (s * s) / 2 := by positivity
    linarith
  rw [abs_div, abs_of_pos hdenpos, div_le_div_iff₀ hdenpos hs0]
  -- |k - p N1| * s ≤ (2(c+p)/(1-p)) * (N1 - k)
  have hcp : 0 ≤ (c + p) * s := le_trans (abs_nonneg _) hnum
  -- From hden: N1 - k ≥ (1-p) s²/2, so (2(c+p)/(1-p))(N1-k) ≥ (2(c+p)/(1-p))·(1-p)s²/2 = (c+p)s²
  have hcp0 : 0 ≤ c + p := by nlinarith [hs0]
  have hrhs : (c + p) * s * s ≤ (2 * (c + p) / (1 - p)) * (N1 - k) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1p]
    nlinarith [hden, hcp0]
  calc |k - p * N1| * s ≤ ((c + p) * s) * s :=
        mul_le_mul_of_nonneg_right hnum (le_of_lt hs0)
    _ = (c + p) * s * s := by ring
    _ ≤ (2 * (c + p) / (1 - p)) * (N1 - k) := hrhs

/-- **√n extraction.**  If `S₀² < n - √n` and `0 ≤ S₀`, then `S₀ < √n`.
Proof: if `√n ≤ S₀` then `n = (√n)² ≤ S₀²`, so `n - √n ≤ n ≤ S₀²`,
contradicting `S₀² < n - √n`. -/
theorem sqrt_gt_of_sq_lt {n : ℕ} {S0 : ℝ} (hS0 : 0 ≤ S0)
    (h : S0 ^ 2 < (n : ℝ) - Real.sqrt n) : S0 < Real.sqrt n := by
  by_contra hcon
  rw [not_lt] at hcon
  have hsn0 : (0 : ℝ) ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hnsq : (n : ℝ) = Real.sqrt n ^ 2 := by
    rw [sq, Real.mul_self_sqrt (by positivity)]
  have hnle : (n : ℝ) ≤ S0 ^ 2 := by
    rw [hnsq]; nlinarith [hcon, hsn0]
  -- n - √n ≤ n ≤ S0^2
  nlinarith [hnle, hsn0, h]

/-! ## The one-directional core (case `m ≤ n`)

Given the largeness `S₀ ≤ √n` with `S₀` large enough, and the window
hypotheses, the ratio `binomPMF n / binomPMF m` is sandwiched in
`[exp(-2B), exp(B)]` with `B = 2(c+p)/(1-p)`.  This is the `m ≤ n` half of the
proof; the `n < m` half follows by reciprocal symmetry in `lemma_6_4`. -/

/-- The constant `B := 2(c+p)/(1-p)` of Appendix A. -/
noncomputable def bigB (p c : ℝ) : ℝ := 2 * (c + p) / (1 - p)

theorem bigB_nonneg {p c : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hc : 0 ≤ c) :
    0 ≤ bigB p c := by
  unfold bigB
  have : 0 < 1 - p := by linarith
  positivity

/-- `bigB` is monotone in the constant `c` (for `p < 1`). -/
theorem bigB_mono {p c c' : ℝ} (hp1 : p < 1) (hcc : c ≤ c') :
    bigB p c ≤ bigB p c' := by
  unfold bigB
  have h1p : 0 < 1 - p := by linarith
  gcongr

/-- **Core (m ≤ n).**  Assume `m ≤ n`, the window `n - √n ≤ m`, the support
`|k - p·n| ≤ c·√n`, and the largeness `2*(c+1)/(1-p) + 2 * bigB p c ≤ √n`.
Then `exp(-(2·B)) ≤ binomPMF n p k / binomPMF m p k ≤ exp B` where `B = bigB p c`. -/
theorem ratio_core_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {c : ℝ} (hc : 0 < c)
    (n m k : ℕ) (hmn : m ≤ n)
    (hwin : (n : ℝ) - Real.sqrt n ≤ (m : ℝ))
    (hk : |(k : ℝ) - p * n| ≤ c * Real.sqrt n)
    (hlarge : 2 * (c + 1) / (1 - p) + 2 * bigB p c ≤ Real.sqrt n) :
    Real.exp (-(2 * bigB p c)) ≤ binomPMF n p k / binomPMF m p k ∧
      binomPMF n p k / binomPMF m p k ≤ Real.exp (bigB p c) := by
  classical
  set s := Real.sqrt n with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have h1p : 0 < 1 - p := by linarith
  have hcp0 : 0 ≤ c + p := by linarith [le_of_lt hp0, le_of_lt hc]
  -- B and its nonnegativity
  set B := bigB p c with hB
  have hB0 : 0 ≤ B := bigB_nonneg (le_of_lt hp0) hp1 (le_of_lt hc)
  -- two largeness consequences
  have hbig1 : 2 * (c + 1) / (1 - p) ≤ s := by
    have : 0 ≤ 2 * B := by linarith
    linarith [hlarge]
  have hbig2 : 2 * B ≤ s := by
    have : 0 ≤ 2 * (c + 1) / (1 - p) := by positivity
    linarith [hlarge]
  -- s positivity from largeness (c>0, p<1 ⟹ 2(c+1)/(1-p) > 0)
  have hspos : 0 < s := by
    have hpos : 0 < 2 * (c + 1) / (1 - p) := by positivity
    linarith [hbig1]
  -- n = s^2
  have hnsq : (n : ℝ) = s * s := by
    rw [hs, Real.mul_self_sqrt (by positivity)]
  -- support bounds on k
  have hkabs := hk
  rw [abs_le] at hkabs
  have hkL : p * n - c * s ≤ (k : ℝ) := by linarith [hkabs.1]
  have hkU : (k : ℝ) ≤ p * n + c * s := by linarith [hkabs.2]
  -- m as real lower bound
  have hmlb : (n : ℝ) - s ≤ (m : ℝ) := hwin
  -- `2*(c+1)*s ≤ (1-p)*n` from hbig1 and n = s^2
  have hbigDen : 2 * (c + 1) * s ≤ (1 - p) * n := by
    rw [hnsq]
    rw [div_le_iff₀ h1p] at hbig1
    nlinarith [hbig1, hspos]
  -- k ≤ m (as reals, then cast)
  have hkm_real : (k : ℝ) ≤ (m : ℝ) := by
    -- k ≤ pn + cs ≤ ... ≤ n - s ≤ m, using (1-p)n ≥ (c+1)s
    have hstep : p * n + c * s ≤ (n : ℝ) - s := by
      nlinarith [hbigDen, hnsq, hspos]
    linarith [hkU, hstep, hmlb]
  have hkm : k ≤ m := by exact_mod_cast hkm_real
  -- binomPMF m positive
  have hbm : 0 < binomPMF m p k := binomPMF_pos hp0 hp1 hkm
  set r := n - m with hr
  have hmr : m + r = n := by omega
  -- r ≤ s as reals
  have hr_real : (r : ℝ) ≤ s := by
    have : (r : ℝ) = (n : ℝ) - (m : ℝ) := by
      rw [hr]; push_cast [Nat.cast_sub hmn]; ring
    rw [this]; linarith [hmlb]
  -- the per-factor bound b := B / s
  set b := B / s with hbdef
  have hb0 : 0 ≤ b := by rw [hbdef]; positivity
  have hb1 : b ≤ 1 / 2 := by
    rw [hbdef, div_le_div_iff₀ hspos (by norm_num : (0:ℝ) < 2)]
    nlinarith [hbig2, hspos]
  -- per-factor deviation bound feeding `ratio_bounds_of_factor_bounds`
  have hbound : ∀ a ∈ Finset.range r,
      -b ≤ ((k : ℝ) - p * ((m : ℝ) + a + 1)) / ((m : ℝ) + a + 1 - k) ∧
        ((k : ℝ) - p * ((m : ℝ) + a + 1)) / ((m : ℝ) + a + 1 - k) ≤ b := by
    intro a ha
    rw [Finset.mem_range] at ha
    set N1 : ℝ := (m : ℝ) + a + 1 with hN1
    -- N1 ≤ n  (since a < r ⟹ m+a+1 ≤ m+r = n)
    have hN1U : N1 ≤ (n : ℝ) := by
      have : (m : ℝ) + (a : ℝ) + 1 ≤ (n : ℝ) := by
        have : (a : ℝ) + 1 ≤ (r : ℝ) := by
          have := ha; exact_mod_cast Nat.succ_le_of_lt ha
        have hmrR : (m : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hmr
        linarith
      simpa [hN1] using this
    -- N1 ≥ n - s  (since N1 ≥ m + 1 ≥ (n - s) + 1 > n - s)
    have hN1L : (n : ℝ) - s ≤ N1 := by
      have : (m : ℝ) ≤ N1 := by
        rw [hN1]; have : (0 : ℝ) ≤ (a : ℝ) := by positivity
        linarith
      linarith [hmlb, this]
    -- numerator bound
    have hnum : |(k : ℝ) - p * N1| ≤ (c + p) * s :=
      dev_num_abs_le (le_of_lt hp0) hs0 hkU hkL hN1U hN1L
    -- denominator bound: (1-p) s²/2 ≤ N1 - k
    have hden : (1 - p) * (s * s) / 2 ≤ N1 - (k : ℝ) := by
      have := dev_den_ge hkU hN1L hbigDen
      rw [← hnsq]; exact this
    -- combine: |x| ≤ B/s = b
    have habs : |((k : ℝ) - p * N1) / (N1 - (k : ℝ))| ≤ b := by
      have := dev_abs_le_B_div hp1 hspos hnum hden
      rw [hbdef, hB]; exact this
    rw [abs_le] at habs
    refine ⟨habs.1, habs.2⟩
  -- the two-sided bound of `ratio_bounds_of_factor_bounds`
  have hpack := ratio_bounds_of_factor_bounds hkm hb0 hb1 hbound hbm
  rw [hmr] at hpack
  obtain ⟨hlo, hhi⟩ := hpack
  -- convert exponents: b * r ≤ B and 2 * b * r ≤ 2 * B
  have hbr : b * (r : ℝ) ≤ B := by
    rw [hbdef, div_mul_eq_mul_div, div_le_iff₀ hspos]
    nlinarith [hr_real, hB0, hspos]
  constructor
  · -- lower bound: exp(-2B) ≤ exp(-2b r) ≤ ratio
    have hmono : Real.exp (-(2 * B)) ≤ Real.exp (-(2 * b) * r) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hbr]
    exact le_trans hmono hlo
  · -- upper bound: ratio ≤ exp(b r) ≤ exp B
    have hmono : Real.exp (b * r) ≤ Real.exp B := Real.exp_le_exp.mpr hbr
    exact le_trans hhi hmono

/-! ## Lemma 6.4 — the main statement

The statement keeps the existential constants `(τ, n₀)` of Appendix A. The conclusion is the
two-sided ratio bound on the window `|k - p·n| ≤ c·√n`.
-/

/-- **Dinur Lemma 6.4** (Appendix A).

For every `p ∈ (0,1)` and `c > 0` there exist `0 < τ < 1` and a threshold `n₀`
such that whenever `n₀ < n - √n ≤ m < n + √n`, for all `k` with
`|k - p·n| ≤ c·√n` the binomial pmfs at `k` are within a factor `τ`:
`τ ≤ B_{n,p}(k) / B_{m,p}(k) ≤ 1/τ`.

Proof: the algebraic reduction `B_{n,p}(k) = X · B_{m,p}(k)`
(Appendix A, `binomPMF_add_eq_prod_mul`) plus the analytic bound on the correction
product `X` by constants independent of `n` (`ratio_core_le` for `m ≤ n`, and the
reciprocal symmetry with constant `c+1` for `n < m`). -/
theorem lemma_6_4 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {c : ℝ} (hc : 0 < c) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ,
      ∀ (n m : ℕ),
        n₀ < (n : ℝ) - Real.sqrt n →
        (n : ℝ) - Real.sqrt n ≤ (m : ℝ) →
        (m : ℝ) < (n : ℝ) + Real.sqrt n →
        ∀ k : ℕ, |(k : ℝ) - p * n| ≤ c * Real.sqrt n →
          τ ≤ binomPMF n p k / binomPMF m p k ∧
            binomPMF n p k / binomPMF m p k ≤ 1 / τ := by
  classical
  have h1p : 0 < 1 - p := by linarith
  -- We use the constant `c+1` everywhere (it dominates `c` and covers the
  -- reciprocal `n < m` case, which calls the core with constant `c+1`).
  set B := bigB p (c + 1) with hB
  have hB0 : 0 ≤ B := bigB_nonneg (le_of_lt hp0) hp1 (by linarith)
  -- the largeness threshold `S₀` (for the core with constant `c+1`)
  set S0 := 2 * ((c + 1) + 1) / (1 - p) + 2 * bigB p (c + 1) with hS0def
  have hS0pos : 0 < S0 := by
    rw [hS0def]; have : 0 < 2 * ((c + 1) + 1) / (1 - p) := by positivity
    have : 0 ≤ 2 * bigB p (c + 1) := by linarith [hB0]
    positivity
  refine ⟨Real.exp (-(2 * B)), Real.exp_pos _, ?_, S0 ^ 2, ?_⟩
  · -- τ = exp(-2B) < 1 since B > 0 (c+1 > 0)
    have hBpos : 0 < B := by
      rw [hB]; unfold bigB; positivity
    have : Real.exp (-(2 * B)) < Real.exp 0 := by
      apply Real.exp_lt_exp.mpr; linarith
    simpa using this
  · intro n m hn0 hwin1 hwin2 k hk
    -- record `S0 < √n` from the threshold
    have hsn : S0 < Real.sqrt n := sqrt_gt_of_sq_lt (le_of_lt hS0pos) hn0
    -- 1/τ = exp(2B)
    have hinv : 1 / Real.exp (-(2 * B)) = Real.exp (2 * B) := by
      rw [Real.exp_neg]; field_simp
    -- `bigB p c ≤ B` (monotonicity), used in both branches
    have hmonoB : bigB p c ≤ B := by rw [hB]; exact bigB_mono hp1 (by linarith)
    rcases le_or_gt m n with hmn | hnm
    · -- Case m ≤ n: apply the core with constant `c`.
      have hlargeC : 2 * (c + 1) / (1 - p) + 2 * bigB p c ≤ Real.sqrt n := by
        -- dominated by `S0 < √n`
        have hd1 : 2 * (c + 1) / (1 - p) ≤ 2 * ((c + 1) + 1) / (1 - p) := by
          gcongr; linarith
        have hd2 : 2 * bigB p c ≤ 2 * bigB p (c + 1) := by linarith [hmonoB, hB]
        have : 2 * (c + 1) / (1 - p) + 2 * bigB p c ≤ S0 := by
          rw [hS0def]; linarith
        linarith [hsn]
      obtain ⟨hlo, hhi⟩ := ratio_core_le hp0 hp1 hc n m k hmn hwin1 hk hlargeC
      refine ⟨?_, ?_⟩
      · -- τ = exp(-2B) ≤ exp(-2 bigB p c) ≤ ratio
        have hmono : Real.exp (-(2 * B)) ≤ Real.exp (-(2 * bigB p c)) := by
          apply Real.exp_le_exp.mpr; linarith [hmonoB]
        exact le_trans hmono hlo
      · -- ratio ≤ exp(bigB p c) ≤ exp(2B) = 1/τ
        rw [hinv]
        have hmono : Real.exp (bigB p c) ≤ Real.exp (2 * B) := by
          apply Real.exp_le_exp.mpr
          have : 0 ≤ bigB p c := bigB_nonneg (le_of_lt hp0) hp1 (le_of_lt hc)
          linarith [hmonoB, hB0]
        exact le_trans hhi hmono
    · -- Case n < m: apply the core with roles (m,n) swapped and constant `c+1`.
      have hnmR : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_lt hnm
      have hsqrt_le : Real.sqrt n ≤ Real.sqrt m := Real.sqrt_le_sqrt hnmR
      -- swapped window: m - √m ≤ n
      have hwin' : (m : ℝ) - Real.sqrt m ≤ (n : ℝ) := by
        -- m < n + √n ⟹ m - √n < n ⟹ m - √m ≤ m - √n < n
        have : (m : ℝ) - Real.sqrt n < (n : ℝ) := by linarith [hwin2]
        linarith [hsqrt_le, this]
      -- swapped support: |k - p m| ≤ (c+1) √m
      have hk' : |(k : ℝ) - p * m| ≤ (c + 1) * Real.sqrt m := by
        have hdiff : (m : ℝ) - (n : ℝ) ≤ Real.sqrt n := by linarith [hwin2]
        have htri : |(k : ℝ) - p * m| ≤ |(k : ℝ) - p * n| + p * ((m : ℝ) - (n : ℝ)) := by
          have hexp : (k : ℝ) - p * m = ((k : ℝ) - p * n) - p * ((m : ℝ) - (n : ℝ)) := by ring
          rw [hexp]
          have := abs_sub_abs_le_abs_sub ((k : ℝ) - p * n) (p * ((m : ℝ) - (n : ℝ)))
          have h2 : |((k : ℝ) - p * n) - p * ((m : ℝ) - (n : ℝ))|
              ≤ |(k : ℝ) - p * n| + |p * ((m : ℝ) - (n : ℝ))| := abs_sub _ _
          have h3 : |p * ((m : ℝ) - (n : ℝ))| = p * ((m : ℝ) - (n : ℝ)) := by
            rw [abs_of_nonneg]; exact mul_nonneg (le_of_lt hp0) (by linarith [hnmR])
          rw [h3] at h2; exact h2
        -- c√n + p(m-n) ≤ c√n + p√n = (c+p)√n ≤ (c+p)√m ≤ (c+1)√m
        have hbound1 : |(k : ℝ) - p * n| + p * ((m : ℝ) - (n : ℝ))
            ≤ (c + 1) * Real.sqrt m := by
          have hpdiff : p * ((m : ℝ) - (n : ℝ)) ≤ p * Real.sqrt n :=
            mul_le_mul_of_nonneg_left hdiff (le_of_lt hp0)
          have hstep : c * Real.sqrt n + p * Real.sqrt n ≤ (c + 1) * Real.sqrt m := by
            have hsn0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
            have : (c + p) * Real.sqrt n ≤ (c + p) * Real.sqrt m :=
              mul_le_mul_of_nonneg_left hsqrt_le (by linarith [le_of_lt hp0, le_of_lt hc])
            have hsm0 : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
            nlinarith [this, hsm0, le_of_lt hp1]
          linarith [hk, hpdiff, hstep]
        linarith [htri, hbound1]
      -- swapped largeness: S0 ≤ √m
      have hlarge' : 2 * ((c + 1) + 1) / (1 - p) + 2 * bigB p (c + 1) ≤ Real.sqrt m := by
        have : S0 ≤ Real.sqrt m := le_trans (le_of_lt hsn) hsqrt_le
        rw [hS0def] at this; exact this
      obtain ⟨hlo, hhi⟩ :=
        ratio_core_le hp0 hp1 (by linarith : (0:ℝ) < c + 1) m n k
          (le_of_lt hnm) hwin' hk' hlarge'
      -- `hlo/hhi` bound `binomPMF m / binomPMF n`; our goal is the reciprocal.
      -- First establish `k ≤ n` (hence `k ≤ m`) for positivity of both pmfs.
      have hkn : k ≤ n := by
        have hkU : (k : ℝ) ≤ p * n + c * Real.sqrt n := by
          have := (abs_le.mp hk).2; linarith
        have hsn0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
        have hnsq : (n : ℝ) = Real.sqrt n * Real.sqrt n := by
          rw [Real.mul_self_sqrt (by positivity)]
        have hbig : c / (1 - p) ≤ Real.sqrt n := by
          have hle : c / (1 - p) ≤ S0 := by
            rw [hS0def]
            have h1 : c / (1 - p) ≤ 2 * ((c + 1) + 1) / (1 - p) := by gcongr; linarith
            have h2 : 0 ≤ 2 * bigB p (c + 1) := by linarith [hB0, hB]
            linarith
          linarith [hsn]
        rw [div_le_iff₀ h1p] at hbig
        have hkn_real : (k : ℝ) ≤ (n : ℝ) := by nlinarith [hkU, hbig, hnsq, hsn0]
        exact_mod_cast hkn_real
      have hbn : 0 < binomPMF n p k := binomPMF_pos hp0 hp1 hkn
      have hbm : 0 < binomPMF m p k :=
        binomPMF_pos hp0 hp1 (le_trans hkn (le_of_lt hnm))
      -- reciprocal identity: binomPMF n / binomPMF m = (binomPMF m / binomPMF n)⁻¹
      set R := binomPMF m p k / binomPMF n p k with hRdef
      have hRpos : 0 < R := by rw [hRdef]; positivity
      have hrecip : binomPMF n p k / binomPMF m p k = 1 / R := by
        rw [hRdef]; field_simp
      rw [hrecip]
      refine ⟨?_, ?_⟩
      · -- τ = exp(-2B) ≤ 1/R  since R ≤ exp B ⟹ 1/R ≥ exp(-B) ≥ exp(-2B)
        have hstep : Real.exp (-(2 * B)) ≤ 1 / R := by
          have hR_le : R ≤ Real.exp B := hhi
          have hinvR : Real.exp (-B) ≤ 1 / R := by
            rw [Real.exp_neg, ← one_div]
            apply one_div_le_one_div_of_le hRpos hR_le
          have : Real.exp (-(2 * B)) ≤ Real.exp (-B) := by
            apply Real.exp_le_exp.mpr; linarith [hB0]
          linarith [this, hinvR]
        exact hstep
      · -- 1/R ≤ exp(2B) = 1/τ  since R ≥ exp(-2B) ⟹ 1/R ≤ exp(2B)
        rw [hinv]
        have hR_ge : Real.exp (-(2 * B)) ≤ R := hlo
        have hstep : 1 / R ≤ 1 / Real.exp (-(2 * B)) :=
          one_div_le_one_div_of_le (Real.exp_pos _) hR_ge
        rwa [hinv] at hstep

/-! ## Variance and the Chebyshev tail bound (for the restricted-window comparison)

Comparing the two binomial mixtures on their full support would require the concentration
condition at every `j ∈ range (m₂+1)`, which fails at `j = 0` for large `n`.  Instead the
two binomial mixtures are compared only on the concentration window, and the
complement is controlled by a Chebyshev tail bound.  We prove here the variance identity and the
Chebyshev tail estimate, plus the length-shifted tail bound used by that comparison. -/

/-- **Single-shift absorption for the binomial pmf.**  `(j+1)·binomPMF (N+1) p (j+1)
= (N+1)·p·binomPMF N p j`, the per-term identity behind both `binomPMF_mean` and the
second factorial moment.  Proved via `cast_succ_mul_choose`. -/
theorem succ_mul_binomPMF_succ (N j : ℕ) (p : ℝ) :
    ((j : ℝ) + 1) * binomPMF (N + 1) p (j + 1)
      = ((N : ℝ) + 1) * p * binomPMF N p j := by
  unfold binomPMF
  have hsub : (N + 1 - (j + 1) : ℕ) = N - j := by omega
  rw [hsub]
  have hab := cast_succ_mul_choose N j
  rw [pow_succ]
  linear_combination (p ^ j * p * (1 - p) ^ (N - j)) * hab

/-- **Second factorial moment.**  `∑_{k≤n} k·(k-1)·binomPMF n p k = n·(n-1)·p²`, via one
`range`-shift and `binomPMF_mean`. -/
theorem binomPMF_second_factorial_moment (n : ℕ) (p : ℝ) :
    (∑ k ∈ Finset.range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * binomPMF n p k)
      = (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 := by
  cases n with
  | zero => simp [binomPMF]
  | succ N =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hkey : ∀ j ∈ Finset.range (N + 1),
        ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) - 1) * binomPMF (N + 1) p (j + 1)
          = ((N : ℝ) + 1) * p * ((j : ℝ) * binomPMF N p j) := by
      intro j _
      have hab := succ_mul_binomPMF_succ N j p
      push_cast
      linear_combination (j : ℝ) * hab
    rw [Finset.sum_congr rfl hkey, ← Finset.mul_sum, binomPMF_mean N p]
    push_cast
    ring

/-- **Variance of the binomial.**  `∑_{k≤n} (k - p·n)²·binomPMF n p k = n·p·(1-p)`.
Expand `(k-pn)² = k(k-1) + (1-2pn)·k + (pn)²` and combine the second factorial moment,
the mean, and the total-mass identity. -/
theorem binomPMF_variance (n : ℕ) (p : ℝ) :
    (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - p * n) ^ 2 * binomPMF n p k)
      = (n : ℝ) * p * (1 - p) := by
  have key : ∀ k : ℕ, ((k : ℝ) - p * n) ^ 2 * binomPMF n p k
      = (k : ℝ) * ((k : ℝ) - 1) * binomPMF n p k
        + (1 - 2 * p * n) * ((k : ℝ) * binomPMF n p k)
        + (p * n) ^ 2 * binomPMF n p k := fun k => by ring
  rw [Finset.sum_congr rfl (fun k _ => key k)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [binomPMF_second_factorial_moment, binomPMF_mean, sum_binomPMF]
  ring

/-- **Chebyshev tail bound.**  For `0 ≤ p ≤ 1` and `0 < D`, the binomial mass at
distance `> D` from the mean `p·n` is at most `n·p·(1-p)/D²`. -/
theorem binomPMF_tail_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {D : ℝ}
    (hD : 0 < D) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => D < |(k : ℝ) - p * n|),
        binomPMF n p k)
      ≤ (n : ℝ) * p * (1 - p) / D ^ 2 := by
  have hD2 : (0 : ℝ) < D ^ 2 := by positivity
  -- On the tail, `binomPMF ≤ (k-pn)²/D² · binomPMF`.
  have hstep1 :
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => D < |(k : ℝ) - p * n|),
          binomPMF n p k)
      ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => D < |(k : ℝ) - p * n|),
          ((k : ℝ) - p * n) ^ 2 / D ^ 2 * binomPMF n p k := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_filter] at hk
    have hlt : D < |(k : ℝ) - p * n| := hk.2
    have hsq : D ^ 2 < ((k : ℝ) - p * n) ^ 2 := by
      have habs : D ^ 2 < |(k : ℝ) - p * n| ^ 2 := by
        nlinarith [hlt, abs_nonneg ((k : ℝ) - p * n), hD.le]
      rwa [sq_abs] at habs
    have hb : 0 ≤ binomPMF n p k := binomPMF_nonneg hp0 hp1 k
    have hge1 : (1 : ℝ) ≤ ((k : ℝ) - p * n) ^ 2 / D ^ 2 := by
      rw [le_div_iff₀ hD2]; nlinarith [hsq]
    nlinarith [mul_le_mul_of_nonneg_right hge1 hb]
  -- Extend to the full support and identify the variance.
  have hstep2 :
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => D < |(k : ℝ) - p * n|),
          ((k : ℝ) - p * n) ^ 2 / D ^ 2 * binomPMF n p k)
      ≤ ∑ k ∈ Finset.range (n + 1), ((k : ℝ) - p * n) ^ 2 / D ^ 2 * binomPMF n p k := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro k _ _
    have hb : 0 ≤ binomPMF n p k := binomPMF_nonneg hp0 hp1 k
    positivity
  have hvar :
      (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - p * n) ^ 2 / D ^ 2 * binomPMF n p k)
      = (n : ℝ) * p * (1 - p) / D ^ 2 := by
    have hcong : ∀ k : ℕ, ((k : ℝ) - p * n) ^ 2 / D ^ 2 * binomPMF n p k
        = (D ^ 2)⁻¹ * (((k : ℝ) - p * n) ^ 2 * binomPMF n p k) := fun k => by
      ring
    rw [Finset.sum_congr rfl (fun k _ => hcong k), ← Finset.mul_sum, binomPMF_variance]
    rw [div_eq_inv_mul]
  linarith [hstep1, hstep2, hvar.le, hvar.ge]

/-! ### The length-shifted tail bound (constant in the lengths)

The comparison is between length `n` (shorter) and length `m₂` (longer, `≈ n`).  The tail
mass to control is the `binomPMF m₂ p ·` mass at distance `> c·√n` from `p·n`.  Since
the mean of `binomPMF m₂ p` is `p·m₂`, we re-center by the triangle inequality:
`{ c√n < |j − pn| } ⊆ { (c−p)√n < |j − p·m₂| }`, and Chebyshev with `D = (c−p)√n`
bounds the shifted tail by `m₂·p(1−p)/((c−p)²·n) ≤ 2·p(1−p)/(c−p)²`. -/

/-- **Re-centering the tail (triangle inequality).**  Under the size relation
`|m₂ − n| ≤ √n` (encoded as `n ≤ m₂` and `m₂ < n + √n`), any `j` with
`c·√n < |j − p·n|` also satisfies `(c−p)·√n < |j − p·m₂|`. -/
theorem tail_center_shift {p c : ℝ} {n m₂ : ℕ} (hp0 : 0 ≤ p) (hnm : n ≤ m₂)
    (hub : (m₂ : ℝ) < (n : ℝ) + Real.sqrt n) {j : ℕ}
    (hj : c * Real.sqrt n < |(j : ℝ) - p * (n : ℝ)|) :
    (c - p) * Real.sqrt n < |(j : ℝ) - p * (m₂ : ℝ)| := by
  have hmn : (n : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hnm
  have hmn_ub : (m₂ : ℝ) - n ≤ Real.sqrt n := by linarith [hub]
  have hshift : |p * (m₂ : ℝ) - p * (n : ℝ)| ≤ p * Real.sqrt n := by
    have hnn : (0 : ℝ) ≤ p * (m₂ : ℝ) - p * (n : ℝ) := by nlinarith [hp0, hmn]
    rw [abs_of_nonneg hnn]
    nlinarith [mul_le_mul_of_nonneg_left hmn_ub hp0]
  have htri : |(j : ℝ) - p * (n : ℝ)| - |(j : ℝ) - p * (m₂ : ℝ)|
      ≤ |p * (m₂ : ℝ) - p * (n : ℝ)| := by
    have h := abs_sub_abs_le_abs_sub ((j : ℝ) - p * (n : ℝ)) ((j : ℝ) - p * (m₂ : ℝ))
    have he : (j : ℝ) - p * (n : ℝ) - ((j : ℝ) - p * (m₂ : ℝ)) = p * (m₂ : ℝ) - p * (n : ℝ) := by
      ring
    rwa [he] at h
  have hexp : (c - p) * Real.sqrt n = c * Real.sqrt n - p * Real.sqrt n := by ring
  linarith [hj, hshift, htri, hexp]

/-- **Length-shifted Chebyshev tail (constant in the lengths).**  For `0 ≤ p ≤ 1`,
`p < c`, `1 ≤ n ≤ m₂` and `m₂ < n + √n`, the `binomPMF m₂ p ·` tail at distance
`> c·√n` from `p·n` is bounded by the length-independent constant `2·p(1−p)/(c−p)²`. -/
theorem binomPMF_shifted_tail_le {p c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : p < c)
    {n m₂ : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m₂) (hub : (m₂ : ℝ) < (n : ℝ) + Real.sqrt n) :
    (∑ j ∈ (Finset.range (m₂ + 1)).filter
        (fun j : ℕ => c * Real.sqrt n < |(j : ℝ) - p * (n : ℝ)|), binomPMF m₂ p j)
      ≤ 2 * p * (1 - p) / (c - p) ^ 2 := by
  have hcp : (0 : ℝ) < c - p := by linarith [hc]
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hD : 0 < (c - p) * Real.sqrt n := by positivity
  -- Subset re-centering.
  have hsub : (Finset.range (m₂ + 1)).filter
        (fun j : ℕ => c * Real.sqrt n < |(j : ℝ) - p * (n : ℝ)|)
      ⊆ (Finset.range (m₂ + 1)).filter
        (fun j : ℕ => (c - p) * Real.sqrt n < |(j : ℝ) - p * (m₂ : ℝ)|) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, tail_center_shift hp0 hnm hub hj.2⟩
  have hstep : (∑ j ∈ (Finset.range (m₂ + 1)).filter
        (fun j : ℕ => c * Real.sqrt n < |(j : ℝ) - p * (n : ℝ)|), binomPMF m₂ p j)
      ≤ ∑ j ∈ (Finset.range (m₂ + 1)).filter
          (fun j : ℕ => (c - p) * Real.sqrt n < |(j : ℝ) - p * (m₂ : ℝ)|), binomPMF m₂ p j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => binomPMF_nonneg hp0 hp1 j)
  -- Chebyshev at length `m₂` with `D = (c-p)√n`.
  have hcheb := binomPMF_tail_le (n := m₂) hp0 hp1 hD
  have hsn2 : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hnpos.le
  have hDsq : ((c - p) * Real.sqrt n) ^ 2 = (c - p) ^ 2 * (n : ℝ) := by
    rw [mul_pow, hsn2]
  rw [hDsq] at hcheb
  -- `m₂ ≤ 2n`.
  have hsqrt_le : Real.sqrt n ≤ (n : ℝ) := by
    nlinarith [Real.sq_sqrt hnpos.le, Real.sqrt_nonneg (n : ℝ),
      (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ))]
  have hm2 : (m₂ : ℝ) ≤ 2 * (n : ℝ) := by linarith [hub, hsqrt_le]
  have hfinal : (m₂ : ℝ) * p * (1 - p) / ((c - p) ^ 2 * (n : ℝ))
      ≤ 2 * p * (1 - p) / (c - p) ^ 2 := by
    have hp1p : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
    have hcpne : (c - p) ≠ 0 := ne_of_gt hcp
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    have hkey : (m₂ : ℝ) * p * (1 - p) / ((c - p) ^ 2 * (n : ℝ))
        = (m₂ : ℝ) / (n : ℝ) * (p * (1 - p) / (c - p) ^ 2) := by
      field_simp
    rw [hkey]
    have hmn2 : (m₂ : ℝ) / (n : ℝ) ≤ 2 := by rw [div_le_iff₀ hnpos]; linarith [hm2]
    have hnn : 0 ≤ p * (1 - p) / (c - p) ^ 2 := by positivity
    calc (m₂ : ℝ) / (n : ℝ) * (p * (1 - p) / (c - p) ^ 2)
        ≤ 2 * (p * (1 - p) / (c - p) ^ 2) := mul_le_mul_of_nonneg_right hmn2 hnn
      _ = 2 * p * (1 - p) / (c - p) ^ 2 := by ring
  linarith [hstep, hcheb, hfinal]

end Binomial
end
end PCP.Dinur
