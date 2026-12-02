import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A quantitative Lipschitz bound for polynomial evaluation — the paper's equation (24)

Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games* (ECCC TR20-093),
§6.3 uses (their (24))

> since `h` is a polynomial of degree at most `8k` with `‖h‖_{L₂(γ)} ≤ 2`, we conclude that
> `|h(x(1−s)) − h(x)| ≤ C_k s (2+|x|)^{8k}` for all `s ∈ (0,1)`.

This file proves that, with an **explicit** constant, in the form
`|p(a) − p(b)| ≤ (Σ|coeff|)·(deg p)·(1 + max(|a|,|b|))^{deg p}·|a − b|`, and then specialises to
the paper's scaling instance `b = a(1−s)`.

Two differences from the printed statement.

* The constant is **explicit** rather than "`C_k`": it is `absCoeffSum p * p.natDegree`.  The
  paper's `C_k` comes from combining this with `‖h‖_{L₂(γ)} ≤ 2` (a bound on the coefficients of a
  degree-`≤ 8k` polynomial in terms of its `L²(γ)` norm), which is a separate step and is not
  part of this file.
* The paper writes `(2+|x|)^{8k}`; the bound proved here is `(1+|x|)^{deg p + 1}` after absorbing
  the factor `|x|` coming from `|x(1−s) − x| = s|x|`.  Both are `O_k((1+|x|)^{O(k)})`, which is all
  §6.3 uses (the term is then integrated against a Gaussian).

Degenerate cases: at `p.natDegree = 0` the bound reads `|p(a) − p(b)| ≤ 0`, which is correct
because a `natDegree`-`0` polynomial is constant.  At `p = 0` both sides are `0`.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators
open BigOperators Finset

noncomputable section

/-! ## The coefficient `ℓ¹` norm -/

/-- `∑_{i ≤ deg p} |p.coeff i|` — the `ℓ¹` norm of the coefficient vector of `p`. -/
def absCoeffSum (p : Polynomial ℝ) : ℝ :=
  ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|

lemma absCoeffSum_nonneg (p : Polynomial ℝ) : 0 ≤ absCoeffSum p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

@[simp] lemma absCoeffSum_zero : absCoeffSum 0 = 0 := by
  simp [absCoeffSum]

/-! ## The monomial estimate -/

/-- `|a^i − b^i| ≤ i · M^{i−1} · |a − b|` with `M = max(|a|,|b|)`. -/
theorem abs_pow_sub_pow_le (a b : ℝ) (i : ℕ) :
    |a ^ i - b ^ i| ≤ (i : ℝ) * (max |a| |b|) ^ (i - 1) * |a - b| := by
  set M : ℝ := max |a| |b| with hM
  have hM0 : 0 ≤ M := le_trans (abs_nonneg a) (le_max_left _ _)
  have hfac : (∑ j ∈ Finset.range i, a ^ j * b ^ (i - 1 - j)) * (a - b) = a ^ i - b ^ i :=
    geom_sum₂_mul a b i
  rw [← hfac, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range i, |a ^ j * b ^ (i - 1 - j)| ≤ M ^ (i - 1) := by
    intro j hj
    have hji : j ≤ i - 1 := by
      have : j < i := Finset.mem_range.1 hj
      omega
    have hsplit : j + (i - 1 - j) = i - 1 := by omega
    rw [abs_mul, abs_pow, abs_pow]
    calc |a| ^ j * |b| ^ (i - 1 - j)
        ≤ M ^ j * M ^ (i - 1 - j) := by
          have h1 : |a| ^ j ≤ M ^ j := pow_le_pow_left₀ (abs_nonneg a) (le_max_left _ _) j
          have h2 : |b| ^ (i - 1 - j) ≤ M ^ (i - 1 - j) :=
            pow_le_pow_left₀ (abs_nonneg b) (le_max_right _ _) _
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = M ^ (i - 1) := by rw [← pow_add, hsplit]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ## The polynomial estimate -/

/-- `M^{i−1} ≤ (1+M)^D` for `0 ≤ M` and `i ≤ D + 1` — the crude uniformisation used below. -/
lemma pow_pred_le_one_add_pow {M : ℝ} (hM : 0 ≤ M) {i D : ℕ} (hi : i ≤ D + 1) :
    M ^ (i - 1) ≤ (1 + M) ^ D := by
  have h1 : M ^ (i - 1) ≤ (1 + M) ^ (i - 1) := by
    gcongr
    linarith
  refine h1.trans ?_
  exact pow_le_pow_right₀ (by linarith) (by omega)

/-- **The paper's (24), with an explicit constant.**
`|p(a) − p(b)| ≤ (Σ|coeff p|)·(deg p)·(1 + max(|a|,|b|))^{deg p}·|a − b|`. -/
theorem abs_eval_sub_eval_le (p : Polynomial ℝ) (a b : ℝ) :
    |p.eval a - p.eval b|
      ≤ absCoeffSum p * (p.natDegree : ℝ) * (1 + max |a| |b|) ^ p.natDegree * |a - b| := by
  set D : ℕ := p.natDegree with hD
  set M : ℝ := max |a| |b| with hM
  have hM0 : 0 ≤ M := le_trans (abs_nonneg a) (le_max_left _ _)
  have hexp : p.eval a - p.eval b
      = ∑ i ∈ Finset.range (D + 1), p.coeff i * (a ^ i - b ^ i) := by
    rw [Polynomial.eval_eq_sum_range (p := p) a, Polynomial.eval_eq_sum_range (p := p) b,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hexp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i ∈ Finset.range (D + 1),
      |p.coeff i * (a ^ i - b ^ i)| ≤ |p.coeff i| * ((D : ℝ) * (1 + M) ^ D * |a - b|) := by
    intro i hi
    have hiD : i ≤ D + 1 := by
      have : i < D + 1 := Finset.mem_range.1 hi
      omega
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_pow_sub_pow_le a b i).trans ?_
    have hMi : M ^ (i - 1) ≤ (1 + M) ^ D := pow_pred_le_one_add_pow hM0 hiD
    have hiR : (i : ℝ) ≤ (D : ℝ) := by
      have : i ≤ D := by
        rcases Nat.lt_succ_iff.1 (Finset.mem_range.1 hi) with h
        exact h
      exact_mod_cast this
    have hpow0 : (0 : ℝ) ≤ M ^ (i - 1) := pow_nonneg hM0 _
    have h1 : (i : ℝ) * M ^ (i - 1) ≤ (D : ℝ) * (1 + M) ^ D := by
      calc (i : ℝ) * M ^ (i - 1) ≤ (D : ℝ) * M ^ (i - 1) := by
            exact mul_le_mul_of_nonneg_right hiR hpow0
        _ ≤ (D : ℝ) * (1 + M) ^ D := by
            exact mul_le_mul_of_nonneg_left hMi (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  refine le_of_eq ?_
  rw [absCoeffSum]
  ring

/-! ## The instance used by §6.3: rescaling the argument -/

/-- **The paper's (24) verbatim, with `b = a(1−s)`.**  For `0 ≤ s ≤ 1`,
`|p(x(1−s)) − p(x)| ≤ (Σ|coeff p|)·(deg p)·s·(1 + |x|)^{deg p + 1}`.

This is the form §6.3 applies to `h` (its `C_k` is `absCoeffSum h * 8k`, and its `(2+|x|)^{8k}` is
this `(1+|x|)^{8k+1}` up to constants). -/
theorem abs_eval_scale_sub_eval_le (p : Polynomial ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (x : ℝ) :
    |p.eval (x * (1 - s)) - p.eval x|
      ≤ absCoeffSum p * (p.natDegree : ℝ) * s * (1 + |x|) ^ (p.natDegree + 1) := by
  have hmax : max |x * (1 - s)| |x| = |x| := by
    refine max_eq_right ?_
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s)]
    linarith
  have hdiff : |x * (1 - s) - x| = s * |x| := by
    have : x * (1 - s) - x = -(s * x) := by ring
    rw [this, abs_neg, abs_mul, abs_of_nonneg hs0]
  have h := abs_eval_sub_eval_le p (x * (1 - s)) x
  rw [hmax, hdiff] at h
  refine h.trans ?_
  have hC : 0 ≤ absCoeffSum p * (p.natDegree : ℝ) :=
    mul_nonneg (absCoeffSum_nonneg p) (Nat.cast_nonneg _)
  have hpow : (0 : ℝ) ≤ (1 + |x|) ^ p.natDegree := by positivity
  have hxle : |x| ≤ 1 + |x| := by linarith
  calc absCoeffSum p * (p.natDegree : ℝ) * (1 + |x|) ^ p.natDegree * (s * |x|)
      ≤ absCoeffSum p * (p.natDegree : ℝ) * (1 + |x|) ^ p.natDegree * (s * (1 + |x|)) := by
        gcongr
    _ = absCoeffSum p * (p.natDegree : ℝ) * s * (1 + |x|) ^ (p.natDegree + 1) := by
        rw [pow_succ]; ring

end

end UniqueGames.EldanMoshkovitz
