import Mathlib

/-!
# Friedgut, Lemma 2.5: the interpolating polynomial

For an integer `t ≥ 1` and `0 < p < 1/(t+1)`, with `q = 1 - p` and `M = -p^t/(1-p^t)`, there is a
real polynomial `Q` of degree at most `t - 1` such that `F(s) = Q(s) (-p/q)^s` satisfies
`F 0 = 1`, `F s = M` for `1 ≤ s ≤ t`, and `F s > M` for every integer `s > t`
(`exists_interpolation_poly`). The proof gives the explicit gap
`F s - M ≥ (-M)(1 - t p/q)` for `s > t` (`exists_interpolation_poly_gap`).

The paper proves this for odd `t` by counting roots of an exponential polynomial and says even `t`
is "quite similar". We instead give one elementary proof for all `t ≥ 1`. Put `a = 1/p`,
`e = -a` and `d = 1 + e = -q/p`. Take `Q` in Newton form about the node `1`:
`Q(x) = M d ∑_{i<t} binom(x-1, i) e^i`, so that for `s = m + 1`, `Q(s) = M d N(m)` with
`N(m) = ∑_{i<t} C(m,i) e^i` the truncated binomial expansion of `d^m = (1+e)^m`.
The defect `D(m) = d^m - N(m)` obeys `D(m+1) = d D(m) + C(m,t-1) e^t`, vanishes for `m < t`, and
`(-1)^m D(m) > 0` for every `m ≥ t` when `a > t + 1`; the latter is an induction over
pairs of steps. Then `F(m+1) = M - M D(m) (-p/q)^m`, which gives all three conclusions.
## References

* Ehud Friedgut, *On the measure of intersecting families, uniqueness and stability*,
  Combinatorica 28 (2008).
-/

open Polynomial Finset

namespace Boolean.Friedgut

noncomputable section

/-! ### Truncated binomial sums and their defect -/

/-- The truncated binomial expansion `∑_{i<t} C(m,i) e^i` of `(1+e)^m`. -/
def truncBinom (t m : ℕ) (e : ℝ) : ℝ := ∑ i ∈ range t, (m.choose i : ℝ) * e ^ i

/-- The defect `(1+e)^m - ∑_{i<t} C(m,i) e^i`. -/
def binomDefect (t m : ℕ) (e : ℝ) : ℝ := (1 + e) ^ m - truncBinom t m e

lemma truncBinom_succ (k m : ℕ) (e : ℝ) :
    truncBinom (k + 1) (m + 1) e
      = (1 + e) * truncBinom (k + 1) m e - (m.choose k : ℝ) * e ^ (k + 1) := by
  unfold truncBinom
  have h1 : ∑ i ∈ range (k + 1), ((m + 1).choose i : ℝ) * e ^ i
      = ∑ i ∈ range k, ((m.choose i : ℝ) + m.choose (i + 1)) * e ^ (i + 1) + 1 := by
    rw [sum_range_succ']
    simp [Nat.choose_succ_succ', Nat.cast_add]
  have h2 : ∑ i ∈ range (k + 1), (m.choose i : ℝ) * e ^ i
      = ∑ i ∈ range k, (m.choose (i + 1) : ℝ) * e ^ (i + 1) + 1 := by
    rw [sum_range_succ']
    simp
  have h3 : ∑ i ∈ range (k + 1), (m.choose i : ℝ) * e ^ i
      = ∑ i ∈ range k, (m.choose i : ℝ) * e ^ i + m.choose k * e ^ k := sum_range_succ _ _
  have h4 : ∑ i ∈ range k, ((m.choose i : ℝ) + m.choose (i + 1)) * e ^ (i + 1)
      = e * ∑ i ∈ range k, (m.choose i : ℝ) * e ^ i
        + ∑ i ∈ range k, (m.choose (i + 1) : ℝ) * e ^ (i + 1) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h1, h4]
  linear_combination (-1 : ℝ) * h2 - e * h3

lemma binomDefect_succ (k m : ℕ) (e : ℝ) :
    binomDefect (k + 1) (m + 1) e
      = (1 + e) * binomDefect (k + 1) m e + (m.choose k : ℝ) * e ^ (k + 1) := by
  unfold binomDefect
  rw [truncBinom_succ]
  ring

lemma binomDefect_zero (k : ℕ) (e : ℝ) : binomDefect (k + 1) 0 e = 0 := by
  unfold binomDefect truncBinom
  rw [sum_range_succ']
  simp

/-- The defect vanishes below the truncation order. -/
lemma binomDefect_eq_zero_of_lt (k : ℕ) (e : ℝ) : ∀ m, m < k + 1 → binomDefect (k + 1) m e = 0
  | 0, _ => binomDefect_zero k e
  | m + 1, hm => by
    rw [binomDefect_succ, binomDefect_eq_zero_of_lt k e m (by omega),
      Nat.choose_eq_zero_of_lt (by omega : m < k)]
    simp

lemma binomDefect_self (k : ℕ) (e : ℝ) : binomDefect (k + 1) (k + 1) e = e ^ (k + 1) := by
  rw [binomDefect_succ, binomDefect_eq_zero_of_lt k e k (by omega), Nat.choose_self]
  simp

/-! ### Sign of the defect above the truncation order -/

/-- The signed defect `V n = (-1)^(k+1+n) D(k+1+n)` at `e = -a`. -/
def signedDefect (k : ℕ) (a : ℝ) (n : ℕ) : ℝ :=
  (-1) ^ (k + 1 + n) * binomDefect (k + 1) (k + 1 + n) (-a)

lemma signedDefect_zero (k : ℕ) (a : ℝ) : signedDefect k a 0 = a ^ (k + 1) := by
  unfold signedDefect
  rw [add_zero, binomDefect_self, ← mul_pow]
  simp

lemma signedDefect_succ (k : ℕ) (a : ℝ) (n : ℕ) :
    signedDefect k a (n + 1)
      = (a - 1) * signedDefect k a n
        - (-1) ^ n * ((k + 1 + n).choose k : ℝ) * a ^ (k + 1) := by
  unfold signedDefect
  rw [show k + 1 + (n + 1) = (k + 1 + n) + 1 by omega, binomDefect_succ]
  have hpow : ((-1 : ℝ) ^ (k + 1 + n + 1)) * (-a) ^ (k + 1) = -((-1) ^ n * a ^ (k + 1)) := by
    rw [neg_pow a, show k + 1 + n + 1 = n + (k + 1) + 1 by omega, pow_succ, pow_add]
    have : ((-1 : ℝ) ^ (k + 1)) * (-1) ^ (k + 1) = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination (-(a ^ (k + 1)) * (-1) ^ n) * this
  linear_combination (((k + 1 + n).choose k : ℝ)) * hpow

/-- Pascal-type comparison: `C(t+2j+2, t-1) ≤ t C(t+2j+1, t-1)` (here `t = k+1`). -/
lemma choose_step_le (k j : ℕ) :
    (k + 1 + 2 * j + 2).choose k ≤ (k + 1) * (k + 1 + 2 * j + 1).choose k := by
  have h := Nat.choose_mul_succ_eq (k + 1 + 2 * j + 1) k
  rw [show k + 1 + 2 * j + 1 + 1 - k = 2 * j + 3 by omega] at h
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 2 * j + 3 by omega)
  rw [← h]
  calc (k + 1 + 2 * j + 1).choose k * (k + 1 + 2 * j + 1 + 1)
      ≤ (k + 1 + 2 * j + 1).choose k * ((k + 1) * (2 * j + 3)) :=
        Nat.mul_le_mul_left _ (by nlinarith)
    _ = (k + 1) * (k + 1 + 2 * j + 1).choose k * (2 * j + 3) := by ring

lemma choose_step_le_real (k j : ℕ) :
    ((k + 1 + 2 * j + 2).choose k : ℝ) ≤ (k + 1) * ((k + 1 + 2 * j + 1).choose k : ℝ) := by
  exact_mod_cast choose_step_le k j

lemma two_step_aux {a V0 C1 C2 : ℝ} (k : ℕ) (ha : (k : ℝ) + 2 < a) (hV0 : 0 < V0)
    (hC1 : 0 ≤ C1) (hC2 : C2 ≤ (k + 1) * C1) (hak : 0 < a ^ (k + 1)) :
    C2 * a ^ (k + 1) < (a - 1) * ((a - 1) * V0 + C1 * a ^ (k + 1)) := by
  have h1 : 0 < (a - 1) * ((a - 1) * V0) := by
    have : 0 < a - 1 := by linarith
    positivity
  have h2 : C2 * a ^ (k + 1) ≤ (a - 1) * C1 * a ^ (k + 1) := by
    have : C2 ≤ (a - 1) * C1 := hC2.trans (by nlinarith)
    exact mul_le_mul_of_nonneg_right this hak.le
  nlinarith

/-- The even-step invariant: `C(t+2j, t-1) a^t < (a-1) V(2j)`. -/
lemma signedDefect_even_bound (k : ℕ) {a : ℝ} (ha : (k : ℝ) + 2 < a) :
    ∀ j : ℕ, ((k + 1 + 2 * j).choose k : ℝ) * a ^ (k + 1) < (a - 1) * signedDefect k a (2 * j)
  | 0 => by
    rw [signedDefect_zero]
    have hak : 0 < a ^ (k + 1) := pow_pos (by linarith) _
    have : ((k + 1 + 2 * 0).choose k : ℝ) = k + 1 := by
      rw [mul_zero, add_zero, Nat.choose_succ_self_right]; push_cast; ring
    rw [this]
    exact mul_lt_mul_of_pos_right (by linarith) hak
  | j + 1 => by
    have ih := signedDefect_even_bound k ha j
    have hak : 0 < a ^ (k + 1) := pow_pos (by linarith) _
    have hodd := signedDefect_succ k a (2 * j)
    rw [(even_two_mul j).neg_one_pow, one_mul] at hodd
    have hV1 : 0 < signedDefect k a (2 * j + 1) := by rw [hodd]; linarith
    have heven := signedDefect_succ k a (2 * j + 1)
    rw [(even_two_mul j).add_one.neg_one_pow] at heven
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, heven,
      show k + 1 + (2 * j + 1 + 1) = k + 1 + 2 * j + 2 by ring]
    have hC : ((k + 1 + 2 * j + 2).choose k : ℝ) ≤ (k + 1) * ((k + 1 + (2 * j + 1)).choose k : ℝ) := by
      rw [show k + 1 + (2 * j + 1) = k + 1 + 2 * j + 1 by ring]; exact choose_step_le_real k j
    have := two_step_aux k ha hV1 (by positivity) hC hak
    linarith

/-- For `a > t + 1`, the signed defect is positive at every order `≥ t`. -/
lemma signedDefect_pos (k : ℕ) {a : ℝ} (ha : (k : ℝ) + 2 < a) (n : ℕ) :
    0 < signedDefect k a n := by
  have ha1 : 0 < a - 1 := by linarith
  have hak : 0 < a ^ (k + 1) := pow_pos (by linarith) _
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h := signedDefect_even_bound k ha j
    have : 0 ≤ ((k + 1 + 2 * j).choose k : ℝ) * a ^ (k + 1) := by positivity
    exact pos_of_mul_pos_right (by linarith) ha1.le
  · have h := signedDefect_even_bound k ha j
    rw [signedDefect_succ, (even_two_mul j).neg_one_pow, one_mul]
    rw [show k + 1 + 2 * j = k + 1 + 2 * j by rfl] at h
    linarith

/-! ### The Newton-form polynomial -/

lemma descPochhammer_eval_neg_one (i : ℕ) :
    (descPochhammer ℝ i).eval (-1) = (-1) ^ i * (i.factorial : ℝ) := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_eval, ih, Nat.factorial_succ, pow_succ]
    push_cast
    ring

/-- `Q(x) = ∑_{i<t} c e^i binom(x-1, i)`. -/
def newtonPoly (t : ℕ) (c e : ℝ) : ℝ[X] :=
  ∑ i ∈ range t, C (c * e ^ i / (i.factorial : ℝ)) * (descPochhammer ℝ i).comp (X - 1)

lemma newtonPoly_natDegree (t : ℕ) (c e : ℝ) : (newtonPoly t c e).natDegree ≤ t - 1 := by
  unfold newtonPoly
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi : i ≤ t - 1 := by have := mem_range.mp hi; omega
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_comp_le.trans ?_
  rw [descPochhammer_natDegree]
  have : (X - 1 : ℝ[X]).natDegree ≤ 1 := natDegree_sub_le_of_le natDegree_X_le natDegree_one.le
  calc i * (X - 1 : ℝ[X]).natDegree ≤ i * 1 := Nat.mul_le_mul_left _ this
    _ ≤ t - 1 := by omega

lemma newtonPoly_eval_succ (t : ℕ) (c e : ℝ) (m : ℕ) :
    (newtonPoly t c e).eval ((m + 1 : ℕ) : ℝ) = c * truncBinom t m e := by
  unfold newtonPoly truncBinom
  rw [eval_finsetSum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_one,
    show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  have : (i.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

lemma newtonPoly_eval_zero (t : ℕ) (c e : ℝ) :
    (newtonPoly t c e).eval 0 = c * ∑ i ∈ range t, (-e) ^ i := by
  unfold newtonPoly
  rw [eval_finsetSum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_one, zero_sub,
    descPochhammer_eval_neg_one, neg_pow e]
  have : (i.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### An explicit lower bound for the normalised signed defect

With `r = 1/(a-1)` the normalised defect `W n = V n r^(t+n)` obeys `W (n+1) = W n - (-1)^n c n`
with `c n = C(t+n, t-1) r^(n+1)`, so `W n = (a r)^t (1 - ∑_{i<n} (-1)^i c i)`. For
`r (t+1) ≤ 2`, in particular `r t ≤ 1`, the terms `c n` decrease, so the alternating partial sums
are at most `c 0 = t r`, which gives `W n ≥ 1 - t r`, uniformly in `n`. -/

/-- Closed form of the normalised signed defect. -/
lemma signedDefect_mul_pow (k : ℕ) {a r : ℝ} (hr : (a - 1) * r = 1) (n : ℕ) :
    signedDefect k a n * r ^ (k + 1 + n) =
      (a * r) ^ (k + 1) *
        (1 - ∑ i ∈ range n, (-1) ^ i * (((k + 1 + i).choose k : ℝ) * r ^ (i + 1))) := by
  induction n with
  | zero => rw [signedDefect_zero]; simp; ring
  | succ n ih =>
    rw [signedDefect_succ, sum_range_succ, show k + 1 + (n + 1) = (k + 1 + n) + 1 by omega,
      pow_succ]
    linear_combination (signedDefect k a n * r ^ (k + 1 + n)) * hr + ih

/-- Alternating partial sums of a nonnegative nonincreasing sequence are at most its first
term. -/
lemma alt_sum_le_first {c : ℕ → ℝ} (hc0 : ∀ i, 0 ≤ c i) (hc : ∀ i, c (i + 1) ≤ c i) (n : ℕ) :
    ∑ i ∈ range n, (-1) ^ i * c i ≤ c 0 := by
  have e1 : ∀ j : ℕ, (-1 : ℝ) ^ (2 * j + 1) = -1 := fun j => by
    rw [pow_succ, pow_mul]; norm_num
  have hodd : ∀ j, ∑ i ∈ range (2 * j + 1), (-1 : ℝ) ^ i * c i ≤ c 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ]
      have e2 : (-1 : ℝ) ^ (2 * j + 1 + 1) = 1 := by rw [pow_succ, e1]; norm_num
      rw [e1, e2]
      have := hc (2 * j + 1)
      linarith
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · cases j with
    | zero => simpa using hc0 0
    | succ j =>
      have h := hodd j
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, sum_range_succ, e1]
      have := hc0 (2 * j + 1)
      linarith
  · exact hodd j

/-- The terms `C(t+i, t-1) r^(i+1)` decrease when `r t ≤ 1` (here `t = k+1`). -/
lemma choose_mul_pow_succ_le (k i : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r * (k + 1) ≤ 1) :
    ((k + 1 + (i + 1)).choose k : ℝ) * r ^ (i + 1 + 1) ≤
      ((k + 1 + i).choose k : ℝ) * r ^ (i + 1) := by
  have h := Nat.choose_mul_succ_eq (k + 1 + i) k
  rw [show k + 1 + i + 1 - k = i + 2 by omega] at h
  have h' : ((k + 1 + (i + 1)).choose k : ℝ) * ((i : ℝ) + 2) =
      ((k + 1 + i).choose k : ℝ) * ((k : ℝ) + 1 + i + 1) := by
    rw [show k + 1 + (i + 1) = k + 1 + i + 1 by omega]; exact_mod_cast h.symm
  have hC : 0 ≤ ((k + 1 + i).choose k : ℝ) := by positivity
  have hri : r * ((k : ℝ) + 1 + i + 1) ≤ (i : ℝ) + 2 := by
    have : (0 : ℝ) ≤ i := i.cast_nonneg
    nlinarith
  have key : ((k + 1 + (i + 1)).choose k : ℝ) * r ≤ ((k + 1 + i).choose k : ℝ) := by
    have h2 : ((k + 1 + (i + 1)).choose k : ℝ) * r * ((i : ℝ) + 2) ≤
        ((k + 1 + i).choose k : ℝ) * ((i : ℝ) + 2) := by
      calc ((k + 1 + (i + 1)).choose k : ℝ) * r * ((i : ℝ) + 2)
          = ((k + 1 + i).choose k : ℝ) * (r * ((k : ℝ) + 1 + i + 1)) := by
            rw [mul_right_comm, h']; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hri hC
    exact le_of_mul_le_mul_right h2 (by positivity)
  rw [pow_succ]
  have := pow_nonneg hr0 (i + 1)
  nlinarith

/-- **Explicit gap.** For `p (t+1) < 1` the normalised signed defect is at least
`1 - t p/(1-p) > 0`, uniformly in the order. -/
lemma signedDefect_mul_pow_ge (k : ℕ) {p : ℝ} (hp0 : 0 < p) (hpk : p * ((k : ℝ) + 2) < 1)
    (n : ℕ) :
    1 - ((k : ℝ) + 1) * (p / (1 - p)) ≤
      signedDefect k (1 / p) n * (p / (1 - p)) ^ (k + 1 + n) := by
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hq : 0 < 1 - p := by nlinarith
  set r := p / (1 - p) with hrdef
  have hr : (1 / p - 1) * r = 1 := by
    rw [hrdef]; field_simp
  have har : 1 / p * r = 1 / (1 - p) := by
    rw [hrdef]; field_simp
  rw [signedDefect_mul_pow k hr n, har]
  have hr0 : 0 ≤ r := by positivity
  have hrk : r * ((k : ℝ) + 1) ≤ 1 := by
    rw [hrdef, div_mul_eq_mul_div, div_le_one hq]; linarith
  have hS := alt_sum_le_first (c := fun i => ((k + 1 + i).choose k : ℝ) * r ^ (i + 1))
    (fun i => by positivity) (fun i => choose_mul_pow_succ_le k i hr0 hrk) n
  have hc0 : ((k + 1 + 0).choose k : ℝ) * r ^ (0 + 1) = ((k : ℝ) + 1) * r := by
    rw [add_zero, Nat.choose_succ_self_right]; push_cast; ring
  rw [hc0] at hS
  have hpow : 1 ≤ (1 / (1 - p)) ^ (k + 1) :=
    one_le_pow₀ (by rw [le_div_iff₀ hq]; linarith)
  have h1 : 0 ≤ 1 - ((k : ℝ) + 1) * r := by linarith
  nlinarith

/-! ### Lemma 2.5 -/

/-- **Friedgut 2008, Lemma 2.5, with an explicit gap** (all `t ≥ 1`). For `0 < p < 1/(t+1)`
there is `Q` of degree at most `t - 1` with `F 0 = 1`, `F s = M` for `1 ≤ s ≤ t`, and
`F s ≥ M + (-M)(1 - t p/q)` for `s > t`, where `F s = Q(s)(-p/q)^s` and `M = -p^t/(1-p^t)`.
The gap `(-M)(1 - t p/q)` is positive and does not depend on `s`. -/
theorem exists_interpolation_poly_gap (t : ℕ) (ht : 1 ≤ t) (p : ℝ) (hp0 : 0 < p)
    (hp : p < 1 / (t + 1)) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ t - 1 ∧
      let q := 1 - p
      let M := -p ^ t / (1 - p ^ t)
      let F : ℕ → ℝ := fun s => Q.eval (s : ℝ) * (-p / q) ^ s
      F 0 = 1 ∧ (∀ s, 1 ≤ s → s ≤ t → F s = M) ∧
        (∀ s : ℕ, t < s → M + (-M) * (1 - t * (p / q)) ≤ F s) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  set q : ℝ := 1 - p with hqdef
  set M : ℝ := -p ^ (k + 1) / (1 - p ^ (k + 1)) with hM
  have hq : 0 < q := by
    have : (1 : ℝ) / (↑(k + 1) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    show 0 < 1 - p; linarith
  have hpt : p ^ (k + 1) < 1 := pow_lt_one₀ hp0.le (by linarith) (by omega)
  have ha : (k : ℝ) + 2 < 1 / p := by
    rw [lt_one_div (by positivity) hp0]; push_cast at hp ⊢; convert hp using 2; ring
  set e : ℝ := -(1 / p) with he
  set d : ℝ := 1 + e with hd
  have hq0 : (1 : ℝ) - p ≠ 0 := by rw [← hqdef]; exact hq.ne'
  have hdr : d * (-p / q) = 1 := by
    simp only [hd, he, q]; field_simp; ring
  refine ⟨newtonPoly (k + 1) (M * d) e, newtonPoly_natDegree _ _ _, ?_⟩
  intro q' M' F
  have key : ∀ m : ℕ, F (m + 1) = M - M * binomDefect (k + 1) m e * (-p / q) ^ m := by
    intro m
    show (newtonPoly (k + 1) (M * d) e).eval ((m + 1 : ℕ) : ℝ) * (-p / q) ^ (m + 1) = _
    rw [newtonPoly_eval_succ]
    clear_value F M' q' d e M q
    have ht : truncBinom (k + 1) m e = d ^ m - binomDefect (k + 1) m e := by
      unfold binomDefect; rw [hd]; ring
    have h1 : (d * (-p / q)) ^ m = 1 := by rw [hdr, one_pow]
    rw [ht]
    linear_combination (M * (d * (-p / q))) * h1
      + (M - M * binomDefect (k + 1) m e * (-p / q) ^ m) * hdr
  refine ⟨?_, ?_, ?_⟩
  · show (newtonPoly (k + 1) (M * d) e).eval ((0 : ℕ) : ℝ) * (-p / q) ^ 0 = 1
    rw [Nat.cast_zero, newtonPoly_eval_zero, pow_zero, mul_one, he, neg_neg,
      geom_sum_eq (by intro h; linarith)]
    have hp1 : 1 - p ^ (k + 1) ≠ 0 := by linarith
    have hpk : p ^ (k + 1) ≠ 0 := by positivity
    have hp1' : 1 / p - 1 ≠ 0 := by intro h; linarith
    simp only [M, hd, he]
    rw [div_pow, one_pow]
    field_simp
    ring
  · intro s hs1 hst
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    rw [key, binomDefect_eq_zero_of_lt k e m (by omega)]
    show M - M * 0 * (-p / q) ^ m = M
    ring
  · intro s hs
    obtain ⟨n, rfl⟩ : ∃ n, s = k + 1 + n + 1 := ⟨s - (k + 2), by omega⟩
    rw [key]
    show M + (-M) * (1 - ((k + 1 : ℕ) : ℝ) * (p / q)) ≤
      M - M * binomDefect (k + 1) (k + 1 + n) e * (-p / q) ^ (k + 1 + n)
    have hD : binomDefect (k + 1) (k + 1 + n) e * (-p / q) ^ (k + 1 + n)
        = signedDefect k (1 / p) n * (p / q) ^ (k + 1 + n) := by
      unfold signedDefect
      rw [← he, show -p / q = (-1) * (p / q) by ring, mul_pow]
      ring
    have hMneg : M < 0 := by
      rw [hM]; exact div_neg_of_neg_of_pos (by have := pow_pos hp0 (k + 1); linarith) (by linarith)
    have hpk : p * ((k : ℝ) + 2) < 1 := by
      rw [lt_div_iff₀ hp0] at ha; linarith
    have hW := signedDefect_mul_pow_ge k hp0 hpk n
    rw [mul_assoc, hD]
    push_cast
    nlinarith

/-- **Friedgut 2008, Lemma 2.5** (all `t ≥ 1`). For `0 < p < 1/(t+1)` there is `Q` of degree at
most `t - 1` such that `F s = Q(s)(-p/q)^s` satisfies `F 0 = 1`, `F s = M` for `1 ≤ s ≤ t`,
and `F s > M` for `s > t`, where `M = -p^t/(1-p^t)`. -/
theorem exists_interpolation_poly (t : ℕ) (ht : 1 ≤ t) (p : ℝ) (hp0 : 0 < p)
    (hp : p < 1 / (t + 1)) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ t - 1 ∧
      let q := 1 - p
      let M := -p ^ t / (1 - p ^ t)
      let F : ℕ → ℝ := fun s => Q.eval (s : ℝ) * (-p / q) ^ s
      F 0 = 1 ∧ (∀ s, 1 ≤ s → s ≤ t → F s = M) ∧ (∀ s : ℕ, t < s → M < F s) := by
  obtain ⟨Q, hQ, h0, hM, hgap⟩ := exists_interpolation_poly_gap t ht p hp0 hp
  refine ⟨Q, hQ, h0, hM, fun s hs => lt_of_lt_of_le ?_ (hgap s hs)⟩
  have htp : (t : ℝ) * p + p < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hp; linarith
  have hq : 0 < 1 - p := by nlinarith [(t.cast_nonneg : (0 : ℝ) ≤ t)]
  have hpt : p ^ t < 1 := pow_lt_one₀ hp0.le (by linarith) (by omega)
  have hM0 : 0 < -(-p ^ t / (1 - p ^ t)) := by
    rw [neg_div, neg_neg]; exact div_pos (pow_pos hp0 t) (by linarith)
  have hr : 0 < 1 - t * (p / (1 - p)) := by
    rw [sub_pos, mul_div_assoc', div_lt_one hq]; linarith
  show -p ^ t / (1 - p ^ t) < -p ^ t / (1 - p ^ t) + -(-p ^ t / (1 - p ^ t)) * (1 - t * (p / (1 - p)))
  nlinarith [mul_pos hM0 hr]

end

end Boolean.Friedgut
