import Invariance.FKMW.SliceToCube.BinomialMixture
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Local lower bounds for the binomial distribution at its integer mean

For `p = r / n` (so the mean `n p = r` is an integer):

* `binomWeight_center_ge`: `b(r) ≥ 1 / (8 √n)` (Stirling);
* `binomWeight_shift_ge`: `b(r + t) ≥ b(r) / 2` whenever `4 t² ≤ m₀ ≤ min(r, n - r)`.

These are used in the averaging step of the low-degree fourth-moment bound on the slice
(`slice_fourth_moment_uniform`): the binomial puts mass `≳ 1/√n` on each level within `O(√n)`
above `r`.
-/

namespace Invariance.FKMW

section

namespace Applications

namespace FourthMoment

open _root_.Finset Real

noncomputable section

/-- One-step ratio of binomial weights: `b(k+1) (k+1)(1-p) = b(k) (n-k) p`. -/
lemma binomWeight_succ {n k : ℕ} (hk : k < n) (p : ℝ) :
    binomWeight n p (k + 1) * ((k + 1 : ℝ) * (1 - p)) =
      binomWeight n p k * (((n - k : ℕ) : ℝ) * p) := by
  unfold binomWeight
  have hc : (n.choose (k + 1) : ℝ) * (k + 1 : ℝ) = (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  have he : n - k = (n - (k + 1)) + 1 := by omega
  have hpow : (1 - p) ^ (n - k) = (1 - p) ^ (n - (k + 1)) * (1 - p) := by rw [he, pow_succ]
  rw [hpow]
  calc (n.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - (k + 1)) * ((k + 1 : ℝ) * (1 - p))
      = ((n.choose (k + 1) : ℝ) * (k + 1 : ℝ)) * p ^ (k + 1) * ((1 - p) ^ (n - (k + 1)) * (1 - p)) := by
        ring
    _ = _ := by rw [hc]; ring

set_option maxHeartbeats 1000000 in
/-- Stirling-type lower bound at the integer mean: `b_{n,r/n}(r) ≥ 1/(8√n)` for `0 < r < n`. -/
lemma binomWeight_center_ge {n r : ℕ} (hr : 0 < r) (hrn : r < n) :
    1 / (8 * Real.sqrt n) ≤ binomWeight n ((r : ℝ) / n) r := by
  set m : ℕ := n - r with hm
  have hm0 : 0 < m := by omega
  have hnrm : n = r + m := by omega
  set E : ℝ := Real.exp 1 with hE
  have hE0 : 0 < E := Real.exp_pos 1
  have hE3 : E < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hb0 : (0 : ℝ) < m := by exact_mod_cast hm0
  have hcab : (n : ℝ) = r + m := by exact_mod_cast hnrm
  -- Stirling bounds
  have hS1 : ∀ k : ℕ, 0 < k → (k.factorial : ℝ) ≤
      E / Real.sqrt 2 * (Real.sqrt (2 * k) * ((k : ℝ) / E) ^ k) := by
    intro k hk
    have hanti : Stirling.stirlingSeq k ≤ Stirling.stirlingSeq 1 := by
      have := Stirling.stirlingSeq'_antitone (Nat.zero_le (k - 1))
      simp only [Function.comp, Nat.succ_eq_add_one, zero_add] at this
      rwa [Nat.sub_add_cancel hk] at this
    rw [Stirling.stirlingSeq_one] at hanti
    have hpos : 0 < Real.sqrt (2 * k) * ((k : ℝ) / E) ^ k := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    unfold Stirling.stirlingSeq at hanti
    rwa [div_le_iff₀ hpos] at hanti
  have hS2 : Real.sqrt Real.pi * (Real.sqrt (2 * n) * ((n : ℝ) / E) ^ n) ≤ (n.factorial : ℝ) := by
    have h := Stirling.sqrt_pi_le_stirlingSeq (show n ≠ 0 by omega)
    have hpos : 0 < Real.sqrt (2 * n) * ((n : ℝ) / E) ^ n := by positivity
    unfold Stirling.stirlingSeq at h
    rwa [le_div_iff₀ hpos] at h
  have hr1 := hS1 r hr
  have hm1 := hS1 m hm0
  -- the binomial weight in factorial form
  have hchoose : (n.choose r : ℝ) = n.factorial / (r.factorial * m.factorial) := by
    rw [Nat.cast_choose ℝ hrn.le]
  have hp1 : 1 - (r : ℝ) / n = (m : ℝ) / n := by
    rw [hcab]; field_simp; ring
  have hbw : binomWeight n ((r : ℝ) / n) r =
      n.factorial / (r.factorial * m.factorial) * (((r : ℝ) / n) ^ r * ((m : ℝ) / n) ^ m) := by
    unfold binomWeight; rw [hchoose, hp1]; ring
  -- the key power identity
  have hkey : ((n : ℝ) / E) ^ n * (((r : ℝ) / n) ^ r * ((m : ℝ) / n) ^ m) =
      ((r : ℝ) / E) ^ r * ((m : ℝ) / E) ^ m := by
    rw [hnrm, pow_add]
    have e1 : ((n : ℝ) / E) * ((r : ℝ) / n) = (r : ℝ) / E := by field_simp
    have e2 : ((n : ℝ) / E) * ((m : ℝ) / n) = (m : ℝ) / E := by field_simp
    rw [← hnrm, ← e1, ← e2, mul_pow, mul_pow]; ring
  have hfr0 : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hfm0 : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hP0 : 0 < ((r : ℝ) / n) ^ r * ((m : ℝ) / n) ^ m := by positivity
  set Br : ℝ := E / Real.sqrt 2 * (Real.sqrt (2 * r) * ((r : ℝ) / E) ^ r) with hBr
  set Bm : ℝ := E / Real.sqrt 2 * (Real.sqrt (2 * m) * ((m : ℝ) / E) ^ m) with hBm
  have hBr0 : 0 < Br := by positivity
  have hBm0 : 0 < Bm := by positivity
  -- lower bound by replacing factorials
  have hlow : Real.sqrt Real.pi * (Real.sqrt (2 * n) * ((n : ℝ) / E) ^ n) / (Br * Bm) *
      (((r : ℝ) / n) ^ r * ((m : ℝ) / n) ^ m) ≤ binomWeight n ((r : ℝ) / n) r := by
    rw [hbw]
    refine mul_le_mul_of_nonneg_right ?_ hP0.le
    calc _ ≤ (n.factorial : ℝ) / (Br * Bm) := div_le_div_of_nonneg_right hS2 (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul hr1 hm1 hfm0.le hBr0.le)
  refine le_trans ?_ hlow
  -- simplify the left-hand side
  have hsimp : Real.sqrt Real.pi * (Real.sqrt (2 * n) * ((n : ℝ) / E) ^ n) / (Br * Bm) *
      (((r : ℝ) / n) ^ r * ((m : ℝ) / n) ^ m) =
      Real.sqrt Real.pi * Real.sqrt (2 * n) /
        ((E / Real.sqrt 2) ^ 2 * (Real.sqrt (2 * r) * Real.sqrt (2 * m))) := by
    rw [hBr, hBm]
    have hX : ((r : ℝ) / E) ^ r * ((m : ℝ) / E) ^ m ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, mul_assoc, mul_assoc, hkey]
    field_simp
  rw [hsimp]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrm : Real.sqrt (2 * r) * Real.sqrt (2 * m) ≤ (n : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [Real.sqrt_le_left (by positivity)]
    rw [hcab]; nlinarith [sq_nonneg ((r : ℝ) - m)]
  have hpi : 1 ≤ Real.sqrt Real.pi := by
    rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
  have hsn : Real.sqrt (2 * n) = Real.sqrt 2 * Real.sqrt n := Real.sqrt_mul (by norm_num) _
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have hsn0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have h2 : 1 ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
  have hden0 : 0 < (E / Real.sqrt 2) ^ 2 * (Real.sqrt (2 * r) * Real.sqrt (2 * m)) := by positivity
  rw [div_le_div_iff₀ (by positivity) hden0, div_pow, hs2]
  have hE2 : E ^ 2 ≤ 9 := by nlinarith
  calc 1 * (E ^ 2 / 2 * (Real.sqrt (2 * r) * Real.sqrt (2 * m)))
      ≤ 9 / 2 * n := by
        rw [one_mul]
        have := mul_le_mul (show E ^ 2 / 2 ≤ 9 / 2 by linarith) hrm (by positivity) (by norm_num)
        linarith
    _ ≤ 8 * n := by linarith
    _ ≤ Real.sqrt Real.pi * Real.sqrt (2 * n) * (8 * Real.sqrt n) := by
        rw [hsn]
        have : 8 * (n : ℝ) = 1 * 1 * (8 * (Real.sqrt n * Real.sqrt n)) := by rw [hsq]; ring
        rw [this]
        have h3 : 1 * 1 ≤ Real.sqrt Real.pi * Real.sqrt 2 := mul_le_mul hpi h2 zero_le_one (by linarith)
        nlinarith [mul_pos hsn0 hsn0]

/-- The binomial weight decays by at most a factor `2` within `√m₀/2` above the integer mean:
`b(r + t) ≥ b(r)/2` when `4t² ≤ m₀ ≤ min(r, n - r)`. -/
lemma binomWeight_shift_ge {n r t : ℕ} (hr : 0 < r) (hrn : r < n) (htn : r + t ≤ n)
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀r : m₀ ≤ r) (hm₀nr : m₀ ≤ ((n - r : ℕ) : ℝ))
    (ht : 4 * (t : ℝ) ^ 2 ≤ m₀) :
    binomWeight n ((r : ℝ) / n) r / 2 ≤ binomWeight n ((r : ℝ) / n) (r + t) := by
  set p : ℝ := (r : ℝ) / n with hp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hnr0 : (0 : ℝ) < ((n - r : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - r by omega)
  have hb0 : 0 ≤ binomWeight n p r :=
    binomWeight_nonneg n p (by positivity) (by rw [hp, div_le_one hn0]; exact_mod_cast hrn.le) r
  rcases Nat.eq_zero_or_pos t with h0 | htpos
  · subst h0; simp only [add_zero]; linarith
  set x : ℝ := (t : ℝ) / m₀ with hx
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast htpos
  have hx0 : 0 ≤ x := by positivity
  have hxq : x ≤ 1 / 4 := by
    rw [hx, div_le_iff₀ hm₀]; nlinarith
  have hxt : 2 * x * t ≤ 1 / 2 := by
    rw [hx]; field_simp; nlinarith
  have hp1 : 1 - p = ((n - r : ℕ) : ℝ) / n := by
    rw [hp]; push_cast [hrn.le]; field_simp
  -- factor bound
  have hfac : ∀ i, i < t → (1 - 2 * x) * binomWeight n p (r + i) ≤ binomWeight n p (r + i + 1) := by
    intro i hi
    have hk : r + i < n := by omega
    have hstep := binomWeight_succ hk p
    have hiR : (i : ℝ) + 1 ≤ t := by exact_mod_cast hi
    have hnri : ((n - (r + i) : ℕ) : ℝ) = ((n - r : ℕ) : ℝ) - i := by
      have : n - (r + i) + i = n - r := by omega
      have h' : ((n - (r + i) : ℕ) : ℝ) + i = ((n - r : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    rw [hnri, hp1] at hstep
    have hpv : p = (r : ℝ) / n := hp
    rw [hpv] at hstep
    have hbk0 : 0 ≤ binomWeight n p (r + i) :=
      binomWeight_nonneg n p (by positivity) (by rw [hp, div_le_one hn0]; exact_mod_cast hrn.le) _
    set B := binomWeight n p (r + i) with hB
    set B1 := binomWeight n p (r + i + 1) with hB1
    have hcast : ((r + i : ℕ) : ℝ) = (r : ℝ) + i := by push_cast; ring
    rw [hcast] at hstep
    -- (1 - x)^2 ≤ ((n-r) - i) r / ((r+i+1)(n-r))
    have hA : 1 - x ≤ (((n - r : ℕ) : ℝ) - i) / ((n - r : ℕ) : ℝ) := by
      rw [le_div_iff₀ hnr0]
      have : (i : ℝ) ≤ x * ((n - r : ℕ) : ℝ) := by
        rw [hx, div_mul_eq_mul_div, le_div_iff₀ hm₀]; nlinarith
      nlinarith
    have hBf : 1 - x ≤ (r : ℝ) / ((r : ℝ) + i + 1) := by
      rw [le_div_iff₀ (by positivity)]
      have : (i : ℝ) + 1 ≤ x * r := by
        rw [hx, div_mul_eq_mul_div, le_div_iff₀ hm₀]; nlinarith
      nlinarith
    have hx1 : 0 ≤ 1 - x := by linarith
    have hprod : 1 - 2 * x ≤ (((n - r : ℕ) : ℝ) - i) / ((n - r : ℕ) : ℝ) *
        ((r : ℝ) / ((r : ℝ) + i + 1)) := by
      have := mul_le_mul hA hBf hx1 (le_trans hx1 hA)
      nlinarith [sq_nonneg x]
    have hden : 0 < ((r : ℝ) + i + 1) * (((n - r : ℕ) : ℝ) / n) := by positivity
    have hB1eq : B1 = B * ((((n - r : ℕ) : ℝ) - i) * ((r : ℝ) / n)) /
        (((r : ℝ) + i + 1) * (((n - r : ℕ) : ℝ) / n)) := by
      rw [eq_div_iff hden.ne', ← hstep]
    have hratio : (((n - r : ℕ) : ℝ) - i) * ((r : ℝ) / n) /
        (((r : ℝ) + i + 1) * (((n - r : ℕ) : ℝ) / n)) =
        (((n - r : ℕ) : ℝ) - i) / ((n - r : ℕ) : ℝ) * ((r : ℝ) / ((r : ℝ) + i + 1)) := by
      field_simp
    rw [hB1eq, mul_div_assoc, hratio]
    calc (1 - 2 * x) * B = B * (1 - 2 * x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod hbk0
  have hind : ∀ i, i ≤ t → (1 - 2 * x) ^ i * binomWeight n p r ≤ binomWeight n p (r + i) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hfac i (by omega)
      have hx2 : 0 ≤ 1 - 2 * x := by linarith
      calc (1 - 2 * x) ^ (i + 1) * binomWeight n p r
          = (1 - 2 * x) * ((1 - 2 * x) ^ i * binomWeight n p r) := by ring
        _ ≤ (1 - 2 * x) * binomWeight n p (r + i) := mul_le_mul_of_nonneg_left h1 hx2
        _ ≤ binomWeight n p (r + i + 1) := h2
        _ = binomWeight n p (r + (i + 1)) := by rw [add_assoc]
  have hbern : 1 - 2 * x * t ≤ (1 - 2 * x) ^ t := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(2 * x) by linarith) t
    have e : (1 : ℝ) + -(2 * x) = 1 - 2 * x := by ring
    rw [e] at this; linarith
  have := hind t le_rfl
  have h12 : (1 : ℝ) / 2 ≤ (1 - 2 * x) ^ t := by linarith
  calc binomWeight n p r / 2 = (1 / 2) * binomWeight n p r := by ring
    _ ≤ (1 - 2 * x) ^ t * binomWeight n p r := mul_le_mul_of_nonneg_right h12 hb0
    _ ≤ _ := this

end

end FourthMoment

end Applications

end

end Invariance.FKMW
