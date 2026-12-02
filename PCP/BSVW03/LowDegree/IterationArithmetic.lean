import Probability.Events.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# BSVW §4.1 — the arithmetic of the Theorem 4.1 iteration

Ben-Sasson–Sudan–Vadhan–Wigderson (BSVW03) obtain Theorem 4.1 by iterating Lemma 4.4: "We repeat
this process several times, and ultimately obtain a function `F` passing the low-degree test with
probability 1 (and hence is a low-degree polynomial).  It is easy to show that distance accumulated
at each step decreases geometrically, so `F` is indeed close to `f`" (§4.2).  The parameter schedule
making that precise is *not* written down in BSVW03; it is supplied by

> Guruswami, Lin, Ren, Sun, Wu (GLRSW), *Almost Optimal Time Lower Bound for Approximating
> Parameterized Clique, CSP, and More, under ETH*, ECCC TR24-075,

whose Theorem A.7 (App. A.2) is the parallel analogue of BSVW Theorem 4.1 and whose proof
(App. A.2) runs the iteration in two cases with explicit schedules.

This file proves the numerical facts that iteration needs:

* `eventProb_eq_zero_of_lt_one_div` — **the granularity step**.  The acceptance probability of the
  test is a multiple of `1/(|𝔽^m|·|S_k|)`, so once it exceeds `1 - |𝔽|^{-2m}` it is exactly `1`
  (App. A.2).  Formalized in the equivalent rejection form: a probability
  strictly below `1/|Ω|` is zero.
* `schedule_card_lower_bound` — the direction sets stay large: the product
  `(1 - 1/(2^10·n))^i · (1 - 2^{-10})` stays above `9/10` for `i ≤ 2n`.
* `sum_geometric_halving_le` — the accumulated distance telescopes.

The iteration itself is carried out in `PCP.BSVW03.LowDegree.Theorem41`.
-/

namespace PCP.BSVW03
section


open scoped BigOperators
open Probability

noncomputable section

/-! ### The granularity step -/

/-- A single satisfying sample already forces the probability up to `1/|Ω|`.

This is the granularity of a uniform probability on a finite sample space, which is the step of
App. A.2 made precise by `eventProb_eq_zero_of_lt_one_div`. -/
theorem one_div_card_le_eventProb_of_mem {Ω : Type*} [Fintype Ω] (E : Ω → Prop)
    {ω : Ω} (hω : E ω) : 1 / (Fintype.card Ω : ℝ) ≤ eventProb E := by
  classical
  have hcardpos : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr ⟨ω⟩
  have hcard : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast hcardpos
  have hsum : (1 : ℝ) ≤ ∑ w : Ω, (if E w then (1 : ℝ) else 0) := by
    have hle := Finset.single_le_sum
      (f := fun w : Ω => if E w then (1 : ℝ) else 0)
      (fun w _ => by positivity) (Finset.mem_univ ω)
    simpa [hω] using hle
  unfold eventProb Probability.avg
  rw [div_le_div_iff_of_pos_right hcard]
  simpa using hsum

/-- **The event-free form of granularity**: if the probability is below `1/|Ω|`, no sample
satisfies the event at all.  This is the form the iteration uses: it upgrades "rejects with
probability `< |𝔽|^{-2m}`" to "never rejects", so that every line restriction really is a
degree-`d` polynomial and the characterization theorem applies. -/
theorem forall_not_of_eventProb_lt_one_div {Ω : Type*} [Fintype Ω] (E : Ω → Prop)
    (h : eventProb E < 1 / (Fintype.card Ω : ℝ)) : ∀ ω : Ω, ¬ E ω := by
  intro ω hω
  exact absurd h (not_lt.mpr (one_div_card_le_eventProb_of_mem E hω))

/-- **Granularity.**  On a finite sample space, a probability strictly below `1/|Ω|` is zero.

This is what turns "the test accepts with probability `> 1 - |𝔽|^{-2m}`" into "the test accepts
with probability exactly `1`" (App. A.2). -/
theorem eventProb_eq_zero_of_lt_one_div {Ω : Type*} [Fintype Ω] (E : Ω → Prop)
    (h : eventProb E < 1 / (Fintype.card Ω : ℝ)) : eventProb E = 0 := by
  classical
  have hall := forall_not_of_eventProb_lt_one_div E h
  unfold eventProb Probability.avg
  have : (∑ w : Ω, (if E w then (1 : ℝ) else 0)) = 0 :=
    Finset.sum_eq_zero fun w _ => by simp [hall w]
  rw [this, zero_div]

/-! ### The direction sets stay large

Round `i` shrinks the direction set by a factor `1 - δ_{i-1}/γ_{i-1} = 1 - 1/(2^10·n)`, where
`n = m log |𝔽|`, and the pre-processing round costs a further `1 - 2^{-10}`
(App. A.2).  Over the `2n` rounds the product stays above `9/10`. -/

/-- Bernoulli, in the shape the schedule needs: `(1 - c)^k ≥ 1 - k·c` for `0 ≤ c ≤ 1`. -/
theorem one_sub_pow_ge_one_sub_mul {c : ℝ} (hc1 : c ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * c ≤ (1 - c) ^ k := by
  have h := one_add_mul_le_pow (a := -c) (by linarith) k
  calc 1 - (k : ℝ) * c = 1 + (k : ℝ) * (-c) := by ring
    _ ≤ (1 + -c) ^ k := h
    _ = (1 - c) ^ k := by ring_nf

/-- **The direction sets stay large** (App. A.2).

For `n ≥ 1` and `i ≤ 2n`: after the pre-processing factor `1 - 2^{-10}` and at most `2n` shrinking
rounds each costing `1 - 1/(2^10 · n)`, the surviving fraction is still at least `9/10`. -/
theorem schedule_card_lower_bound {n : ℕ} (hn : 1 ≤ n) {i : ℕ} (hi : i ≤ 2 * n) :
    (9 : ℝ) / 10 ≤ (1 - 1 / (2 ^ 10 * (n : ℝ))) ^ i * (1 - 1 / 2 ^ 10) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hc0 : (0 : ℝ) ≤ 1 / (2 ^ 10 * (n : ℝ)) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hc1 : 1 / (2 ^ 10 * (n : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  -- Bernoulli, then `i ≤ 2n` collapses the `n`.
  have hbern := one_sub_pow_ge_one_sub_mul hc1 i
  have hle : (i : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hi
  have hstep : 1 - (2 : ℝ) / 2 ^ 10 ≤ 1 - (i : ℝ) * (1 / (2 ^ 10 * (n : ℝ))) := by
    have hkey : (i : ℝ) * (1 / (2 ^ 10 * (n : ℝ))) ≤ 2 / 2 ^ 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hpow : 1 - (2 : ℝ) / 2 ^ 10 ≤ (1 - 1 / (2 ^ 10 * (n : ℝ))) ^ i := le_trans hstep hbern
  have hposfac : (0 : ℝ) < 1 - 1 / 2 ^ 10 := by norm_num
  nlinarith [hpow, hposfac]

/-! ### The accumulated distance telescopes -/

/-- `∑_{i < k} 4 · (2^{-i} · δ) ≤ 8δ` for `0 ≤ δ`.

This is the distance accumulation in the case `δ < 1/(2^60 · m log|𝔽|)`
(App. A.2), where `δ_i = 2^{-i+1}·δ`; the geometric sum is what makes
the total a constant multiple of `δ` rather than growing with the number of rounds. -/
theorem sum_geometric_halving_le {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    (∑ i ∈ Finset.range k, 4 * ((1 / 2 : ℝ) ^ i * δ)) ≤ 8 * δ := by
  have hgeom : (∑ i ∈ Finset.range k, ((1 : ℝ) / 2) ^ i) ≤ 2 := by
    rw [geom_sum_eq (by norm_num : ((1 : ℝ) / 2) ≠ 1)]
    have hpow : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ k := by positivity
    have heq : ((((1 : ℝ) / 2) ^ k - 1) / ((1 : ℝ) / 2 - 1)) = 2 - 2 * ((1 : ℝ) / 2) ^ k := by
      field_simp
      ring
    rw [heq]
    linarith
  have hrw : (∑ i ∈ Finset.range k, 4 * ((1 / 2 : ℝ) ^ i * δ)) =
      4 * δ * ∑ i ∈ Finset.range k, ((1 : ℝ) / 2) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hrw]
  nlinarith [hgeom, hδ]

end

end
end PCP.BSVW03
