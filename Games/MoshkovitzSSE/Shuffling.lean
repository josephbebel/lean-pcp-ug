import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Games.MoshkovitzSSE.CoordinateCount

/-!
# The shuffling-size estimate, corrected

Part of the formalization of Moshkovitz, *Strong Parallel Repetition for Unique Games on Small
Set Expanders* (arXiv:2103.08743 / ECCC TR21-042), a paper that has been withdrawn.  This file is
entry E13 of the component's `ERRATA.md` (Lemma 3.6 of the paper).

Only the *size estimate* of the shuffling construction is treated here.  The fortified soundness
of shuffling is where the rare-event conditioning error occurs; that part is withdrawn and not
formalized (see the module `Games.MoshkovitzSSE.Withdrawn`).

The paper needs: a sample of `t = Θ(1/γ)` suggestions contains at least one and at most 1000
taken suggestions with noticeable probability, where each suggestion is taken independently with
probability `p = γ^{1+η}`.

The written proof bounds the first-hit probability using

`(1 − p)^t ≤ 1 − tp`,

which is false in general: `false_bernoulli_inequality` below refutes it at `p = 1/2`, `t = 2`.
The correction is to use `1 − (1 − p)^t ≥ 1 − e^{−pt}` instead.  That is
`one_sub_exp_le_hit_prob`; combined with `1 − e^{−x} ≥ x/(1+x)` it gives the quantitative form
`hit_prob_ge`, and at the paper's parameters `p = γ^{1+η}`, `t ≥ 1/γ` it gives

`1 − (1 − p)^t ≥ γ^η / 2 = Ω(min{γ^η, 1})`

(`shuffling_hit_prob_ge`), the lower bound the paper intends.

The matching upper-tail estimate ("at most 1000 taken suggestions") is Markov's inequality on
the number of taken coordinates: `shuffling_upper_tail`, a direct instance of
`Games.MoshkovitzSSE.prob_count_ge_le`.
-/

namespace Games.MoshkovitzSSE

open Games
open scoped BigOperators
open Probability

noncomputable section

/-! ## The false inequality used in the manuscript -/

/-- **The manuscript's inequality is false.**  `(1 − p)^t ≤ 1 − t·p` fails already at
`p = 1/2`, `t = 2`: the left side is `1/4` and the right side is `0`.  (It is the *reverse* of
Bernoulli's inequality `1 − t·p ≤ (1 − p)^t`, which is the true statement.) -/
theorem false_bernoulli_inequality :
    ¬ (∀ (p : ℝ) (t : ℕ), 0 ≤ p → p ≤ 1 → (1 - p) ^ t ≤ 1 - t * p) := by
  intro h
  have h2 := h (1 / 2) 2 (by norm_num) (by norm_num)
  norm_num at h2

/-- Bernoulli's inequality, in the direction that *is* true — recorded to make the sign of the
manuscript's error explicit. -/
theorem true_bernoulli_inequality (p : ℝ) (t : ℕ) (hp : p ≤ 1) :
    1 - t * p ≤ (1 - p) ^ t := by
  have := one_add_mul_le_pow (a := -p) (by linarith) t
  calc 1 - t * p = 1 + t * (-p) := by ring
    _ ≤ (1 + -p) ^ t := this
    _ = (1 - p) ^ t := by ring_nf

/-! ## The corrected estimate -/

/-- `(1 − p)^t ≤ e^{−p t}` for `0 ≤ p ≤ 1`: the replacement inequality, in the form
`1 − (1 − p)^t ≥ 1 − e^{−pt}`. -/
theorem pow_one_sub_le_exp (p : ℝ) (hp1 : p ≤ 1) (t : ℕ) :
    (1 - p) ^ t ≤ Real.exp (-(p * t)) := by
  have hstep : (1 - p) ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  calc (1 - p) ^ t ≤ (Real.exp (-p)) ^ t := by
        refine pow_le_pow_left₀ (by linarith) hstep t
    _ = Real.exp (-(p * t)) := by
        rw [← Real.exp_nat_mul]
        ring_nf

/-- The corrected first-hit bound: `1 − (1 − p)^t ≥ 1 − e^{−pt}`. -/
theorem one_sub_exp_le_hit_prob (p : ℝ) (hp1 : p ≤ 1) (t : ℕ) :
    1 - Real.exp (-(p * t)) ≤ 1 - (1 - p) ^ t := by
  have := pow_one_sub_le_exp p hp1 t
  linarith

/-- `1 − e^{−x} ≥ x / (1 + x)` for `x ≥ 0`. -/
theorem one_sub_exp_neg_ge (x : ℝ) (hx : 0 ≤ x) :
    x / (1 + x) ≤ 1 - Real.exp (-x) := by
  have hpos : (0 : ℝ) < 1 + x := by linarith
  have hexp : 1 + x ≤ Real.exp x := by
    have := Real.add_one_le_exp x
    linarith
  have hinv : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le hpos hexp
  have hid : 1 - 1 / (1 + x) = x / (1 + x) := by
    field_simp
    ring
  linarith [hinv, hid.ge, hid.le]

/-- **The corrected shuffling-size estimate, quantitative form.**  If each of `t` independent
suggestions is taken with probability `p ∈ [0,1]`, the probability that at least one is taken is
at least `pt / (1 + pt)`. -/
theorem hit_prob_ge (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) :
    (p * t) / (1 + p * t) ≤ 1 - (1 - p) ^ t := by
  have hx : (0 : ℝ) ≤ p * t := by positivity
  exact le_trans (one_sub_exp_neg_ge (p * t) hx) (one_sub_exp_le_hit_prob p hp1 t)

/-- **The corrected `Ω(min{γ^η, 1})` bound.**  With the paper's parameters `p = γ^{1+η}` and
`t ≥ 1/γ`, the probability that a sample of `t` suggestions contains a taken one is at least
`γ^η / 2`.  Since `0 < γ ≤ 1` forces `γ^η ≤ 1`, this is exactly `Ω(min{γ^η, 1})`. -/
theorem shuffling_hit_prob_ge {γ η : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    {t : ℕ} (ht : 1 / γ ≤ t) :
    γ ^ η / 2 ≤ 1 - (1 - γ ^ (1 + η)) ^ t := by
  have hrpow : γ ^ (1 + η) = γ * γ ^ η := by
    rw [Real.rpow_add hγ0, Real.rpow_one]
  have hpow_le_one : γ ^ η ≤ 1 := Real.rpow_le_one (le_of_lt hγ0) hγ1 hη
  have hpow_pos : 0 < γ ^ η := Real.rpow_pos_of_pos hγ0 η
  have hp0 : 0 ≤ γ ^ (1 + η) := le_of_lt (Real.rpow_pos_of_pos hγ0 (1 + η))
  have hp1 : γ ^ (1 + η) ≤ 1 :=
    Real.rpow_le_one (le_of_lt hγ0) hγ1 (by linarith)
  -- `p · t ≥ γ^η`
  have hpt : γ ^ η ≤ γ ^ (1 + η) * t := by
    rw [hrpow, mul_comm γ (γ ^ η), mul_assoc]
    have hγt : 1 ≤ γ * t := by
      rw [div_le_iff₀ hγ0] at ht
      linarith
    nlinarith [hpow_pos]
  have hkey := hit_prob_ge (γ ^ (1 + η)) hp0 hp1 t
  refine le_trans ?_ hkey
  -- `γ^η / 2 ≤ x / (1 + x)` for `x = p·t ≥ γ^η` and `γ^η ≤ 1`
  set x := γ ^ (1 + η) * (t : ℝ) with hx
  have hxpos : 0 < 1 + x := by
    have : 0 ≤ x := by positivity
    linarith
  rw [le_div_iff₀ hxpos]
  have hxge : γ ^ η ≤ x := hpt
  nlinarith [hpow_pos, hpow_le_one, hxge]

/-! ## The upper tail -/

/-- **The upper-tail half of the shuffling-size estimate.**  Under the `t`-fold i.i.d. product,
the probability that at least `m` of the `t` sampled suggestions are taken is at most
`t · p / m`, where `p = μ.prob Taken` and `0 < m`.  With `p = γ^{1+η}` and `t = Θ(1/γ)` the mean
`t·p = Θ(γ^η) ≤ Θ(1)`, so the probability of reaching a large constant `m` is `O(1/m)`, the
standard estimate the paper appeals to. -/
theorem shuffling_upper_tail {α : Type*} [Fintype α] (μ : FDist α) (t : ℕ)
    (Taken : α → Prop) [DecidablePred Taken] {m : ℕ} (hm : 0 < m) :
    (FDist.iid μ t).prob (fun ω => m ≤ count fun i => Taken (ω i)) ≤ t * μ.prob Taken / m :=
  prob_count_ge_le μ t Taken hm

end

end Games.MoshkovitzSSE
