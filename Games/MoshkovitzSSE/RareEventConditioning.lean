import Probability.FDist.Conditioning

/-!
# Rare-event conditioning

Part of the formalization of Moshkovitz, *Strong Parallel Repetition for Unique Games on Small
Set Expanders* (arXiv:2103.08743 / ECCC TR21-042), a paper that has been withdrawn.  This file
records *why* the paper's fortification argument fails (entry E102 of
`Games/MoshkovitzSSE/ERRATA.md`); the lemma itself is self-contained and reusable.

A Raz-style coordinate-simulation argument produces an **additive** total-variation estimate
`d_TV(P, Q) ≤ τ`.  The withdrawn argument then conditions on a further event `A` of probability
about `γ`, and needs the *conditional* distributions to remain close.  The general bound proved
here (`tv_cond_le`) is

`d_TV(P(·|A), Q(·|A)) ≤ 2τ / (Q(A) − τ)`,

so conditional closeness requires `τ = o(Q(A))`.  In the withdrawn construction
`γ = δ^Θ(1/δ)` while the available estimate is only `τ = O(δ)`, i.e. `τ ≫ γ`: the additive
estimate is exponentially too weak at the scale of the event being conditioned on.  This is a
quantitative failure that cannot be repaired by changing constants.

`tv_cond_tight` (module `Games.MoshkovitzSSE.ConditioningTight`) shows that the inflation is
real: two distributions at total-variation distance `γ` whose conditionals on an event of mass
`γ` are *mutually singular*.

`Probability.FDist.tv_cond_eq_prob_le` covers only the special case in which `P` and `Q` assign
the *same* mass to `A`; the bound below drops that hypothesis, which is what the application
needs.
-/

namespace Games.MoshkovitzSSE

open Games
open scoped BigOperators
open Probability

noncomputable section

variable {α : Type*} [Fintype α]

/-- Pointwise decomposition of the difference of two conditional point masses. -/
theorem abs_cond_sub_le (P Q : FDist α) (A : α → Prop) [DecidablePred A]
    (hP : P.probNNReal A ≠ 0) (hQ : Q.probNNReal A ≠ 0)
    (hPA : 0 < P.prob A) (hQA : 0 < Q.prob A) (a : α) :
    |((P.cond A hP).p a : ℝ) - ((Q.cond A hQ).p a : ℝ)| ≤
      |(P.p a : ℝ) - (Q.p a : ℝ)| / P.prob A +
        (if A a then (Q.p a : ℝ) else 0) * |Q.prob A - P.prob A| / (P.prob A * Q.prob A) := by
  classical
  by_cases hA : A a
  · have hPc : ((P.cond A hP).p a : ℝ) = (P.p a : ℝ) / P.prob A := by
      rw [FDist.cond_apply_of_mem P A hP hA]
      simp [FDist.prob]
    have hQc : ((Q.cond A hQ).p a : ℝ) = (Q.p a : ℝ) / Q.prob A := by
      rw [FDist.cond_apply_of_mem Q A hQ hA]
      simp [FDist.prob]
    rw [hPc, hQc, ite_eq_left hA]
    have hsplit :
        (P.p a : ℝ) / P.prob A - (Q.p a : ℝ) / Q.prob A =
          ((P.p a : ℝ) - (Q.p a : ℝ)) / P.prob A +
            (Q.p a : ℝ) * (Q.prob A - P.prob A) / (P.prob A * Q.prob A) := by
      field_simp
      ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have h1 : |((P.p a : ℝ) - (Q.p a : ℝ)) / P.prob A| =
        |(P.p a : ℝ) - (Q.p a : ℝ)| / P.prob A := by
      rw [abs_div, abs_of_pos hPA]
    have h2 : |(Q.p a : ℝ) * (Q.prob A - P.prob A) / (P.prob A * Q.prob A)| =
        (Q.p a : ℝ) * |Q.prob A - P.prob A| / (P.prob A * Q.prob A) := by
      rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Q.p a : ℝ)),
        abs_of_pos (by positivity : (0 : ℝ) < P.prob A * Q.prob A)]
    rw [h1, h2]
  · have hPc : ((P.cond A hP).p a : ℝ) = 0 := by
      rw [FDist.cond_apply_of_not_mem P A hP hA]; simp
    have hQc : ((Q.cond A hQ).p a : ℝ) = 0 := by
      rw [FDist.cond_apply_of_not_mem Q A hQ hA]; simp
    rw [hPc, hQc, ite_eq_right hA]
    simp only [sub_zero, abs_zero, zero_mul, zero_div, add_zero]
    positivity

/-- The `ℓ¹` distance between two finite distributions is twice their total-variation
distance. -/
theorem sum_abs_sub_eq_two_tv (P Q : FDist α) :
    ∑ a : α, |(P.p a : ℝ) - (Q.p a : ℝ)| = 2 * FDist.tv P Q := by
  unfold FDist.tv
  ring

/-- **The rare-event conditioning bound.**

If `d_TV(P, Q) ≤ τ` and `τ < Q(A)`, then

`d_TV(P(·|A), Q(·|A)) ≤ 2τ / (Q(A) − τ)`.

Conditioning on an event of mass `Q(A)` therefore *amplifies* an additive total-variation error
by a factor `1 / (Q(A) − τ)`: useful conditional information requires `τ = o(Q(A))`.  This is
exactly the estimate the withdrawn fortification argument of arXiv:2103.08743 lacks. -/
theorem tv_cond_le (P Q : FDist α) (A : α → Prop) [DecidablePred A]
    (hP : P.probNNReal A ≠ 0) (hQ : Q.probNNReal A ≠ 0)
    {τ : ℝ} (hτ : FDist.tv P Q ≤ τ) (hlt : τ < Q.prob A) :
    FDist.tv (P.cond A hP) (Q.cond A hQ) ≤ 2 * τ / (Q.prob A - τ) := by
  classical
  have hτ0 : 0 ≤ τ := le_trans (FDist.tv_nonneg P Q) hτ
  have hQApos : 0 < Q.prob A := lt_of_le_of_lt hτ0 hlt
  -- `P(A)` cannot be much smaller than `Q(A)`.
  have hsub : Q.prob A - P.prob A ≤ τ :=
    le_trans (le_trans (Q.prob_sub_le_tv P A) (le_of_eq (FDist.tv_comm Q P))) hτ
  have hPAge : Q.prob A - τ ≤ P.prob A := by linarith
  have hPApos : 0 < P.prob A := lt_of_lt_of_le (by linarith) hPAge
  -- Sum the pointwise bound.
  have hpt := fun a => abs_cond_sub_le P Q A hP hQ hPApos hQApos a
  have hsum :
      ∑ a : α, |((P.cond A hP).p a : ℝ) - ((Q.cond A hQ).p a : ℝ)| ≤
        (∑ a : α, |(P.p a : ℝ) - (Q.p a : ℝ)|) / P.prob A +
          (∑ a : α, (if A a then (Q.p a : ℝ) else 0)) * |Q.prob A - P.prob A| /
            (P.prob A * Q.prob A) := by
    calc
      ∑ a : α, |((P.cond A hP).p a : ℝ) - ((Q.cond A hQ).p a : ℝ)|
          ≤ ∑ a : α, (|(P.p a : ℝ) - (Q.p a : ℝ)| / P.prob A +
              (if A a then (Q.p a : ℝ) else 0) * |Q.prob A - P.prob A| /
                (P.prob A * Q.prob A)) := Finset.sum_le_sum fun a _ => hpt a
      _ = (∑ a : α, |(P.p a : ℝ) - (Q.p a : ℝ)|) / P.prob A +
            (∑ a : α, (if A a then (Q.p a : ℝ) else 0)) * |Q.prob A - P.prob A| /
              (P.prob A * Q.prob A) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul]
  have hqmass : (∑ a : α, (if A a then (Q.p a : ℝ) else 0)) = Q.prob A := by
    unfold FDist.prob FDist.probNNReal
    push_cast
    refine Finset.sum_congr rfl ?_
    intro a _ha
    by_cases h : A a <;> simp [h]
  rw [sum_abs_sub_eq_two_tv (P.cond A hP) (Q.cond A hQ), sum_abs_sub_eq_two_tv P Q, hqmass]
    at hsum
  have hqA : Q.prob A * |Q.prob A - P.prob A| / (P.prob A * Q.prob A) =
      |Q.prob A - P.prob A| / P.prob A := by
    field_simp
  rw [hqA] at hsum
  have habs : |Q.prob A - P.prob A| ≤ τ := by
    have h2 : P.prob A - Q.prob A ≤ τ := le_trans (P.prob_sub_le_tv Q A) hτ
    rw [abs_le]
    constructor <;> linarith
  have h1 : 2 * FDist.tv P Q / P.prob A ≤ 2 * τ / P.prob A := by
    gcongr
  have h2 : |Q.prob A - P.prob A| / P.prob A ≤ τ / P.prob A := by
    gcongr
  have hcombine : 2 * τ / P.prob A + τ / P.prob A = 3 * τ / P.prob A := by ring
  have htv : FDist.tv (P.cond A hP) (Q.cond A hQ) ≤ (3 / 2) * τ / P.prob A := by
    have hhalf : (3 : ℝ) * τ / P.prob A = 2 * ((3 / 2) * τ / P.prob A) := by ring
    linarith [hsum, h1, h2, hcombine, hhalf]
  refine htv.trans ?_
  have hden : 0 < Q.prob A - τ := by linarith
  have hnum : (0 : ℝ) ≤ (3 / 2) * τ := by linarith
  have hstep1 : (3 / 2) * τ / P.prob A ≤ (3 / 2) * τ / (Q.prob A - τ) := by
    gcongr
  have hstep2 : (3 / 2) * τ / (Q.prob A - τ) ≤ 2 * τ / (Q.prob A - τ) := by
    gcongr
    linarith
  linarith

end

end Games.MoshkovitzSSE
