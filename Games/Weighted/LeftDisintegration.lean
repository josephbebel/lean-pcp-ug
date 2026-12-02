import Games.Weighted.EdgeSampling
import Probability.FDist.TotalVariation.Basic

/-!
# Disintegration on Alice's question

Sampling Alice's marginal and then an edge conditioned on that question
reproduces the original law. The chain rule bounds the probability of a joint
event from a lower bound on each conditional probability.
-/

namespace Games

open Fortification
open scoped BigOperators

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- The conditional edge law at Alice's question, in point form: the analogue of
`Games.condOnRight_apply_of_ne_zero` for `condOnLeft`. -/
theorem condOnLeft_apply_of_ne_zero {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A]
    [Fintype B] [DecidableEq X] (E : EGame Ω X Y A B) {x : X}
    (h : E.q.probNNReal (fun ω => E.left ω = x) ≠ 0) (ω : Ω) :
    (Games.condOnLeft E x).p ω =
      if E.left ω = x then E.q.p ω / (Games.qLeft E).p x else 0 := by
  classical
  rw [Games.condOnLeft_of_ne_zero E h, Games.qLeft_apply]
  by_cases hω : E.left ω = x
  · rw [Probability.FDist.cond_apply_of_mem _ _ h hω, ite_eq_left hω]
  · rw [Probability.FDist.cond_apply_of_not_mem _ _ h hω, ite_eq_right hω]

/-- **Disintegration on the left.**  Drawing Alice's question from its marginal and then drawing
the edge from the conditional law at that question reproduces the edge law.

This is `Games.bind_condOnRight` with left and right exchanged; it is needed because §5
samples `v` from the *left* marginal. -/
theorem bind_condOnLeft {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] (E : EGame Ω X Y A B) :
    (Games.qLeft E).bind (Games.condOnLeft E) = E.q := by
  classical
  apply Probability.FDist.ext
  intro ω
  rw [Probability.FDist.bind_apply]
  have hzero : ∀ x : X, x ≠ E.left ω →
      (Games.qLeft E).p x * (Games.condOnLeft E x).p ω = 0 := by
    intro x hx
    by_cases h : E.q.probNNReal (fun ω' => E.left ω' = x) = 0
    · rw [Games.qLeft_apply, h, zero_mul]
    · rw [condOnLeft_apply_of_ne_zero E h, ite_eq_right (Ne.symm hx), mul_zero]
  have hsum : (∑ x : X, (Games.qLeft E).p x * (Games.condOnLeft E x).p ω)
      = (Games.qLeft E).p (E.left ω) * (Games.condOnLeft E (E.left ω)).p ω :=
    Finset.sum_eq_single_of_mem (E.left ω) (Finset.mem_univ _)
      (fun x _hx hne => hzero x hne)
  rw [hsum]
  by_cases h : E.q.probNNReal (fun ω' => E.left ω' = E.left ω) = 0
  · have hle : E.q.p ω ≤ (Games.qLeft E).p (E.left ω) := Games.le_qLeft_apply E ω
    have hz : (Games.qLeft E).p (E.left ω) = 0 := by
      rw [Games.qLeft_apply]; exact h
    rw [hz, zero_mul]
    exact (le_antisymm (hz ▸ hle) zero_le).symm
  · have hne : (Games.qLeft E).p (E.left ω) ≠ 0 := by
      rw [Games.qLeft_apply]; exact h
    rw [condOnLeft_apply_of_ne_zero E h, ite_eq_left rfl]
    field_simp

/-- Off the fibre of a positive-mass question, its conditional law has no mass. -/
theorem condOnLeft_eq_zero_of_ne {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A]
    [Fintype B] [DecidableEq X] (E : EGame Ω X Y A B) {x : X}
    (h : E.q.probNNReal (fun ω => E.left ω = x) ≠ 0) {ω : Ω} (hω : E.left ω ≠ x) :
    (condOnLeft E x).p ω = 0 := by
  rw [condOnLeft_apply_of_ne_zero E h, ite_eq_right hω]

/-- Multiply the marginal mass of a question event by a uniform lower bound
on the relevant conditional probabilities to bound the joint event. -/
theorem prob_chain_left {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] (E : EGame Ω X Y A B) (V : X → Prop) [DecidablePred V]
    (S : X → Ω → Prop) [∀ x, DecidablePred (S x)] {c : ℝ}
    (hcond : ∀ x, V x → c ≤ (condOnLeft E x).prob (S x)) :
    c * (qLeft E).prob V ≤ E.q.prob (fun e => V (E.left e) ∧ S (E.left e) e) := by
  classical
  rw [← bind_condOnLeft E, Probability.FDist.prob_bind,
    Probability.FDist.prob_eq_sum_filter, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hv : V x
  · rw [ite_eq_left hv, mul_comm c]
    by_cases hz : E.q.probNNReal (fun e => E.left e = x) = 0
    · simp [qLeft_apply, hz]
    · have hprob :
          (condOnLeft E x).prob (fun e => V (E.left e) ∧ S (E.left e) e) =
          (condOnLeft E x).prob (S x) := by
        simp only [Probability.FDist.prob_eq_sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases he : E.left e = x
        · simp [he, hv]
        · simp [condOnLeft_eq_zero_of_ne E hz he]
      rw [hprob]
      exact mul_le_mul_of_nonneg_left (hcond x hv) (by positivity)
  · rw [ite_eq_right hv, mul_zero]
    exact mul_nonneg (by positivity) (Probability.FDist.prob_nonneg _ _)

end

end Games
