import Games.Weighted.EdgeGameBridge
import Probability.FDist.Conditioning

/-!
# Sampling an edge, and conditioning on an endpoint

A noise-based test needs more than a weighted edge law; it needs to *walk* on it: draw a vertex
from a marginal, then draw an incident edge from the conditional law at that vertex.  Section 5 of
Braverman–Khot–Minzer, *On Rich 2-to-1 Games* (ECCC TR19-141), does this twice ("sample `v ∈ R`
at random, then two neighbours `u, w` of `v` independently at random").

This file defines, for `Games.Fortification.EGame` (the weighted game with an abstract edge
index), the two vertex marginals `qLeft`, `qRight`, the edge laws `condOnLeft`, `condOnRight`
conditioned on an endpoint, the disintegration identity `bind_condOnRight`, and its consequence
`winProb_eq_sum_condOnRight` for win probabilities.

## Implementation notes

`FDist.cond` requires the conditioning event to have nonzero mass.  A vertex `y : Y` that no edge
touches has mass `0`, and there is no conditional law at it.  `condOnRight` therefore returns the
unconditioned law as a junk value at such `y`.  This convention is harmless:

* `condOnRight_apply_of_ne_zero`, the only point-mass lemma, is stated under the positive-mass
  hypothesis, so nothing is claimed about the junk branch;
* `bind_condOnRight` (the disintegration identity `q = qRight ≫= condOnRight`) is proved for all
  `y`, including the junk ones; the junk branch contributes `0` because such `y` carry weight `0`
  in the outer sum.

Making the vertex type a subtype of touched vertices would put a dependent type into every
statement that uses these laws; the junk-value convention keeps the types flat.

* At a zero-mass `y` both sides of `bind_condOnRight` are `0`, and the proof uses
  `E.q.p ω ≤ (qRight E).p (E.right ω)` (`le_qRight_apply`) to see it.
* `qRight_apply` identifies the marginal mass of `y` with the probability of the event
  `right ω = y`, so the two ways of writing "the mass at a vertex" agree.
-/

namespace Games

open Games Games.Fortification

open scoped BigOperators

noncomputable section

variable {Ω X Y A B : Type*}
variable [Fintype Ω] [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-! ## The two vertex marginals -/

/-- The law of Alice's question. -/
def qLeft (E : EGame Ω X Y A B) : Probability.FDist X :=
  E.q.map E.left

/-- The law of Bob's question. -/
def qRight (E : EGame Ω X Y A B) : Probability.FDist Y :=
  E.q.map E.right

theorem qLeft_apply [DecidableEq X] (E : EGame Ω X Y A B) (x : X) :
    (qLeft E).p x = E.q.probNNReal fun ω => E.left ω = x := by
  rw [qLeft, Probability.FDist.map_apply]

theorem qRight_apply [DecidableEq Y] (E : EGame Ω X Y A B) (y : Y) :
    (qRight E).p y = E.q.probNNReal fun ω => E.right ω = y := by
  rw [qRight, Probability.FDist.map_apply]

/-- An edge weighs no more than its right endpoint. -/
theorem le_qRight_apply [DecidableEq Y] (E : EGame Ω X Y A B) (ω : Ω) :
    E.q.p ω ≤ (qRight E).p (E.right ω) := by
  classical
  rw [qRight_apply]
  unfold Probability.FDist.probNNReal
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum
    (f := fun ω' => if E.right ω' = E.right ω then E.q.p ω' else 0)
    (fun _ω' _ => zero_le) (Finset.mem_univ ω))
  simp

/-- An edge weighs no more than its left endpoint. -/
theorem le_qLeft_apply [DecidableEq X] (E : EGame Ω X Y A B) (ω : Ω) :
    E.q.p ω ≤ (qLeft E).p (E.left ω) := by
  classical
  rw [qLeft_apply]
  unfold Probability.FDist.probNNReal
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum
    (f := fun ω' => if E.left ω' = E.left ω then E.q.p ω' else 0)
    (fun _ω' _ => zero_le) (Finset.mem_univ ω))
  simp

/-! ## Conditioning on an endpoint -/

/-- The edge law conditioned on Bob's question being `y`.  At a `y` of mass `0` — a vertex no edge
touches — there is no conditional law and the unconditioned law is returned; see the module
docstring. -/
def condOnRight [DecidableEq Y] (E : EGame Ω X Y A B) (y : Y) :
    Probability.FDist Ω :=
  if h : E.q.probNNReal (fun ω => E.right ω = y) = 0 then E.q
  else E.q.cond (fun ω => E.right ω = y) h

/-- The edge law conditioned on Alice's question being `x`.  At an `x` of mass `0` the
unconditioned law is returned, as for `condOnRight`. -/
def condOnLeft [DecidableEq X] (E : EGame Ω X Y A B) (x : X) :
    Probability.FDist Ω :=
  if h : E.q.probNNReal (fun ω => E.left ω = x) = 0 then E.q
  else E.q.cond (fun ω => E.left ω = x) h

theorem condOnRight_of_ne_zero [DecidableEq Y] (E : EGame Ω X Y A B) {y : Y}
    (h : E.q.probNNReal (fun ω => E.right ω = y) ≠ 0) :
    condOnRight E y = E.q.cond (fun ω => E.right ω = y) h := by
  rw [condOnRight, dite_eq_right h]

theorem condOnLeft_of_ne_zero [DecidableEq X] (E : EGame Ω X Y A B) {x : X}
    (h : E.q.probNNReal (fun ω => E.left ω = x) ≠ 0) :
    condOnLeft E x = E.q.cond (fun ω => E.left ω = x) h := by
  rw [condOnLeft, dite_eq_right h]

theorem condOnRight_apply_of_ne_zero [DecidableEq Y] (E : EGame Ω X Y A B) {y : Y}
    (h : E.q.probNNReal (fun ω => E.right ω = y) ≠ 0) (ω : Ω) :
    (condOnRight E y).p ω =
      if E.right ω = y then E.q.p ω / (qRight E).p y else 0 := by
  classical
  rw [condOnRight_of_ne_zero E h, qRight_apply]
  by_cases hω : E.right ω = y
  · rw [Probability.FDist.cond_apply_of_mem _ _ h hω, ite_eq_left hω]
  · rw [Probability.FDist.cond_apply_of_not_mem _ _ h hω, ite_eq_right hω]

/-- **Disintegration.**  Drawing Bob's question from its marginal and then drawing the edge from
the conditional law at that question reproduces the edge law.  This is the identity a two-step
"pick a vertex, then pick an incident edge" sampler needs to be faithful. -/
theorem bind_condOnRight [DecidableEq Y] (E : EGame Ω X Y A B) :
    (qRight E).bind (condOnRight E) = E.q := by
  classical
  apply Probability.FDist.ext
  intro ω
  rw [Probability.FDist.bind_apply]
  have hzero : ∀ y : Y, y ≠ E.right ω →
      (qRight E).p y * (condOnRight E y).p ω = 0 := by
    intro y hy
    by_cases h : E.q.probNNReal (fun ω' => E.right ω' = y) = 0
    · rw [qRight_apply, h, zero_mul]
    · rw [condOnRight_apply_of_ne_zero E h, ite_eq_right (Ne.symm hy), mul_zero]
  have hsum : (∑ y : Y, (qRight E).p y * (condOnRight E y).p ω)
      = (qRight E).p (E.right ω) * (condOnRight E (E.right ω)).p ω :=
    Finset.sum_eq_single_of_mem (E.right ω) (Finset.mem_univ _)
      (fun y _hy hne => hzero y hne)
  rw [hsum]
  by_cases h : E.q.probNNReal (fun ω' => E.right ω' = E.right ω) = 0
  · -- a zero-mass endpoint: the edge itself then has mass zero
    have hle : E.q.p ω ≤ (qRight E).p (E.right ω) := le_qRight_apply E ω
    have hz : (qRight E).p (E.right ω) = 0 := by rw [qRight_apply]; exact h
    rw [hz, zero_mul]
    exact (le_antisymm (hz ▸ hle) zero_le).symm
  · have hne : (qRight E).p (E.right ω) ≠ 0 := by
      rw [qRight_apply]; exact h
    rw [condOnRight_apply_of_ne_zero E h, ite_eq_left rfl]
    field_simp

/-- **Conditioning on an endpoint, at the level of acceptance probabilities.**  The win
probability of a strategy is the average, over Bob's question, of its win probability on the
conditional edge law. -/
theorem winProb_eq_sum_condOnRight [DecidableEq Y] (E : EGame Ω X Y A B)
    (σ : Strategy X Y A B) :
    E.winProb σ =
      ∑ y : Y, ((qRight E).p y : ℝ) *
        (condOnRight E y).prob fun ω => E.accept ω (σ.1 (E.left ω)) (σ.2 (E.right ω)) := by
  classical
  unfold EGame.winProb
  rw [← bind_condOnRight E]
  exact Probability.FDist.prob_bind _ _ _

end

end Games
