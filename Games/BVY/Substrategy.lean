import Games.General.Robust

/-!
# Classical substrategies

This file defines classical substrategies (Definition 2.1 of Bavarian–Vidick–Yuen, *Parallel
repetition via fortification: analytic view and the quantum case*, arXiv:1603.05349) and the value
of a game against a substrategy pair (Definition 2.2).  Quantum substrategies are not formalized.

A *substrategy* is a partial randomized strategy: `w x a ∈ [0, 1]` is the weight Alice puts on
answering `a` to `x`, and the total weight `mass x = ∑ a, w x a` is allowed to be **less than
1**: Alice may abstain.  A substrategy with `mass x = 1` everywhere is an ordinary randomized
strategy.

Substrategies replace the *subgames* of Moshkovitz and of Bhangale–Saptharishi–Varma–Venkat: the
indicator substrategy of a rectangle `S × T` together with a strategy on that rectangle recovers
the subgame exactly, up to the scaling factor `μ(S × T)`.  This identity, from the proof of
Claim 3.2 of the paper, is `valSub_indicator` together with `massSub_indicator` below; it is used
to compare the analytic and combinatorial notions of fortification in `Games.BVY.Fortified`.

## References

* [BVY] M. Bavarian, T. Vidick, H. Yuen, *Parallel repetition via fortification: analytic view
  and the quantum case*, arXiv:1603.05349.
-/

namespace Games.BVY

open Games
open scoped BigOperators
open Probability

noncomputable section

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- A **classical substrategy**: nonnegative answer weights totalling at most one per question. -/
structure Substrategy (X A : Type*) [Fintype X] [Fintype A] where
  /-- The weight placed on answer `a` at question `x`. -/
  w : X → A → ℝ
  nonneg : ∀ x a, 0 ≤ w x a
  mass_le_one : ∀ x, ∑ a, w x a ≤ 1

namespace Substrategy

/-- The total weight a substrategy places at a question — its "largeness" at that point. -/
def mass (f : Substrategy X A) (x : X) : ℝ := ∑ a, f.w x a

theorem mass_nonneg (f : Substrategy X A) (x : X) : 0 ≤ f.mass x :=
  Finset.sum_nonneg fun a _ => f.nonneg x a

theorem mass_le_one' (f : Substrategy X A) (x : X) : f.mass x ≤ 1 := f.mass_le_one x

end Substrategy

section Indicator

variable [DecidableEq X] [DecidableEq A]

/-- The indicator substrategy of a set of questions `S` together with a deterministic strategy
`p` on it: weight one on `p x` when `x ∈ S`, and no weight at all otherwise. -/
def indicatorSub (S : Finset X) (p : X → A) : Substrategy X A where
  w := fun x a => (if x ∈ S then (1 : ℝ) else 0) * (if p x = a then (1 : ℝ) else 0)
  nonneg := by
    intro x a
    by_cases hx : x ∈ S <;> by_cases ha : p x = a <;> simp [hx, ha]
  mass_le_one := by
    intro x
    rw [← Finset.mul_sum, Finset.sum_ite_eq]
    by_cases hx : x ∈ S <;> simp [hx]

@[simp]
theorem indicatorSub_w (S : Finset X) (p : X → A) (x : X) (a : A) :
    (indicatorSub S p).w x a =
      (if x ∈ S then (1 : ℝ) else 0) * (if p x = a then (1 : ℝ) else 0) := rfl

@[simp]
theorem indicatorSub_mass (S : Finset X) (p : X → A) (x : X) :
    (indicatorSub S p).mass x = if x ∈ S then 1 else 0 := by
  unfold Substrategy.mass
  simp only [indicatorSub_w]
  rw [← Finset.mul_sum, Finset.sum_ite_eq]
  by_cases hx : x ∈ S <;> simp [hx]

end Indicator

/-! ## The value of a game against a substrategy pair -/

variable (G : Game X Y A B)

/-- Decidability of acceptance is supplied classically, as elsewhere in the game model. -/
instance acceptDecidable (x : X) (y : Y) (a : A) (b : B) : Decidable (G.accept x y a b) := by
  classical
  exact Classical.propDecidable _

/-- **The value of `G` against a substrategy pair** (Definition 2.2 of [BVY]):

`val(G, f, g) = E_{(x,y) ∼ μ} ∑_{a,b} V(a,b|x,y) · f(x,a) · g(y,b)`. -/
def valSub (f : Substrategy X A) (g : Substrategy Y B) : ℝ :=
  ∑ z : X × Y, (G.q.p z : ℝ) *
    ∑ a : A, ∑ b : B, (if G.accept z.1 z.2 a b then f.w z.1 a * g.w z.2 b else 0)

/-- **The mass of a substrategy pair**: `E_{(x,y) ∼ μ} f(x) · g(y)`.  For the indicator
substrategy of a rectangle this is the rectangle's edge mass; the paper uses it throughout as the
measure of a substrategy's size. -/
def massSub (f : Substrategy X A) (g : Substrategy Y B) : ℝ :=
  ∑ z : X × Y, (G.q.p z : ℝ) * (f.mass z.1 * g.mass z.2)

theorem valSub_nonneg (f : Substrategy X A) (g : Substrategy Y B) : 0 ≤ valSub G f g := by
  classical
  refine Finset.sum_nonneg fun z _ => mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  by_cases h : G.accept z.1 z.2 a b
  · simp only [ite_eq_left h]
    exact mul_nonneg (f.nonneg _ _) (g.nonneg _ _)
  · simp [h]

theorem massSub_nonneg (f : Substrategy X A) (g : Substrategy Y B) : 0 ≤ massSub G f g :=
  Finset.sum_nonneg fun z _ =>
    mul_nonneg (by positivity) (mul_nonneg (f.mass_nonneg _) (g.mass_nonneg _))

/-! ## Indicator substrategies recover subgames

The identity `val(G, f_{S,p}, g_{T,q}) = val(G|_{S×T}, p, q) · μ(S × T)` from the proof of Claim 3.2
of [BVY] is proved in two halves: the value against the indicator pair is the *joint* mass of
"the questions land in the rectangle and the provers win", and the mass of the indicator pair is
exactly `μ(S × T)`. -/

variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

/-- The mass of an indicator substrategy pair is the edge mass of its rectangle. -/
theorem massSub_indicator (S : Finset X) (T : Finset Y) (p : X → A) (q : Y → B) :
    massSub G (indicatorSub S p) (indicatorSub T q) = G.rectMass S T := by
  classical
  unfold massSub Game.rectMass FDist.prob FDist.probNNReal
  push_cast
  refine Finset.sum_congr rfl ?_
  intro z _hz
  by_cases hz1 : z.1 ∈ S
  · by_cases hz2 : z.2 ∈ T
    · simp [hz1, hz2, Game.rectEvent]
    · simp [hz1, hz2, Game.rectEvent]
  · simp [hz1, Game.rectEvent]

/-- The value of `G` against an indicator substrategy pair is the joint mass of "the questions
land in the rectangle **and** the provers win". -/
theorem valSub_indicator (S : Finset X) (T : Finset Y) (σ : Strategy X Y A B) :
    valSub G (indicatorSub S σ.1) (indicatorSub T σ.2) =
      G.q.prob (fun z => Game.rectEvent S T z ∧ G.wins z.1 z.2 (σ.1 z.1) (σ.2 z.2)) := by
  classical
  unfold valSub FDist.prob FDist.probNNReal
  push_cast
  refine Finset.sum_congr rfl ?_
  intro z _hz
  have hterm : ∀ a : A, ∀ b : B,
      (if G.accept z.1 z.2 a b then
          (indicatorSub S σ.1).w z.1 a * (indicatorSub T σ.2).w z.2 b else 0) =
        ((if z.1 ∈ S then (1 : ℝ) else 0) * (if z.2 ∈ T then (1 : ℝ) else 0)) *
          ((if σ.1 z.1 = a then (1 : ℝ) else 0) * (if σ.2 z.2 = b then (1 : ℝ) else 0) *
            (if G.accept z.1 z.2 a b then (1 : ℝ) else 0)) := by
    intro a b
    by_cases hz1 : z.1 ∈ S <;> by_cases hz2 : z.2 ∈ T <;>
      by_cases ha : σ.1 z.1 = a <;> by_cases hb : σ.2 z.2 = b <;>
        by_cases hacc : G.accept z.1 z.2 a b <;>
          simp [indicatorSub, hz1, hz2, ha, hb, hacc]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hterm a b))]
  simp only [← Finset.mul_sum]
  have hinner :
      (∑ a : A, ∑ b : B,
          (if σ.1 z.1 = a then (1 : ℝ) else 0) * (if σ.2 z.2 = b then (1 : ℝ) else 0) *
            (if G.accept z.1 z.2 a b then (1 : ℝ) else 0)) =
        (if G.accept z.1 z.2 (σ.1 z.1) (σ.2 z.2) then (1 : ℝ) else 0) := by
    have hb : ∀ a : A,
        (∑ b : B, (if σ.1 z.1 = a then (1 : ℝ) else 0) * (if σ.2 z.2 = b then (1 : ℝ) else 0) *
            (if G.accept z.1 z.2 a b then (1 : ℝ) else 0)) =
          (if σ.1 z.1 = a then (1 : ℝ) else 0) *
            (if G.accept z.1 z.2 a (σ.2 z.2) then (1 : ℝ) else 0) := by
      intro a
      rw [show (∑ b : B, (if σ.1 z.1 = a then (1 : ℝ) else 0) *
            (if σ.2 z.2 = b then (1 : ℝ) else 0) *
              (if G.accept z.1 z.2 a b then (1 : ℝ) else 0)) =
          ∑ b : B, (if σ.2 z.2 = b then
            (if σ.1 z.1 = a then (1 : ℝ) else 0) *
              (if G.accept z.1 z.2 a b then (1 : ℝ) else 0) else 0) from ?_]
      · rw [Finset.sum_ite_eq]
        simp
      · refine Finset.sum_congr rfl ?_
        intro b _hb
        by_cases hb2 : σ.2 z.2 = b <;> simp [hb2]
    rw [Finset.sum_congr rfl (fun a _ => hb a)]
    rw [show (∑ a : A, (if σ.1 z.1 = a then (1 : ℝ) else 0) *
          (if G.accept z.1 z.2 a (σ.2 z.2) then (1 : ℝ) else 0)) =
        ∑ a : A, (if σ.1 z.1 = a then
          (if G.accept z.1 z.2 a (σ.2 z.2) then (1 : ℝ) else 0) else 0) from ?_]
    · rw [Finset.sum_ite_eq]
      simp
    · refine Finset.sum_congr rfl ?_
      intro a _ha
      by_cases ha2 : σ.1 z.1 = a <;> simp [ha2]
  rw [hinner]
  by_cases hz1 : z.1 ∈ S
  · by_cases hz2 : z.2 ∈ T
    · by_cases hacc : G.accept z.1 z.2 (σ.1 z.1) (σ.2 z.2) <;>
        simp [hz1, hz2, hacc, Game.rectEvent, Game.wins]
    · simp [hz1, hz2, Game.rectEvent]
  · simp [hz1, Game.rectEvent]

end

end Games.BVY
