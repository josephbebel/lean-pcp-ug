import Games.BVY.Biregular

/-!
# Biregularization of an arbitrary game

This file proves Lemma 2.8 (biregularization lemma) of Bavarian–Vidick–Yuen, *Parallel repetition
via fortification: analytic view and the quantum case* (arXiv:1603.05349), following the "general
case" paragraph of its Appendix A. Only the classical value is treated.

`biregular_graphical` (in `Games.BVY.Biregular`) proves the graphical case, Lemma 2.10, which is
exact.  The general case is obtained by first approximating an arbitrary game by a graphical one:

> Fix an integer `q`.  Replace `μ(x, y)` by `⌊q·μ(x,y)⌋/q`, and put the excess probability on a
> fresh question pair `(x_nul, y_nul)` carrying an always-winnable predicate.  The result `G̃` is a
> graphical game with `q` (possibly parallel) edges, and `val(G) ≤ val(G̃) ≤ val(G) + τ` as soon as
> `|X|·|Y| ≤ τ·q`.

Composing with `biregular_graphical` gives the general biregularization lemma
(`biregular_general`, `exists_biregularization`): `biregOf G q` is bi-regular, has both question
sets of size exactly `q`, keeps the answer alphabets, and its value lies in
`[val(G), val(G) + τ]`.

## The edge type

The `q` edges are given explicitly: `edgeCount` parallel edges over each pair `z : X × Y`, plus
`excess` edges over the null pair.  So

`TEdge μ q = (Σ z : X × Y, Fin (edgeCount μ q z)) ⊕ Fin (excess μ q)`,

whose cardinality is exactly `q`.  The null pair lives in `Option X × Option Y`; the acceptance
predicate is extended by `True` there, which is the paper's "arbitrary winnable predicate".

## Degenerate cases

* `q = 0` cannot occur: a `Game X Y A B` has a law `G.q : FDist (X × Y)`, so `X × Y` is nonempty
  (`nonempty_of_fdist`), hence `1 ≤ |X|·|Y| ≤ τ·q`.  The `NeZero q` binder is needed for
  `FDist.uniform (TEdge …)` to typecheck; by the same inequality it is implied by the hypothesis
  `|X|·|Y| ≤ τ·q`, which also forces `τ > 0`.
* If the law already lies on the `1/q` grid, then `excess = 0` and `TEdge` still has `q`
  elements, because the rounded masses already sum to `1`.  The null pair then has probability
  `0`, so `G̃` is `G` with an unreachable extra question.

## References

* [BVY] M. Bavarian, T. Vidick, H. Yuen, *Parallel repetition via fortification: analytic view
  and the quantum case*, arXiv:1603.05349.
-/

namespace Games.BVY

open Games Games.Fortification
open scoped BigOperators
open Probability

noncomputable section

section General

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-! ## Preliminaries on finite laws -/

/-- A finite distribution lives on a nonempty type.  In particular the question set of a game is
never empty, which is what rules out the degenerate `q = 0`. -/
theorem nonempty_of_fdist {α : Type*} [Fintype α] (μ : FDist α) : Nonempty α := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hm := μ.mass_one
  simp [Finset.univ_eq_empty] at hm

/-! ## Rounding the question law down to the `1/q` grid -/

/-- The number of parallel edges the rounding assigns to the question pair `z`: the paper's
`⌊q·μ(x,y)⌋`. -/
def edgeCount (μ : FDist (X × Y)) (q : ℕ) (z : X × Y) : ℕ :=
  ⌊(q : ℝ) * ((μ.p z : NNReal) : ℝ)⌋₊

/-- Rounding down: the rounded mass never exceeds the true one. -/
theorem edgeCount_le_mul (μ : FDist (X × Y)) (q : ℕ) (z : X × Y) :
    ((edgeCount μ q z : ℕ) : ℝ) ≤ (q : ℝ) * ((μ.p z : NNReal) : ℝ) :=
  Nat.floor_le (by positivity)

/-- Rounding down loses less than `1/q` of mass per question pair. -/
theorem lt_edgeCount_add_one (μ : FDist (X × Y)) (q : ℕ) (z : X × Y) :
    (q : ℝ) * ((μ.p z : NNReal) : ℝ) < ((edgeCount μ q z : ℕ) : ℝ) + 1 :=
  Nat.lt_floor_add_one _

/-- The rounded masses use at most `q` edges in total. -/
theorem sum_edgeCount_le (μ : FDist (X × Y)) (q : ℕ) :
    (∑ z : X × Y, edgeCount μ q z) ≤ q := by
  have hreal : (∑ z : X × Y, ((edgeCount μ q z : ℕ) : ℝ)) ≤ (q : ℝ) := by
    calc (∑ z : X × Y, ((edgeCount μ q z : ℕ) : ℝ))
        ≤ ∑ z : X × Y, (q : ℝ) * ((μ.p z : NNReal) : ℝ) :=
          Finset.sum_le_sum fun z _ => edgeCount_le_mul μ q z
      _ = (q : ℝ) * ∑ z : X × Y, ((μ.p z : NNReal) : ℝ) := by rw [Finset.mul_sum]
      _ = (q : ℝ) := by rw [sum_coe_p, mul_one]
  have : ((∑ z : X × Y, edgeCount μ q z : ℕ) : ℝ) ≤ (q : ℝ) := by
    rw [Nat.cast_sum]; exact hreal
  exact_mod_cast this

/-- The number of edges left over for the null question pair. -/
def excess (μ : FDist (X × Y)) (q : ℕ) : ℕ :=
  q - ∑ z : X × Y, edgeCount μ q z

/-- The rounded masses together with the excess account for all `q` edges. -/
theorem sum_edgeCount_add_excess (μ : FDist (X × Y)) (q : ℕ) :
    (∑ z : X × Y, edgeCount μ q z) + excess μ q = q :=
  Nat.add_sub_cancel' (sum_edgeCount_le μ q)

/-! ## The edge type of the rounded game -/

/-- **The edge type**: `⌊q·μ(z)⌋` parallel edges over each question pair `z`, and `excess` edges
over the null pair.  Parallel edges are needed here; the abstract edge type of `IsGraphical`
allows them. -/
abbrev TEdge (μ : FDist (X × Y)) (q : ℕ) : Type _ :=
  (Σ z : X × Y, Fin (edgeCount μ q z)) ⊕ Fin (excess μ q)

/-- The rounded game has exactly `q` edges. -/
@[simp] theorem card_TEdge (μ : FDist (X × Y)) (q : ℕ) :
    Fintype.card (TEdge μ q) = q := by
  rw [Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact sum_edgeCount_add_excess μ q

instance instNonemptyTEdge (μ : FDist (X × Y)) (q : ℕ) [NeZero q] : Nonempty (TEdge μ q) :=
  Fintype.card_pos_iff.mp (by rw [card_TEdge]; exact Nat.pos_of_ne_zero (NeZero.ne q))

/-- Alice's endpoint map: an edge over `z` sits at `some z.1`, an excess edge at the null
question. -/
def tex (μ : FDist (X × Y)) (q : ℕ) : TEdge μ q → Option X :=
  Sum.elim (fun s => some s.1.1) (fun _ => none)

/-- Bob's endpoint map. -/
def tey (μ : FDist (X × Y)) (q : ℕ) : TEdge μ q → Option Y :=
  Sum.elim (fun s => some s.1.2) (fun _ => none)

@[simp] theorem tex_inl (μ : FDist (X × Y)) (q : ℕ) (s : Σ z : X × Y, Fin (edgeCount μ q z)) :
    tex μ q (Sum.inl s) = some s.1.1 := rfl

@[simp] theorem tex_inr (μ : FDist (X × Y)) (q : ℕ) (i : Fin (excess μ q)) :
    tex μ q (Sum.inr i) = none := rfl

@[simp] theorem tey_inl (μ : FDist (X × Y)) (q : ℕ) (s : Σ z : X × Y, Fin (edgeCount μ q z)) :
    tey μ q (Sum.inl s) = some s.1.2 := rfl

@[simp] theorem tey_inr (μ : FDist (X × Y)) (q : ℕ) (i : Fin (excess μ q)) :
    tey μ q (Sum.inr i) = none := rfl

/-! ## The rounded game -/

/-- **The rounded game `G̃`.**  Questions are a uniformly random one of the `q` edges; the
acceptance predicate is `G`'s on pairs of ordinary questions and `True` (always winnable) as soon
as one of the two questions is the null one. -/
def tildeGame (G : Game X Y A B) (q : ℕ) [NeZero q] : Game (Option X) (Option Y) A B where
  q := (FDist.uniform (TEdge G.q q)).map (fun e => (tex G.q q e, tey G.q q e))
  accept := fun x' y' a b =>
    x'.elim True (fun x => y'.elim True (fun y => G.accept x y a b))

/-- `G̃` is a graphical game on `TEdge`, by construction. -/
theorem isGraphical_tildeGame (G : Game X Y A B) (q : ℕ) [NeZero q] :
    IsGraphical (tildeGame G q) (tex G.q q) (tey G.q q) := rfl

@[simp] theorem tildeGame_accept_some (G : Game X Y A B) (q : ℕ) [NeZero q]
    (x : X) (y : Y) (a : A) (b : B) :
    (tildeGame G q).accept (some x) (some y) a b ↔ G.accept x y a b := Iff.rfl

@[simp] theorem tildeGame_accept_none_left (G : Game X Y A B) (q : ℕ) [NeZero q]
    (y' : Option Y) (a : A) (b : B) :
    (tildeGame G q).accept none y' a b := trivial

@[simp] theorem tildeGame_accept_none_right (G : Game X Y A B) (q : ℕ) [NeZero q]
    (x : X) (a : A) (b : B) :
    (tildeGame G q).accept (some x) none a b := trivial

/-! ## The excess mass -/

/-- The excess mass is exactly the total mass lost to rounding. -/
theorem excess_div_eq (μ : FDist (X × Y)) (q : ℕ) [NeZero q] :
    ((excess μ q : ℕ) : ℝ) / (q : ℝ) =
      ∑ z : X × Y, (((μ.p z : NNReal) : ℝ) - ((edgeCount μ q z : ℕ) : ℝ) / (q : ℝ)) := by
  have hq : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hcast : ((excess μ q : ℕ) : ℝ) =
      (q : ℝ) - ((∑ z : X × Y, edgeCount μ q z : ℕ) : ℝ) := by
    unfold excess
    rw [Nat.cast_sub (sum_edgeCount_le μ q)]
  rw [Finset.sum_sub_distrib, sum_coe_p, hcast, ← Finset.sum_div, Nat.cast_sum]
  field_simp

/-- Each question pair loses less than `1/q`. -/
theorem sub_edgeCount_div_le (μ : FDist (X × Y)) (q : ℕ) [NeZero q] (z : X × Y) :
    ((μ.p z : NNReal) : ℝ) - ((edgeCount μ q z : ℕ) : ℝ) / (q : ℝ) ≤ 1 / (q : ℝ) := by
  have hq : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hq]
  have := lt_edgeCount_add_one μ q z
  nlinarith [this]

/-- The rounded mass is at most the true mass. -/
theorem edgeCount_div_le (μ : FDist (X × Y)) (q : ℕ) [NeZero q] (z : X × Y) :
    ((edgeCount μ q z : ℕ) : ℝ) / (q : ℝ) ≤ ((μ.p z : NNReal) : ℝ) := by
  have hq : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [div_le_iff₀ hq]
  have := edgeCount_le_mul μ q z
  nlinarith [this]

/-- **The excess mass is at most `|X|·|Y|/q`**, hence at most `τ` once `|X|·|Y| ≤ τ·q`. -/
theorem excess_div_le (μ : FDist (X × Y)) (q : ℕ) [NeZero q] :
    ((excess μ q : ℕ) : ℝ) / (q : ℝ) ≤
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (q : ℝ) := by
  rw [excess_div_eq μ q]
  calc (∑ z : X × Y, (((μ.p z : NNReal) : ℝ) - ((edgeCount μ q z : ℕ) : ℝ) / (q : ℝ)))
      ≤ ∑ _z : X × Y, 1 / (q : ℝ) :=
        Finset.sum_le_sum fun z _ => sub_edgeCount_div_le μ q z
    _ = ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (q : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod]
        push_cast
        ring

variable [DecidableEq X] [DecidableEq Y]

/-- Any bilinear quantity of `G̃` splits into the rounded part over pairs of ordinary questions and
one term for the null pair. -/
theorem sum_tildeGame (G : Game X Y A B) (q : ℕ) [NeZero q] (W : Option X → Option Y → ℝ) :
    (∑ z : Option X × Option Y, (((tildeGame G q).q.p z : NNReal) : ℝ) * W z.1 z.2) =
      (∑ z : X × Y, ((edgeCount G.q q z : ℕ) : ℝ) / (q : ℝ) * W (some z.1) (some z.2))
        + ((excess G.q q : ℕ) : ℝ) / (q : ℝ) * W none none := by
  classical
  rw [sum_graphical (isGraphical_tildeGame G q) W, card_TEdge]
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [tex_inl, tey_inl]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · simp only [tex_inr, tey_inr]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- **The rounded law is the paper's `μ̃(x,y) = ⌊q·μ(x,y)⌋/q`** on pairs of ordinary questions. -/
theorem tildeGame_q_some (G : Game X Y A B) (q : ℕ) [NeZero q] (x : X) (y : Y) :
    ((((tildeGame G q).q.p (some x, some y) : NNReal)) : ℝ) =
      ((edgeCount G.q q (x, y) : ℕ) : ℝ) / (q : ℝ) := by
  classical
  have h := sum_tildeGame G q
    (fun x' y' => if (x', y') = ((some x : Option X), (some y : Option Y)) then (1 : ℝ) else 0)
  simp only [Prod.mk.injEq, Option.some.injEq] at h
  rw [show (∑ z : Option X × Option Y, (((tildeGame G q).q.p z : NNReal) : ℝ) *
        (if z.1 = some x ∧ z.2 = some y then (1 : ℝ) else 0)) =
      ∑ z : Option X × Option Y,
        (if z = (some x, some y) then (((tildeGame G q).q.p z : NNReal) : ℝ) else 0) from
    Finset.sum_congr rfl fun z _ => by
      by_cases hz : z = (some x, some y)
      · subst hz; simp
      · rw [ite_eq_right hz, ite_eq_right (by simpa [Prod.ext_iff] using hz), mul_zero]] at h
  rw [Finset.sum_ite_eq' (Finset.univ : Finset (Option X × Option Y)) (some x, some y)
    fun z => (((tildeGame G q).q.p z : NNReal) : ℝ)] at h
  rw [ite_eq_left (Finset.mem_univ _)] at h
  rw [h]
  rw [show (∑ z : X × Y, ((edgeCount G.q q z : ℕ) : ℝ) / (q : ℝ) *
        (if z.1 = x ∧ z.2 = y then (1 : ℝ) else 0)) =
      ∑ z : X × Y, (if z = (x, y) then ((edgeCount G.q q z : ℕ) : ℝ) / (q : ℝ) else 0) from
    Finset.sum_congr rfl fun z _ => by
      by_cases hz : z = (x, y)
      · subst hz; simp
      · rw [ite_eq_right hz, ite_eq_right (by simpa [Prod.ext_iff] using hz), mul_zero]]
  rw [Finset.sum_ite_eq' (Finset.univ : Finset (X × Y)) (x, y)
    fun z => ((edgeCount G.q q z : ℕ) : ℝ) / (q : ℝ)]
  simp

/-- **The fresh question pair carries exactly the rounded-off excess**, `(q − ∑⌊qμ⌋)/q`. -/
theorem tildeGame_q_none (G : Game X Y A B) (q : ℕ) [NeZero q] :
    ((((tildeGame G q).q.p (none, none) : NNReal)) : ℝ) =
      ((excess G.q q : ℕ) : ℝ) / (q : ℝ) := by
  classical
  have h := sum_tildeGame G q
    (fun x' y' => if (x', y') = ((none : Option X), (none : Option Y)) then (1 : ℝ) else 0)
  rw [show (∑ z : Option X × Option Y, (((tildeGame G q).q.p z : NNReal) : ℝ) *
        (if (z.1, z.2) = ((none : Option X), (none : Option Y)) then (1 : ℝ) else 0)) =
      ∑ z : Option X × Option Y,
        (if z = (none, none) then (((tildeGame G q).q.p z : NNReal) : ℝ) else 0) from
    Finset.sum_congr rfl fun z _ => by
      by_cases hz : z = (none, none)
      · subst hz; simp
      · rw [ite_eq_right hz, ite_eq_right (by simpa [Prod.ext_iff] using hz), mul_zero]] at h
  rw [Finset.sum_ite_eq' (Finset.univ : Finset (Option X × Option Y)) (none, none)
    fun z => (((tildeGame G q).q.p z : NNReal) : ℝ)] at h
  rw [ite_eq_left (Finset.mem_univ _)] at h
  rw [h]
  simp


/-! ## Values -/

/-- The win probability of `G̃`, split as in `sum_tildeGame`.  The null pair always wins, so it
contributes its full mass. -/
theorem winProb_tildeGame (G : Game X Y A B) (q : ℕ) [NeZero q]
    (σ' : Strategy (Option X) (Option Y) A B) :
    (tildeGame G q).winProb σ' =
      (∑ z : X × Y, ((edgeCount G.q q z : ℕ) : ℝ) / (q : ℝ) *
          (if G.accept z.1 z.2 (σ'.1 (some z.1)) (σ'.2 (some z.2)) then (1 : ℝ) else 0))
        + ((excess G.q q : ℕ) : ℝ) / (q : ℝ) := by
  classical
  rw [winProb_eq_sum]
  rw [sum_tildeGame G q
    (fun x' y' => if (tildeGame G q).accept x' y' (σ'.1 x') (σ'.2 y') then (1 : ℝ) else 0)]
  -- The ordinary pairs match definitionally; the null pair is always won.
  congr 1
  simp only [tildeGame_accept_none_left, ite_true, mul_one]

/-- The extension of a strategy for `G` to `G̃`: answer arbitrarily at the null question. -/
def liftStrat [Nonempty A] [Nonempty B] (σ : Strategy X Y A B) :
    Strategy (Option X) (Option Y) A B :=
  (fun x' => x'.elim (Classical.arbitrary A) σ.1,
    fun y' => y'.elim (Classical.arbitrary B) σ.2)

/-- The restriction of a strategy for `G̃` to `G`. -/
def restrictStrat (σ' : Strategy (Option X) (Option Y) A B) : Strategy X Y A B :=
  (fun x => σ'.1 (some x), fun y => σ'.2 (some y))

/-- **Rounding only helps**: a strategy scores at least as much in `G̃` as in `G`, because the mass
rounded away is redirected to a pair that is always won. -/
theorem winProb_le_winProb_tildeGame [Nonempty A] [Nonempty B]
    (G : Game X Y A B) (q : ℕ) [NeZero q] (σ : Strategy X Y A B) :
    G.winProb σ ≤ (tildeGame G q).winProb (liftStrat σ) := by
  classical
  set w : X × Y → ℝ :=
    fun z => if G.accept z.1 z.2 (σ.1 z.1) (σ.2 z.2) then (1 : ℝ) else 0 with hw
  have hw0 : ∀ z, 0 ≤ w z := fun z => by rw [hw]; dsimp only; split <;> norm_num
  have hw1 : ∀ z, w z ≤ 1 := fun z => by rw [hw]; dsimp only; split <;> norm_num
  rw [winProb_tildeGame G q (liftStrat σ), winProb_eq_sum G σ]
  have hlhs : (∑ z : X × Y, ((G.q.p z : NNReal) : ℝ) * w z) =
      (∑ z : X × Y, ((edgeCount G.q q z : ℕ) : ℝ) / (q : ℝ) * w z)
        + ∑ z : X × Y, (((G.q.p z : NNReal) : ℝ)
            - ((edgeCount G.q q z : ℕ) : ℝ) / (q : ℝ)) * w z := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  have hgap : (∑ z : X × Y, (((G.q.p z : NNReal) : ℝ)
      - ((edgeCount G.q q z : ℕ) : ℝ) / (q : ℝ)) * w z)
      ≤ ((excess G.q q : ℕ) : ℝ) / (q : ℝ) := by
    rw [excess_div_eq G.q q]
    refine Finset.sum_le_sum fun z _ => ?_
    have hz : 0 ≤ ((G.q.p z : NNReal) : ℝ) - ((edgeCount G.q q z : ℕ) : ℝ) / (q : ℝ) := by
      have := edgeCount_div_le G.q q z
      linarith
    nlinarith [hw1 z, hz]
  have hsame : (∑ z : X × Y, ((edgeCount G.q q z : ℕ) : ℝ) / (q : ℝ) * w z) =
      ∑ z : X × Y, ((edgeCount G.q q z : ℕ) : ℝ) / (q : ℝ) *
        (if G.accept z.1 z.2 ((liftStrat σ).1 (some z.1)) ((liftStrat σ).2 (some z.2)) then
          (1 : ℝ) else 0) := rfl
  rw [hlhs, ← hsame]
  linarith [hgap]

/-- **Rounding costs at most the excess**: a strategy for `G̃` restricts to one for `G` losing at
most the null pair's mass. -/
theorem winProb_tildeGame_le [Nonempty A] [Nonempty B]
    (G : Game X Y A B) (q : ℕ) [NeZero q] (σ' : Strategy (Option X) (Option Y) A B) :
    (tildeGame G q).winProb σ' ≤
      G.winProb (restrictStrat σ') + ((excess G.q q : ℕ) : ℝ) / (q : ℝ) := by
  classical
  set w : X × Y → ℝ :=
    fun z => if G.accept z.1 z.2 (σ'.1 (some z.1)) (σ'.2 (some z.2)) then (1 : ℝ) else 0 with hw
  have hw0 : ∀ z, 0 ≤ w z := fun z => by rw [hw]; dsimp only; split <;> norm_num
  rw [winProb_tildeGame G q σ']
  have hres : G.winProb (restrictStrat σ') = ∑ z : X × Y, ((G.q.p z : NNReal) : ℝ) * w z :=
    winProb_eq_sum G (restrictStrat σ')
  rw [hres]
  have hmain : (∑ z : X × Y, ((edgeCount G.q q z : ℕ) : ℝ) / (q : ℝ) * w z)
      ≤ ∑ z : X × Y, ((G.q.p z : NNReal) : ℝ) * w z := by
    refine Finset.sum_le_sum fun z _ => ?_
    exact mul_le_mul_of_nonneg_right (edgeCount_div_le G.q q z) (hw0 z)
  linarith [hmain]

/-- **`val(G) ≤ val(G̃)`.** -/
theorem value_le_value_tildeGame [Nonempty A] [Nonempty B]
    (G : Game X Y A B) (q : ℕ) [NeZero q] :
    G.value ≤ (tildeGame G q).value := by
  refine Game.value_le_of_forall_strategy _ fun σ => ?_
  exact le_trans (winProb_le_winProb_tildeGame G q σ)
    (Game.strategyValue_le_value _ (liftStrat σ))

/-- **`val(G̃) ≤ val(G) + excess`.** -/
theorem value_tildeGame_le [Nonempty A] [Nonempty B]
    (G : Game X Y A B) (q : ℕ) [NeZero q] :
    (tildeGame G q).value ≤ G.value + ((excess G.q q : ℕ) : ℝ) / (q : ℝ) := by
  refine Game.value_le_of_forall_strategy _ fun σ' => ?_
  refine le_trans (winProb_tildeGame_le G q σ') ?_
  have := Game.strategyValue_le_value G (restrictStrat σ')
  linarith

/-! ## The biregularization of an arbitrary game -/

/-- **The biregularization of an arbitrary game**: round the question law to the `1/q` grid, then
biregularize the resulting graphical game.  Both question sets are the `q`-element edge type. -/
def biregOf (G : Game X Y A B) (q : ℕ) [NeZero q] :
    Game (TEdge G.q q) (TEdge G.q q) A B :=
  biregGame (tex G.q q) (tey G.q q) (tildeGame G q)

/-- **Lemma 2.8 of [BVY]** (biregularization, general case).

For every game `G` and every integer `q` with `|X|·|Y| ≤ τ·q`, the game `biregOf G q` is
bi-regular, has both question sets of size exactly `q`, keeps the answer alphabets `A`, `B`, and

`val(G) ≤ val(biregOf G q) ≤ val(G) + τ`.

The hypothesis `|X|·|Y| ≤ τ·q` already forces `τ > 0` and `q > 0` (a game's question set is
nonempty); `NeZero q` records `q > 0` as an instance, so that the uniform law on the edge type
exists. -/
theorem biregular_general [Nonempty A] [Nonempty B]
    (G : Game X Y A B) (τ : ℝ) (q : ℕ) [NeZero q]
    (hq : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤ τ * (q : ℝ)) :
    IsBiregular (biregOf G q).q ∧
      Fintype.card (TEdge G.q q) = q ∧
      G.value ≤ (biregOf G q).value ∧
      (biregOf G q).value ≤ G.value + τ := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨hbir, hval⟩ :=
    biregular_graphical (Ed := TEdge G.q q) (isGraphical_tildeGame G q)
  refine ⟨hbir, card_TEdge G.q q, ?_, ?_⟩
  · rw [show (biregOf G q) = biregGame (tex G.q q) (tey G.q q) (tildeGame G q) from rfl, hval]
    exact value_le_value_tildeGame G q
  · rw [show (biregOf G q) = biregGame (tex G.q q) (tey G.q q) (tildeGame G q) from rfl, hval]
    have hτ : ((excess G.q q : ℕ) : ℝ) / (q : ℝ) ≤ τ := by
      refine le_trans (excess_div_le G.q q) ?_
      rw [div_le_iff₀ hqpos]
      linarith [hq]
    have := value_tildeGame_le G q
    linarith

omit [DecidableEq X] [DecidableEq Y] in
/-- The paper's choice of `q`: for every `τ ∈ (0, 1]` there is an integer `q > 0` with
`|X||Y|/τ ≤ q ≤ 2|X||Y|/τ`.  With this `q` the question sets of `biregOf G q` have size at most
`2|X||Y|/τ`, sharper than the paper's `8|X|²|Y|/τ` (which counts `X_int` as `⋃_x {x} × [d_x]`). -/
theorem exists_q_of_pos (G : Game X Y A B) (τ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ q : ℕ, 0 < q ∧
      (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤ τ * (q : ℝ) ∧
      (q : ℝ) ≤ 2 * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / τ := by
  have hne : Nonempty (X × Y) := nonempty_of_fdist G.q
  have hcard : 1 ≤ (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) := by
    have : 1 ≤ Fintype.card (X × Y) := Fintype.card_pos_iff.mpr hne
    rw [Fintype.card_prod] at this
    exact_mod_cast this
  set R : ℝ := ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / τ with hR
  have hR1 : 1 ≤ R := by
    rw [hR, le_div_iff₀ hτ]
    nlinarith [hcard, hτ1, hτ]
  refine ⟨⌈R⌉₊, ?_, ?_, ?_⟩
  · exact Nat.ceil_pos.mpr (by linarith)
  · have hle : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
    rw [hR, div_le_iff₀ hτ] at hle
    linarith [hle]
  · have hlt : (⌈R⌉₊ : ℝ) < R + 1 := Nat.ceil_lt_add_one (by linarith)
    have : R + 1 ≤ 2 * R := by linarith
    calc (⌈R⌉₊ : ℝ) ≤ R + 1 := le_of_lt hlt
      _ ≤ 2 * R := this
      _ = 2 * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / τ := by rw [hR]; ring

/-- **Lemma 2.8 of [BVY], existential form.**

For every game `G` and every error parameter `τ ∈ (0, 1]` there is a bi-regular game whose two
question sets are one and the same `q`-element type with `q ≤ 2|X|·|Y|/τ`, whose answer alphabets
are `G`'s, and whose value satisfies `val(G) ≤ val(G_int) ≤ val(G) + τ`.

The edge count is written `n + 1` so that `NeZero` is available to the uniform law on the edge
type. -/
theorem exists_biregularization [Nonempty A] [Nonempty B]
    (G : Game X Y A B) (τ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ n : ℕ,
      ((n + 1 : ℕ) : ℝ) ≤ 2 * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / τ ∧
      IsBiregular (biregOf G (n + 1)).q ∧
      Fintype.card (TEdge G.q (n + 1)) = n + 1 ∧
      G.value ≤ (biregOf G (n + 1)).value ∧
      (biregOf G (n + 1)).value ≤ G.value + τ := by
  obtain ⟨q, hq0, hq1, hq2⟩ := exists_q_of_pos G τ hτ hτ1
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = n + 1 := ⟨q - 1, (Nat.succ_pred_eq_of_pos hq0).symm⟩
  obtain ⟨hbir, hcard, hlow, hhigh⟩ := biregular_general G τ (n + 1) hq1
  exact ⟨n, hq2, hbir, hcard, hlow, hhigh⟩

end General

end

end Games.BVY
