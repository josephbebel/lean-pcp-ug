import PCP.Dinur.Powering.Basic
import PCP.Dinur.Unsat
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Data.Finset.Sigma
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# The random-walk model for the soundness of graph powering (Dinur §6)

This module sets up the probability space on which the soundness of graph powering (Lemma 1.6
of I. Dinur, *The PCP theorem by gap amplification*) is analysed, for the loopless model
`PoweringData`. The edges of the powered graph of `PCP.Dinur.Powering.Basic` are the length-`t`
walks of `G` (each pair `(u, v)` appears once per length-`t` walk from `u` to `v`, via
`SimpleGraph.finsetWalkLength`), so the sample space is the uniform distribution on length-`t`
walks.

## Main definitions and results

* `walkSpace P t`: the `Finset` of all length-`t` walks of `G`; `walkSpace_card_eq_numEdges`
  identifies its size with `numEdges (power t)`.
* `walkRejects P t sigmaTilde e`: the powered constraint on the endpoints of `e` rejects the
  assignment `sigmaTilde` of `Gᵗ`. By `walkRejectProb_eq_unsatFracOn`, the unsat fraction of
  `sigmaTilde` in the powered graph equals `Pr_e[walkRejects e]`.
* `opinionAt`, `popularCount`, `popularOpinion`: the plurality assignment `σ : V → S` of Eq. (4);
  `σ(v)` is a value `a` maximizing the number of `⌈t/2⌉`-walks from `v` whose endpoint's opinion
  assigns `a` to `v`.
* `rejectingEdgeFrac` and `UNSAT_le_rejectingEdgeFrac`: the set `F ⊆ E(G)` of edges rejecting `σ`
  satisfies `|F|/|E| ≥ UNSAT(G)` (Eq. (6)).
* `middleWindow`, `Ni`, `Ncount`: the middle window `I = {i | t/2 - √t/2 < i ≤ t/2 + √t/2}`, the
  hit indicators `Nᵢ`, and `N = ∑_{i∈I} Nᵢ`.
* `walkRejects_of_Ncount_pos` and `prob_Ncount_pos_le_UNSAT_power`: a walk that is hit at a
  middle-window step is rejected by the powered constraint, hence `Pr_e[N(e) > 0] ≤ UNSAT(Gᵗ)`.
-/

namespace PCP.Dinur
section

open ConstraintGraph
open scoped BigOperators

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V]

/-! ## The walk sample space and its measure -/

/-- The sample space of Dinur's random-walk model: the `Finset` of all length-`t` walks of `G`,
as dependent triples `⟨u, v, e⟩` with `e : Walk u v` of length `t`. It is the support of the
uniform distribution on length-`t` walks; its cardinality is `numEdges (power t)`
(`walkSpace_card_eq_numEdges`). -/
def walkSpace (P : PoweringData V S) (t : ℕ) :
    Finset ((u : V) × (v : V) × P.toGraph.Walk u v) :=
  (Finset.univ : Finset V).sigma fun u =>
    (Finset.univ : Finset V).sigma fun v =>
      P.toGraph.finsetWalkLength t u v

theorem mem_walkSpace {P : PoweringData V S} {t : ℕ}
    {x : (u : V) × (v : V) × P.toGraph.Walk u v} :
    x ∈ P.walkSpace t ↔ x.2.2.length = t := by
  obtain ⟨u, v, e⟩ := x
  simp only [walkSpace, Finset.mem_sigma, Finset.mem_univ, true_and]
  exact SimpleGraph.mem_finsetWalkLength_iff

/-- The sample-space cardinality as the double sum of walk counts. -/
theorem walkSpace_card (P : PoweringData V S) (t : ℕ) :
    (P.walkSpace t).card =
      ∑ u : V, ∑ v : V, (P.toGraph.finsetWalkLength t u v).card := by
  rw [walkSpace, Finset.card_sigma]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.card_sigma]

variable [Fintype S] [DecidableEq S]

/-- The number of powered edges as the same double sum of walk counts. -/
theorem numEdges_power (P : PoweringData V S) (t : ℕ) :
    (P.power t).numEdges =
      ∑ u : V, ∑ v : V, (P.toGraph.finsetWalkLength t u v).card := by
  rw [numEdges, power, powerEdges, Multiset.card_bind]
  rw [← Finset.sum_eq_multiset_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Function.comp_apply, Multiset.card_bind]
  rw [← Finset.sum_eq_multiset_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Multiset.card_replicate]

/-- The number of length-`t` walks equals the number of powered edges
`numEdges (power t)`: the powered-edge multiset replicates each `(u,v)`-edge
once per length-`t` walk from `u` to `v`. -/
theorem walkSpace_card_eq_numEdges (P : PoweringData V S) (t : ℕ) :
    (P.walkSpace t).card = (P.power t).numEdges := by
  rw [walkSpace_card, numEdges_power]

/-! ## The rejection event and the rejection probability -/

/-- The **rejection event**: the powered constraint `walkEdgeRel t u v` rejects the
`Gᵗ`-assignment `sigmaTilde` on the walk `e : Walk u v`, i.e. the pair of opinions
`(sigmaTilde u, sigmaTilde v)` is *not* accepted.  This depends only on the walk's
endpoints (all parallel walks `u → v` carry the same constraint). -/
def walkRejects (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) : Prop :=
  (sigmaTilde x.1, sigmaTilde x.2.1) ∉ P.walkEdgeRel t x.1 x.2.1

noncomputable instance (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) :
    Decidable (P.walkRejects t sigmaTilde x) :=
  inferInstanceAs (Decidable (_ ∉ _))

/-- Double-sum form of the rejected powered-edge count: each `(u,v)` block
contributes its walk count exactly when the constraint rejects. -/
theorem unsatCount_power_eq_sum
    (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    (P.power t).unsatCount sigmaTilde =
      ∑ u : V, ∑ v : V,
        (if (sigmaTilde u, sigmaTilde v) ∉ P.walkEdgeRel t u v then
          (P.toGraph.finsetWalkLength t u v).card else 0) := by
  classical
  rw [unsatCount, unsatEdges, power, powerEdges, Multiset.filter_bind,
    Multiset.card_bind, ← Finset.sum_eq_multiset_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Function.comp_apply, Multiset.filter_bind, Multiset.card_bind,
    ← Finset.sum_eq_multiset_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  -- every copy of the `(u,v)`-edge carries the constraint `walkEdgeRel t u v`
  by_cases hrej : SatisfiesEdge sigmaTilde
      ({ fst := u, snd := v, rel := P.walkEdgeRel t u v } :
        ConstraintEdge V (P.BallAlphabet t))
  · -- accepted: no copy is unsatisfied
    rw [ite_eq_right (by simpa [SatisfiesEdge] using hrej)]
    rw [Multiset.filter_eq_nil.mpr, Multiset.card_zero]
    intro e he
    rw [Multiset.eq_of_mem_replicate he]
    simpa using hrej
  · rw [ite_eq_left (by simpa [SatisfiesEdge] using hrej)]
    rw [Multiset.filter_eq_self.mpr, Multiset.card_replicate]
    intro e he
    rw [Multiset.eq_of_mem_replicate he]
    simpa using hrej

/-- Double-sum form of the rejecting-walk count: matches `unsatCount_power_eq_sum`. -/
theorem walkRejects_card_eq_sum
    (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    ((P.walkSpace t).filter (P.walkRejects t sigmaTilde)).card =
      ∑ u : V, ∑ v : V,
        (if (sigmaTilde u, sigmaTilde v) ∉ P.walkEdgeRel t u v then
          (P.toGraph.finsetWalkLength t u v).card else 0) := by
  classical
  rw [walkSpace, Finset.filter_sigma, Finset.card_sigma]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.filter_sigma, Finset.card_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  -- `walkRejects` depends only on the endpoints `(u,v)`, so the filter keeps all or none
  -- of the walks `u → v`
  by_cases hrej : (sigmaTilde u, sigmaTilde v) ∉ P.walkEdgeRel t u v
  · rw [ite_eq_left hrej]
    rw [Finset.filter_true_of_mem]
    intro e _
    exact hrej
  · rw [ite_eq_right hrej]
    rw [Finset.filter_false_of_mem, Finset.card_empty]
    intro e _
    exact hrej

/-- **Rejected powered edges are counted by rejecting walks** (Dinur §6). Both counts are the
double sum over `(u,v)` of the walk count, weighted by whether `walkEdgeRel t u v` rejects
`(sigmaTilde u, sigmaTilde v)`. -/
theorem unsatCount_power_eq_walkRejects_card
    (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    (P.power t).unsatCount sigmaTilde =
      ((P.walkSpace t).filter (P.walkRejects t sigmaTilde)).card := by
  rw [unsatCount_power_eq_sum, walkRejects_card_eq_sum]

/-- The **walk-rejection probability**: the fraction of length-`t` walks rejected
by the `Gᵗ`-assignment `sigmaTilde` under the uniform walk measure. -/
noncomputable def walkRejectProb (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) : ℝ :=
  (((P.walkSpace t).filter (P.walkRejects t sigmaTilde)).card : ℝ) /
    ((P.walkSpace t).card : ℝ)

/-- The walk-rejection probability under the uniform walk measure equals the powered graph's
unsat fraction of `sigmaTilde`: the numerators agree by `unsatCount_power_eq_walkRejects_card`
and the denominators by `walkSpace_card_eq_numEdges`. -/
theorem walkRejectProb_eq_unsatFracOn [Nonempty S]
    (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    P.walkRejectProb t sigmaTilde = (P.power t).unsatFracOn sigmaTilde := by
  rw [walkRejectProb, unsatFracOn, unsatCount_power_eq_walkRejects_card,
    walkSpace_card_eq_numEdges]

/-! ## The plurality assignment (Eq. (4)) -/

/-- `opinionAt sigmaTilde w v`: the value `σ̃(w)_v ∈ S` that `w`'s opinion vector assigns to the
vertex `v`. It is `sigmaTilde w j` for some seat index `j` with `seat t w j = v`, and
`Classical.arbitrary S` if `v` has no seat in `w`'s ball.

The seating `seat t w` need not be injective, so when several seats hold `v` the index `j` is an
unspecified one of them. In Dinur's model `v` lies in `w`'s `⌈t/2⌉`-ball exactly when `w` is
reached by a `⌈t/2⌉`-walk from `v`, which is how `opinionAt` is used below.
`opinionAt_eq_sigmaTilde_of_seat` assumes that all seats for `v` in `w`'s ball carry the same
opinion symbol. -/
noncomputable def opinionAt [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (w v : V) : S :=
  if h : ∃ j : Fin (P.ballCap t), P.seat t w j = v then
    sigmaTilde w h.choose
  else
    Classical.arbitrary S

omit [Fintype S] [DecidableEq S] in
/-- When `v` is seated at index `j` in `w`'s ball and the seating reads `v` only
through `j`'s value, `opinionAt sigmaTilde w v = sigmaTilde w j`.

`hinj` records the consistency the seating must satisfy on `v`: every index that
seats `v` carries the same opinion symbol.  This is automatic when the seating is
injective on the ball (as Dinur's seating is when the ball fits the alphabet
capacity, cf. `seat_surjOn_ball`). -/
theorem opinionAt_eq_sigmaTilde_of_seat [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (w v : V)
    (j : Fin (P.ballCap t)) (hj : P.seat t w j = v)
    (hinj : ∀ k : Fin (P.ballCap t), P.seat t w k = v →
      sigmaTilde w k = sigmaTilde w j) :
    P.opinionAt t sigmaTilde w v = sigmaTilde w j := by
  unfold opinionAt
  have hex : ∃ k : Fin (P.ballCap t), P.seat t w k = v := ⟨j, hj⟩
  rw [dite_eq_left hex]
  exact hinj hex.choose hex.choose_spec

/-- `popularCount sigmaTilde v a` — the number of `⌈t/2⌉`-walks from `v` that end
at a vertex `w` reading `v` as `a` (i.e. `opinionAt sigmaTilde w v = a`).  This is
the (unnormalised) `Pr[X_v = a]` of Eq (4): `X_v` takes value `a` with probability
proportional to this count. -/
noncomputable def popularCount [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (v : V) (a : S) : ℕ :=
  ∑ w : V,
    ((P.toGraph.finsetWalkLength (ballRadius t) v w).filter
      (fun _ => P.opinionAt t sigmaTilde w v = a)).card

/-- The **plurality assignment** `σ : V → S` of Eq. (4): for each vertex `v`, `σ(v)` is a value
`a` maximizing `popularCount sigmaTilde v a`, the most likely reading of `v` by the endpoint of
a random `⌈t/2⌉`-walk from `v`. The maximum is taken with `Finset.exists_max_image` over the
nonempty alphabet `S`. -/
noncomputable def popularOpinion [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) : Assignment V S :=
  fun v =>
    ((Finset.univ : Finset S).exists_max_image
      (P.popularCount t sigmaTilde v) Finset.univ_nonempty).choose

/-- `popularOpinion v` indeed maximises `popularCount sigmaTilde v` over `S`
(Eq 4): no symbol has a strictly larger count. -/
theorem popularCount_le_popularOpinion [Nonempty S]
    (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (v : V) (a : S) :
    P.popularCount t sigmaTilde v a ≤
      P.popularCount t sigmaTilde v (P.popularOpinion t sigmaTilde v) := by
  have hspec := ((Finset.univ : Finset S).exists_max_image
    (P.popularCount t sigmaTilde v) Finset.univ_nonempty).choose_spec
  exact hspec.2 a (Finset.mem_univ a)

/-! ## The rejecting-edge set `F` and `|F|/|E| ≥ UNSAT(G)` (Eq. (6)) -/

/-- The set `F` of base-graph edges that **reject** the popular-opinion assignment
`σ` — Dinur's `F ⊆ E(G)` of Eq (6).  Concretely it is the multiset of edges of
the base constraint graph `base` left unsatisfied by `popularOpinion sigmaTilde`. -/
noncomputable def rejectingEdges [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (base : ConstraintGraph V S) : Multiset (ConstraintEdge V S) :=
  base.unsatEdges (P.popularOpinion t sigmaTilde)

/-- The fraction `|F|/|E|` of base-graph edges rejecting `σ` (Eq 6).  Equal to
`unsatFracOn base σ`. -/
noncomputable def rejectingEdgeFrac [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (base : ConstraintGraph V S) : ℝ :=
  (Multiset.card (P.rejectingEdges t sigmaTilde base) : ℝ) / (base.numEdges : ℝ)

theorem rejectingEdgeFrac_eq_unsatFracOn [Nonempty S]
    (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (base : ConstraintGraph V S) :
    P.rejectingEdgeFrac t sigmaTilde base =
      base.unsatFracOn (P.popularOpinion t sigmaTilde) := by
  rw [rejectingEdgeFrac, rejectingEdges, unsatFracOn, unsatCount]

/-- **Eq (6)**: `|F|/|E| ≥ UNSAT(G)`.  The popular-opinion assignment `σ` cannot
beat the minimum unsat fraction of the base graph, so the fraction of base edges
it leaves unsatisfied is at least `UNSAT(G)`. -/
theorem UNSAT_le_rejectingEdgeFrac [Nonempty S]
    (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (base : ConstraintGraph V S) :
    base.UNSAT ≤ P.rejectingEdgeFrac t sigmaTilde base := by
  rw [rejectingEdgeFrac_eq_unsatFracOn]
  exact base.UNSAT_le _

/-! ## The middle window `I` and the hit-indicators `Nᵢ`, `N` -/

/-- The **middle index window** `I = {i ≤ t | t/2 - √t/2 < i ≤ t/2 + √t/2}` of Dinur §6, as a
`Finset ℕ`. It has about `√t` elements, the source of the `√t` amplification factor. -/
noncomputable def middleWindow (t : ℕ) : Finset ℕ :=
  (Finset.range (t + 1)).filter
    (fun i => (t : ℝ) / 2 - Real.sqrt t / 2 < (i : ℝ) ∧
      (i : ℝ) ≤ (t : ℝ) / 2 + Real.sqrt t / 2)

theorem mem_middleWindow {t i : ℕ} :
    i ∈ middleWindow t ↔
      i ≤ t ∧ (t : ℝ) / 2 - Real.sqrt t / 2 < (i : ℝ) ∧
        (i : ℝ) ≤ (t : ℝ) / 2 + Real.sqrt t / 2 := by
  simp only [middleWindow, Finset.mem_filter, Finset.mem_range, Nat.lt_add_one_iff]

/-- A walk `e = (v₀, …, v_t)` is **hit by its `i`-th edge** (Dinur Definition 6.1)
under the `Gᵗ`-assignment `sigmaTilde` and popular-opinion `σ = popularOpinion`:

1. the `i`-th step `(v_{i-1}, v_i)` is a `G`-edge whose base relation `rel`
   **rejects** `σ` (i.e. `(σ v_{i-1}, σ v_i) ∉ rel v_{i-1} v_i` — the edge is in
   `F`); and
2. `σ̃(v₀)_{v_{i-1}} = σ(v_{i-1})` and `σ̃(v_t)_{v_i} = σ(v_i)` (the endpoints'
   opinions read the plurality values on this edge); and
3. `v_{i-1} ∈ Γ(v₀)` and `v_i ∈ Γ(v_t)` (the two middle vertices are *seated* in
   the respective endpoints' `⌈t/2⌉`-balls).

Conjunct 3 is implicit in Dinur's Definition 6.1: the opinion `σ̃(v₀)_{v_{i-1}}`
referenced by condition 2 is only defined when `v_{i-1} ∈ Γ(v₀)`.  Making it
explicit is what lets a hit walk reject the powered constraint (the seated
opinions are pinned), and it is exactly the reachability event whose probability
the first-moment analysis (Eq 8–9, `p_u·p_v`) computes.

Here `v_{i-1} = getVert e (i-1)`, `v_i = getVert e i`, `v₀ = endpoint u`,
`v_t = endpoint v`. -/
def hitByEdge [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) (i : ℕ) : Prop :=
  let e := x.2.2
  let σ := P.popularOpinion t sigmaTilde
  P.toGraph.Adj (e.getVert (i - 1)) (e.getVert i) ∧
  (σ (e.getVert (i - 1)), σ (e.getVert i)) ∉ P.rel (e.getVert (i - 1)) (e.getVert i) ∧
  P.opinionAt t sigmaTilde x.1 (e.getVert (i - 1)) = σ (e.getVert (i - 1)) ∧
  P.opinionAt t sigmaTilde x.2.1 (e.getVert i) = σ (e.getVert i) ∧
  e.getVert (i - 1) ∈ P.ballFinset t x.1 ∧
  e.getVert i ∈ P.ballFinset t x.2.1

noncomputable instance [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) (i : ℕ) :
    Decidable (P.hitByEdge t sigmaTilde x i) := by
  unfold hitByEdge; infer_instance

/-- The hit predicate `hitByEdge` with the decoded assignment `σ` as a parameter instead of the
plurality assignment `popularOpinion`. It still depends on `sigmaTilde`, through the opinion
conditions. -/
def hitByEdgeOn [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) (i : ℕ) : Prop :=
  let e := x.2.2
  P.toGraph.Adj (e.getVert (i - 1)) (e.getVert i) ∧
  (σ (e.getVert (i - 1)), σ (e.getVert i)) ∉ P.rel (e.getVert (i - 1)) (e.getVert i) ∧
  P.opinionAt t sigmaTilde x.1 (e.getVert (i - 1)) = σ (e.getVert (i - 1)) ∧
  P.opinionAt t sigmaTilde x.2.1 (e.getVert i) = σ (e.getVert i) ∧
  e.getVert (i - 1) ∈ P.ballFinset t x.1 ∧
  e.getVert i ∈ P.ballFinset t x.2.1

noncomputable instance [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) (i : ℕ) :
    Decidable (P.hitByEdgeOn t sigmaTilde σ x i) := by
  unfold hitByEdgeOn; infer_instance

/-- `hitByEdge` is exactly `hitByEdgeOn` at the decoder `popularOpinion`. -/
theorem hitByEdge_eq_on [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) (i : ℕ) :
    P.hitByEdge t sigmaTilde x i ↔
      P.hitByEdgeOn t sigmaTilde (P.popularOpinion t sigmaTilde) x i := Iff.rfl

/-- `Nᵢ(e) = 1` iff `e` is hit by its `i`-th edge, else `0` (Dinur Section 6.1). -/
noncomputable def Ni [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) (i : ℕ) : ℕ :=
  if P.hitByEdge t sigmaTilde x i then 1 else 0

/-- The hit indicator `Ni` with the decoded assignment `σ` as a parameter (built from
`hitByEdgeOn σ`). -/
noncomputable def NiOn [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) (i : ℕ) : ℕ :=
  if P.hitByEdgeOn t sigmaTilde σ x i then 1 else 0

/-- `Ni` is exactly `NiOn` at the decoder `popularOpinion`. -/
theorem Ni_eq_on [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) (i : ℕ) :
    P.Ni t sigmaTilde x i = P.NiOn t sigmaTilde (P.popularOpinion t sigmaTilde) x i := by
  unfold Ni NiOn
  simp only [hitByEdge_eq_on]

/-- `N(e) = ∑_{i ∈ I} Nᵢ(e)` — the number of times `e` is hit in its middle
portion (Dinur Section 6). -/
noncomputable def Ncount [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) : ℕ :=
  ∑ i ∈ middleWindow t, P.Ni t sigmaTilde x i

/-- The hit count `Ncount` with the decoded assignment `σ` as a parameter (the sum of `NiOn σ`
over the middle window). -/
noncomputable def NcountOn [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) : ℕ :=
  ∑ i ∈ middleWindow t, P.NiOn t sigmaTilde σ x i

/-- `Ncount` is exactly `NcountOn` at the decoder `popularOpinion`. -/
theorem Ncount_eq_on [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) :
    P.Ncount t sigmaTilde x =
      P.NcountOn t sigmaTilde (P.popularOpinion t sigmaTilde) x := by
  unfold Ncount NcountOn
  exact Finset.sum_congr rfl fun i _ => P.Ni_eq_on t sigmaTilde x i

/-- `N(e) > 0` iff `e` is hit by some middle-window edge. -/
theorem Ncount_pos_iff [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) :
    0 < P.Ncount t sigmaTilde x ↔
      ∃ i ∈ middleWindow t, P.hitByEdge t sigmaTilde x i := by
  rw [Ncount, Nat.pos_iff_ne_zero, Ne, Finset.sum_eq_zero_iff]
  push Not
  constructor
  · rintro ⟨i, hi, hne⟩
    refine ⟨i, hi, ?_⟩
    by_contra h
    exact hne (by rw [Ni, ite_eq_right h])
  · rintro ⟨i, hi, hhit⟩
    exact ⟨i, hi, by rw [Ni, ite_eq_left hhit]; exact one_ne_zero⟩

/-! ## Intermediate vertices of a walk lie in the endpoint balls -/

omit [Fintype S] [DecidableEq S] in
/-- An intermediate vertex `e.getVert k` of a length-`t` walk from `u`, with
`k ≤ ⌈t/2⌉ = ballRadius t`, lies in `u`'s `⌈t/2⌉`-ball: the length-`k` prefix
`e.take k` is a walk `u → e.getVert k` of length `k < ballRadius t + 1`. -/
theorem getVert_mem_ballFinset (P : PoweringData V S) (t : ℕ)
    {u v : V} (e : P.toGraph.Walk u v) (ht : e.length = t)
    {k : ℕ} (hk : k ≤ ballRadius t) :
    e.getVert k ∈ P.ballFinset t u := by
  rw [mem_ballFinset]
  refine ⟨e.take k, ?_⟩
  rw [SimpleGraph.mem_finsetWalkLengthLT_iff, SimpleGraph.Walk.take_length, ht]
  -- length of prefix is `k ⊓ t = k` (since `k ≤ ⌈t/2⌉ ≤ t`), and `k < ⌈t/2⌉+1`.
  have hrt : ballRadius t ≤ t := by unfold ballRadius; omega
  have hkt : k ≤ t := le_trans hk hrt
  rw [Nat.min_eq_left hkt]
  exact Nat.lt_succ_of_le hk

omit [Fintype S] [DecidableEq S] in
/-- A vertex `e.getVert k` of a length-`t` walk `e : u → v` with `t - k ≤ ballRadius t` lies in
`v`'s `⌈t/2⌉`-ball. This is the version of `getVert_mem_ballFinset` for the end of the walk: the
reversed walk `e.reverse : v → u` has `e.reverse.getVert (t - k) = e.getVert k`. -/
theorem getVert_mem_ballFinset_reverse (P : PoweringData V S) (t : ℕ)
    {u v : V} (e : P.toGraph.Walk u v) (ht : e.length = t)
    {k : ℕ} (hk : t - k ≤ ballRadius t) :
    e.getVert k ∈ P.ballFinset t v := by
  -- reduce to the prefix bound on the reversed walk
  have hrev : e.reverse.getVert (t - k) = e.getVert k := by
    rw [SimpleGraph.Walk.getVert_reverse, ht]
    by_cases hkt : k ≤ t
    · rw [Nat.sub_sub_self hkt]
    · -- `k > t`: both sides are the final vertex `v` (getVert past length saturates)
      push Not at hkt
      rw [e.getVert_of_length_le (by omega), e.getVert_of_length_le (by omega)]
  rw [← hrev]
  exact P.getVert_mem_ballFinset t e.reverse (by rw [SimpleGraph.Walk.length_reverse, ht]) hk

/-! ## Walk counts and the loopless ball bound

The `d`-regular counting facts behind Dinur's constant-size alphabet: the total number of
length-`n` walks from a vertex is `dⁿ` (`sum_card_finsetWalkLength_eq_pow`), and the ball bound
`|Γ(u)| ≤ ∑_{k≤⌈t/2⌉} dᵏ` without self-loops (`ballFinset_card_le_sum_pow`). Dinur's sharper
`|Γ(u)| ≤ d^⌈t/2⌉` uses the self-loops of `G`; the loopless bound is the one used for `ballCap`
here. -/

omit [Fintype S] [DecidableEq S] in
/-- **Walk-count recurrence.** The number of length-`(n+1)` walks `u → v` is the sum over the
neighbors `w` of `u` of the number of length-`n` walks `w → v` (from the definition of
`finsetWalkLength` as a `biUnion` of `map`s). -/
theorem card_finsetWalkLength_succ (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (u v : V) :
    (G.finsetWalkLength (n + 1) u v).card =
      ∑ w ∈ G.neighborFinset u, (G.finsetWalkLength n w v).card := by
  rw [SimpleGraph.finsetWalkLength]
  rw [Finset.card_biUnion]
  · -- reindex the subtype sum over `neighborSet u` as a `neighborFinset` sum
    rw [← Finset.sum_attach (G.neighborFinset u)
      (fun w => (G.finsetWalkLength n w v).card)]
    refine Finset.sum_bij (fun (w : G.neighborSet u) _ =>
      (⟨w.1, by rw [SimpleGraph.mem_neighborFinset]; exact w.2⟩ :
        {x // x ∈ G.neighborFinset u})) ?_ ?_ ?_ ?_
    · intro a _; exact Finset.mem_attach _ _
    · intro a _ b _ h; exact Subtype.ext (by simpa using h)
    · intro b _
      refine ⟨⟨b.1, by have := b.2; rw [SimpleGraph.mem_neighborFinset] at this; exact this⟩,
        Finset.mem_univ _, ?_⟩
      exact Subtype.ext rfl
    · intro a _; rw [Finset.card_map]
  · -- disjointness: different first neighbors give walks with different `.snd`
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpa hpb
    rw [Finset.mem_map] at hpa hpb
    obtain ⟨pa, _, hpa⟩ := hpa
    obtain ⟨pb, _, hpb⟩ := hpb
    apply hab
    -- the first vertex after `u` is `a.1` on one side and `b.1` on the other
    -- `hpa`/`hpb` are restated with the adjacency proof given by `mem_neighborSet` (definitionally
    -- equal to the membership proof inside `Finset.map`), so that `rw` sees the `cons` shape
    have hpa' : SimpleGraph.Walk.cons ((G.mem_neighborSet u (a : V)).mp a.property) pa = p := hpa
    have hpb' : SimpleGraph.Walk.cons ((G.mem_neighborSet u (b : V)).mp b.property) pb = p := hpb
    have : (a : V) = (b : V) := by
      have ha := congrArg SimpleGraph.Walk.getVert (hpa'.trans hpb'.symm)
      have hg := congrFun ha 1
      rwa [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_cons_succ,
        SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_zero] at hg
    exact Subtype.ext this

omit [Fintype S] [DecidableEq S] in
/-- **Total walk count `= dⁿ`.** In a `d`-regular graph, the number of length-`n` walks from a
fixed vertex `u` (summed over all endpoints) is `dⁿ`. By induction on `n` with
`card_finsetWalkLength_succ`. -/
theorem sum_card_finsetWalkLength_eq_pow (P : PoweringData V S) (n : ℕ) (u : V) :
    ∑ v : V, (P.toGraph.finsetWalkLength n u v).card = P.d ^ n := by
  induction n generalizing u with
  | zero =>
    simp only [pow_zero]
    rw [Finset.sum_eq_single u]
    · rw [SimpleGraph.finsetWalkLength, dite_eq_left rfl, Finset.card_singleton]
    · intro v _ hv
      rw [SimpleGraph.finsetWalkLength, dite_eq_right (fun h => hv h.symm), Finset.card_empty]
    · intro h; exact absurd (Finset.mem_univ u) h
  | succ n ih =>
    -- expand each `(n+1)`-walk count by its first step, swap sums, use regularity
    have hstep : ∑ v : V, (P.toGraph.finsetWalkLength (n + 1) u v).card =
        ∑ v : V, ∑ w ∈ P.toGraph.neighborFinset u,
          (P.toGraph.finsetWalkLength n w v).card := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [card_finsetWalkLength_succ]
    rw [hstep, Finset.sum_comm]
    -- inner sum `= dⁿ` by IH, and there are `degree u = d` neighbors
    simp_rw [ih]
    rw [Finset.sum_const, P.toGraph.card_neighborFinset_eq_degree,
      P.regular.degree_eq u, smul_eq_mul, pow_succ, mul_comm]

omit [Fintype S] [DecidableEq S] in
/-- The number of length-`<n` walks `u → v` is the sum of the length-`k` walk
counts for `k < n` (the `disjiUnion` defining `finsetWalkLengthLT`). -/
theorem card_finsetWalkLengthLT (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (u v : V) :
    (G.finsetWalkLengthLT n u v).card =
      ∑ k ∈ Finset.range n, (G.finsetWalkLength k u v).card := by
  -- `finsetWalkLengthLT` is a `disjiUnion` over `range n`; it is rewritten as a `biUnion`
  -- with a separate disjointness proof, since rewriting through the mathlib definition
  -- carries its internal disjointness proof term along
  have hset : G.finsetWalkLengthLT n u v =
      (Finset.range n).biUnion (fun l => G.finsetWalkLength l u v) := by
    ext p
    simp only [SimpleGraph.mem_finsetWalkLengthLT_iff, Finset.mem_biUnion, Finset.mem_range,
      SimpleGraph.mem_finsetWalkLength_iff]
    exact ⟨fun h => ⟨p.length, h, rfl⟩, fun ⟨l, hl, hpl⟩ => hpl ▸ hl⟩
  rw [hset, Finset.card_biUnion]
  intro k _ l _ hkl
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro p hpk hpl
  exact hkl ((SimpleGraph.mem_finsetWalkLength_iff.mp hpk).symm.trans
    (SimpleGraph.mem_finsetWalkLength_iff.mp hpl))

omit [Fintype S] [DecidableEq S] in
/-- **Loopless ball bound.** In a `d`-regular graph, the radius-`⌈t/2⌉` ball has at most
`∑_{k ≤ ⌈t/2⌉} dᵏ` vertices: each ball vertex is the endpoint of some walk of length `≤ ⌈t/2⌉`
from `u`, and there are `∑_{k<⌈t/2⌉+1} dᵏ` such walks (`sum_card_finsetWalkLength_eq_pow`).
With Dinur's self-loops the bound would be `d^⌈t/2⌉`. -/
theorem ballFinset_card_le_sum_pow (P : PoweringData V S) (t : ℕ) (u : V) :
    (P.ballFinset t u).card ≤
      ∑ k ∈ Finset.range (ballRadius t + 1), P.d ^ k := by
  classical
  -- each ball vertex is the endpoint of at least one walk of length `< ⌈t/2⌉+1`, so the ball
  -- has at most as many vertices as there are such walks
  have hinj : (P.ballFinset t u).card ≤
      ∑ v : V, (P.toGraph.finsetWalkLengthLT (ballRadius t + 1) u v).card := by
    conv_lhs => rw [Finset.card_eq_sum_ones (P.ballFinset t u)]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (P.ballFinset t u)) (fun v _ _ => Nat.zero_le _))
    refine Finset.sum_le_sum fun v hv => ?_
    exact Finset.card_pos.mpr (mem_ballFinset.mp hv)
  refine le_trans hinj ?_
  -- the total walk count `∑_v #(walks <⌈t/2⌉+1) = ∑_{k≤⌈t/2⌉} d^k`
  refine le_of_eq ?_
  rw [Finset.sum_congr rfl (fun v _ => card_finsetWalkLengthLT
    P.toGraph (ballRadius t + 1) u v)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact P.sum_card_finsetWalkLength_eq_pow k u

/-! ## Hit walks are rejected (the combinatorial core of Lemma 1.6) -/

/-- **A hit walk is rejected, given seats.** If `e` is hit by its `i`-th edge, and the vertices
`v_{i-1}, v_i` are seated in the balls of the endpoints `v₀, v_t` at indices `i', j'` whose
values are the ones `opinionAt` reads (`haU`, `haV`), then the powered constraint
`walkEdgeRel t v₀ v_t` rejects `(sigmaTilde v₀, sigmaTilde v_t)`, that is, `walkRejects e`.

The proof applies `walkEdgeRel_rejects`: the hit condition fixes the seated opinions of `v₀, v_t`
to `σ`, and the base relation rejects `σ` on the edge `(v_{i-1}, v_i)`, so no common local
witness satisfies the powered constraint. -/
theorem hitByEdge_walkRejects_of_seats [Nonempty S]
    (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) (i : ℕ)
    (hhit : P.hitByEdge t sigmaTilde x i)
    (i' j' : Fin (P.ballCap t))
    (hseatU : P.seat t x.1 i' = x.2.2.getVert (i - 1))
    (hseatV : P.seat t x.2.1 j' = x.2.2.getVert i)
    (hxmem : x.2.2.getVert (i - 1) ∈
      P.ballFinset t x.1 ∪ P.ballFinset t x.2.1)
    (hymem : x.2.2.getVert i ∈
      P.ballFinset t x.1 ∪ P.ballFinset t x.2.1)
    (haU : sigmaTilde x.1 i' = P.opinionAt t sigmaTilde x.1 (x.2.2.getVert (i - 1)))
    (haV : sigmaTilde x.2.1 j' = P.opinionAt t sigmaTilde x.2.1 (x.2.2.getVert i)) :
    P.walkRejects t sigmaTilde x := by
  obtain ⟨hadj, hrelrej, hopU, hopV, _, _⟩ := hhit
  set σ := P.popularOpinion t sigmaTilde with hσ
  set e := x.2.2 with he
  -- the hit condition fixes the seated opinions to `σ`
  have hai : sigmaTilde x.1 i' = σ (e.getVert (i - 1)) := by
    rw [haU, hopU]
  have hbj : sigmaTilde x.2.1 j' = σ (e.getVert i) := by
    rw [haV, hopV]
  refine P.walkEdgeRel_rejects t x.1 x.2.1 (sigmaTilde x.1) (sigmaTilde x.2.1)
    (e.getVert (i - 1)) (e.getVert i) i' j' hseatU hseatV hxmem hymem hadj ?_
  rw [hai, hbj]
  exact hrelrej

/-- **A hit walk is rejected, given that seats exist.** If `e` is hit by its `i`-th edge and the
vertices `v_{i-1}, v_i` have seats in the balls of the endpoints (`∃ i', seat t v₀ i' = v_{i-1}`
and `∃ j', seat t v_t j' = v_i`), then the walk rejects `sigmaTilde`.

The proof takes the seat indices that `opinionAt` selects, uses the hit condition to fix their
values to `σ`, gets the ball memberships from `seat_mem_ballFinset`, and applies
`walkEdgeRel_rejects`. -/
theorem hitByEdge_walkRejects_of_seatExists [Nonempty S]
    (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) (i : ℕ)
    (hhit : P.hitByEdge t sigmaTilde x i)
    (hexU : ∃ i' : Fin (P.ballCap t), P.seat t x.1 i' = x.2.2.getVert (i - 1))
    (hexV : ∃ j' : Fin (P.ballCap t), P.seat t x.2.1 j' = x.2.2.getVert i) :
    P.walkRejects t sigmaTilde x := by
  obtain ⟨hadj, hrelrej, hopU, hopV, _, _⟩ := hhit
  set σ := P.popularOpinion t sigmaTilde with hσ
  set e := x.2.2 with he
  -- the seat indices that `opinionAt` selects at `v₀` and `v_t`
  set i' := hexU.choose with hi'
  have hseatU : P.seat t x.1 i' = e.getVert (i - 1) := hexU.choose_spec
  set j' := hexV.choose with hj'
  have hseatV : P.seat t x.2.1 j' = e.getVert i := hexV.choose_spec
  have haU : sigmaTilde x.1 i' = P.opinionAt t sigmaTilde x.1 (e.getVert (i - 1)) := by
    unfold opinionAt
    rw [dite_eq_left hexU]
  have haV : sigmaTilde x.2.1 j' = P.opinionAt t sigmaTilde x.2.1 (e.getVert i) := by
    unfold opinionAt
    rw [dite_eq_left hexV]
  -- the hit condition fixes the seated opinions to `σ`
  have hai : sigmaTilde x.1 i' = σ (e.getVert (i - 1)) := by rw [haU, hopU]
  have hbj : sigmaTilde x.2.1 j' = σ (e.getVert i) := by rw [haV, hopV]
  have hxmem : e.getVert (i - 1) ∈ P.ballFinset t x.1 ∪ P.ballFinset t x.2.1 :=
    Finset.mem_union_left _ (hseatU ▸ P.seat_mem_ballFinset t x.1 i')
  have hymem : e.getVert i ∈ P.ballFinset t x.1 ∪ P.ballFinset t x.2.1 :=
    Finset.mem_union_right _ (hseatV ▸ P.seat_mem_ballFinset t x.2.1 j')
  refine P.walkEdgeRel_rejects t x.1 x.2.1 (sigmaTilde x.1) (sigmaTilde x.2.1)
    (e.getVert (i - 1)) (e.getVert i) i' j' hseatU hseatV hxmem hymem hadj ?_
  rw [hai, hbj]
  exact hrelrej

/-- **A walk with `N(e) > 0` rejects `sigmaTilde`** (Dinur §6). Such a walk is hit at some
middle-window step, so by `hitByEdge_walkRejects_of_seatExists` it suffices that the two
vertices of the hit edge have seats in the endpoint balls.

A hit includes the ball memberships `v_{i-1} ∈ Γ(v₀)` and `v_i ∈ Γ(v_t)` (the third condition of
`hitByEdge`; in Dinur's Definition 6.1 they are implicit, since the opinion `σ̃(v₀)_{v_{i-1}}` is
only defined when `v_{i-1}` is in `v₀`'s ball). Each membership gives a seat index by
`seat_surjOn_ball`, using the capacity bound `(ballFinset t ·).card ≤ ballCap t =
∑_{k≤⌈t/2⌉} dᵏ` of `ballFinset_card_le_sum_pow`. No bound `i-1, t-i ≤ ⌈t/2⌉` on the index is
needed. -/
theorem walkRejects_of_Ncount_pos [Nonempty S]
    (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (x : (u : V) × (v : V) × P.toGraph.Walk u v)
    (hx : x ∈ P.walkSpace t)
    (hN : 0 < P.Ncount t sigmaTilde x) :
    P.walkRejects t sigmaTilde x := by
  have _ : x ∈ P.walkSpace t := hx
  obtain ⟨i, hi, hhit⟩ := (P.Ncount_pos_iff t sigmaTilde x).mp hN
  -- a hit includes the two ball memberships
  have hmemU : x.2.2.getVert (i - 1) ∈ P.ballFinset t x.1 := hhit.2.2.2.2.1
  have hmemV : x.2.2.getVert i ∈ P.ballFinset t x.2.1 := hhit.2.2.2.2.2
  -- the loopless ball bound `card ≤ ballCap t = ∑_{k≤⌈t/2⌉} dᵏ`
  have hcapU : (P.ballFinset t x.1).card ≤ P.ballCap t :=
    P.ballFinset_card_le_sum_pow t x.1
  have hcapV : (P.ballFinset t x.2.1).card ≤ P.ballCap t :=
    P.ballFinset_card_le_sum_pow t x.2.1
  -- each membership gives a seat index by `seat_surjOn_ball`
  exact P.hitByEdge_walkRejects_of_seatExists t sigmaTilde x i hhit
    (P.seat_surjOn_ball t x.1 hcapU hmemU)
    (P.seat_surjOn_ball t x.2.1 hcapV hmemV)

/-- **`Pr_e[N(e) > 0] ≤ unsatFracOn (Gᵗ) sigmaTilde`** under the uniform walk measure (Dinur §6).
The walks with `N > 0` are among the rejecting walks (`walkRejects_of_Ncount_pos`), so their
probability is at most the walk-rejection probability, which is the powered graph's unsat
fraction of `sigmaTilde`. -/
theorem prob_Ncount_pos_le_unsatFracOn [Nonempty S]
    (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (hcard : 0 < (P.walkSpace t).card) :
    (((P.walkSpace t).filter (fun x => 0 < P.Ncount t sigmaTilde x)).card : ℝ) /
        ((P.walkSpace t).card : ℝ) ≤
      (P.power t).unsatFracOn sigmaTilde := by
  rw [← walkRejectProb_eq_unsatFracOn, walkRejectProb]
  have hsub : (P.walkSpace t).filter (fun x => 0 < P.Ncount t sigmaTilde x) ⊆
      (P.walkSpace t).filter (P.walkRejects t sigmaTilde) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, P.walkRejects_of_Ncount_pos t sigmaTilde x hx.1 hx.2⟩
  have hcardle :
      (((P.walkSpace t).filter (fun x => 0 < P.Ncount t sigmaTilde x)).card : ℝ) ≤
        (((P.walkSpace t).filter (P.walkRejects t sigmaTilde)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  gcongr

/-- **`Pr_e[N(e) > 0] ≤ UNSAT(Gᵗ)` for a minimizing assignment.** When `sigmaTilde` attains
`UNSAT(Gᵗ)`, the probability that `N > 0` is at most `UNSAT(Gᵗ)`. Combined with the moment bounds
this gives the `√t` factor in Lemma 1.6. -/
theorem prob_Ncount_pos_le_UNSAT_power [Nonempty S]
    (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (hmin : (P.power t).unsatFracOn sigmaTilde = (P.power t).UNSAT)
    (hcard : 0 < (P.walkSpace t).card) :
    (((P.walkSpace t).filter (fun x => 0 < P.Ncount t sigmaTilde x)).card : ℝ) /
        ((P.walkSpace t).card : ℝ) ≤
      (P.power t).UNSAT := by
  rw [← hmin]
  exact P.prob_Ncount_pos_le_unsatFracOn t sigmaTilde hcard

end PoweringData

end
end PCP.Dinur
