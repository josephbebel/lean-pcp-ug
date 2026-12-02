import PCP.Dinur.Unsat
import PCP.Dinur.Spectral.ExpanderInterface
import PCP.Dinur.Amplification.RandomWalk
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Multiset.Bind
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Graph powering (Dinur Lemma 1.6)

This module formalizes Dinur's **graph powering** operation `G ↦ Gᵗ`
(I. Dinur, "The PCP theorem by gap amplification", "Graph Powering", Lemma 1.6),
which raises a `d`-regular constraint graph to the `t`-th power, amplifying its
unsat-value by a factor of roughly `√t`.

## Design

Mathlib's walk-counting machinery (`SimpleGraph.finsetWalkLength`,
`SimpleGraph.fintypeSetPathLength`, etc.) lives on `SimpleGraph`, not on the raw
`Multiset` edge model of `ConstraintGraph`.  So powering is defined on a
`PoweringData` bundle: a `SimpleGraph V` that is `d`-regular, plus a per-pair
constraint relation `rel u v : Finset (S × S)`.  This is exactly the
"`d`-regular constraint graph" hypothesis powering requires.

* `ballFinset P t u` — the `Γ(u)` of Dinur: the set of vertices reachable from
  `u` by a walk of length at most the ball radius `⌈t/2⌉ = (t+1)/2`.
* The `Gᵗ` alphabet is the **constant-size** type `Σ^{ballCap t}`, modelled here
  as `BallAlphabet P t = Fin (P.ballCap t) → S`.  A value
  `a : Fin (ballCap t) → S` is `u`'s opinion of the vertices in its `⌈t/2⌉`-ball,
  read through a canonical *seating* `seat P t u : Fin (ballCap t) → V` of the
  ball vertices (padded with `u`).  Its size `|S|^{ballCap t}` does **not** grow
  with `|V|`.
* `seat P t u i` — the `i`-th vertex of `Γ(u)` in the canonical list order
  (`(ballFinset t u).toList`), padded with `u` past the end.
* `walkEdgeRel P t u v` — the constraint on the powered edge `(u,v)`: the pairs
  `(a, b) : BallAlphabet × BallAlphabet` for which there exists a global
  `σ : V → S` whose seated values reproduce `a` at `u`'s seats and `b` at `v`'s
  seats, and that *locally satisfies* `rel` on every adjacent on-ball pair
  (Dinur's condition, Lemma 1.6).
* `powerEdges P t` — one labelled edge with constraint `walkEdgeRel t u v` for
  every length-`t` walk from `u` to `v` (multiplicity = walk count, matching
  "`k` parallel edges iff `k` walks").
* `power P t : ConstraintGraph V (BallAlphabet P t)` — the powered constraint
  graph over the constant-size alphabet.

## Main results

* **Completeness** (`power_satisfies_liftAssignment`,
  `UNSAT_power_eq_zero_of_unsat_eq_zero`): if `σ` satisfies every `rel`-edge of
  `G`, then `liftAssignment σ` satisfies `Gᵗ`, so `UNSAT(Gᵗ) = 0` when
  `UNSAT(G) = 0`.

* **Ingredients of soundness** for Lemma 1.6 (the `√t` factor): the rejection
  criterion `walkEdgeRel_rejects` (Def 6.1 — a walk hit by a middle `F`-edge
  rejects) and the seat-coverage lemma `seat_surjOn_ball`.  The soundness
  statement itself is proved for Dinur's self-looped walk measure, as
  `PoweringData.lazy_UNSAT_selfLoopPower_ge_amplified` in
  `PCP.Dinur.SelfLoop.Amplification`.  Its finite uniform `ConstraintGraph`
  realization is `PoweringData.selfLoopPower` in `PCP.Dinur.SelfLoop.FinitePower`,
  with `UNSAT_selfLoopPower_eq_selfLoopUNSAT` identifying the two `UNSAT` values.
-/

namespace PCP.Dinur
section

open ConstraintGraph
open scoped BigOperators

/-- The data powering operates on: a simple `d`-regular graph on the vertex type
`V` together with a per-pair binary constraint `rel u v : Finset (S × S)`.

`decAdj` is exposed as a field so that `finsetWalkLength` and the `Fintype` of
walks synthesize from a `PoweringData`. -/
structure PoweringData (V S : Type*) [Fintype V] [DecidableEq V] where
  /-- The underlying `d`-regular simple graph. -/
  toGraph : SimpleGraph V
  /-- Adjacency is decidable (needed for walk counting). -/
  decAdj : DecidableRel toGraph.Adj
  /-- The (common) degree. -/
  d : ℕ
  /-- `toGraph` is `d`-regular. -/
  regular : toGraph.IsRegularOfDegree d
  /-- The per-pair binary constraint relation. -/
  rel : V → V → Finset (S × S)

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V]

attribute [instance] PoweringData.decAdj

/-- The ball radius `⌈t/2⌉`, written with `Nat` division as `(t + 1) / 2`. -/
def ballRadius (t : ℕ) : ℕ := (t + 1) / 2

/-- `Γ(u)`: the set of vertices reachable from `u` by a walk of length at most
the ball radius `⌈t/2⌉`.  A vertex `v` is in the ball iff there is a walk from
`u` to `v` of length `< ballRadius t + 1`, i.e. of length `≤ ballRadius t`. -/
def ballFinset (P : PoweringData V S) (t : ℕ) (u : V) : Finset V :=
  Finset.univ.filter
    (fun v => (P.toGraph.finsetWalkLengthLT (ballRadius t + 1) u v).Nonempty)

theorem mem_ballFinset {P : PoweringData V S} {t : ℕ} {u v : V} :
    v ∈ P.ballFinset t u ↔
      (P.toGraph.finsetWalkLengthLT (ballRadius t + 1) u v).Nonempty := by
  simp [ballFinset]

/-- Every vertex is in its own ball (the empty walk has length `0 < r + 1`). -/
theorem self_mem_ballFinset (P : PoweringData V S) (t : ℕ) (u : V) :
    u ∈ P.ballFinset t u := by
  rw [mem_ballFinset]
  refine ⟨SimpleGraph.Walk.nil, ?_⟩
  rw [SimpleGraph.mem_finsetWalkLengthLT_iff]
  simp

/-- The **ball-seating capacity** `∑_{k ≤ ⌈t/2⌉} dᵏ`: an explicit constant upper
bound on `|Γ(u)|` valid for a `d`-regular *loopless* `SimpleGraph` (a radius-`r`
ball has at most `∑_{k≤r} dᵏ` vertices, since each ball vertex is the endpoint of
a length-`≤r` walk, of which there are `∑_{k≤r} dᵏ`).  Dinur's `Σ^{d^⌈t/2⌉}` uses
the self-loop refinement `|Γ(u)| ≤ d^⌈t/2⌉`; in the loopless model we use the
constant `∑_{k≤r} dᵏ` instead.  Both are **independent of `|V|`** (depend
only on `d, t`), which is all the linear size-blowup of `Gᵗ` requires.  See
`PCP.Dinur.PoweringData.ballFinset_card_le_sum_pow` (in `PCP.Dinur.Powering.WalkMeasure`)
for the bound `|Γ(u)| ≤ ballCap`. -/
def ballCap (P : PoweringData V S) (t : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (ballRadius t + 1), P.d ^ k

/-- The **constant-size powered alphabet** of Dinur's `Gᵗ`.  A value
`a : Fin (ballCap t) → S` records `u`'s opinion of the (at most `ballCap t`)
vertices of its `⌈t/2⌉`-ball, read through the canonical seating `seat t u`.
The alphabet size `|S|^{ballCap t}` is **independent of `|V|`**
(Dinur's self-loop count is `d^⌈t/2⌉ ≤ ballCap t`). -/
abbrev BallAlphabet (P : PoweringData V S) (t : ℕ) : Type _ :=
  Fin (P.ballCap t) → S

/-- The canonical **seating** of `u`'s ball: `seat t u i` is the `i`-th vertex of
`Γ(u)` in the list order `(ballFinset t u).toList`, padded with `u` for indices
that run past the end of the ball.  Each seated vertex lies
in `Γ(u)` (see `seat_mem_ballFinset`). -/
noncomputable def seat (P : PoweringData V S) (t : ℕ) (u : V) :
    Fin (P.ballCap t) → V :=
  fun i => ((P.ballFinset t u).toList).getD i.val u

/-- Every seated vertex lies in `u`'s ball: in-range seats are
elements of `(ballFinset t u).toList` (hence in `ballFinset t u`), and
out-of-range seats default to `u`, which is in `ballFinset t u`. -/
theorem seat_mem_ballFinset (P : PoweringData V S) (t : ℕ) (u : V)
    (i : Fin (P.ballCap t)) :
    P.seat t u i ∈ P.ballFinset t u := by
  unfold seat
  rw [List.getD_eq_getElem?_getD]
  by_cases hlt : i.val < ((P.ballFinset t u).toList).length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    have hmem : ((P.ballFinset t u).toList)[i.val] ∈ (P.ballFinset t u).toList :=
      List.getElem_mem hlt
    exact (Finset.mem_toList).mp hmem
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]
    exact P.self_mem_ballFinset t u

/-- The seating list has length equal to the ball cardinality. -/
theorem length_toList_ballFinset (P : PoweringData V S) (t : ℕ) (u : V) :
    ((P.ballFinset t u).toList).length = (P.ballFinset t u).card := by
  rw [Finset.length_toList]

/-- **Seat surjectivity onto the ball.**  When the ball `Γ(u)` is no larger than
the seating capacity `ballCap t`, every ball vertex `v ∈ Γ(u)` is seated, i.e.
`v = seat t u i` for some index `i`.  This is the surjectivity that makes a global
witness reproducing `A` at `u`'s seats *determine* the assignment on all of
`Γ(u)`. -/
theorem seat_surjOn_ball (P : PoweringData V S) (t : ℕ) (u : V)
    (hcap : (P.ballFinset t u).card ≤ P.ballCap t)
    {v : V} (hv : v ∈ P.ballFinset t u) :
    ∃ i : Fin (P.ballCap t), P.seat t u i = v := by
  -- `v` is in the list of ball vertices, hence at some index `k < length ≤ ballCap t`.
  have hmem : v ∈ (P.ballFinset t u).toList := (Finset.mem_toList).mpr hv
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
  have hklen : k < (P.ballFinset t u).toList.length := hk
  have hkcap : k < P.ballCap t := by
    rw [length_toList_ballFinset] at hklen
    exact lt_of_lt_of_le hklen hcap
  refine ⟨⟨k, hkcap⟩, ?_⟩
  unfold seat
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklen, Option.getD_some]
  exact hget

variable [Fintype S] [DecidableEq S]

/-- Decidability of the predicate defining `walkEdgeRel`: a `Fintype` existential over
`V → S` (`Fintype.decidableExistsFintype`) whose body is a conjunction of `Fintype`/
`Finset`-bounded quantifiers over decidable atoms. -/
noncomputable instance walkEdgeRelDecidable (P : PoweringData V S) (t : ℕ)
    (u v : V) (ab : P.BallAlphabet t × P.BallAlphabet t) : Decidable
    (∃ σ : V → S,
      (∀ i, ab.1 i = σ (P.seat t u i)) ∧
      (∀ i, ab.2 i = σ (P.seat t v i)) ∧
      (∀ x ∈ P.ballFinset t u ∪ P.ballFinset t v,
        ∀ y ∈ P.ballFinset t u ∪ P.ballFinset t v,
          P.toGraph.Adj x y → (σ x, σ y) ∈ P.rel x y)) :=
  Fintype.decidableExistsFintype

/-- The powered-edge constraint on `(u, v)` (Dinur Lemma 1.6): the pairs of
constant-size opinions `(a, b) : BallAlphabet × BallAlphabet` that admit a common
global witness `σ : V → S` whose **seated** values reproduce `a` at `u`'s seats
and `b` at `v`'s seats, and which satisfies `rel` on every adjacent pair lying in
`Γ(u) ∪ Γ(v)`.

We encode the "agrees with `a` on `Γ(u)`" condition through the seating: for all
coordinates `i`, `a i = σ (seat t u i)` (and likewise `b` at `v`); and the "locally
satisfies `rel`" condition as: for all `x` in `Γ(u) ∪ Γ(v)` and `y` in
`Γ(u) ∪ Γ(v)` adjacent in `toGraph`, the pair `(σ x, σ y)` is accepted by
`rel x y`. -/
noncomputable def walkEdgeRel (P : PoweringData V S) (t : ℕ) (u v : V) :
    Finset (P.BallAlphabet t × P.BallAlphabet t) :=
  Finset.univ.filter
    (fun ab => ∃ σ : V → S,
      (∀ i, ab.1 i = σ (P.seat t u i)) ∧
      (∀ i, ab.2 i = σ (P.seat t v i)) ∧
      (∀ x ∈ P.ballFinset t u ∪ P.ballFinset t v,
        ∀ y ∈ P.ballFinset t u ∪ P.ballFinset t v,
          P.toGraph.Adj x y → (σ x, σ y) ∈ P.rel x y))

theorem mem_walkEdgeRel {P : PoweringData V S} {t : ℕ} {u v : V}
    {ab : P.BallAlphabet t × P.BallAlphabet t} :
    ab ∈ P.walkEdgeRel t u v ↔
      ∃ σ : V → S,
        (∀ i, ab.1 i = σ (P.seat t u i)) ∧
        (∀ i, ab.2 i = σ (P.seat t v i)) ∧
        (∀ x ∈ P.ballFinset t u ∪ P.ballFinset t v,
          ∀ y ∈ P.ballFinset t u ∪ P.ballFinset t v,
            P.toGraph.Adj x y → (σ x, σ y) ∈ P.rel x y) := by
  rw [walkEdgeRel, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

/-- **Walk-edge rejection criterion** (Dinur Definition 6.1, "hit by its `i`-th
edge").  This is the local-consistency half of Lemma 1.6's soundness: a powered
edge `(u, w)` is *rejected* by the powered-graph opinion pair `(a, b)` whenever
there is a `G`-edge `(x, y)` lying inside `Γ(u) ∪ Γ(w)` that *fails* the base
constraint `rel x y` on the values `a, b` force on it.

Concretely, suppose `x` is seated at index `i` of `u`'s ball (`seat t u i = x`)
and `y` at index `j` of `w`'s ball (`seat t w j = y`), so that *every* global
witness `σ` reproducing `a` at `u`'s seats and `b` at `w`'s seats is forced to set
`σ x = a i` and `σ y = b j`.  If `(a i, b j) ∉ rel x y` while `x, y` are adjacent
and both lie in `Γ(u) ∪ Γ(w)`, then no witness can satisfy the on-ball
`rel`-condition, hence `(a, b) ∉ walkEdgeRel t u w`.

This is exactly the implication "a walk hit by a middle `F`-edge rejects under
`σ⃗`" used in (6.1)/(6.10): the middle edge `(v_{i-1}, v_i) ∈ F` is ball-adjacent,
`v_{i-1} ∈ Γ(v₀)`, `v_i ∈ Γ(v_t)`, and the seated opinions are pinned to the
plurality values that `F` declares inconsistent. -/
theorem walkEdgeRel_rejects (P : PoweringData V S) (t : ℕ) (u w : V)
    (a b : P.BallAlphabet t) (x y : V)
    (i j : Fin (P.ballCap t))
    (hx : P.seat t u i = x) (hy : P.seat t w j = y)
    (hxmem : x ∈ P.ballFinset t u ∪ P.ballFinset t w)
    (hymem : y ∈ P.ballFinset t u ∪ P.ballFinset t w)
    (hadj : P.toGraph.Adj x y)
    (hrej : (a i, b j) ∉ P.rel x y) :
    (a, b) ∉ P.walkEdgeRel t u w := by
  rw [mem_walkEdgeRel]
  rintro ⟨σ, hu, hw, hrel⟩
  -- The witness reproduces `a, b` at the seats, pinning `σ x = a i`, `σ y = b j`.
  have hσx : σ x = a i := by rw [← hx]; exact (hu i).symm
  have hσy : σ y = b j := by rw [← hy]; exact (hw j).symm
  -- But `rel` must hold on the ball-adjacent pair `(x, y)`, contradicting `hrej`.
  have : (σ x, σ y) ∈ P.rel x y := hrel x hxmem y hymem hadj
  rw [hσx, hσy] at this
  exact hrej this

/-- The labelled edges of `Gᵗ`: for each ordered pair `(u, v)`, one edge with
endpoints `u, v` and constraint `walkEdgeRel t u v`, repeated once per length-`t`
walk from `u` to `v` (so the multiplicity equals the walk count, matching Dinur's
"`k` parallel edges iff `k` walks"). -/
noncomputable def powerEdges (P : PoweringData V S) (t : ℕ) :
    Multiset (ConstraintEdge V (P.BallAlphabet t)) :=
  (Finset.univ : Finset V).val.bind fun u =>
    (Finset.univ : Finset V).val.bind fun v =>
      Multiset.replicate
        (P.toGraph.finsetWalkLength t u v).card
        { fst := u, snd := v, rel := P.walkEdgeRel t u v }

/-- Dinur's `Gᵗ`: the powered constraint graph over the constant-size alphabet
`BallAlphabet P t = Fin (ballCap t) → S`. -/
noncomputable def power (P : PoweringData V S) (t : ℕ) :
    ConstraintGraph V (P.BallAlphabet t) :=
  { edges := P.powerEdges t }

/-- The completeness witness assignment for `Gᵗ`: every vertex `u` reports the
true `σ` read through its own seating, i.e. the opinion
`fun i => σ (seat t u i)`. -/
noncomputable def liftAssignment (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V S) : Assignment V (P.BallAlphabet t) :=
  fun u => fun i => σ (P.seat t u i)

/-! ## Completeness -/

/-- Membership characterization of an edge of `powerEdges`: it is one of the
`(u, v)`-labelled edges and there is a length-`t` walk from `u` to `v`. -/
theorem mem_powerEdges {P : PoweringData V S} {t : ℕ}
    {e : ConstraintEdge V (P.BallAlphabet t)} :
    e ∈ P.powerEdges t ↔
      ∃ u v : V, 0 < (P.toGraph.finsetWalkLength t u v).card ∧
        e = { fst := u, snd := v, rel := P.walkEdgeRel t u v } := by
  unfold powerEdges
  simp only [Multiset.mem_bind, Finset.mem_val, Finset.mem_univ, true_and,
    Multiset.mem_replicate, ne_eq]
  constructor
  · rintro ⟨u, v, hc, he⟩
    exact ⟨u, v, Nat.pos_of_ne_zero hc, he⟩
  · rintro ⟨u, v, hc, he⟩
    exact ⟨u, v, Nat.pos_iff_ne_zero.mp hc, he⟩

/-- **Completeness of powering.**  If `σ` satisfies every `rel`-edge of `G`
(i.e. for all adjacent `x y`, `(σ x, σ y) ∈ rel x y`), then `liftAssignment σ`
satisfies the powered graph `Gᵗ`. -/
theorem power_satisfies_liftAssignment (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V S)
    (hσ : ∀ x y : V, P.toGraph.Adj x y → (σ x, σ y) ∈ P.rel x y) :
    (P.power t).Satisfies (P.liftAssignment t σ) := by
  intro e he
  rw [power] at he
  rw [mem_powerEdges] at he
  obtain ⟨u, v, _hc, rfl⟩ := he
  -- the constraint is `walkEdgeRel t u v`; provide the witness `σ`
  rw [SatisfiesEdge, mem_walkEdgeRel]
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro i; rfl
  · intro i; rfl
  · intro x _ y _ hadj
    exact hσ x y hadj

/-- If `G` is `rel`-satisfiable in the sense that some assignment satisfies all
edges of `toGraph`, then `Gᵗ` is satisfiable. -/
theorem power_satisfiable (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V S)
    (hσ : ∀ x y : V, P.toGraph.Adj x y → (σ x, σ y) ∈ P.rel x y) :
    (P.power t).Satisfiable :=
  ⟨P.liftAssignment t σ, power_satisfies_liftAssignment P t σ hσ⟩

/-- **Completeness in terms of `UNSAT`.**  If there is an assignment satisfying
all `rel`-edges of `G`, then `UNSAT(Gᵗ) = 0`.

Needs the `Fintype`/`DecidableEq`/`Nonempty` instances on the powered alphabet
`BallAlphabet P t = Fin (ballCap t) → S`, which are derived (as a Pi type over a
finite index into a finite, nonempty `S`) from those of `S`. -/
theorem UNSAT_power_eq_zero_of_unsat_eq_zero [Nonempty S]
    (P : PoweringData V S) (t : ℕ) (σ : Assignment V S)
    (hσ : ∀ x y : V, P.toGraph.Adj x y → (σ x, σ y) ∈ P.rel x y) :
    (P.power t).UNSAT = 0 :=
  (UNSAT_eq_zero_iff_satisfiable (P.power t)).mpr
    (power_satisfiable P t σ hσ)

/-! ## Soundness

The soundness (amplification) half of Lemma 1.6 is proved for Dinur's self-looped
walk measure in `PCP.Dinur.SelfLoop.Amplification`
(`PoweringData.lazy_UNSAT_selfLoopPower_ge_amplified`, the §6.1 amplification
inequality for `selfLoopUNSAT`); the finite uniform `ConstraintGraph` realization is
`PoweringData.selfLoopPower` in `PCP.Dinur.SelfLoop.FinitePower`. -/

end PoweringData

end
end PCP.Dinur
