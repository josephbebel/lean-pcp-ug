import PCP.LDT.Graph.FinalFailure
import Probability.Events.Card

/-!
# Connected-component partition of the final graph

The graph-partition lemma of Raz–Safra, as used by Moshkovitz–Raz (MR) in *Sub-constant error
low degree test of almost-linear size*, is proved by a deletion process and partitions the
final graph into its connected components (`graphComponentPart`). This file proves the finite
facts about that partition:

* equality of component labels is equivalent to graph reachability;
* the mass of a component label is its cardinality divided by the number of vertices;
* if the deletion process has no remaining Operation 2, each component is a clique;
* if it has no remaining Operation 1, each nontrivial component has mass above `2α`, so it is
  a large part in the sense of `largePartFinset`.
-/

namespace PCP.Graph

open Probability

noncomputable section

variable {V : Type*}

section Reachability

variable [Fintype V] {E : V → V → Prop} {u v : V}

/-- Equal connected-component finsets imply reachability. -/
theorem graphReach_of_graphComponentFinset_eq
    (hcomp : graphComponentFinset E u = graphComponentFinset E v) :
    graphReach E u v := by
  have hv : v ∈ graphComponentFinset E v :=
    (mem_graphComponentFinset_iff (E := E) (v := v) (w := v)).2
      (graphReach_refl E v)
  have hvu : v ∈ graphComponentFinset E u := by
    rw [hcomp]
    exact hv
  exact (mem_graphComponentFinset_iff (E := E) (v := u) (w := v)).1 hvu

/-- Component finsets are equal exactly for reachable vertices. -/
theorem graphComponentFinset_eq_iff_reachable :
    graphComponentFinset E u = graphComponentFinset E v ↔ graphReach E u v := by
  constructor
  · exact graphReach_of_graphComponentFinset_eq
  · intro hreach
    exact graphComponentFinset_eq_of_reachable (E := E) hreach

/-- Equality of component-partition labels is reachability. -/
theorem graphComponentPart_eq_iff_reachable :
    graphComponentPart E u = graphComponentPart E v ↔ graphReach E u v := by
  exact graphComponentFinset_eq_iff_reachable (E := E) (u := u) (v := v)

end Reachability

section Mass

variable [Fintype V] {E : V → V → Prop}

/--
The probability mass of the component label of `v` is exactly the cardinality
of `v`'s connected component divided by `|V|`.
-/
theorem partMass_graphComponentPart_eq_component_card_div (v : V) :
    partMass (graphComponentPart E) (graphComponentPart E v) =
      ((graphComponentFinset E v).card : ℝ) / (Fintype.card V : ℝ) := by
  classical
  have hevent :
      (fun u : V => graphComponentPart E u = graphComponentPart E v) =
        (fun u : V => u ∈ graphComponentFinset E v) := by
    funext u
    apply propext
    constructor
    · intro hu
      have hreach : graphReach E v u :=
        (graphComponentFinset_eq_iff_reachable (E := E) (u := v) (v := u)).1 hu.symm
      exact (mem_graphComponentFinset_iff (E := E) (v := v) (w := u)).2 hreach
    · intro hu
      have hreach :=
        (mem_graphComponentFinset_iff (E := E) (v := v) (w := u)).1 hu
      exact (graphComponentFinset_eq_of_reachable (E := E) hreach).symm
  rw [partMass, hevent, eventProb_mem_finset]

end Mass

section LargeComponentMass

variable [Fintype V] {E : V → V → Prop}

/--
A positive-mass part of the component partition has a representative vertex, so a component
label `i : Finset V` of positive mass is `graphComponentFinset E v` for some `v`.
-/
theorem exists_vertex_of_graphComponentPart_partMass_pos
    {i : Finset V} (hpos : 0 < partMass (graphComponentPart E) i) :
    ∃ v : V, graphComponentPart E v = i := by
  by_contra hnone
  push Not at hnone
  have hevent :
      (fun v : V => graphComponentPart E v = i) =
        fun _v : V => False := by
    funext v
    simp [hnone v]
  rw [partMass, hevent, eventProb_false] at hpos
  linarith

/--
A part in `largePartFinset (graphComponentPart E) θ` with `0 < θ` is the component of some
vertex `v` with at least `θ |V|` elements.
-/
theorem exists_component_card_ge_threshold_mul_of_mem_largePartFinset
    [Nonempty V]
    {θ : ℝ} (hθ_pos : 0 < θ)
    {i : Finset V}
    (hi : i ∈ largePartFinset (graphComponentPart E) θ) :
    ∃ v : V, graphComponentPart E v = i ∧
      θ * (Fintype.card V : ℝ) ≤ ((graphComponentFinset E v).card : ℝ) := by
  classical
  have hmass : θ ≤ partMass (graphComponentPart E) i := by
    exact (Finset.mem_filter.mp hi).2
  have hmass_pos : 0 < partMass (graphComponentPart E) i :=
    hθ_pos.trans_le hmass
  rcases exists_vertex_of_graphComponentPart_partMass_pos
      (E := E) (i := i) hmass_pos with
    ⟨v, hv⟩
  refine ⟨v, hv, ?_⟩
  have hmass_v :
      θ ≤
        ((graphComponentFinset E v).card : ℝ) / (Fintype.card V : ℝ) := by
    rw [← partMass_graphComponentPart_eq_component_card_div (E := E) v]
    simpa [hv]
  have hV_pos : 0 < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos
  exact (le_div_iff₀ hV_pos).1 hmass_v

end LargeComponentMass

section StableComponents

variable [Fintype V]
variable {E : V → V → Prop} {u v : V}

/--
If Operation 2 is unavailable, two distinct vertices with the same final
component label are adjacent.  This is the component-label form of the final
clique conclusion.
-/
theorem graphAdj_of_graphComponentPart_eq_of_noOperationTwo
    (hno2 : GraphNoOperationTwo E)
    (hsame : graphComponentPart E u = graphComponentPart E v)
    (hne : v ≠ u) :
    graphAdj E u v := by
  have hreach : graphReach E u v :=
    (graphComponentPart_eq_iff_reachable (E := E) (u := u) (v := v)).1 hsame
  exact graph_component_clique_of_noOperationTwo
    (E := E) (v := u) (u := v) hno2 hreach hne

/--
Every final component selected as a large part is a clique when Operation 2 is unavailable.
-/
theorem graphComponentPart_largePart_clique_of_noOperationTwo
    {θ : ℝ} (hno2 : GraphNoOperationTwo E)
    {i : Finset V} (hi : i ∈ largePartFinset (graphComponentPart E) θ)
    {u v : V} (hu : graphComponentPart E u = i) (hv : graphComponentPart E v = i)
    (hne : v ≠ u) :
    graphAdj E u v := by
  have _hmass : θ ≤ partMass (graphComponentPart E) i :=
    (Finset.mem_filter.mp hi).2
  exact graphAdj_of_graphComponentPart_eq_of_noOperationTwo
    (E := E) hno2 (hu.trans hv.symm) hne

variable [Nonempty V]

/--
If Operation 1 is unavailable, a nontrivial final component has mass larger
than `2α`.
-/
theorem partMass_graphComponentPart_gt_two_mul_of_noOperationOne
    {α : ℝ} (hno1 : GraphNoOperationOne E α)
    (hsame : graphComponentPart E u = graphComponentPart E v)
    (hne : v ≠ u) :
    2 * α < partMass (graphComponentPart E) (graphComponentPart E u) := by
  have hreach : graphReach E u v :=
    (graphComponentPart_eq_iff_reachable (E := E) (u := u) (v := v)).1 hsame
  have hcard :=
    graph_nontrivial_component_card_gt_of_noOperationOne
      (E := E) (v := u) (u := v) hno1 hreach hne
  rw [partMass_graphComponentPart_eq_component_card_div (E := E) u]
  have hV_pos : 0 < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos
  exact (lt_div_iff₀ hV_pos).2 hcard

/--
If Operation 1 is unavailable, every nontrivial final component is a large part at threshold
`2α`.
-/
theorem graphComponentPart_mem_largePartFinset_two_mul_of_noOperationOne
    {α : ℝ} (hno1 : GraphNoOperationOne E α)
    (hsame : graphComponentPart E u = graphComponentPart E v)
    (hne : v ≠ u) :
    graphComponentPart E u ∈
      largePartFinset (graphComponentPart E) (2 * α) := by
  classical
  have hmass :=
    partMass_graphComponentPart_gt_two_mul_of_noOperationOne
      (E := E) (u := u) (v := v) hno1 hsame hne
  simp [largePartFinset, hmass.le]

end StableComponents

end

end PCP.Graph
