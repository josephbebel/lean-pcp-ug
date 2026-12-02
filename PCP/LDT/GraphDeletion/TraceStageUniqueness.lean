import PCP.LDT.GraphDeletion.TraceInvariant
import PCP.LDT.GraphDeletion.OperationTwoCharge

/-!
# Each vertex and each pair is charged at most once

In the Raz–Safra deletion process (as used in the Moshkovitz–Raz low-degree test), an Operation 1
step is charged to its pivot and an Operation 2 pair `(d, n) ∈ D_i × N_i` to the step at which it
becomes disconnected. Neither is charged twice. An Operation 1 pivot lies in a nontrivial
component when chosen and is isolated afterwards, so no later step chooses it. An Operation 2 pair
stays disconnected after step `i`, while every pair in a later `D_j × N_j` is connected through the
pivot of step `j`.

This file proves both facts: injectivity of the Operation 1 pivot choice, giving the `2α|V|²`
bound, and injectivity of `operationTwoPairCharge`, giving with almost-transitivity the
`(α/2)|V|²` bound (`highDegreeDeletionSum_le_of_almostTransitive_trace_separated_after`).
-/

namespace PCP.Graph



noncomputable section

variable {V I : Type*}

/-! ## Operation 1 -/

/--
The vertex chosen at each step `i` lies in a nontrivial component of `Ecur i`: it reaches some
other vertex.
-/
def OperationOneChosenNontrivialAt
    (Ecur : I → V → V → Prop) (chosen : I → V) : Prop :=
  ∀ i : I, ∃ u : V, u ≠ chosen i ∧ graphReach (Ecur i) (chosen i) u

/--
After Operation 1 chooses a vertex, that vertex is isolated from every
distinct vertex in every later current graph.
-/
def OperationOneChosenIsolatedAfter
    [LT I] (Ecur : I → V → V → Prop) (chosen : I → V) : Prop :=
  ∀ (i j : I) (u : V), i < j → u ≠ chosen i → ¬ graphReach (Ecur j) (chosen i) u

section OperationOne

variable [LinearOrder I] {Ecur : I → V → V → Prop} {chosen : I → V}

/--
Operation 1 pivots are distinct: if each chosen vertex lies in a nontrivial component when chosen
and is isolated in every later graph, the choice map is injective.
-/
theorem operationOne_chosen_injective_of_isolated_after_nontrivial
    (hisolated : OperationOneChosenIsolatedAfter Ecur chosen)
    (hnontrivial : OperationOneChosenNontrivialAt Ecur chosen) :
    Function.Injective chosen := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · rcases hnontrivial j with ⟨u, hu_ne, hu_reach⟩
    have hu_ne_i : u ≠ chosen i := by
      intro hui
      exact hu_ne (hui.trans hij)
    have hreach_i : graphReach (Ecur j) (chosen i) u := by
      simpa [hij] using hu_reach
    exact False.elim ((hisolated i j u hlt hu_ne_i) hreach_i)
  · exact heq
  · rcases hnontrivial i with ⟨u, hu_ne, hu_reach⟩
    have hu_ne_j : u ≠ chosen j := by
      intro huj
      exact hu_ne (huj.trans hij.symm)
    have hreach_j : graphReach (Ecur i) (chosen j) u := by
      simpa [hij] using hu_reach
    exact False.elim ((hisolated j i u hgt hu_ne_j) hreach_j)

section OperationOneAccounting

variable [Fintype V] [Fintype I]
variable {Ecur : I → V → V → Prop} {chosen : I → V}

/--
Operation 1 accounting: if each chosen vertex lies in a nontrivial component when chosen and is
isolated in every later graph, and each step deletes at most `2α|V|` edges, then all steps
together delete at most `2α|V|²` edges.
-/
theorem lowDegreeDeletionSum_le_of_isolated_after_nontrivial
    (lowDeleted : I → ℝ) {α : ℝ} (hα_nonneg : 0 ≤ α)
    (hisolated : OperationOneChosenIsolatedAfter Ecur chosen)
    (hnontrivial : OperationOneChosenNontrivialAt Ecur chosen)
    (hdeleted : ∀ i : I,
      lowDeleted i ≤ 2 * α * (Fintype.card V : ℝ)) :
    (∑ i : I, lowDeleted i) ≤
      2 * α * (Fintype.card V : ℝ) ^ (2 : ℕ) :=
  lowDegreeDeletionSum_le
    (V := V) chosen
    (operationOne_chosen_injective_of_isolated_after_nontrivial
      (Ecur := Ecur) hisolated hnontrivial)
    lowDeleted hα_nonneg hdeleted

end OperationOneAccounting

end OperationOne

/-! ## Operation 2 -/

/--
At each step `i`, every `d ∈ D i` and `n ∈ N i` are connected in `Ecur i`.
-/
def OperationTwoPairsConnectedAt
    [Fintype V] (Ecur : I → V → V → Prop) (D N : I → Finset V) : Prop :=
  ∀ (i : I) (d n : V), d ∈ D i → n ∈ N i → graphReach (Ecur i) d n

/--
For `i < j`, every `d ∈ D i` and `n ∈ N i` are disconnected in `Ecur j`.
-/
def OperationTwoPairsSeparatedAfter
    [Fintype V] [LT I] (Ecur : I → V → V → Prop) (D N : I → Finset V) : Prop :=
  ∀ (i j : I) (d n : V), i < j → d ∈ D i → n ∈ N i →
    ¬ graphReach (Ecur j) d n

section Connectivity

variable [Fintype V] {E : V → V → Prop} {pivot d n : V}

/--
If `d` is in the defect set of `pivot` and `n` is a current neighbor of
`pivot`, then `d` and `n` are connected in the current graph: go from `d` back
to `pivot`, then across the neighbor edge.
-/
theorem graphReach_of_mem_defect_and_neighbor
    (hd : d ∈ graphDefectFinset E pivot)
    (hn : n ∈ graphNeighborFinset E pivot) :
    graphReach E d n := by
  have hd_info :=
    (mem_graphDefectFinset_iff (E := E) (v := pivot) (w := d)).1 hd
  have hn_adj :=
    (mem_graphNeighborFinset_iff (E := E) (v := pivot) (w := n)).1 hn
  exact graphReach_tail (graphReach_symm hd_info.1) hn_adj

end Connectivity

section StageUniqueness

variable [Fintype V] [LinearOrder I]
variable {Ecur : I → V → V → Prop} {D N : I → Finset V}

omit [LinearOrder I] in
/--
If each `D i` lies in the defect set and each `N i` in the neighbor set of `pivot i` in `Ecur i`,
then `OperationTwoPairsConnectedAt` holds.
-/
theorem operationTwoPairsConnectedAt_of_defect_neighbor
    (pivot : I → V)
    (hD : ∀ (i : I) (d : V), d ∈ D i →
      d ∈ graphDefectFinset (Ecur i) (pivot i))
    (hN : ∀ (i : I) (n : V), n ∈ N i →
      n ∈ graphNeighborFinset (Ecur i) (pivot i)) :
    OperationTwoPairsConnectedAt Ecur D N := by
  intro i d n hd hn
  exact graphReach_of_mem_defect_and_neighbor
    (E := Ecur i) (pivot := pivot i) (hD i d hd) (hN i n hn)

/--
If pairs of step `i` are disconnected at every later step and connected at their own step, then
no ordered pair lies in `D_i × N_i` and `D_j × N_j` for two different steps `i ≠ j`.
-/
theorem operationTwo_stageUnique_of_separated_after_connected
    (hsep : OperationTwoPairsSeparatedAfter Ecur D N)
    (hconn : OperationTwoPairsConnectedAt Ecur D N) :
    ∀ (i j : I) (d n : V), d ∈ D i → n ∈ N i → d ∈ D j → n ∈ N j →
      i = j := by
  intro i j d n hdi hni hdj hnj
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim ((hsep i j d n hij hdi hni) (hconn j d n hdj hnj))
  · exact hij
  · exact False.elim ((hsep j i d n hij hdj hnj) (hconn i d n hdi hni))

/--
If pairs of step `i` are disconnected at every later step, and `D i`, `N i` lie in the defect and
neighbor sets of `pivot i` in `Ecur i`, then no ordered pair lies in `D_i × N_i` for two different
steps.
-/
theorem operationTwo_stageUnique_of_separated_after_defect_neighbor
    (pivot : I → V)
    (hsep : OperationTwoPairsSeparatedAfter Ecur D N)
    (hD : ∀ (i : I) (d : V), d ∈ D i →
      d ∈ graphDefectFinset (Ecur i) (pivot i))
    (hN : ∀ (i : I) (n : V), n ∈ N i →
      n ∈ graphNeighborFinset (Ecur i) (pivot i)) :
    ∀ (i j : I) (d n : V), d ∈ D i → n ∈ N i → d ∈ D j → n ∈ N j →
      i = j :=
  operationTwo_stageUnique_of_separated_after_connected
    (Ecur := Ecur) (D := D) (N := N) hsep
    (operationTwoPairsConnectedAt_of_defect_neighbor
      (Ecur := Ecur) (D := D) (N := N) pivot hD hN)

/--
Under the hypotheses of `operationTwo_stageUnique_of_separated_after_defect_neighbor`, the
Operation 2 charge `operationTwoPairCharge D N` is injective.
-/
theorem operationTwoPairCharge_injective_of_separated_after_defect_neighbor
    (pivot : I → V)
    (hsep : OperationTwoPairsSeparatedAfter Ecur D N)
    (hD : ∀ (i : I) (d : V), d ∈ D i →
      d ∈ graphDefectFinset (Ecur i) (pivot i))
    (hN : ∀ (i : I) (n : V), n ∈ N i →
      n ∈ graphNeighborFinset (Ecur i) (pivot i)) :
    Function.Injective (operationTwoPairCharge D N) :=
  operationTwoPairCharge_injective_of_stage_unique D N
    (operationTwo_stageUnique_of_separated_after_defect_neighbor
      (Ecur := Ecur) (D := D) (N := N) pivot hsep hD hN)

section OperationTwoAccounting

variable [Nonempty V] [DecidableEq V] [Fintype I]
variable {Ecur : I → V → V → Prop} {D N : I → Finset V}

/--
Operation 2 accounting from the trace invariants: the separation of earlier pairs makes
`operationTwoPairCharge` injective, and the defect and neighbor hypotheses let the
almost-transitivity bound apply at each step, so all Operation 2 steps together delete at most
`(α/2)|V|²` edges.
-/
theorem highDegreeDeletionSum_le_of_almostTransitive_trace_separated_after
    (E₀ : V → V → Prop) {ε α : ℝ} (hAT : AlmostTransitive E₀ ε)
    (hsub : ∀ i : I, GraphSubrelation (Ecur i) E₀)
    (hsymm₀ : ∀ a b : V, E₀ a b → E₀ b a)
    (hdeletedSep : ∀ i : I, DeletedOriginalEdgesSeparated E₀ (Ecur i))
    (pivot : I → V)
    (hstageSep : OperationTwoPairsSeparatedAfter Ecur D N)
    (deletedAt : I → ℝ) (hα_nonneg : 0 ≤ α)
    (hε_le : ε ≤ α ^ (2 : ℕ))
    (hN_large : ∀ i : I, 2 * α * (Fintype.card V : ℝ) < ((N i).card : ℝ))
    (hD : ∀ (i : I) (d : V), d ∈ D i →
      d ∈ graphDefectFinset (Ecur i) (pivot i))
    (hN : ∀ (i : I) (n : V), n ∈ N i →
      n ∈ graphNeighborFinset (Ecur i) (pivot i))
    (hdeleted : ∀ i : I,
      deletedAt i ≤
        ((directedEdgesBetweenFinset (Ecur i) (D i) (N i)).card : ℝ)) :
    (∑ i : I, deletedAt i) ≤
      (α / 2) * (Fintype.card V : ℝ) ^ (2 : ℕ) :=
  highDegreeDeletionSum_le_of_almostTransitive_trace
    (V := V) (I := I) E₀ Ecur hAT hsub hsymm₀ hdeletedSep
    pivot D N (operationTwoPairCharge D N)
    (operationTwoPairCharge_injective_of_separated_after_defect_neighbor
      (Ecur := Ecur) (D := D) (N := N) pivot hstageSep hD hN)
    deletedAt hα_nonneg hε_le hN_large hD hN hdeleted

end OperationTwoAccounting

end StageUniqueness

end

end PCP.Graph
