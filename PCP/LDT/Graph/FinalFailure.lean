import PCP.LDT.GraphDeletion.Accounting
import PCP.LDT.Graph.StablePartition

/-!
# Final graph partition failures

In the Raz–Safra deletion proof, the final partition is into the connected components of the
final graph `Efinal`. An edge of the original graph `E₀` whose endpoints land in different final
parts must therefore be absent from `Efinal`. This file proves that inclusion and the resulting
bound of the partition-failure count by the number of ordered edges of `E₀` missing from
`Efinal`.
-/

namespace PCP.Graph



noncomputable section

variable {V ι : Type*}

/-- A partition map is constant on final connected components. -/
def GraphReachRespectsPart (Efinal : V → V → Prop) (part : V → ι) : Prop :=
  ∀ u v : V, graphReach Efinal u v → part u = part v

/--
The final partition label: send a vertex to its connected component in the final graph, as a
finset.
-/
def graphComponentPart [Fintype V] (Efinal : V → V → Prop) (v : V) : Finset V :=
  graphComponentFinset Efinal v

/-- Ordered edges of the original graph `E₀` that are absent from the final graph `Efinal`. -/
def missingCurrentOrderedEdge
    (E₀ Efinal : V → V → Prop) (uv : V × V) : Prop :=
  E₀ uv.1 uv.2 ∧ ¬ Efinal uv.1 uv.2

section Failure

variable {E₀ Efinal : V → V → Prop} {part : V → ι}

/-- The component partition `graphComponentPart Efinal` is constant on connected components. -/
theorem graphReachRespectsPart_componentPart [Fintype V] :
    GraphReachRespectsPart Efinal (graphComponentPart Efinal) := by
  intro u v huv
  exact graphComponentFinset_eq_of_reachable
    (E := Efinal) (v := u) (w := v) huv

/--
If `part` is constant on connected components of `Efinal`, then every partition-failure edge of
`E₀` is missing from `Efinal`.
-/
theorem partitionFailure_imp_missingCurrentOrderedEdge
    (hpart : GraphReachRespectsPart Efinal part) {uv : V × V}
    (hfail : partitionFailure (V := V) (ι := ι) E₀ part uv) :
    missingCurrentOrderedEdge E₀ Efinal uv := by
  rcases hfail with ⟨hE, hpart_ne⟩
  refine ⟨hE, ?_⟩
  intro hfinal
  have hreach : graphReach Efinal uv.1 uv.2 :=
    graphReach_single (Or.inl hfinal)
  exact hpart_ne (hpart uv.1 uv.2 hreach)

/--
Counting form of `partitionFailure_imp_missingCurrentOrderedEdge`.
-/
theorem eventCard_partitionFailure_le_missingCurrentOrderedEdge
    [Fintype V] [DecidableEq V]
    (E₀ Efinal : V → V → Prop) (part : V → ι)
    (hpart : GraphReachRespectsPart Efinal part) :
    (eventCard (partitionFailure (V := V) (ι := ι) E₀ part) : ℝ) ≤
      (eventCard (missingCurrentOrderedEdge E₀ Efinal) : ℝ) := by
  classical
  unfold eventCard
  exact_mod_cast Finset.card_le_card (by
    intro uv huv
    simp at huv ⊢
    exact partitionFailure_imp_missingCurrentOrderedEdge
      (E₀ := E₀) (Efinal := Efinal) (part := part) hpart huv)

/--
If at most `badOrderedPairs` ordered edges of `E₀` are missing from `Efinal`, then at most
`badOrderedPairs` ordered edges are partition failures, for any `part` constant on the
components of `Efinal`.
-/
theorem eventCard_partitionFailure_le_of_missingCurrentOrderedEdge_le
    [Fintype V] [DecidableEq V]
    (E₀ Efinal : V → V → Prop) (part : V → ι)
    (hpart : GraphReachRespectsPart Efinal part) {badOrderedPairs : ℝ}
    (hmissing :
      (eventCard (missingCurrentOrderedEdge E₀ Efinal) : ℝ) ≤ badOrderedPairs) :
    (eventCard (partitionFailure (V := V) (ι := ι) E₀ part) : ℝ) ≤
      badOrderedPairs :=
  (eventCard_partitionFailure_le_missingCurrentOrderedEdge
    (V := V) (ι := ι) E₀ Efinal part hpart).trans hmissing

/--
For the component partition of `Efinal`, the partition-failure count is at most the number of
ordered edges of `E₀` missing from `Efinal`.
-/
theorem eventCard_partitionFailure_componentPart_le_missingCurrentOrderedEdge
    [Fintype V] [DecidableEq V]
    (E₀ Efinal : V → V → Prop) :
    (eventCard
      (partitionFailure (V := V) (ι := Finset V) E₀ (graphComponentPart Efinal)) :
        ℝ) ≤
      (eventCard (missingCurrentOrderedEdge E₀ Efinal) : ℝ) :=
  eventCard_partitionFailure_le_missingCurrentOrderedEdge
    (V := V) (ι := Finset V) E₀ Efinal (graphComponentPart Efinal)
    (graphReachRespectsPart_componentPart (Efinal := Efinal))

/--
If at most `badOrderedPairs` ordered edges of `E₀` are missing from `Efinal`, the component
partition of `Efinal` has at most `badOrderedPairs` partition failures.
-/
theorem eventCard_partitionFailure_componentPart_le_of_missingCurrentOrderedEdge_le
    [Fintype V] [DecidableEq V]
    (E₀ Efinal : V → V → Prop) {badOrderedPairs : ℝ}
    (hmissing :
      (eventCard (missingCurrentOrderedEdge E₀ Efinal) : ℝ) ≤ badOrderedPairs) :
    (eventCard
      (partitionFailure (V := V) (ι := Finset V) E₀ (graphComponentPart Efinal)) :
        ℝ) ≤ badOrderedPairs :=
  (eventCard_partitionFailure_componentPart_le_missingCurrentOrderedEdge
    (V := V) E₀ Efinal).trans hmissing

end Failure

end

end PCP.Graph
