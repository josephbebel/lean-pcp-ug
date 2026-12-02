import PCP.LDT.GraphDeletion.AlmostTransitiveBounds
import PCP.LDT.Graph.StablePartition

/-!
# The deleted-edge separation invariant and almost-transitivity

In the Raz–Safra deletion proof (as used in the Moshkovitz–Raz low-degree test),
almost-transitivity is a hypothesis about nonedges of the original graph, but Operation 2 is
applied to nonedges of the current graph after some deletions. The invariant that bridges the two
is `DeletedOriginalEdgesSeparated`: the endpoints of every deleted original edge lie in different
current components. Consequently a vertex in the component of `v` that is not adjacent to `v` in
the current graph was not adjacent to `v` in the original graph either.

This file defines the invariant and uses it to derive, for each Operation 2 step, the per-step
bound `|D| ε |V|` from almost-transitivity of the original graph, and the summed bound
`(α/2) |V|²` (`highDegreeDeletionSum_le_of_almostTransitive_trace`).
-/

namespace PCP.Graph



noncomputable section

variable {V I : Type*}

/--
Every directed edge of `Ecur` is a directed edge of `E₀`.
-/
def GraphSubrelation (Ecur E₀ : V → V → Prop) : Prop :=
  ∀ a b : V, Ecur a b → E₀ a b

/--
The current undirected graph is a subgraph of the original undirected graph.
-/
def GraphAdjSubgraph (Ecur E₀ : V → V → Prop) : Prop :=
  ∀ a b : V, graphAdj Ecur a b → graphAdj E₀ a b

/--
Every original edge that is absent from the current graph has endpoints in different connected
components of the current graph: deleted edges separate their endpoints.
-/
def DeletedOriginalEdgesSeparated (E₀ Ecur : V → V → Prop) : Prop :=
  ∀ a b : V, graphAdj E₀ a b → ¬ graphAdj Ecur a b → ¬ graphReach Ecur a b

section Basic

variable {Ecur E₀ : V → V → Prop}

theorem graphAdjSubgraph_of_subrelation
    (hsub : GraphSubrelation Ecur E₀) :
    GraphAdjSubgraph Ecur E₀ := by
  intro a b hab
  rcases hab with hab | hba
  · exact Or.inl (hsub a b hab)
  · exact Or.inr (hsub b a hba)

theorem graphDefect_original_nonadj_of_deleted_separated
    [Fintype V] {u v : V}
    (hsep : DeletedOriginalEdgesSeparated E₀ Ecur)
    (huDef : u ∈ graphDefectFinset Ecur v) :
    ¬ graphAdj E₀ v u := by
  classical
  have huInfo :=
    (mem_graphDefectFinset_iff (E := Ecur) (v := v) (w := u)).1 huDef
  intro hOrig
  exact (hsep v u hOrig huInfo.2.2) huInfo.1

theorem graphDefect_original_ordered_nonedge_of_deleted_separated
    [Fintype V] {u v : V}
    (hsep : DeletedOriginalEdgesSeparated E₀ Ecur)
    (huDef : u ∈ graphDefectFinset Ecur v) :
    ¬ E₀ u v := by
  intro huv
  exact graphDefect_original_nonadj_of_deleted_separated
    (Ecur := Ecur) (E₀ := E₀) hsep huDef (Or.inr huv)

theorem graphDefect_ne_pivot
    [Fintype V] {u v : V}
    (huDef : u ∈ graphDefectFinset Ecur v) :
    u ≠ v := by
  classical
  exact ((mem_graphDefectFinset_iff (E := Ecur) (v := v) (w := u)).1 huDef).2.1

theorem graphNeighbor_original_ordered_edge_of_subgraph
    [Fintype V] {w v : V}
    (hsubAdj : GraphAdjSubgraph Ecur E₀)
    (hsymm₀ : ∀ a b : V, E₀ a b → E₀ b a)
    (hw : w ∈ graphNeighborFinset Ecur v) :
    E₀ w v := by
  have hcur := (mem_graphNeighborFinset_iff (E := Ecur) (v := v) (w := w)).1 hw
  have horig := hsubAdj v w hcur
  rcases horig with hvw | hwv
  · exact hsymm₀ v w hvw
  · exact hwv

/--
Monotonicity of directed deletion-pair counts under inclusion of edge
relations.
-/
theorem directedEdgesBetweenFinset_card_le_of_subrelation
    [DecidableEq V] (R S : V → V → Prop) (D N : Finset V)
    (hsub : ∀ a b : V, R a b → S a b) :
    (directedEdgesBetweenFinset R D N).card ≤
      (directedEdgesBetweenFinset S D N).card := by
  classical
  unfold directedEdgesBetweenFinset
  exact Finset.card_le_card (by
    intro uv huv
    simp at huv ⊢
    exact ⟨huv.1, hsub uv.1 uv.2 huv.2⟩)

end Basic

section OperationTwo

variable [Fintype V] [Nonempty V] [DecidableEq V]

/--
Operation 2 per-step bound from the trace invariants: if `Ecur ⊆ E₀`, `E₀` is symmetric and
`ε`-almost transitive, `DeletedOriginalEdgesSeparated E₀ Ecur` holds, `D` lies in the current
defect set of `v` and `N` in its current neighbor set, then there are at most `|D| ε |V|` directed
`Ecur`-edges from `D` to `N`.

The separation invariant makes every `u ∈ D` an original nonneighbor of `v`, and `Ecur ⊆ E₀` makes
every `w ∈ N` an original neighbor; `directedEdgesBetweenFinset_card_le_of_almostTransitive`
then bounds the directed `E₀`-edges from `D` to `N`.
-/
theorem directedEdgesBetweenFinset_card_le_of_almostTransitive_trace
    (E₀ Ecur : V → V → Prop) {ε : ℝ} (hAT : AlmostTransitive E₀ ε)
    (hsub : GraphSubrelation Ecur E₀)
    (hsymm₀ : ∀ a b : V, E₀ a b → E₀ b a)
    (hsep : DeletedOriginalEdgesSeparated E₀ Ecur)
    (D N : Finset V) (v : V)
    (hD : ∀ u : V, u ∈ D → u ∈ graphDefectFinset Ecur v)
    (hN : ∀ w : V, w ∈ N → w ∈ graphNeighborFinset Ecur v) :
    ((directedEdgesBetweenFinset Ecur D N).card : ℝ) ≤
      (D.card : ℝ) * ε * (Fintype.card V : ℝ) := by
  have hsubAdj : GraphAdjSubgraph Ecur E₀ :=
    graphAdjSubgraph_of_subrelation (Ecur := Ecur) (E₀ := E₀) hsub
  have hmonoNat :
      (directedEdgesBetweenFinset Ecur D N).card ≤
        (directedEdgesBetweenFinset E₀ D N).card :=
    directedEdgesBetweenFinset_card_le_of_subrelation Ecur E₀ D N hsub
  have hmono :
      ((directedEdgesBetweenFinset Ecur D N).card : ℝ) ≤
        ((directedEdgesBetweenFinset E₀ D N).card : ℝ) := by
    exact_mod_cast hmonoNat
  have hbound :
      ((directedEdgesBetweenFinset E₀ D N).card : ℝ) ≤
        (D.card : ℝ) * ε * (Fintype.card V : ℝ) :=
    directedEdgesBetweenFinset_card_le_of_almostTransitive
      (V := V) E₀ hAT D N v
      (fun u hu => graphDefect_ne_pivot (Ecur := Ecur) (v := v) (hD u hu))
      (fun u hu =>
        graphDefect_original_ordered_nonedge_of_deleted_separated
          (Ecur := Ecur) (E₀ := E₀) hsep (hD u hu))
      (fun w hw =>
        graphNeighbor_original_ordered_edge_of_subgraph
          (Ecur := Ecur) (E₀ := E₀) hsubAdj hsymm₀ (hN w hw))
  exact hmono.trans hbound

/--
Summed Operation 2 bound from the trace invariants: under the hypotheses of
`directedEdgesBetweenFinset_card_le_of_almostTransitive_trace` at every step, with `ε ≤ α²`,
`|N_i| > 2α|V|`, an injective charge of the pairs `D_i × N_i`, and step `i` deleting at most the
directed `D_i`-to-`N_i` edges, all steps together delete at most `(α/2) |V|²` edges.
-/
theorem highDegreeDeletionSum_le_of_almostTransitive_trace
    [Fintype I]
    (E₀ : V → V → Prop) (Ecur : I → V → V → Prop)
    {ε α : ℝ} (hAT : AlmostTransitive E₀ ε)
    (hsub : ∀ i : I, GraphSubrelation (Ecur i) E₀)
    (hsymm₀ : ∀ a b : V, E₀ a b → E₀ b a)
    (hsep : ∀ i : I, DeletedOriginalEdgesSeparated E₀ (Ecur i))
    (pivot : I → V) (D N : I → Finset V)
    (charge : (Sigma fun i : I => (D i) × (N i)) → V × V)
    (hcharge : Function.Injective charge)
    (deletedAt : I → ℝ) (hα_nonneg : 0 ≤ α)
    (hε_le : ε ≤ α ^ (2 : ℕ))
    (hN_large : ∀ i : I, 2 * α * (Fintype.card V : ℝ) < ((N i).card : ℝ))
    (hD : ∀ (i : I) (u : V), u ∈ D i →
      u ∈ graphDefectFinset (Ecur i) (pivot i))
    (hN : ∀ (i : I) (w : V), w ∈ N i →
      w ∈ graphNeighborFinset (Ecur i) (pivot i))
    (hdeleted : ∀ i : I,
      deletedAt i ≤
        ((directedEdgesBetweenFinset (Ecur i) (D i) (N i)).card : ℝ)) :
    (∑ i : I, deletedAt i) ≤
      (α / 2) * (Fintype.card V : ℝ) ^ (2 : ℕ) := by
  apply highDegreeDeletionSum_le_of_raw_bound
    (V := V) D N charge hcharge deletedAt hα_nonneg hε_le hN_large
  intro i
  exact (hdeleted i).trans
    (directedEdgesBetweenFinset_card_le_of_almostTransitive_trace
      (V := V) E₀ (Ecur i) hAT (hsub i) hsymm₀ (hsep i)
      (D i) (N i) (pivot i) (hD i) (hN i))

end OperationTwo

end

end PCP.Graph
