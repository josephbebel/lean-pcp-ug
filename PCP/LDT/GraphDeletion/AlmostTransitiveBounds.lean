import PCP.LDT.Graph.AlmostTransitive
import PCP.LDT.GraphDeletion.Accounting

/-!
# Operation 2 deletion bounds from almost-transitivity

The Raz–Safra graph-partition proof used in the Moshkovitz–Raz (MR) low-degree test combines
three ingredients: almost-transitivity of the consistency graph, the invariants of the deletion
process, and the count of deleted edges.

`PCP.LDT.GraphDeletion.Accounting` proves the count from a per-fiber bound. This file derives
that per-fiber bound from almost-transitivity: if every `w ∈ N` satisfies `E w v` for a pivot `v`,
and `u ≠ v` with `¬ E u v`, then the `w ∈ N` with `E u w` are common neighbors of the nonedge
`(u, v)`, so there are at most `ε |V|` of them. Summing over the steps gives the `(α/2) |V|²`
Operation 2 bound (`highDegreeDeletionSum_le_of_almostTransitive`).
-/

namespace PCP.Graph



noncomputable section

variable {V I : Type*}

section Fiber

variable [Fintype V] [Nonempty V] [DecidableEq V]

/--
If `E` is `ε`-almost transitive, a distinct nonedge `(u, v)` has at most `ε |V|` common
neighbors.
-/
theorem commonNeighborFinset_card_le_of_almostTransitive
    (E : V → V → Prop) {ε : ℝ} (hAT : AlmostTransitive E ε)
    {u v : V} (hne : u ≠ v) (huv : ¬ E u v) :
    ((commonNeighborFinset E u v).card : ℝ) ≤
      ε * (Fintype.card V : ℝ) := by
  have hprob := hAT u v hne huv
  rw [commonNeighborProb_eq_card_div] at hprob
  have hcard_pos : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card V)
  exact (div_le_iff₀ hcard_pos).1 hprob

omit [Nonempty V] in
/--
If `E w v` for every `w ∈ N`, then the `E`-fiber from `u` into `N` is contained in the
common-neighbor set of `(u, v)`.
-/
theorem directedEdgeFiberCard_le_commonNeighborFinset_card
    (E : V → V → Prop) {u v : V} (N : Finset V)
    (hN : ∀ w : V, w ∈ N → E w v) :
    directedEdgeFiberCard E N u ≤ (commonNeighborFinset E u v).card := by
  classical
  unfold directedEdgeFiberCard commonNeighborFinset commonNeighborEvent
  exact Finset.card_le_card (by
    intro w hw
    simp at hw ⊢
    exact ⟨hw.2, hN w hw.1⟩)

/--
Per-fiber Operation 2 bound from almost-transitivity: for a distinct nonedge `(u, v)` and a set
`N` with `E w v` for all `w ∈ N`, the vertices `w ∈ N` with `E u w` are common neighbors of
`(u, v)`, so there are at most `ε |V|` of them.
-/
theorem directedEdgeFiberCard_le_of_almostTransitive
    (E : V → V → Prop) {ε : ℝ} (hAT : AlmostTransitive E ε)
    {u v : V} (hne : u ≠ v) (huv : ¬ E u v) (N : Finset V)
    (hN : ∀ w : V, w ∈ N → E w v) :
    (directedEdgeFiberCard E N u : ℝ) ≤
      ε * (Fintype.card V : ℝ) := by
  have hsubsetNat :=
    directedEdgeFiberCard_le_commonNeighborFinset_card
      (u := u) (v := v) E N hN
  have hsubset :
      (directedEdgeFiberCard E N u : ℝ) ≤
        ((commonNeighborFinset E u v).card : ℝ) := by
    exact_mod_cast hsubsetNat
  have hcommon := commonNeighborFinset_card_le_of_almostTransitive E hAT hne huv
  exact hsubset.trans hcommon

/--
Set form of `directedEdgeFiberCard_le_of_almostTransitive`: if every `u ∈ D` satisfies `u ≠ v`
and `¬ E u v`, and every `w ∈ N` satisfies `E w v`, then every `D`-fiber into `N` has at most
`ε |V|` elements.
-/
theorem directedEdgeFiberCard_le_of_almostTransitive_sets
    (E : V → V → Prop) {ε : ℝ} (hAT : AlmostTransitive E ε)
    (D N : Finset V) (v : V)
    (hD_ne : ∀ u : V, u ∈ D → u ≠ v)
    (hD : ∀ u : V, u ∈ D → ¬ E u v)
    (hN : ∀ w : V, w ∈ N → E w v) :
    ∀ u : V, u ∈ D →
      (directedEdgeFiberCard E N u : ℝ) ≤
        ε * (Fintype.card V : ℝ) := by
  intro u hu
  exact directedEdgeFiberCard_le_of_almostTransitive
    E hAT (hD_ne u hu) (hD u hu) N hN

/--
Under the hypotheses of `directedEdgeFiberCard_le_of_almostTransitive_sets`, there are at most
`|D| ε |V|` directed `E`-pairs from `D` to `N`; this bounds the edges deleted by one Operation 2
step.
-/
theorem directedEdgesBetweenFinset_card_le_of_almostTransitive
    (E : V → V → Prop) {ε : ℝ} (hAT : AlmostTransitive E ε)
    (D N : Finset V) (v : V)
    (hD_ne : ∀ u : V, u ∈ D → u ≠ v)
    (hD : ∀ u : V, u ∈ D → ¬ E u v)
    (hN : ∀ w : V, w ∈ N → E w v) :
    ((directedEdgesBetweenFinset E D N).card : ℝ) ≤
      (D.card : ℝ) * ε * (Fintype.card V : ℝ) := by
  exact directedEdgesBetweenFinset_card_le_of_fiber_card_le
    (V := V) E D N
    (directedEdgeFiberCard_le_of_almostTransitive_sets
      E hAT D N v hD_ne hD hN)

end Fiber

section OperationTwo

variable [Fintype V] [Nonempty V] [DecidableEq V] [Fintype I]

/--
Operation 2 accounting with the per-fiber estimate derived from almost-transitivity. Suppose
`ε ≤ α²`, each `N_i` has more than `2α|V|` vertices `w`, all with `E w (pivot i)`, each `u ∈ D_i`
satisfies `u ≠ pivot i` and `¬ E u (pivot i)`, the charge of the pairs `D_i × N_i` into `V × V` is
injective, and step `i` deletes at most the number of directed `E`-pairs from `D_i` to `N_i`.
Then all steps together delete at most `(α/2) |V|²` edges.
-/
theorem highDegreeDeletionSum_le_of_almostTransitive
    (E : V → V → Prop) {ε α : ℝ} (hAT : AlmostTransitive E ε)
    (pivot : I → V) (D N : I → Finset V)
    (charge : (Sigma fun i : I => (D i) × (N i)) → V × V)
    (hcharge : Function.Injective charge)
    (deletedAt : I → ℝ) (hα_nonneg : 0 ≤ α)
    (hε_le : ε ≤ α ^ (2 : ℕ))
    (hN_large : ∀ i : I, 2 * α * (Fintype.card V : ℝ) < ((N i).card : ℝ))
    (hD_ne : ∀ (i : I) (u : V), u ∈ D i → u ≠ pivot i)
    (hD_sep : ∀ (i : I) (u : V), u ∈ D i → ¬ E u (pivot i))
    (hN_neigh : ∀ (i : I) (w : V), w ∈ N i → E w (pivot i))
    (hdeleted : ∀ i : I,
      deletedAt i ≤ ((directedEdgesBetweenFinset E (D i) (N i)).card : ℝ)) :
    (∑ i : I, deletedAt i) ≤
      (α / 2) * (Fintype.card V : ℝ) ^ (2 : ℕ) := by
  exact highDegreeDeletionSum_le_of_fiber_card_bounds
    (V := V)
    (R := fun _i => E)
    D N charge hcharge deletedAt hα_nonneg hε_le hN_large
    hdeleted
    (fun i => directedEdgeFiberCard_le_of_almostTransitive_sets
      E hAT (D i) (N i) (pivot i) (hD_ne i) (hD_sep i) (hN_neigh i))

end OperationTwo

end

end PCP.Graph
