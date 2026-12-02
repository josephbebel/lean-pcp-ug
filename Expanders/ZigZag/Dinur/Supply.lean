import Expanders.ZigZag.Construction

/-!
# Dinur's expander-existence theorem from the RVW construction

`Expanders.ZigZag.exists_edgeExpanderSupply` proves `Nonempty (EdgeExpanderSupply Unit)` from the
explicit Reingold–Vadhan–Wigderson (RVW, "Entropy waves, the zig-zag graph product, and new
constant-degree expanders") affine-plane zig-zag construction; this is Lemma 2.1 of Dinur, "The
PCP theorem by gap amplification" (J. ACM 2007).  Because that
construction imports Dinur's `EdgeExpanderSupply` structure (it is built on
`ConstraintGraph`/`edgeExpansion`/Cheeger), the existence proof cannot live in
`PCP.Dinur.Spectral.ExpanderFamily` without an import cycle.  This module proves Dinur's
`exists_edgeExpanderSupply` for an arbitrary alphabet `S`.  The spectral family
theorems `exists_expanderGraphSupply` and `exists_expanderFamily` are proved in
`Expanders.ZigZag.Dinur.Spectral`.  The exported names live in the
`PCP.Dinur.ConstraintGraph` namespace.

The `EdgeExpanderSupply` only constrains *graph structure* (degree, edge expansion), which is
independent of the constraint alphabet, so a `Unit`-constraint supply relabels to any `S` by
`relabelConstraints`, which preserves `underlyingMultiset` and hence `adjCount` / regularity /
`edgeExpansion`.
-/

open scoped BigOperators

namespace Expanders.ZigZag

open PCP.Dinur PCP.Dinur.ConstraintGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Type*}

/-- Relabel a `Unit`-constraint graph to alphabet `S` (endpoints unchanged, constraints
replaced by `∅`).  Used only to transport an `EdgeExpanderSupply Unit` to arbitrary `S`. -/
def relabelConstraints (G : ConstraintGraph V Unit) : ConstraintGraph V S :=
  ⟨G.edges.map (fun e => ⟨e.fst, e.snd, (∅ : Finset (S × S))⟩)⟩

omit [Fintype V] [DecidableEq V] in
@[simp] lemma underlyingMultiset_relabelConstraints (G : ConstraintGraph V Unit) :
    underlyingMultiset (relabelConstraints (S := S) G) = underlyingMultiset G := by
  unfold relabelConstraints underlyingMultiset
  rw [Multiset.map_map]
  rfl

omit [Fintype V] in
@[simp] lemma adjCount_relabelConstraints (G : ConstraintGraph V Unit) (i j : V) :
    (relabelConstraints (S := S) G).adjCount i j = G.adjCount i j := by
  unfold ConstraintGraph.adjCount
  rw [underlyingMultiset_relabelConstraints]

lemma isRegularWithLoops_relabelConstraints {G : ConstraintGraph V Unit} {d : ℕ}
    (h : G.IsRegularWithLoops d) :
    (relabelConstraints (S := S) G).IsRegularWithLoops d := by
  intro i
  simp_rw [adjCount_relabelConstraints]
  exact h i

omit [Fintype V] in
@[simp] lemma cutEdgeCount_relabelConstraints (G : ConstraintGraph V Unit) (X : Finset V) :
    (relabelConstraints (S := S) G).cutEdgeCount X = G.cutEdgeCount X := by
  unfold ConstraintGraph.cutEdgeCount
  rw [underlyingMultiset_relabelConstraints]

@[simp] lemma edgeExpansion_relabelConstraints (G : ConstraintGraph V Unit) :
    (relabelConstraints (S := S) G).edgeExpansion = G.edgeExpansion := by
  unfold ConstraintGraph.edgeExpansion
  simp_rw [cutEdgeCount_relabelConstraints]

/-- Transport an `EdgeExpanderSupply Unit` to an arbitrary alphabet `S` (same degree, same
expansion bound — only the constraint labels change, which `edgeExpansion`/regularity ignore). -/
def edgeExpanderSupplyRelabel (E : EdgeExpanderSupply Unit) : EdgeExpanderSupply S where
  d := E.d
  h := E.h
  d_pos := E.d_pos
  h_pos := E.h_pos
  graph := fun n => relabelConstraints (E.graph n)
  regular := fun n => isRegularWithLoops_relabelConstraints (E.regular n)
  expansion_ge := fun n hn => by
    rw [edgeExpansion_relabelConstraints]; exact E.expansion_ge n hn

end Expanders.ZigZag

namespace Expanders.ZigZag
section
open PCP.Dinur.ConstraintGraph

/-- **Dinur Lemma 2.1.** A constant-degree edge-expander supply exists
for every alphabet `S`, using the RVW affine-plane
zig-zag construction `Expanders.ZigZag.exists_edgeExpanderSupply` (for `S = Unit`) transported to
arbitrary `S` by `Expanders.ZigZag.edgeExpanderSupplyRelabel`. -/
theorem _root_.PCP.Dinur.ConstraintGraph.exists_edgeExpanderSupply (S : Type*) : Nonempty (EdgeExpanderSupply S) :=
  ZigZag.exists_edgeExpanderSupply.map (ZigZag.edgeExpanderSupplyRelabel (S := S))

-- The spectral theorems `exists_expanderGraphSupply` and `exists_expanderFamily`
-- are in `Expanders.ZigZag.Dinur.Spectral`, using `expander_of_connected_signfree`
-- to upgrade the RVW edge-expander supply.

end
end Expanders.ZigZag
