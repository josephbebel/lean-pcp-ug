import PCP.Dinur.Powering.SpectralBridge
import Expanders.ZigZag.Dinur.ExpanderSupply

/-!
# Vertex-equivalence transport for constraint graphs

`Expanders.ZigZag.ConstraintGraph.mapVertices` transports endpoint-only graph
structure along a vertex map, and preservation of spectral regularity and edge expansion
under an equivalence is proved there.  This file proves the constraint-side facts
used in Dinur's preprocessing and in the iteration of the main amplification step: labelled
edge counts, unsatisfied-edge counts, unsat fractions, `UNSAT`, size, and combinatorial
regularity are invariant under such a transport.  The special case `toFin` relabels the
vertices by `Fin (Fintype.card V)`.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators

variable {V W S : Type*}

@[simp] theorem numEdges_mapVertices (f : V → W) (G : ConstraintGraph V S) :
    (Expanders.ZigZag.ConstraintGraph.mapVertices f G).numEdges = G.numEdges := by
  unfold numEdges Expanders.ZigZag.ConstraintGraph.mapVertices
  rw [Multiset.card_map]

variable [DecidableEq S]

omit [DecidableEq S] in
@[simp] theorem satisfiesEdge_mapEdge (e : V ≃ W) (σ : Assignment W S)
    (edge : ConstraintEdge V S) :
    SatisfiesEdge σ (Expanders.ZigZag.ConstraintGraph.mapEdge e edge) ↔
      SatisfiesEdge (fun v => σ (e v)) edge := by
  rfl

@[simp] theorem unsatCount_mapVertices (e : V ≃ W) (G : ConstraintGraph V S)
    (σ : Assignment W S) :
    (Expanders.ZigZag.ConstraintGraph.mapVertices e G).unsatCount σ =
      G.unsatCount (fun v => σ (e v)) := by
  unfold unsatCount unsatEdges Expanders.ZigZag.ConstraintGraph.mapVertices
  rw [Multiset.filter_map, Multiset.card_map]
  rfl

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable [Fintype S]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype S] in
/-- Unsat fractions are invariant under vertex-equivalence transport, after
pulling the transported assignment back along the equivalence. -/
theorem unsatFracOn_mapVertices (e : V ≃ W) (G : ConstraintGraph V S)
    (σ : Assignment W S) :
    (Expanders.ZigZag.ConstraintGraph.mapVertices e G).unsatFracOn σ =
      G.unsatFracOn (fun v => σ (e v)) := by
  unfold unsatFracOn
  rw [unsatCount_mapVertices, numEdges_mapVertices]

variable [Nonempty S]

/-- `UNSAT` is invariant under vertex-equivalence transport. -/
theorem UNSAT_mapVertices (e : V ≃ W) (G : ConstraintGraph V S) :
    (Expanders.ZigZag.ConstraintGraph.mapVertices e G).UNSAT = G.UNSAT := by
  refine le_antisymm ?_ ?_
  · obtain ⟨σ, hσ⟩ := G.exists_unsatFracOn_eq_UNSAT
    let τ : Assignment W S := fun w => σ (e.symm w)
    calc (Expanders.ZigZag.ConstraintGraph.mapVertices e G).UNSAT
        ≤ (Expanders.ZigZag.ConstraintGraph.mapVertices e G).unsatFracOn τ :=
          UNSAT_le _ τ
      _ = G.unsatFracOn σ := by
          rw [unsatFracOn_mapVertices]
          congr 1
          funext v
          simp [τ]
      _ = G.UNSAT := hσ
  · obtain ⟨τ, hτ⟩ := (Expanders.ZigZag.ConstraintGraph.mapVertices e G).exists_unsatFracOn_eq_UNSAT
    calc G.UNSAT
        ≤ G.unsatFracOn (fun v => τ (e v)) :=
          UNSAT_le _ _
      _ = (Expanders.ZigZag.ConstraintGraph.mapVertices e G).unsatFracOn τ := by
          rw [unsatFracOn_mapVertices]
      _ = (Expanders.ZigZag.ConstraintGraph.mapVertices e G).UNSAT := hτ

omit [DecidableEq V] [DecidableEq W] [Fintype S] [DecidableEq S] [Nonempty S] in
/-- Constraint-graph size is invariant under vertex-equivalence transport. -/
theorem size_mapVertices (e : V ≃ W) (G : ConstraintGraph V S) :
    (Expanders.ZigZag.ConstraintGraph.mapVertices e G).size = G.size := by
  unfold size Expanders.ZigZag.ConstraintGraph.mapVertices
  rw [Multiset.card_map, ← Fintype.card_congr e]

omit [Fintype S] [DecidableEq S] [Nonempty S] in
/-- Combinatorial regularity is invariant under vertex-equivalence transport. -/
theorem isRegular_mapVertices (e : V ≃ W) {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegular d) :
    (Expanders.ZigZag.ConstraintGraph.mapVertices e G).IsRegular d :=
  isRegular_of_isRegularWithLoops
    (Expanders.ZigZag.ConstraintGraph.isRegularWithLoops_mapVertices e
      (isRegularWithLoops_of_isRegular hreg))

/-- `toFin` preserves the unsat value. -/
theorem UNSAT_toFin (G : ConstraintGraph V S) :
    (Expanders.ZigZag.ConstraintGraph.toFin G).UNSAT = G.UNSAT :=
  UNSAT_mapVertices (Fintype.equivFin V) G

omit [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S] in
/-- `toFin` preserves constraint-graph size. -/
theorem size_toFin (G : ConstraintGraph V S) :
    (Expanders.ZigZag.ConstraintGraph.toFin G).size = G.size :=
  size_mapVertices (Fintype.equivFin V) G

omit [Fintype S] [DecidableEq S] [Nonempty S] in
/-- `toFin` preserves combinatorial regularity. -/
theorem isRegular_toFin {G : ConstraintGraph V S} {d : ℕ} (hreg : G.IsRegular d) :
    (Expanders.ZigZag.ConstraintGraph.toFin G).IsRegular d :=
  isRegular_mapVertices (Fintype.equivFin V) hreg

end ConstraintGraph
end
end PCP.Dinur
