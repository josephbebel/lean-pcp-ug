import PCP.Dinur.ConstraintGraph
import PCP.Dinur.Unsat
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Base case of the gap reduction (Dinur, Proposition 1.4)

We turn graph `3`-colorability into a constraint-graph satisfiability gap: from a
finite `SimpleGraph G` we build a constraint graph `ofSimpleGraph G` over the
alphabet `Fin 3` whose every edge carries the inequality constraint
`{(a,b) : a ≠ b}`, so that

* `ofSimpleGraph G` is satisfiable iff `G` is `3`-colorable
  (`unsat_ofSimpleGraph_eq_zero_iff_colorable`), and
* if `G` is not `3`-colorable then
  `UNSAT(ofSimpleGraph G) ≥ 1 / (ofSimpleGraph G).numEdges`
  (`one_div_size_le_unsat_ofSimpleGraph`), with denominator
  `2 * G.edgeFinset.card`, the number of oriented constraint edges.

Together with the NP-hardness of `3`-colorability, this is Dinur's Proposition 1.4.
This file is purely combinatorial: NP-hardness is not asserted here; it is a
hypothesis where the gap-reduction chain is assembled.

The edge set is built from the **darts** (oriented edges) of `G`, so each
undirected edge contributes its two orientations and `numEdges = 2·|E(G)|`.  As
the inequality constraint is symmetric, this double counting preserves both
satisfiability and the unsat fraction.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open SimpleGraph

variable {V : Type*}

/-- The inequality constraint `c(e) = {(a,b) : a ≠ b}` over the `3`-symbol
alphabet. -/
def neqRel : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter (fun p => p.1 ≠ p.2)

@[simp] theorem mem_neqRel {p : Fin 3 × Fin 3} : p ∈ neqRel ↔ p.1 ≠ p.2 := by
  simp [neqRel]

/-- The base-case constraint graph of a finite simple graph: one inequality
constraint per dart (oriented edge). -/
noncomputable def ofSimpleGraph (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    ConstraintGraph V (Fin 3) where
  edges :=
    (Finset.univ : Finset G.Dart).val.map
      (fun d => { fst := d.fst, snd := d.snd, rel := neqRel })

variable {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
theorem satisfiesEdge_ofSimpleGraph_iff (σ : Assignment V (Fin 3)) (d : G.Dart) :
    SatisfiesEdge σ ({ fst := d.fst, snd := d.snd, rel := neqRel } : ConstraintEdge V (Fin 3)) ↔
      σ d.fst ≠ σ d.snd := by
  simp [SatisfiesEdge]

theorem satisfies_ofSimpleGraph_iff (σ : Assignment V (Fin 3)) :
    (ofSimpleGraph G).Satisfies σ ↔ ∀ d : G.Dart, σ d.fst ≠ σ d.snd := by
  unfold Satisfies ofSimpleGraph
  constructor
  · intro h d
    exact (satisfiesEdge_ofSimpleGraph_iff σ d).mp
      (h _ (Multiset.mem_map.mpr ⟨d, Finset.mem_val.mpr (Finset.mem_univ d), rfl⟩))
  · intro h e he
    obtain ⟨d, _, rfl⟩ := Multiset.mem_map.mp he
    exact (satisfiesEdge_ofSimpleGraph_iff σ d).mpr (h d)

/-- `ofSimpleGraph G` is satisfiable iff `G` is `3`-colorable. -/
theorem satisfiable_ofSimpleGraph_iff_colorable :
    (ofSimpleGraph G).Satisfiable ↔ G.Colorable 3 := by
  constructor
  · rintro ⟨σ, hσ⟩
    have hvalid := (satisfies_ofSimpleGraph_iff σ).mp hσ
    exact ⟨Coloring.mk σ (fun {v w} hvw => hvalid ⟨(v, w), hvw⟩)⟩
  · rintro ⟨C⟩
    refine ⟨(C : V → Fin 3), (satisfies_ofSimpleGraph_iff _).mpr (fun d => ?_)⟩
    exact C.valid d.adj

/-- `UNSAT(ofSimpleGraph G) = 0` iff `G` is `3`-colorable. -/
theorem unsat_ofSimpleGraph_eq_zero_iff_colorable [DecidableEq V] :
    (ofSimpleGraph G).UNSAT = 0 ↔ G.Colorable 3 := by
  rw [UNSAT_eq_zero_iff_satisfiable, satisfiable_ofSimpleGraph_iff_colorable]

theorem numEdges_ofSimpleGraph :
    (ofSimpleGraph G).numEdges = 2 * G.edgeFinset.card := by
  have hcard : (ofSimpleGraph G).numEdges = Fintype.card G.Dart := by
    simp only [numEdges, ofSimpleGraph, Multiset.card_map]
    rfl
  rw [hcard, G.dart_card_eq_twice_card_edges]

/-- Dinur Proposition 1.4: a non-`3`-colorable graph yields a constraint graph
whose unsat-value is at least `1 / (ofSimpleGraph G).numEdges`, where
`(ofSimpleGraph G).numEdges = 2 * G.edgeFinset.card`. -/
theorem one_div_size_le_unsat_ofSimpleGraph [DecidableEq V] (h : ¬ G.Colorable 3) :
    1 / ((ofSimpleGraph G).numEdges : ℝ) ≤ (ofSimpleGraph G).UNSAT := by
  have hne : (ofSimpleGraph G).UNSAT ≠ 0 :=
    fun hz => h (unsat_ofSimpleGraph_eq_zero_iff_colorable.mp hz)
  exact one_div_numEdges_le_UNSAT_of_pos _
    (lt_of_le_of_ne (UNSAT_nonneg _) (Ne.symm hne))

end ConstraintGraph
end
end PCP.Dinur
