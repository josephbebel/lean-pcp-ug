import Hardness.Feige.Theorem211.GapSource
import PCP.Dinur.Transport

/-!
# Dinur's constant-gap graph source with vertices in `Fin m`

`PCP.Dinur.ConstraintGraph.RoutedPrep1.combpcpLemma83_tail_constantGap` (the graph-level
consequence of Lemma 8.3 in Dinur's gap amplification) concludes
`∃ stK : PositiveGraphState (Fin 8), …`, and `PositiveGraphState` has the vertex type
`V : Type` as a field.  So the conclusion quantifies over a type: the alphabet is `Fin 8`, but
the vertex set is an arbitrary `Type` with `Classical.decEq` and no encoding.

`combpcpLemma83_tail_constantGap_fin` is the same theorem with the vertex type replaced by
`Fin m` for a natural number `m`, transported along `Expanders.ZigZag.ConstraintGraph.toFin`.
Edge count, satisfiability, `UNSAT` and `size` are preserved, so every quantitative conclusion
is unchanged, and the graph-size bound bounds an index range.

The transport fixes the representation, not computability: `toFin` goes through
`Fintype.equivFin`, and the transported graph is still obtained by choice from the amplification
chain, whose step function is `fun st => Classical.choose (hnext st)`.  No `Complexity.FP` claim
follows from the `Fin` indexing alone.

The transport lemmas for `UNSAT`, `size` and `numEdges` are in `PCP.Dinur.Transport`;
satisfiability is transported here (`satisfiable_mapVertices`).
-/

noncomputable section

namespace Hardness.Feige

open PCP.Dinur PCP.Dinur.ConstraintGraph

variable {V W S : Type*}

/-- Satisfiability transports along a vertex equivalence: pull a satisfying
assignment back, or push it forward through the inverse. -/
theorem satisfiable_mapVertices (e : V ≃ W) (G : ConstraintGraph V S) :
    (Expanders.ZigZag.ConstraintGraph.mapVertices e G).Satisfiable ↔ G.Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun v => σ (e v), fun edge hedge => ?_⟩
    exact (satisfiesEdge_mapEdge e σ edge).mp
      (hσ _ (Multiset.mem_map_of_mem (Expanders.ZigZag.ConstraintGraph.mapEdge e) hedge))
  · rintro ⟨σ, hσ⟩
    refine ⟨fun w => σ (e.symm w), fun edge hedge => ?_⟩
    obtain ⟨edge', hedge', rfl⟩ := Multiset.mem_map.mp hedge
    refine (satisfiesEdge_mapEdge e (fun w => σ (e.symm w)) edge').mpr ?_
    simpa using hσ edge' hedge'

variable [Fintype V]

/-- `toFin` preserves the labelled edge count. -/
theorem numEdges_toFin (G : ConstraintGraph V S) :
    (Expanders.ZigZag.ConstraintGraph.toFin G).numEdges = G.numEdges :=
  numEdges_mapVertices _ G

/-- `toFin` preserves satisfiability. -/
theorem satisfiable_toFin (G : ConstraintGraph V S) :
    (Expanders.ZigZag.ConstraintGraph.toFin G).Satisfiable ↔ G.Satisfiable :=
  satisfiable_mapVertices _ G

/-- The constant-gap source with vertices in `Fin m`: there are `0 < γ ≤ 1`, `B ≥ 1` and
`pSize, pGap > 0` such that every sized 3SAT instance `φ` on `n` has, for some `m`, a constraint
graph on `Fin m` with alphabet `Fin 8` and at least one edge, satisfiable iff `φ` is, with
`UNSAT ≥ γ` when `φ` is unsatisfiable, and with size at most
`B ^ (pGap · (log₂ (log₂ n + 2) + 1) + 1) · n · (log₂ n + 2) ^ pSize`.

This is `PCP.Dinur.ConstraintGraph.RoutedPrep1.combpcpLemma83_tail_constantGap` with the graph
transported to `Fin (Fintype.card V)`. -/
theorem combpcpLemma83_tail_constantGap_fin :
    ∃ gamma B : ℝ, ∃ pSize pGap : ℕ,
      0 < gamma ∧ gamma ≤ 1 ∧ 1 ≤ B ∧ 0 < pSize ∧ 0 < pGap ∧
        ∀ (n : ℕ) (φ : PCP.SizedThreeSAT n),
          ∃ (m : ℕ) (G : ConstraintGraph (Fin m) (Fin 8)),
            0 < G.numEdges ∧
            (G.Satisfiable ↔ PCP.sizedThreeSATSatisfiable φ) ∧
            (¬PCP.sizedThreeSATSatisfiable φ → gamma ≤ G.UNSAT) ∧
            (G.size : ℝ) ≤
              B ^ (pGap * (Nat.log 2 (Nat.log 2 n + 2) + 1) + 1) *
                ((n : ℝ) * ((Nat.log 2 n : ℝ) + 2) ^ pSize) := by
  obtain ⟨gamma, B, pSize, pGap, hgamma, hgamma1, hB, hpSize, hpGap, hmain⟩ :=
    PCP.Dinur.ConstraintGraph.RoutedPrep1.combpcpLemma83_tail_constantGap
  refine ⟨gamma, B, pSize, pGap, hgamma, hgamma1, hB, hpSize, hpGap, ?_⟩
  intro n φ
  obtain ⟨st, hsat, hgap, hsize⟩ := hmain n φ
  refine ⟨Fintype.card st.V, Expanders.ZigZag.ConstraintGraph.toFin st.graph, ?_, ?_, ?_, ?_⟩
  · rw [numEdges_toFin]
    exact st.numEdges_pos
  · rw [satisfiable_toFin]
    exact hsat
  · intro hφ
    rw [UNSAT_toFin]
    exact hgap hφ
  · rw [size_toFin]
    exact hsize

end Hardness.Feige

end
