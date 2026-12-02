import Games.FeigeKilian.McKayWormald.SupportEdges.TwoCarrier

/-!
# McKay--Wormald: eventual two-support probability

This file specializes the prescribed-graph form of Lemma 3.4 of McKay--Wormald to two fixed
endpoint pairs, as needed for the overlap term of the reverse-switching count `Y₃`.  The
simultaneous support event is identified with the residual graphs containing the union of the two
endpoint edges.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical Filter
open Asymptotics

/-- Lemma 3.4 for two simultaneous support conditions: conditionally on the double-link graph `D`,
the fraction of clean residual graphs supporting the two non-loop pairs `e, f` (neither of them an
edge of `D`) is eventually the main term
`mckayWormaldGraphClassRatioMainTerm` for the union of the two edges, times `1 + r`, with `|r|`
at most `40` times the loop collision scale times the number of prescribed edges, divided by the
number of edges `M / 2`. -/
theorem mckayWormald_eventually_fixedD_twoSupport_probability_exists_relativeError
    {ι : Type*} (l : Filter ι)
    (n : ι → ℕ) (d : ℕ)
    (D : ∀ i, SimpleGraph (Fin (n i)))
    (e f : ∀ i, Fin (n i) × Fin (n i))
    (hM : Tendsto
      (fun i => ((∑ _v : Fin (n i), d) : ℝ)) l atTop)
    (hHsmall :
      (fun i =>
        (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph (D i)) : ℝ)) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (hJsmall :
      (fun i =>
        (mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) *
          ((mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) +
            (mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport
                ((D i) ⊔
                  (SimpleGraph.edge (e i).1 (e i).2 ⊔
                    SimpleGraph.edge (f i).1 (f i).2))) : ℝ)) *
          (mckayWormaldMultigraphEdgeCount
            (mckayWormaldSimpleGraphMultigraph
              (SimpleGraph.edge (e i).1 (e i).2 ⊔
                SimpleGraph.edge (f i).1 (f i).2)) : ℝ)) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (he : ∀ᶠ i in l, (e i).1 ≠ (e i).2)
    (hf : ∀ᶠ i in l, (f i).1 ≠ (f i).2)
    (hDe : ∀ᶠ i in l, ¬ (D i).Adj (e i).1 (e i).2)
    (hDf : ∀ᶠ i in l, ¬ (D i).Adj (f i).1 (f i).2)
    (hnonempty : ∀ᶠ i in l,
      0 < Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport
            ((D i) ⊔
              (SimpleGraph.edge (e i).1 (e i).2 ⊔
                SimpleGraph.edge (f i).1 (f i).2)))
          (mckayWormaldDoubleProfileMultigraph (D i))
          (fun _ : Fin (n i) => d))) :
    ∀ᶠ i in l, ∃ r : ℝ,
      ((Fintype.card
        (mckayWormaldCleanResidualGraphWithTwoSupportEdges
          (d := d) (D i) (e i) (f i)) : ℝ) /
        (Fintype.card
          (mckayWormaldCleanResidualGraph (d := d) (D i)) : ℝ)) =
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph (D i))
          (mckayWormaldSimpleGraphMultigraph
            (SimpleGraph.edge (e i).1 (e i).2 ⊔
              SimpleGraph.edge (f i).1 (f i).2))
          (fun _ : Fin (n i) => d) * (1 + r) ∧
      |r| ≤ 40 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((D i) ⊔
              (SimpleGraph.edge (e i).1 (e i).2 ⊔
                SimpleGraph.edge (f i).1 (f i).2)))
          (fun _ : Fin (n i) => d) : ℝ) *
        (mckayWormaldMultigraphEdgeCount
          (mckayWormaldSimpleGraphMultigraph
            (SimpleGraph.edge (e i).1 (e i).2 ⊔
              SimpleGraph.edge (f i).1 (f i).2)) : ℝ)) /
        ((∑ _v : Fin (n i), d) / 2 : ℕ) := by
  let G : ∀ i, SimpleGraph (Fin (n i)) := fun i =>
    SimpleGraph.edge (e i).1 (e i).2 ⊔ SimpleGraph.edge (f i).1 (f i).2
  have hdisjoint : ∀ᶠ i in l, Disjoint (D i) (G i) := by
    filter_upwards [hDe, hDf] with i hDei hDfi
    dsimp [G]
    exact disjoint_sup_right.mpr ⟨
      (SimpleGraph.disjoint_edge (D i)).2 hDei,
      (SimpleGraph.disjoint_edge (D i)).2 hDfi⟩
  have hprob :=
    mckayWormald_eventually_fixedD_prescribedGraph_probability_exists_relativeError
      l n d D G hM hHsmall (by simpa [G] using hJsmall) hdisjoint
        (by simpa [G] using hnonempty)
  have hcard : ∀ᶠ i in l,
      Fintype.card
          (mckayWormaldCleanResidualGraphWithTwoSupportEdges
            (d := d) (D i) (e i) (f i)) =
        Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) (D i) (G i)) := by
    filter_upwards [he, hf, hDe, hDf] with i hei hfi hDei hDfi
    exact mckayWormaldCleanResidualGraph_withTwoSupportEdges_card_eq_prescribedGraph_card
      (D i) (e i) (f i) hei hfi hDei hDfi
  filter_upwards [hprob, hcard] with i hi hci
  rcases hi with ⟨r, hri, hrbound⟩
  refine ⟨r, ?_, ?_⟩
  · rw [hci]
    simpa [G] using hri
  · simpa [G] using hrbound

end
end
end Games.FeigeKilian
