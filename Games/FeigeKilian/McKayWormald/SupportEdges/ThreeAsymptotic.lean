import Games.FeigeKilian.McKayWormald.SupportEdges.ThreeCarrier

/-!
# McKay--Wormald: eventual three-support probability

This file specializes the prescribed-graph form of Lemma 3.4 of McKay--Wormald to three fixed
endpoint pairs, as needed for the two shared intersections `p₁p₂ ∩ p₅p₆` and `p₂p₄ ∩ p₆p₈` in the
`P₁` inclusion--exclusion term of Lemma 4.4.  The simultaneous three-edge support event is
identified with the residual graphs containing the union of the three endpoint edges.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical Filter
open Asymptotics

/-- Lemma 3.4 for three simultaneous support conditions: conditionally on the double-link
graph `D`, the fraction of clean residual graphs supporting the three non-loop pairs `e, f, g`
(none of them an edge of `D`) is eventually the main term
`mckayWormaldGraphClassRatioMainTerm` for the union of the three edges, times `1 + r`, with
`|r|` at most `40` times the loop collision scale times the number of prescribed edges, divided
by the number of edges `M / 2`. -/
theorem mckayWormald_eventually_fixedD_threeSupport_probability_exists_relativeError
    {ι : Type*} (l : Filter ι)
    (n : ι → ℕ) (d : ℕ)
    (D : ∀ i, SimpleGraph (Fin (n i)))
    (e f g : ∀ i, Fin (n i) × Fin (n i))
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
                    (SimpleGraph.edge (f i).1 (f i).2 ⊔
                      SimpleGraph.edge (g i).1 (g i).2)))) : ℝ)) *
          (mckayWormaldMultigraphEdgeCount
            (mckayWormaldSimpleGraphMultigraph
              (SimpleGraph.edge (e i).1 (e i).2 ⊔
                (SimpleGraph.edge (f i).1 (f i).2 ⊔
                  SimpleGraph.edge (g i).1 (g i).2))) : ℝ)) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (he : ∀ᶠ i in l, (e i).1 ≠ (e i).2)
    (hf : ∀ᶠ i in l, (f i).1 ≠ (f i).2)
    (hg : ∀ᶠ i in l, (g i).1 ≠ (g i).2)
    (hDe : ∀ᶠ i in l, ¬ (D i).Adj (e i).1 (e i).2)
    (hDf : ∀ᶠ i in l, ¬ (D i).Adj (f i).1 (f i).2)
    (hDg : ∀ᶠ i in l, ¬ (D i).Adj (g i).1 (g i).2)
    (hnonempty : ∀ᶠ i in l,
      0 < Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport
            ((D i) ⊔
              (SimpleGraph.edge (e i).1 (e i).2 ⊔
                (SimpleGraph.edge (f i).1 (f i).2 ⊔
                  SimpleGraph.edge (g i).1 (g i).2))))
          (mckayWormaldDoubleProfileMultigraph (D i))
          (fun _ : Fin (n i) => d))) :
    ∀ᶠ i in l, ∃ r : ℝ,
      ((Fintype.card
        (mckayWormaldCleanResidualGraphWithThreeSupportEdges
          (d := d) (D i) (e i) (f i) (g i)) : ℝ) /
        (Fintype.card
          (mckayWormaldCleanResidualGraph (d := d) (D i)) : ℝ)) =
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph (D i))
          (mckayWormaldSimpleGraphMultigraph
            (SimpleGraph.edge (e i).1 (e i).2 ⊔
              (SimpleGraph.edge (f i).1 (f i).2 ⊔
                SimpleGraph.edge (g i).1 (g i).2)))
          (fun _ : Fin (n i) => d) * (1 + r) ∧
      |r| ≤ 40 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((D i) ⊔
              (SimpleGraph.edge (e i).1 (e i).2 ⊔
                (SimpleGraph.edge (f i).1 (f i).2 ⊔
                  SimpleGraph.edge (g i).1 (g i).2))))
          (fun _ : Fin (n i) => d) : ℝ) *
        (mckayWormaldMultigraphEdgeCount
          (mckayWormaldSimpleGraphMultigraph
            (SimpleGraph.edge (e i).1 (e i).2 ⊔
              (SimpleGraph.edge (f i).1 (f i).2 ⊔
                SimpleGraph.edge (g i).1 (g i).2))) : ℝ)) /
        ((∑ _v : Fin (n i), d) / 2 : ℕ) := by
  let G : ∀ i, SimpleGraph (Fin (n i)) := fun i =>
    SimpleGraph.edge (e i).1 (e i).2 ⊔
      (SimpleGraph.edge (f i).1 (f i).2 ⊔
        SimpleGraph.edge (g i).1 (g i).2)
  have hdisjoint : ∀ᶠ i in l, Disjoint (D i) (G i) := by
    filter_upwards [hDe, hDf, hDg] with i hDei hDfi hDgi
    dsimp [G]
    exact disjoint_sup_right.mpr ⟨
      (SimpleGraph.disjoint_edge (D i)).2 hDei,
      disjoint_sup_right.mpr ⟨
        (SimpleGraph.disjoint_edge (D i)).2 hDfi,
        (SimpleGraph.disjoint_edge (D i)).2 hDgi⟩⟩
  have hprob :=
    mckayWormald_eventually_fixedD_prescribedGraph_probability_exists_relativeError
      l n d D G hM hHsmall (by simpa [G] using hJsmall) hdisjoint
        (by simpa [G] using hnonempty)
  have hcard : ∀ᶠ i in l,
      Fintype.card
          (mckayWormaldCleanResidualGraphWithThreeSupportEdges
            (d := d) (D i) (e i) (f i) (g i)) =
        Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) (D i) (G i)) := by
    filter_upwards [he, hf, hg, hDe, hDf, hDg] with i hei hfi hgi hDei hDfi hDgi
    have hcard' :=
      mckayWormaldCleanResidualGraph_withThreeSupportEdges_card_eq_prescribedGraph_card
        (d := d) (D i) (e i) (f i) (g i) hei hfi hgi hDei hDfi hDgi
    simp only [G, sup_assoc] at hcard' ⊢
    exact hcard'
  filter_upwards [hprob, hcard] with i hi hci
  rcases hi with ⟨r, hri, hrbound⟩
  refine ⟨r, ?_, ?_⟩
  · rw [hci]
    simpa [G] using hri
  · simpa [G] using hrbound

end
end
end Games.FeigeKilian
