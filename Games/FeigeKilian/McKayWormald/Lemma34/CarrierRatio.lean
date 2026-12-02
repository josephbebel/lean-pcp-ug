import Games.FeigeKilian.McKayWormald.Lemma34.ProbabilityScale

/-!
# McKay–Wormald: the edge probability for residual graphs of a fixed double-link graph

Fix a double-link graph `D` and an ordered pair `x ≠ x'` not adjacent in `D`. The probability
estimate for the configuration model is an odds ratio of two sums over coloured pairing fibres;
the completion counts identify it with the fraction of residual graphs compatible with `D` that
contain the edge `xx'`, the quantity in the weighted sum of Lemma 3.4. The result
(`mckayWormaldFixedD_cleanCarrierRatio_exists_relativeError`) writes this fraction as
`λ (1 + r) / (1 + λ (1 + r))` with `λ` the main term of the class ratio and an explicit bound on
`|r|`. Nonemptiness of the source class is derived from the paper's hypothesis that the edge
counts are small compared with the number `M` of edges.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- For a class with no loops, no triple links and `|E(D)|` double links, `x ≠ x'` not adjacent
in `D`, `2M` ports in total, a nonempty graph class, and the smallness hypotheses `hmass` and
`hproduct` relative to `M`: the fraction of residual graphs compatible with `D` that contain the
edge `xx'` equals `λ (1 + r) / (1 + λ (1 + r))` for some `r` with `|r| ≤ 4 λ_loop e / M`, where
`λ = mckayWormaldGraphClassRatioMainTerm`, `λ_loop` is the loop collision scale of `D ⊔ xx'` and
`e` the edge count of the single-edge multigraph. -/
theorem mckayWormaldFixedD_cleanCarrierRatio_exists_relativeError
    {n d M : ℕ}
    (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hne : x ≠ x') (hDx : ¬ D.Adj x x')
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hfull : 0 < Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldLoopedSimpleGraphSupport D)
        (mckayWormaldDoubleProfileMultigraph D)
        (fun _ : Fin n => d)))
    (hM : 0 < M)
    (hmass : 2 * (mckayWormaldMultigraphEdgeCount
        (mckayWormaldDoubleProfileMultigraph D) +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ SimpleGraph.edge x x')) (fun _ : Fin n => d) +
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldSingleEdgeMultigraph x x')) ≤ M)
    (hproduct : 2 * mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport
          (D ⊔ SimpleGraph.edge x x')) (fun _ : Fin n => d) *
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldSingleEdgeMultigraph x x') ≤ M) :
    ∃ r : ℝ,
      (Fintype.card
        (mckayWormaldCleanResidualGraphWithEdge (d := d) D x x') : ℝ) /
          Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) =
        (mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSingleEdgeMultigraph x x')
          (fun _ : Fin n => d) * (1 + r)) /
          (1 + mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSingleEdgeMultigraph x x')
            (fun _ : Fin n => d) * (1 + r)) ∧
      |r| ≤ 4 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ SimpleGraph.edge x x')) (fun _ : Fin n => d) : ℝ) *
        (mckayWormaldMultigraphEdgeCount
          (mckayWormaldSingleEdgeMultigraph x x') : ℝ)) / M := by
  have hclean := mckayWormaldFixedD_clean_carrier_card_pos_of_fullGraphClass
    i D hiell hidouble hit hfull
  have hsource :=
    mckayWormaldFixedD_source_card_pos_of_clean_carrier_mass_scale
      i D x x' hiell hidouble hit hne hDx hport hg hmass hclean
  rcases mckayWormaldFixedD_residualEdgeProbability_exists_relativeError
      i D x x' hiell hidouble hit hne hDx hport hg hsource hM hmass hproduct with
    ⟨r, hratio, herr⟩
  have hcarrier := mckayWormaldFixedD_residualEdgeProbability_eq_cleanCarrierRatio
    i D x x' hiell hidouble hit hne hDx hsource
  refine ⟨r, ?_, herr⟩
  dsimp only at hratio hcarrier ⊢
  exact hcarrier.symm.trans hratio

end
end
end Games.FeigeKilian
