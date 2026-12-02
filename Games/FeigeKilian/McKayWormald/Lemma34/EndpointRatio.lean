import Games.FeigeKilian.McKayWormald.Lemma34.ClassIndex
import Games.FeigeKilian.McKayWormald.Lemma34.EndpointScale

/-!
# McKay–Wormald: the edge probability for residual graphs, uniformly in the edge

For a family of double-link graphs `D_i` on `Fin (n_i)` with regular degree `d`, whose edge
counts and degree products are small compared with the total degree `n_i d`, the formula of
`mckayWormaldFixedD_cleanCarrierRatio_exists_relativeError` holds eventually, simultaneously for
all ordered pairs `x ≠ x'` that are not edges of `D_i`, with `M = n_i d / 2`. These are the pairs
that occur in the weighted sum of Lemma 3.4. Endpoints of zero residual degree are treated in
`Games.FeigeKilian.McKayWormald.Lemma34.ZeroResidualEndpoint`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical Filter
open scoped BigOperators

/-- Suppose the total degree `∑_v d` tends to infinity along `l`; the edge count of the doubled
profile of `D_i`, and `Δ (Δ + Δ_D)` with `Δ` the maximum degree and `Δ_D` the maximum degree of
the support of `D_i`, are `o(∑_v d)`; and the graph classes are eventually nonempty. Then
eventually, for every ordered pair `x ≠ x'` not adjacent in `D_i`, the fraction of residual graphs
compatible with `D_i` that contain `xx'` equals `λ (1 + r) / (1 + λ (1 + r))` for some `r` with
`|r| ≤ 4 λ_loop e / M`, where `M = (∑_v d) / 2` and `λ`, `λ_loop`, `e` are as in
`mckayWormaldFixedD_cleanCarrierRatio_exists_relativeError`. -/
theorem mckayWormald_eventually_fixedD_cleanCarrierRatio_exists_relativeError
    {ι : Type*} (l : Filter ι)
    (n : ι → ℕ) (d : ℕ)
    (D : ∀ i, SimpleGraph (Fin (n i)))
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
              (mckayWormaldLoopedSimpleGraphSupport (D i)) : ℝ))) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (hnonempty : ∀ᶠ i in l,
      0 < Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D i))
          (mckayWormaldDoubleProfileMultigraph (D i))
          (fun _ : Fin (n i) => d))) :
    ∀ᶠ i in l, ∀ x x' : Fin (n i), x ≠ x' → ¬ (D i).Adj x x' →
      ∃ r : ℝ,
        (Fintype.card
          (mckayWormaldCleanResidualGraphWithEdge (d := d) (D i) x x') : ℝ) /
            Fintype.card
              (mckayWormaldCleanResidualGraph (d := d) (D i)) =
          (mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph (D i))
            (mckayWormaldSingleEdgeMultigraph x x')
            (fun _ : Fin (n i) => d) * (1 + r)) /
            (1 + mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph (D i))
              (mckayWormaldSingleEdgeMultigraph x x')
              (fun _ : Fin (n i) => d) * (1 + r)) ∧
        |r| ≤ 4 * ((mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((D i) ⊔ SimpleGraph.edge x x')) (fun _ : Fin (n i) => d) : ℝ) *
          (mckayWormaldMultigraphEdgeCount
            (mckayWormaldSingleEdgeMultigraph x x') : ℝ)) /
          ((∑ _v : Fin (n i), d) / 2 : ℕ) := by
  let k : ∀ i, Fin (n i) → ℕ := fun _ _ => d
  have hM' : Tendsto
      (fun i => ((∑ v : Fin (n i), k i v) : ℝ)) l atTop := by
    simpa [k] using hM
  have hJsmall' :
      (fun i =>
        (mckayWormaldDegreeMaximum (k i) : ℝ) *
          ((mckayWormaldDegreeMaximum (k i) : ℝ) +
            (mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport (D i)) : ℝ))) =o[l]
        (fun i => ((∑ v : Fin (n i), k i v) : ℝ)) := by
    simpa [k] using hJsmall
  have hnonempty' : ∀ᶠ i in l,
      0 < Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D i))
          (mckayWormaldDoubleProfileMultigraph (D i)) (k i)) := by
    simpa [k] using hnonempty
  have hside := mckayWormald_eventually_fixedD_endpoint_sideConditions
    l n k D (fun i => mckayWormaldDoubleProfileMultigraph (D i))
    hM' hHsmall hJsmall' hnonempty'
  filter_upwards [hside, hnonempty] with i hsidei hfull
  have hsidei' :
      0 < (∑ _v : Fin (n i), d) / 2 ∧
      1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) ∧
      ∀ x x' : Fin (n i),
        2 * (mckayWormaldMultigraphEdgeCount
            (mckayWormaldDoubleProfileMultigraph (D i)) +
          mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((D i) ⊔ SimpleGraph.edge x x'))
            (fun _ : Fin (n i) => d) + 1) ≤
          (∑ _v : Fin (n i), d) / 2 ∧
        2 * mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((D i) ⊔ SimpleGraph.edge x x'))
            (fun _ : Fin (n i) => d) ≤
          (∑ _v : Fin (n i), d) / 2 := by
    simpa [k] using hsidei
  rcases hsidei' with ⟨hMpos, hg, hendpoint⟩
  intro x x' hne hDx
  have hport :
      Fintype.card (mckayWormaldPort (fun _ : Fin (n i) => d)) =
        2 * ((∑ _v : Fin (n i), d) / 2) := by
    obtain ⟨p⟩ := Fintype.card_pos_iff.mp hfull
    have hEven : Even
        (Fintype.card (mckayWormaldPort (fun _ : Fin (n i) => d))) :=
      mckayWormald_finitePairingOn_card_even p.1
    rw [even_iff_two_dvd] at hEven
    have hdiv : 2 ∣ ∑ _v : Fin (n i), d := by
      simpa [mckayWormaldPort, Fintype.card_sigma] using hEven
    obtain ⟨q, hq⟩ := hdiv
    have hsum : (∑ _v : Fin (n i), d) =
        2 * ((∑ _v : Fin (n i), d) / 2) := by
      omega
    simpa [mckayWormaldPort, Fintype.card_sigma] using hsum
  have hsingle :
      mckayWormaldMultigraphEdgeCount
        (mckayWormaldSingleEdgeMultigraph x x') = 1 :=
    mckayWormaldSingleEdgeMultigraph_edgeCount_eq_one x x' hne
  have hmass :
      2 * (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph (D i)) +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((D i) ⊔ SimpleGraph.edge x x'))
          (fun _ : Fin (n i) => d) +
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldSingleEdgeMultigraph x x')) ≤
      (∑ _v : Fin (n i), d) / 2 := by
    simpa [hsingle] using (hendpoint x x').1
  have hproduct :
      2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((D i) ⊔ SimpleGraph.edge x x'))
          (fun _ : Fin (n i) => d) *
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldSingleEdgeMultigraph x x') ≤
      (∑ _v : Fin (n i), d) / 2 := by
    simpa [hsingle] using (hendpoint x x').2
  obtain ⟨r, hratio, herr⟩ :=
    mckayWormaldFixedD_cleanCarrierRatio_exists_relativeError
      (mckayWormaldFixedDClassIndex (d := d) (D i)) (D i) x x'
      (mckayWormaldFixedDClassIndex_loopCount (d := d) (D i))
      (mckayWormaldFixedDClassIndex_doubleLinkCount (d := d) (D i))
      (mckayWormaldFixedDClassIndex_tripleLinkCount (d := d) (D i))
      hne hDx hport hg hfull hMpos hmass hproduct
  exact ⟨r, hratio, herr⟩

end
end
end Games.FeigeKilian
