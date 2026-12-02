import Games.FeigeKilian.McKayWormald.Lemma35.BaseNonemptiness
import Games.FeigeKilian.McKayWormald.SparseSupport
import Games.FeigeKilian.McKayWormald.Iteration.ProductNormalization

/-!
# McKay--Wormald: doubled-profile ratios for Lemma 3.5

The fixed-residual argument compares the two graph classes obtained by adding a doubled
non-loop edge to a common doubled residual profile.  This file specializes the generic
graph-class ratio to that exact profile and transports its target through the finite
double-profile equivalence.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The graph-class ratio after adding the doubled optional edge. -/
theorem mckayWormaldLemma35_doubleProfileRatio_exists_relativeError
    {n d M : ℕ}
    (D G : SimpleGraph (Fin n)) (x x' : Fin n) (hne : x ≠ x')
    (hDx : ¬ D.Adj x x')
    (hDG : ∀ ⦃u v : Fin n⦄, D.Adj u v → G.Adj u v)
    (hGxx' : G.Adj x x')
    (hsource : 0 < Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldLoopedSimpleGraphSupport G)
        (mckayWormaldDoubleProfileMultigraph D)
        (fun _ : Fin n => d)))
    (hM : 0 < M)
    (hmass :
        2 * (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph D) +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport G)
          (fun _ : Fin n => d) +
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleEdgeMultigraph x x')) ≤ M)
    (hproduct :
      2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport G)
          (fun _ : Fin n => d) *
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleEdgeMultigraph x x') ≤ M)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d)) :
    ∃ r : ℝ,
      (Fintype.card
          (mckayWormaldGraphClass
            (mckayWormaldLoopedSimpleGraphSupport G)
            (mckayWormaldDoubleProfileMultigraph
              (D ⊔ SimpleGraph.edge x x'))
            (fun _ : Fin n => d)) : ℝ) /
        (Fintype.card
          (mckayWormaldGraphClass
            (mckayWormaldLoopedSimpleGraphSupport G)
            (mckayWormaldDoubleProfileMultigraph D)
            (fun _ : Fin n => d)) : ℝ) =
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldDoubleEdgeMultigraph x x')
          (fun _ : Fin n => d) * (1 + r) ∧
      |r| ≤ 4 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport G)
          (fun _ : Fin n => d) : ℝ) * 2) / M := by
  let L := mckayWormaldLoopedSimpleGraphSupport G
  let k : Fin n → ℕ := fun _ => d
  let H := mckayWormaldDoubleProfileMultigraph D
  let J := mckayWormaldDoubleEdgeMultigraph x x'
  have hHsupport : mckayWormaldMultigraphSupportedBy H L := by
    simpa [H, L] using
      (mckayWormaldDoubleProfileMultigraph_supportedBy_loopedSimpleGraphSupport
        D G hDG)
  have hJsupport : mckayWormaldMultigraphSupportedBy J L := by
    simpa [J, L] using
      (mckayWormaldDoubleEdgeMultigraph_supportedBy_loopedSimpleGraphSupport
        G x x' hGxx')
  have hsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H J) L :=
    mckayWormaldMultigraphAdd_supportedBy L H J hHsupport hJsupport
  have hratio := mckayWormaldGraphClass_exists_relativeError
    L k M H J hport hg hsupport hsource hM
      (by simpa [H, J, L, k] using hmass)
      (by simpa [J, L, k] using hproduct)
  rcases hratio with ⟨r, hratio, herr⟩
  have hcard := Fintype.card_congr
    (mckayWormaldGraphClass_doubleProfile_add_doubleEdge_equiv
      L D x x' hne hDx k)
  refine ⟨r, ?_, ?_⟩
  · simpa [H, J, L, k] using hcard ▸ hratio
  · simpa [J, L, k,
      mckayWormaldDoubleEdgeMultigraph_edgeCount_eq_two x x' hne] using herr

end
end
end Games.FeigeKilian
