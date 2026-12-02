import UniqueGames.ConstantRegime.InfluenceList.AffineOuter.Bridge
import UniqueGames.ConstantRegime.InfluenceList.EdgeLocal.Soundness

/-!
# Incidence-degree bridge for affine projection outers

The edge-local projection compiler consumes `ProjectionOuter.EdgeDegreeBounds`.
Affine projection outers are left-regular by construction, and the external
PCP family already provides a right-degree bound.  This file connects those
two interfaces without involving any analytic/influence comparison theorem.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionOuter

variable {q deg : ℕ} [NeZero q] (G : AffineProjectionOuter q deg)

/--
The finite projection outer induced by an affine projection outer has left
degree at most `deg`, and inherits the affine right-degree bound.
-/
theorem toProjectionOuter_edgeDegreeBounds_of_rightDegreeBound
    [Nonempty G.U] [NeZero deg] {B : ℕ}
    (hright : G.RightDegreeBound B) :
    (G.toProjectionOuter).EdgeDegreeBounds deg B := by
  classical
  constructor
  · intro u
    have hcard :
        Fintype.card
            {e : G.U × Fin deg // (G.toProjectionOuter).source e = u}
          ≤ Fintype.card (Fin deg) := by
      refine Fintype.card_le_of_embedding ?_
      refine
        { toFun := fun e => e.1.2
          inj' := ?_ }
      intro a b hab
      apply Subtype.ext
      apply Prod.ext
      · have ha : a.1.1 = u := by
          simpa [AffineProjectionOuter.toProjectionOuter] using a.2
        have hb : b.1.1 = u := by
          simpa [AffineProjectionOuter.toProjectionOuter] using b.2
        rw [ha, hb]
      · exact hab
    have hleft :
        (G.toProjectionOuter.leftIncidentEdges u).card =
          Fintype.card
            {e : G.U × Fin deg // (G.toProjectionOuter).source e = u} := by
      change
        (Finset.univ.filter
            (fun e : G.U × Fin deg => (G.toProjectionOuter).source e = u)).card =
          Fintype.card
            {e : G.U × Fin deg // (G.toProjectionOuter).source e = u}
      rw [← Finset.card_subtype
        (fun e : G.U × Fin deg => (G.toProjectionOuter).source e = u)
        (Finset.univ : Finset (G.U × Fin deg))]
      simp
    rw [hleft]
    simpa using hcard
  · intro v
    change
      (Finset.univ.filter
          (fun e : G.U × Fin deg => G.edgeVertex e.1 e.2 = v)).card ≤ B
    simpa [ProjectionOuter.rightIncidentEdges, AffineProjectionOuter.rightIncidences,
      AffineProjectionOuter.toProjectionOuter] using hright v

end AffineProjectionOuter

end

end UniqueGames.ConstantRegime
