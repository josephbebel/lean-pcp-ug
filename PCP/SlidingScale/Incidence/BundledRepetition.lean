import PCP.SlidingScale.Bundled
import PCP.SlidingScale.Incidence.Resources

/-!
# Presenting a finite projection multigraph as a `BundledProjectionGame`

`BundledProjectionGame` stores its vertex, edge and label types as `Fin` types.  This file
transports a finite projection Label-Cover multigraph (in the application, the repeated
incidence test) along `Fintype.equivFin` for all five types, and shows that the encoding keeps
the partial projections, every parallel edge, and the vertex degrees: satisfied fractions,
perfect completeness and bi-regularity are preserved.
-/

namespace PCP.SlidingScale

open PCP
open scoped BigOperators

noncomputable section

variable {X Y E A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype E] [Fintype A] [Fintype B]

/-- The `BundledProjectionGame` obtained from `I` by enumerating each of its five finite types
with `Fintype.equivFin`. -/
abbrev finiteProjectionGame (I : ProjectionLabelCoverMultigraph X Y E A B) :
    BundledProjectionGame where
  nX := Fintype.card X
  nY := Fintype.card Y
  nE := Fintype.card E
  sX := Fintype.card A
  sY := Fintype.card B
  game := {
    left := fun e => Fintype.equivFin X (I.left ((Fintype.equivFin E).symm e))
    right := fun e => Fintype.equivFin Y (I.right ((Fintype.equivFin E).symm e))
    project := fun e a => (I.project ((Fintype.equivFin E).symm e)
      ((Fintype.equivFin A).symm a)).map (Fintype.equivFin B)
    edge_nonempty := I.edge_nonempty.map (Fintype.equivFin E) }

/-- The satisfied fraction of a labeling of the encoded game equals the satisfied fraction of
the decoded labeling of `I`. -/
theorem finiteProjectionGame_satFrac [DecidableEq B]
    (I : ProjectionLabelCoverMultigraph X Y E A B) (L : (finiteProjectionGame I).Labeling) :
    (finiteProjectionGame I).satFrac L = I.satFrac
      (fun x => (Fintype.equivFin A).symm (L.1 (Fintype.equivFin X x)),
        fun y => (Fintype.equivFin B).symm (L.2 (Fintype.equivFin Y y))) := by
  classical
  let L0 := (fun x => (Fintype.equivFin A).symm (L.1 (Fintype.equivFin X x)),
    fun y => (Fintype.equivFin B).symm (L.2 (Fintype.equivFin Y y)))
  have hacc (e : E) : I.SatisfiesEdge L0 e ↔
      (finiteProjectionGame I).game.SatisfiesEdge L (Fintype.equivFin E e) := by
    simp [finiteProjectionGame, ProjectionLabelCoverMultigraph.SatisfiesEdge, L0,
      Option.map_eq_some_iff, ← Equiv.eq_symm_apply]
  have hcard := Fintype.card_congr ((Fintype.equivFin E).subtypeEquiv hacc)
  unfold BundledProjectionGame.satFrac ProjectionLabelCoverMultigraph.satFrac
  simp only [Fintype.card_fin]
  congr 1
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact_mod_cast hcard.symm

/-- If `I` is completely satisfiable, so is its encoding. -/
theorem finiteProjectionGame_completeness
    (I : ProjectionLabelCoverMultigraph X Y E A B) (h : I.CompletelySatisfiable) :
    (finiteProjectionGame I).Perfect := by
  obtain ⟨L, hL⟩ := h
  refine ⟨(fun x => Fintype.equivFin A (L.1 ((Fintype.equivFin X).symm x)),
    fun y => Fintype.equivFin B (L.2 ((Fintype.equivFin Y).symm y))), ?_⟩
  intro e
  change Option.map (Fintype.equivFin B) (I.project _ _) = _
  simp only [Equiv.symm_apply_apply]
  rw [show I.project ((Fintype.equivFin E).symm e)
      (L.1 (I.left ((Fintype.equivFin E).symm e))) =
      some (L.2 (I.right ((Fintype.equivFin E).symm e))) from hL _]
  rfl

/-- The encoding preserves left- and right-regularity with the same degrees. -/
theorem finiteProjectionGame_regular [DecidableEq X] [DecidableEq Y]
    (I : ProjectionLabelCoverMultigraph X Y E A B) {dX dY : ℕ}
    (hx : I.LeftRegular dX) (hy : I.RightRegular dY) :
    (finiteProjectionGame I).IsBiregular dX dY := by
  classical
  constructor
  · intro x
    have he : ∀ e : E, I.left e = (Fintype.equivFin X).symm x ↔
        (finiteProjectionGame I).game.left (Fintype.equivFin E e) = x := by
      intro e
      simp [finiteProjectionGame, Equiv.eq_symm_apply]
    rw [← Fintype.card_congr ((Fintype.equivFin E).subtypeEquiv he)]
    exact hx _
  · intro y
    have he : ∀ e : E, I.right e = (Fintype.equivFin Y).symm y ↔
        (finiteProjectionGame I).game.right (Fintype.equivFin E e) = y := by
      intro e
      simp [finiteProjectionGame, Equiv.eq_symm_apply]
    rw [← Fintype.card_congr ((Fintype.equivFin E).subtypeEquiv he)]
    exact hy _

end

end PCP.SlidingScale
