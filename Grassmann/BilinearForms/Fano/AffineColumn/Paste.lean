import Grassmann.BilinearForms.Fano.AffineColumn.Representative

/-!
# Pasting the affine column patches of one Fano component

Given a set of Fano planes, each carrying a `Sign`-valued patch on its points, choose one plane
of the set through each ambient point (its carrier, `fanoPlanePatchCarrier`) and evaluate that
plane's patch there. The resulting function on `F₂³` (`fanoPlanePatchPaste`) can fail to match
the patch of another plane of the set only at a point where the two patches disagree. Applied to
the column patches of an affine column component, this gives
`FanoAffineJointColumnPlane.exists_componentColumnPaste`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

attribute [local instance] Classical.propDecidable

/-- The carrier plane of an ambient point `y`: some plane of `component` containing `y`, or
`fallback` if no plane of `component` contains `y`. -/
def fanoPlanePatchCarrier
    (component : Finset (NonzeroVector 3)) (fallback : NonzeroVector 3)
    (y : Fin 3 → F2) : NonzeroVector 3 :=
  if h : ∃ n ∈ component, y ∈ fanoPlane n then Classical.choose h else fallback

/-- Whenever a component plane contains the point, the chosen carrier belongs
to the component. -/
theorem fanoPlanePatchCarrier_mem
    (component : Finset (NonzeroVector 3)) (fallback n : NonzeroVector 3)
    (y : Fin 3 → F2) (hn : n ∈ component) (hy : y ∈ fanoPlane n) :
    fanoPlanePatchCarrier component fallback y ∈ component := by
  rw [fanoPlanePatchCarrier]
  split
  next h => exact (Classical.choose_spec h).1
  next h => exact False.elim (h ⟨n, hn, hy⟩)

/-- Whenever a component plane contains the point, the chosen carrier also
contains that point. -/
theorem fanoPlanePatchCarrier_contains
    (component : Finset (NonzeroVector 3)) (fallback n : NonzeroVector 3)
    (y : Fin 3 → F2) (hn : n ∈ component) (hy : y ∈ fanoPlane n) :
    y ∈ fanoPlane (fanoPlanePatchCarrier component fallback y) := by
  rw [fanoPlanePatchCarrier]
  split
  next h => exact (Classical.choose_spec h).2
  next h => exact False.elim (h ⟨n, hn, hy⟩)

/-- The paste of plane patches: at `y` it is the carrier plane's patch value, and `1` when the
carrier does not contain `y`. -/
def fanoPlanePatchPaste
    (component : Finset (NonzeroVector 3)) (fallback : NonzeroVector 3)
    (patch : (n : NonzeroVector 3) → fanoPlane n → Sign)
    (y : Fin 3 → F2) : Sign :=
  let carrier := fanoPlanePatchCarrier component fallback y
  if hy : y ∈ fanoPlane carrier then patch carrier ⟨y, hy⟩
  else ⟨1, Or.inr rfl⟩

/-- At a point covered by the component, the paste is exactly the patch of
its chosen carrier plane. -/
theorem fanoPlanePatchPaste_eq_carrier
    (component : Finset (NonzeroVector 3)) (fallback n : NonzeroVector 3)
    (patch : (m : NonzeroVector 3) → fanoPlane m → Sign)
    (y : Fin 3 → F2) (hn : n ∈ component) (hy : y ∈ fanoPlane n) :
    fanoPlanePatchPaste component fallback patch y =
      patch (fanoPlanePatchCarrier component fallback y)
        ⟨y, fanoPlanePatchCarrier_contains component fallback n y hn hy⟩ := by
  simp only [fanoPlanePatchPaste]
  rw [dite_eq_left]

/-- If the paste differs from the patch of a component plane `n` at a point `y` of `n`, then
some component plane `m` through `y` has patch value equal to the paste and different from that
of `n`. -/
theorem fanoPlanePatchPaste_disagreement_witness
    (component : Finset (NonzeroVector 3)) (fallback n : NonzeroVector 3)
    (patch : (m : NonzeroVector 3) → fanoPlane m → Sign)
    (y : Fin 3 → F2) (hn : n ∈ component) (hy : y ∈ fanoPlane n)
    (hdisagree :
      fanoPlanePatchPaste component fallback patch y ≠ patch n ⟨y, hy⟩) :
    ∃ m ∈ component, ∃ hm : y ∈ fanoPlane m,
      fanoPlanePatchPaste component fallback patch y = patch m ⟨y, hm⟩ ∧
        patch m ⟨y, hm⟩ ≠ patch n ⟨y, hy⟩ := by
  let m := fanoPlanePatchCarrier component fallback y
  have hmComponent : m ∈ component :=
    fanoPlanePatchCarrier_mem component fallback n y hn hy
  have hmPlane : y ∈ fanoPlane m :=
    fanoPlanePatchCarrier_contains component fallback n y hn hy
  have hpaste : fanoPlanePatchPaste component fallback patch y = patch m ⟨y, hmPlane⟩ :=
    fanoPlanePatchPaste_eq_carrier component fallback n patch y hn hy
  refine ⟨m, hmComponent, hmPlane, hpaste, ?_⟩
  intro hequal
  exact hdisagree (hpaste.trans hequal)

/-- The total ambient paste obtained from the fixed selected column patches
of one rooted affine component. -/
def fanoAffineJointColumnComponentPaste {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (root : NonzeroVector 3) (v : NonzeroVector q) :
    (Fin 3 → F2) → Sign :=
  fanoPlanePatchPaste (fanoAffineJointColumnComponent g localCross root) root
    (fun n ↦ fanoAffineJointSelectedColumnPatch g localCross n v)

/-- For a column-type root plane, all planes of its column component store one common column
direction `v`, and the paste of their column patches fails on a member plane only where a
second member plane through the same point has a different patch value. -/
theorem FanoAffineJointColumnPlane.exists_componentColumnPaste
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (root : NonzeroVector 3)
    (hroot : FanoAffineJointColumnPlane g localCross root) :
    ∃ (v : NonzeroVector q) (paste : (Fin 3 → F2) → Sign),
      (∀ n ∈ fanoAffineJointColumnComponent g localCross root,
        (fanoAffineJointSelectedPlaneCross g localCross n).columnDirection? = some v) ∧
      ∀ n ∈ fanoAffineJointColumnComponent g localCross root,
        ∀ (y : Fin 3 → F2) (hy : y ∈ fanoPlane n),
          paste y ≠ fanoAffineJointSelectedColumnPatch g localCross n v ⟨y, hy⟩ →
            ∃ m ∈ fanoAffineJointColumnComponent g localCross root,
              ∃ hm : y ∈ fanoPlane m,
                paste y =
                    fanoAffineJointSelectedColumnPatch g localCross m v ⟨y, hm⟩ ∧
                  fanoAffineJointSelectedColumnPatch g localCross m v ⟨y, hm⟩ ≠
                    fanoAffineJointSelectedColumnPatch g localCross n v ⟨y, hy⟩ := by
  obtain ⟨v, hdirection⟩ :=
    hroot.exists_commonStoredDirection_on_component g localCross root
  refine ⟨v, fanoAffineJointColumnComponentPaste g localCross root v, hdirection, ?_⟩
  intro n hn y hy hdisagree
  exact fanoPlanePatchPaste_disagreement_witness
    (fanoAffineJointColumnComponent g localCross root) root n
    (fun m ↦ fanoAffineJointSelectedColumnPatch g localCross m v)
    y hn hy hdisagree

end
end Grassmann.BilinearForms
