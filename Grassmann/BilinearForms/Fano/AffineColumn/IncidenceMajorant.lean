import Grassmann.BilinearForms.Fano.AffineColumn.EventCount

/-!
# Global incidence majorant for paid affine component pairs

Sending an ordered pair of distinct Fano planes to its common point gives an ordered plane-pair
incidence (`FanoOrderedPlanePairIncidence`). This injects the paid pairs of any set of planes
into the global paid event `fanoAffineJointScalarPaidMajorantIncidences`, whose size is
measured by the Fano incidence rates.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

attribute [local instance] Classical.propDecidable

/-- A nonzero Fano point together with an ordered pair of planes through it. -/
abbrev FanoOrderedPlanePairIncidence :=
  Σ x : NonzeroVector 3, FanoPlanesThroughPoint x × FanoPlanesThroughPoint x

/-- Ordered incidences whose two planes are distinct and satisfy
`FanoAffineJointScalarPairPaid` (far overlap, active incidence, or inactive constant incidence)
at their common point. -/
def fanoAffineJointScalarPaidMajorantIncidences {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    Finset FanoOrderedPlanePairIncidence :=
  Finset.univ.filter fun incidence ↦
    ∃ hnm : incidence.2.1.1 ≠ incidence.2.2.1,
      FanoAffineJointScalarPairPaid g localCross
        incidence.2.1.1 incidence.2.2.1 hnm

/-- The paid ordered pairs within any set of planes inject into the paid majorant event, via
their common Fano point. -/
theorem card_fanoAffineJointScalarPaidPlanePairs_le_majorantIncidences
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (component : Finset (NonzeroVector 3)) :
    (fanoAffineJointScalarPaidPlanePairs g localCross component).card ≤
      (fanoAffineJointScalarPaidMajorantIncidences g localCross).card := by
  let source := fanoAffineJointScalarPaidPlanePairs g localCross component
  let target := fanoAffineJointScalarPaidMajorantIncidences g localCross
  let embed : ↥source → ↥target := fun pair ↦
    let hsource := Finset.mem_filter.mp pair.2
    let hnm := Classical.choose hsource.2.2.2
    let x := fanoPlaneCommonPoint pair.1.1 pair.1.2 hnm
    let xn : FanoPlanesThroughPoint x :=
      ⟨pair.1.1, fanoPlaneCommonPoint_mem_left pair.1.1 pair.1.2 hnm⟩
    let xm : FanoPlanesThroughPoint x :=
      ⟨pair.1.2, fanoPlaneCommonPoint_mem_right pair.1.1 pair.1.2 hnm⟩
    ⟨⟨x, (xn, xm)⟩, by
      simp only [target, fanoAffineJointScalarPaidMajorantIncidences,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hnm, Classical.choose_spec hsource.2.2.2⟩⟩
  refine Finset.card_le_card_of_injective (f := embed) ?_
  intro first second hequal
  apply Subtype.ext
  have hnormals := congrArg
    (fun incidence : ↥target ↦ (incidence.1.2.1.1, incidence.1.2.2.1)) hequal
  exact hnormals

end
end Grassmann.BilinearForms
