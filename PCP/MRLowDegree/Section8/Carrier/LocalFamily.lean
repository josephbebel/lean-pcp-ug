import PCP.MRLowDegree.Section8.Carrier.PolynomialView

/-!
# Section 8 local families indexed by carriers

The graph of Sections 7 and 8 of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*, has the affine hyperplanes themselves (their *carriers*,
`PlowDimFixedCoreSection8CarrierVertex`) as vertices, not chosen represented bases for them.
This file defines a family of local polynomials indexed by carriers,
`PlowDimFixedCoreSection8CarrierLocalFamily`, and its pullback to represented indices.

Same-carrier consistency and the degree bound are proved once for the carrier polynomial views
and restated here for the represented pullback, together with the equivalence of represented
and carrier-level consistency.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k d : ℕ}

/--
A family of Section 8 local polynomials indexed by affine hyperplanes (carriers).

The view of each carrier gives a coordinate polynomial in every represented chart of that
carrier, together with a value function independent of the chart, and a degree bound `d`.
-/
structure PlowDimFixedCoreSection8CarrierLocalFamily
    (K F : Type*) [Field K] [Field F] [Algebra K F]
    [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
    (k d : ℕ) where
  views :
    ∀ V : PlowDimFixedCoreSection8CarrierVertex K F k,
      PlowDimFixedCoreSection8CarrierVertex.PolynomialView
        (K := K) (F := F) (k := k) V d

namespace PlowDimFixedCoreSection8CarrierLocalFamily

variable (L : PlowDimFixedCoreSection8CarrierLocalFamily K F k d)

/-- The pullback of a carrier-indexed local family to represented hyperplane indices. -/
def representedLocalPolynomial :
    PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F :=
  PlowDimFixedCoreSection8CarrierVertex.representedLocalPolynomial
    (K := K) (F := F) (k := k) d L.views

/-- Every polynomial of the represented pullback has total degree at most `d`. -/
theorem represented_totalDegree_le
    (i : PlowDimRepresentedHyperplaneIndex K F k) :
    (L.representedLocalPolynomial i).totalDegree ≤ d :=
  PlowDimFixedCoreSection8CarrierVertex.representedLocalPolynomial_totalDegree_le
    (K := K) (F := F) (k := k) d L.views i

/-- The represented pullback is same-carrier consistent. -/
theorem represented_sameCarrierConsistent :
    Section8.DistinctNonedge.sameCarrierConsistent
      (K := K) (F := F) (k := k) L.representedLocalPolynomial :=
  PlowDimFixedCoreSection8CarrierVertex.sameCarrierConsistent_representedLocalPolynomial
    (K := K) (F := F) (k := k) d L.views

/-- The carrier-level local view induced by a carrier-indexed polynomial family. -/
def localView
    (V : PlowDimFixedCoreSection8CarrierVertex K F k) :
    PlowDimFixedCoreSection8CarrierVertex.LocalView
      (K := K) (F := F) (k := k) V :=
  PlowDimFixedCoreSection8CarrierVertex.localViewFromPolynomialViews
    (K := K) (F := F) (k := k) d L.views V

/--
Represented consistency of the pullback is exactly consistency of the
underlying carrier views.
-/
theorem representedConsistent_iff_carrierConsistent
    (i j : PlowDimRepresentedHyperplaneIndex K F k) :
    plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := k) L.representedLocalPolynomial i j ↔
      PlowDimFixedCoreSection8CarrierVertex.Consistent
        (K := K) (F := F) (k := k) L.localView
        (PlowDimFixedCoreSection8CarrierVertex.ofIndex
          (K := K) (F := F) (k := k) i)
        (PlowDimFixedCoreSection8CarrierVertex.ofIndex
          (K := K) (F := F) (k := k) j) :=
  PlowDimFixedCoreSection8CarrierVertex.representedConsistent_iff_carrierConsistent
    (K := K) (F := F) (k := k) d L.views i j

/--
For indices with different carriers, off-diagonal adjacency of the represented pullback is
equivalent to off-diagonal adjacency of the carrier views.
-/
theorem representedOffDiagonalRelation_iff_carrierOffDiagonalRelation_of_carrier_ne
    {i j : PlowDimRepresentedHyperplaneIndex K F k}
    (hcarrier_ne :
      PlowDimFixedCoreSection8CarrierVertex.ofIndex
          (K := K) (F := F) (k := k) i ≠
        PlowDimFixedCoreSection8CarrierVertex.ofIndex
          (K := K) (F := F) (k := k) j) :
    plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) L.representedLocalPolynomial i j ↔
      PlowDimFixedCoreSection8CarrierVertex.OffDiagonalRelation
        (K := K) (F := F) (k := k) L.localView
        (PlowDimFixedCoreSection8CarrierVertex.ofIndex
          (K := K) (F := F) (k := k) i)
        (PlowDimFixedCoreSection8CarrierVertex.ofIndex
          (K := K) (F := F) (k := k) j) :=
  PlowDimFixedCoreSection8CarrierVertex.representedOffDiagonalRelation_iff_carrierOffDiagonalRelation_of_carrier_ne
    (K := K) (F := F) (k := k) d L.views hcarrier_ne

end PlowDimFixedCoreSection8CarrierLocalFamily

end

end
end PCP.MRLowDegree
