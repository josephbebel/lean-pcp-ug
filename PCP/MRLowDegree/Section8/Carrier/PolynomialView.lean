import PCP.MRLowDegree.Section8.Carrier.Vertex

/-!
# Polynomial views indexed by carriers (Section 8)

In Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*, the oracle assigns
a polynomial to each affine hyperplane (its *carrier*, `PlowDimFixedCoreSection8CarrierVertex`),
not to each represented index. This module models that: a `PolynomialView` of a carrier gives a
value function on the ambient space and, in every represented chart of the carrier, a polynomial
that evaluates to that value.

The main result is the induced family on represented indices
(`PlowDimFixedCoreSection8CarrierVertex.representedLocalPolynomial`), with a proof of
`Section8.DistinctNonedge.sameCarrierConsistent`. Thus the Section 8 statements about
represented indices can be applied to carrier-indexed data. Same-carrier consistency is false
for arbitrary families of polynomials indexed by representations, so it cannot be assumed for
those.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k : ℕ}

namespace PlowDimFixedCoreSection8CarrierVertex

/--
A polynomial view of an affine carrier `V`, of degree at most `d`.

`value` is a function on the ambient space; `polynomial i hi` is a coordinate polynomial in the
chart of any represented index `i` with carrier `V`, of total degree at most `d`, whose value at
`x` is `value` at the point of the carrier addressed by `x`. Since the evaluation law refers to
the chart-independent `value`, different representations are consistent by construction.
-/
structure PolynomialView
    (V : PlowDimFixedCoreSection8CarrierVertex K F k) (d : ℕ) where
  value : ManifoldAmbient F (k + 1) → F
  polynomial :
    ∀ i : PlowDimRepresentedHyperplaneIndex K F k,
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier = V.1 →
        MvPolynomial (Fin k) F
  eval_polynomial :
    ∀ (i : PlowDimRepresentedHyperplaneIndex K F k)
      (hi :
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier = V.1)
      (x : ManifoldAmbient F k),
      MvPolynomial.eval x (polynomial i hi) =
        value ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point x)
  totalDegree_le :
    ∀ (i : PlowDimRepresentedHyperplaneIndex K F k)
      (hi :
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier = V.1),
      (polynomial i hi).totalDegree ≤ d

namespace PolynomialView

variable {V : PlowDimFixedCoreSection8CarrierVertex K F k}
variable {d : ℕ}
variable (P : PolynomialView (K := K) (F := F) (k := k) V d)

omit [DecidableEq F] [Fintype Fˣ] in
/-- At any point `z` of the carrier, the chart polynomial evaluated at the chart coordinates of
`z` equals `value z`. -/
theorem eval_polynomial_at_carrierPoint
    (i : PlowDimRepresentedHyperplaneIndex K F k)
    (hi :
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier = V.1)
    (z : ManifoldAmbient F (k + 1))
    (hz :
      z ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier) :
    MvPolynomial.eval
        ((plowDimFixedCoreSection8Hyperplane
          (K := K) (F := F) i).coordinateEquivCarrier.symm ⟨z, hz⟩)
        (P.polynomial i hi) =
      P.value z := by
  let H := plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i
  let y := H.coordinateEquivCarrier.symm ⟨z, hz⟩
  have hpoint : H.point y = z := by
    exact congrArg Subtype.val (H.coordinateEquivCarrier.apply_symm_apply ⟨z, hz⟩)
  rw [P.eval_polynomial i hi y]
  rw [hpoint]

end PolynomialView

/-- The family on represented indices given by carrier polynomial views: index `i` gets the
polynomial of the view of its carrier, in the chart of `i`. -/
def representedLocalPolynomial
    (d : ℕ)
    (views :
      ∀ V : PlowDimFixedCoreSection8CarrierVertex K F k,
        PolynomialView (K := K) (F := F) (k := k) V d)
    (i : PlowDimRepresentedHyperplaneIndex K F k) :
    MvPolynomial (Fin k) F :=
  (views (ofIndex (K := K) (F := F) (k := k) i)).polynomial i rfl

omit [DecidableEq F] [Fintype Fˣ] in
/-- Every polynomial of the represented pullback has total degree at most `d`. -/
theorem representedLocalPolynomial_totalDegree_le
    (d : ℕ)
    (views :
      ∀ V : PlowDimFixedCoreSection8CarrierVertex K F k,
        PolynomialView (K := K) (F := F) (k := k) V d)
    (i : PlowDimRepresentedHyperplaneIndex K F k) :
    (representedLocalPolynomial (K := K) (F := F) (k := k) d views i).totalDegree ≤ d :=
  (views (ofIndex (K := K) (F := F) (k := k) i)).totalDegree_le i rfl

/-- The carrier-level local view given by carrier polynomial views: the value function of the
view, restricted to the carrier. -/
def localViewFromPolynomialViews
    (d : ℕ)
    (views :
      ∀ V : PlowDimFixedCoreSection8CarrierVertex K F k,
        PolynomialView (K := K) (F := F) (k := k) V d)
    (V : PlowDimFixedCoreSection8CarrierVertex K F k) :
    LocalView (K := K) (F := F) (k := k) V :=
  fun x => (views V).value x.1

omit [DecidableEq F] [Fintype Fˣ] in
/--
The represented-index pullback of carrier polynomial views is same-carrier consistent.
-/
theorem sameCarrierConsistent_representedLocalPolynomial
    (d : ℕ)
    (views :
      ∀ V : PlowDimFixedCoreSection8CarrierVertex K F k,
        PolynomialView (K := K) (F := F) (k := k) V d) :
    Section8.DistinctNonedge.sameCarrierConsistent
      (K := K) (F := F) (k := k)
      (representedLocalPolynomial (K := K) (F := F) (k := k) d views) := by
  intro i j hcarrier z hzi hzj
  have hV :
      ofIndex (K := K) (F := F) (k := k) i =
        ofIndex (K := K) (F := F) (k := k) j := by
    exact Subtype.ext hcarrier
  unfold plowDimFixedCoreSection8LocalValue representedLocalPolynomial
  have hleft :
    MvPolynomial.eval
        ((plowDimFixedCoreSection8Hyperplane
          (K := K) (F := F) i).coordinateEquivCarrier.symm ⟨z, hzi⟩)
        ((views (ofIndex (K := K) (F := F) (k := k) i)).polynomial i rfl) =
      (views (ofIndex (K := K) (F := F) (k := k) i)).value z :=
    (views (ofIndex (K := K) (F := F) (k := k) i)).eval_polynomial_at_carrierPoint
      i rfl z hzi
  have hright :
      MvPolynomial.eval
        ((plowDimFixedCoreSection8Hyperplane
          (K := K) (F := F) j).coordinateEquivCarrier.symm ⟨z, hzj⟩)
        ((views (ofIndex (K := K) (F := F) (k := k) j)).polynomial j rfl) =
      (views (ofIndex (K := K) (F := F) (k := k) j)).value z :=
    (views (ofIndex (K := K) (F := F) (k := k) j)).eval_polynomial_at_carrierPoint
      j rfl z hzj
  rw [hleft, hright]
  rw [← hV]

omit [DecidableEq F] [Fintype Fˣ] in
/--
For carrier-indexed polynomial views, consistency of two represented indices is equivalent
to consistency of their carriers.
-/
theorem representedConsistent_iff_carrierConsistent
    (d : ℕ)
    (views :
      ∀ V : PlowDimFixedCoreSection8CarrierVertex K F k,
        PolynomialView (K := K) (F := F) (k := k) V d)
    (i j : PlowDimRepresentedHyperplaneIndex K F k) :
    plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := k)
        (representedLocalPolynomial (K := K) (F := F) (k := k) d views) i j ↔
      Consistent
        (K := K) (F := F) (k := k)
        (localViewFromPolynomialViews (K := K) (F := F) (k := k) d views)
        (ofIndex (K := K) (F := F) (k := k) i)
        (ofIndex (K := K) (F := F) (k := k) j) := by
  constructor
  · intro hcons z hzi hzj
    unfold localViewFromPolynomialViews
    have hleft :
        MvPolynomial.eval
            ((plowDimFixedCoreSection8Hyperplane
              (K := K) (F := F) i).coordinateEquivCarrier.symm ⟨z, hzi⟩)
            ((views (ofIndex (K := K) (F := F) (k := k) i)).polynomial i rfl) =
          (views (ofIndex (K := K) (F := F) (k := k) i)).value z :=
      (views (ofIndex (K := K) (F := F) (k := k) i)).eval_polynomial_at_carrierPoint
        i rfl z hzi
    have hright :
        MvPolynomial.eval
            ((plowDimFixedCoreSection8Hyperplane
              (K := K) (F := F) j).coordinateEquivCarrier.symm ⟨z, hzj⟩)
            ((views (ofIndex (K := K) (F := F) (k := k) j)).polynomial j rfl) =
          (views (ofIndex (K := K) (F := F) (k := k) j)).value z :=
      (views (ofIndex (K := K) (F := F) (k := k) j)).eval_polynomial_at_carrierPoint
        j rfl z hzj
    have hraw := hcons z hzi hzj
    unfold representedLocalPolynomial plowDimFixedCoreSection8LocalValue at hraw
    rw [hleft, hright] at hraw
    exact hraw
  · intro hcons z hzi hzj
    unfold representedLocalPolynomial
    unfold plowDimFixedCoreSection8LocalValue
    have hleft :
        MvPolynomial.eval
            ((plowDimFixedCoreSection8Hyperplane
              (K := K) (F := F) i).coordinateEquivCarrier.symm ⟨z, hzi⟩)
            ((views (ofIndex (K := K) (F := F) (k := k) i)).polynomial i rfl) =
          (views (ofIndex (K := K) (F := F) (k := k) i)).value z :=
      (views (ofIndex (K := K) (F := F) (k := k) i)).eval_polynomial_at_carrierPoint
        i rfl z hzi
    have hright :
        MvPolynomial.eval
            ((plowDimFixedCoreSection8Hyperplane
              (K := K) (F := F) j).coordinateEquivCarrier.symm ⟨z, hzj⟩)
            ((views (ofIndex (K := K) (F := F) (k := k) j)).polynomial j rfl) =
          (views (ofIndex (K := K) (F := F) (k := k) j)).value z :=
      (views (ofIndex (K := K) (F := F) (k := k) j)).eval_polynomial_at_carrierPoint
        j rfl z hzj
    rw [hleft, hright]
    exact hcons z hzi hzj

omit [DecidableEq F] [Fintype Fˣ] in
/--
For distinct carrier vertices, the represented off-diagonal relation agrees
with the carrier off-diagonal relation of the paper.
-/
theorem representedOffDiagonalRelation_iff_carrierOffDiagonalRelation_of_carrier_ne
    (d : ℕ)
    (views :
      ∀ V : PlowDimFixedCoreSection8CarrierVertex K F k,
        PolynomialView (K := K) (F := F) (k := k) V d)
    {i j : PlowDimRepresentedHyperplaneIndex K F k}
    (hcarrier_ne :
      ofIndex (K := K) (F := F) (k := k) i ≠
        ofIndex (K := K) (F := F) (k := k) j) :
    plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k)
        (representedLocalPolynomial (K := K) (F := F) (k := k) d views) i j ↔
      OffDiagonalRelation
        (K := K) (F := F) (k := k)
        (localViewFromPolynomialViews (K := K) (F := F) (k := k) d views)
        (ofIndex (K := K) (F := F) (k := k) i)
        (ofIndex (K := K) (F := F) (k := k) j) := by
  have hij : i ≠ j := by
    intro hij
    exact hcarrier_ne (by rw [hij])
  constructor
  · intro hrel
    exact
      ⟨hcarrier_ne,
        (representedConsistent_iff_carrierConsistent
          (K := K) (F := F) (k := k) d views i j).1 hrel.2⟩
  · intro hrel
    exact
      ⟨hij,
        (representedConsistent_iff_carrierConsistent
          (K := K) (F := F) (k := k) d views i j).2 hrel.2⟩

end PlowDimFixedCoreSection8CarrierVertex

end

end
end PCP.MRLowDegree
