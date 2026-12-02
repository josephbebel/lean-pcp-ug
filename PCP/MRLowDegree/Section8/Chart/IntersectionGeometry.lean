import PCP.MRLowDegree.Section8.BadEvents
import PCP.MRLowDegree.Section4.DirectionIncidence

/-!
# Intersection charts of two Section 8 hyperplanes

Geometry of the intersection of two represented hyperplanes in `F^(k+1)`, used in Section 8 of
Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*, to bound the
bad events of `PCP.MRLowDegree.Section8.BadEvents`.

An intersection chart `PlowDimFixedCoreSection8IntersectionChart` is a represented
`(k - 1)`-flat whose carrier is the intersection of the two hyperplanes. From a chart we prove:

* the intersection has `|F|^(k-1)` points and its `K`-direction module has dimension `k - 1`;
* the two hyperplanes are inconsistent exactly when their local views, restricted to the chart,
  disagree at some chart coordinate;
* a uniformly random subfield direction is tangent to the intersection with probability
  exactly `1 / |K|^2` when `1 ≤ k`, and in any case at most `1 / |K|`; and
* the same bound for the event lifted to the fixed-pair Section 8 fiber.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k : ℕ}

/--
An intersection chart for two represented hyperplanes `i`, `j` in `F^(k+1)`: a represented
`(k - 1)`-flat `chart` in `F^(k+1)` whose carrier is exactly the intersection of the two
hyperplane carriers (`carrier_eq`).
-/
structure PlowDimFixedCoreSection8IntersectionChart
    (i j : PlowDimRepresentedHyperplaneIndex K F k) where
  chart : SubfieldAffineFlat K F (k - 1) (k + 1)
  carrier_eq :
    ∀ x : ManifoldAmbient F (k + 1),
      x ∈ chart.carrier ↔
        x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier ∧
          x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier

namespace PlowDimFixedCoreSection8IntersectionChart

variable {i j : PlowDimRepresentedHyperplaneIndex K F k}
variable (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)

/-- The ambient point represented by an intersection-chart coordinate. -/
def point (a : ManifoldAmbient F (k - 1)) : ManifoldAmbient F (k + 1) :=
  C.chart.point a

omit [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem point_mem_chart (a : ManifoldAmbient F (k - 1)) :
    C.point a ∈ C.chart.carrier :=
  C.chart.point_mem_carrier a

omit [DecidableEq F] [Fintype Fˣ] in
/-- A chart point lies in the left represented hyperplane carrier. -/
theorem point_mem_left (a : ManifoldAmbient F (k - 1)) :
    C.point a ∈
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier :=
  ((C.carrier_eq (C.point a)).1 (C.point_mem_chart a)).1

omit [DecidableEq F] [Fintype Fˣ] in
/-- A chart point lies in the right represented hyperplane carrier. -/
theorem point_mem_right (a : ManifoldAmbient F (k - 1)) :
    C.point a ∈
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier :=
  ((C.carrier_eq (C.point a)).1 (C.point_mem_chart a)).2

omit [DecidableEq F] [Fintype Fˣ] in
/-- The chart carrier is exactly the represented hyperplane-pair intersection. -/
theorem mem_chart_iff_mem_pair (x : ManifoldAmbient F (k + 1)) :
    x ∈ C.chart.carrier ↔
      x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier ∧
        x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier :=
  C.carrier_eq x

omit [DecidableEq F] [Fintype Fˣ] in
/-- The represented codimension-two intersection has exactly `|F|^(k-1)` points. -/
theorem card_carrier :
    Fintype.card {x : ManifoldAmbient F (k + 1) // x ∈ C.chart.carrier} =
      Fintype.card F ^ (k - 1) :=
  C.chart.card_carrier

omit [DecidableEq F] [Fintype Fˣ] in
/-- The `K`-direction module of the intersection chart has dimension `k - 1`. -/
theorem directionSubmodule_finrank :
    Module.finrank K C.chart.directionSubmodule = k - 1 :=
  C.chart.directionSubmodule_finrank

/-- The local view of hyperplane `i` (its local polynomial evaluated in its own chart) at the
chart point `C.point a`. -/
def leftLocalValue
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (a : ManifoldAmbient F (k - 1)) : F :=
  plowDimFixedCoreSection8LocalValue
    (K := K) (F := F) (k := k) localPolynomial i (C.point a) (C.point_mem_left a)

/-- The local view of hyperplane `j` at the chart point `C.point a`. -/
def rightLocalValue
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (a : ManifoldAmbient F (k - 1)) : F :=
  plowDimFixedCoreSection8LocalValue
    (K := K) (F := F) (k := k) localPolynomial j (C.point a) (C.point_mem_right a)

omit [DecidableEq F] [Fintype Fˣ] in
/--
Consistency of the represented hyperplane pair is equivalent to equality of
the two restricted local views at every coordinate of the codimension-two
intersection chart.
-/
theorem consistent_iff_forall_chart_leftLocalValue_eq_rightLocalValue
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) :
    plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := k) localPolynomial i j ↔
      ∀ a : ManifoldAmbient F (k - 1),
        C.leftLocalValue localPolynomial a = C.rightLocalValue localPolynomial a := by
  constructor
  · intro hconsistent a
    exact hconsistent (C.point a) (C.point_mem_left a) (C.point_mem_right a)
  · intro hchart x hxi hxj
    have hxchart : x ∈ C.chart.carrier := (C.mem_chart_iff_mem_pair x).2 ⟨hxi, hxj⟩
    rcases hxchart with ⟨a, rfl⟩
    exact hchart a

omit [Fintype Fˣ] in
/--
If the hyperplanes `i` and `j` are inconsistent, their restricted local views differ at some
chart coordinate.
-/
theorem exists_chart_leftLocalValue_ne_rightLocalValue_of_not_consistent
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (hnon :
      ¬ plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := k) localPolynomial i j) :
    ∃ a : ManifoldAmbient F (k - 1),
      C.leftLocalValue localPolynomial a ≠ C.rightLocalValue localPolynomial a := by
  classical
  by_contra hno
  apply hnon
  rw [C.consistent_iff_forall_chart_leftLocalValue_eq_rightLocalValue localPolynomial]
  intro a
  by_contra hne
  exact hno ⟨a, hne⟩

omit [Fintype Fˣ] in
/--
The hyperplanes `i` and `j` are inconsistent if and only if their restricted local views differ
at some chart coordinate.
-/
theorem not_consistent_iff_exists_chart_leftLocalValue_ne_rightLocalValue
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) :
    (¬ plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := k) localPolynomial i j) ↔
      ∃ a : ManifoldAmbient F (k - 1),
        C.leftLocalValue localPolynomial a ≠ C.rightLocalValue localPolynomial a := by
  constructor
  · exact C.exists_chart_leftLocalValue_ne_rightLocalValue_of_not_consistent localPolynomial
  · rintro ⟨a, hne⟩ hconsistent
    exact hne
      (hconsistent (C.point a) (C.point_mem_left a) (C.point_mem_right a))

/--
A polynomial on the chart coordinates whose value at `a` is the left restricted local view minus
the right one at `a`.
-/
structure DiscrepancyPolynomial
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) where
  polynomial : MvPolynomial (Fin (k - 1)) F
  eval_eq :
    ∀ a : ManifoldAmbient F (k - 1),
      MvPolynomial.eval a polynomial =
        C.leftLocalValue localPolynomial a - C.rightLocalValue localPolynomial a

namespace DiscrepancyPolynomial

variable {C}
variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
variable (D : C.DiscrepancyPolynomial localPolynomial)

omit [DecidableEq F] [Fintype Fˣ] in
/-- The discrepancy vanishes at a coordinate exactly when the two chart values agree. -/
theorem eval_eq_zero_iff (a : ManifoldAmbient F (k - 1)) :
    MvPolynomial.eval a D.polynomial = 0 ↔
      C.leftLocalValue localPolynomial a = C.rightLocalValue localPolynomial a := by
  rw [D.eval_eq a]
  exact sub_eq_zero

omit [Fintype Fˣ] in
/--
If the hyperplanes `i` and `j` are inconsistent, every discrepancy polynomial is nonzero.
-/
theorem polynomial_ne_zero_of_not_consistent
    (hnon :
      ¬ plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := k) localPolynomial i j) :
    D.polynomial ≠ 0 := by
  classical
  rcases
      C.exists_chart_leftLocalValue_ne_rightLocalValue_of_not_consistent
        localPolynomial hnon with
    ⟨a, hne⟩
  intro hzero
  have heval : MvPolynomial.eval a D.polynomial = 0 := by
    rw [hzero]
    simp
  exact hne ((D.eval_eq_zero_iff a).1 heval)

end DiscrepancyPolynomial

/--
The bad-direction event for the chart: the sampled subfield direction lies in the direction
space of the intersection, that is, the line it spans is parallel to the intersection.
-/
def thirdHyperplaneDirectionBad (u : PlowDimFixedCoreSection8LineCore K k) : Prop :=
  embeddedSubfieldVector (K := K) (F := F) u ∈ C.chart.directionCarrier

omit [DecidableEq F] [Fintype Fˣ] in
/--
The bad third-direction event is equivalently membership in the chart's
`K`-direction module.
-/
theorem thirdHyperplaneDirectionBad_iff_mem_directionSubmodule
    (u : PlowDimFixedCoreSection8LineCore K k) :
    C.thirdHyperplaneDirectionBad u ↔ u ∈ C.chart.directionSubmodule := by
  rw [thirdHyperplaneDirectionBad]
  rw [C.chart.embeddedSubfieldVector_mem_directionCarrier_iff u]
  rw [← C.chart.mem_directionSubmodule_iff_embedded_mem_subfieldDirectionCarrier u]

omit [DecidableEq F] [Fintype Fˣ] in
/--
Exact bad-direction count for a codimension-two represented intersection
chart: a uniformly random subfield direction is tangent to the chart with
probability `1 / |K|^2`.
-/
theorem eventProb_thirdHyperplaneDirectionBad_eq_inv_card_sq
    (hk : 1 ≤ k) :
    eventProb C.thirdHyperplaneDirectionBad =
      1 / (Fintype.card K : ℝ) ^ (2 : ℕ) := by
  classical
  let q : ℝ := Fintype.card K
  have hq_ne : q ≠ 0 := by
    change (Fintype.card K : ℝ) ≠ 0
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card K ≠ 0)
  have hpow_ne : q ^ (k - 1) ≠ 0 := pow_ne_zero _ hq_ne
  calc
    eventProb C.thirdHyperplaneDirectionBad
        = q ^ (k - 1) / q ^ (k + 1) := by
          change
            eventProb
                (fun u : PlowDimFixedCoreSection8LineCore K k =>
                  embeddedSubfieldVector (K := K) (F := F) u ∈ C.chart.directionCarrier)
              =
            q ^ (k - 1) / q ^ (k + 1)
          simpa [q] using
            SubfieldAffineFlat.eventProb_embeddedSubfieldVector_mem_directionCarrier
              (K := K) (F := F) C.chart
    _ = q ^ (k - 1) / (q ^ (k - 1) * q ^ (2 : ℕ)) := by
          rw [show k + 1 = (k - 1) + 2 by omega, pow_add]
    _ = 1 / q ^ (2 : ℕ) := by
          field_simp [hpow_ne, hq_ne]

omit [DecidableEq F] [Fintype Fˣ] in
/-- A uniformly random subfield direction is tangent to the chart with probability at most
`1 / |K|`. -/
theorem eventProb_thirdHyperplaneDirectionBad_le_inv_card :
    eventProb C.thirdHyperplaneDirectionBad ≤ 1 / (Fintype.card K : ℝ) := by
  classical
  exact
    SubfieldAffineFlat.eventProb_embeddedSubfieldVector_mem_directionCarrier_le_inv_card
      (K := K) (F := F) C.chart (by omega)

/-- The bad-direction event on the fixed-pair Section 8 fiber: its direction component is
tangent to the chart. -/
def fiberBadGeometry (fiber : PlowDimFixedCoreSection8PairFiber K F k) : Prop :=
  C.thirdHyperplaneDirectionBad fiber.1

omit [DecidableEq F] [Fintype Fˣ] in
/--
The codimension-two bad-geometry event has mass at most `1 / |K|` on each
fixed Section 8 pair fiber.
-/
theorem eventProb_fiberBadGeometry_le_inv_card :
    eventProb C.fiberBadGeometry ≤ 1 / (Fintype.card K : ℝ) := by
  apply eventProb_prod_le_of_left_fiber_bound
    (A := PlowDimFixedCoreSection8LineCore K k)
    (B := ManifoldAmbient F k)
    (E := C.fiberBadGeometry)
  intro _x
  exact eventProb_thirdHyperplaneDirectionBad_le_inv_card (K := K) (F := F) C

end PlowDimFixedCoreSection8IntersectionChart

end

end
end PCP.MRLowDegree
