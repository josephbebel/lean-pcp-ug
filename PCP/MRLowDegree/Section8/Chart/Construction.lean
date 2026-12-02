import PCP.MRLowDegree.Section8.Chart.Existence

/-!
# Section 8 intersection charts from coordinate cuts

This module constructs the data of
`PlowDimFixedCoreSection8OffDiagonalIntersectionChartExistence` (an intersection chart for every
raw-inconsistent off-diagonal pair of represented hyperplanes, Section 8 of Moshkovitz–Raz,
*Sub-constant error low degree test of almost-linear size*) from a coordinate cut inside one
hyperplane of each pair.

The construction follows the paper: for a pair of represented
hyperplanes, first cut the left hyperplane in its own chart coordinates by a
represented codimension-one coordinate flat, then embed that coordinate cut
back into the ambient space.  The resulting represented `(k - 1)`-flat has
carrier exactly the ambient intersection of the two represented hyperplane
carriers.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k : ℕ}

/--
A represented codimension-one cut in the left hyperplane's own coordinates.

For a pair `(i, j)`, this is a `(k - 1)`-flat `cut` in `F^k` whose carrier is exactly the set of
chart coordinates `a` such that the point of hyperplane `i` with coordinates `a` lies in
hyperplane `j`.
-/
structure PlowDimFixedCoreSection8LeftCoordinateCut
    (i j : PlowDimRepresentedHyperplaneIndex K F k) where
  cut : SubfieldAffineFlat K F (k - 1) k
  mem_cut_iff_point_mem_right :
    ∀ a : ManifoldAmbient F k,
      a ∈ cut.carrier ↔
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point a ∈
          (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier

namespace PlowDimFixedCoreSection8LeftCoordinateCut

variable {i j : PlowDimRepresentedHyperplaneIndex K F k}
variable (G : PlowDimFixedCoreSection8LeftCoordinateCut (K := K) (F := F) i j)

/--
Embed the left-coordinate cut back into the ambient space through the left
represented hyperplane.
-/
def ambientChart : SubfieldAffineFlat K F (k - 1) (k + 1) :=
  SubfieldAffineFlat.relative
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i) G.cut

omit [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem ambientChart_carrier_subset_left :
    G.ambientChart.carrier ⊆
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier := by
  exact SubfieldAffineFlat.relative_carrier_subset
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i) G.cut

omit [DecidableEq F] [Fintype Fˣ] in
theorem ambientChart_carrier_subset_right :
    G.ambientChart.carrier ⊆
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier := by
  intro x hx
  rcases hx with ⟨a, rfl⟩
  rw [ambientChart, SubfieldAffineFlat.relative_point]
  exact (G.mem_cut_iff_point_mem_right (G.cut.point a)).1 (G.cut.point_mem_carrier a)

omit [DecidableEq F] [Fintype Fˣ] in
theorem mem_ambientChart_iff_mem_pair (x : ManifoldAmbient F (k + 1)) :
    x ∈ G.ambientChart.carrier ↔
      x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier ∧
        x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier := by
  constructor
  · intro hx
    exact ⟨G.ambientChart_carrier_subset_left hx, G.ambientChart_carrier_subset_right hx⟩
  · rintro ⟨hleft, hright⟩
    rcases hleft with ⟨a, rfl⟩
    rw [ambientChart]
    have hcut : a ∈ G.cut.carrier := (G.mem_cut_iff_point_mem_right a).2 hright
    rcases hcut with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    rw [SubfieldAffineFlat.relative_point, hb]

omit [DecidableEq F] [Fintype Fˣ] in
/--
The ambient embedding of a left-coordinate cut is a Section 8 intersection
chart for the represented hyperplane pair.
-/
def intersectionChart :
    PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j where
  chart := G.ambientChart
  carrier_eq := G.mem_ambientChart_iff_mem_pair

end PlowDimFixedCoreSection8LeftCoordinateCut

/--
Pairwise geometric construction data for the raw-inconsistent off-diagonal
pairs: for every pair `i ≠ j` that is not `plowDimFixedCoreSection8Consistent`, a coordinate cut
of hyperplane `i` by hyperplane `j`.

This is a more elementary input than the chart-existence structure: it asks for
the coordinate cut inside one represented hyperplane, and
`offDiagonalIntersectionChartExistence` below performs the ambient chart construction.
-/
structure PlowDimFixedCoreSection8RawInconsistentCoordinateCutFamily
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) where
  leftCoordinateCut :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
      ¬ plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := k) localPolynomial i j →
        PlowDimFixedCoreSection8LeftCoordinateCut (K := K) (F := F) i j

namespace PlowDimFixedCoreSection8RawInconsistentCoordinateCutFamily

variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
variable (G :
  PlowDimFixedCoreSection8RawInconsistentCoordinateCutFamily
    (K := K) (F := F) (k := k) localPolynomial)

omit [DecidableEq F] [Fintype Fˣ] in
/--
A raw-inconsistent off-diagonal pair receives the represented ambient
intersection chart obtained from its left-coordinate cut.
-/
def intersectionChart
    (i j : PlowDimRepresentedHyperplaneIndex K F k) (hne : i ≠ j)
    (hnon :
      ¬ plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := k) localPolynomial i j) :
    PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j :=
  (G.leftCoordinateCut i j hne hnon).intersectionChart

omit [DecidableEq F] [Fintype Fˣ] in
/--
The coordinate-cut family supplies the Section 8 chart-existence
structure.
-/
def offDiagonalIntersectionChartExistence :
    PlowDimFixedCoreSection8OffDiagonalIntersectionChartExistence
      (K := K) (F := F) (k := k) localPolynomial where
  chart := G.intersectionChart

omit [DecidableEq F] [Fintype Fˣ] in
/--
The intersection chart of a pair `i ≠ j` that is not related by
`plowDimFixedCoreSection8OffDiagonalRelation` (an off-diagonal nonedge), for callers that start
from the graph nonedge rather than from raw inconsistency.
-/
def intersectionChartOfOffDiagonalNonedge
    {i j : PlowDimRepresentedHyperplaneIndex K F k} (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial i j) :
    PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j :=
  (G.offDiagonalIntersectionChartExistence).chartOfOffDiagonalNonedge hne hnonedge

end PlowDimFixedCoreSection8RawInconsistentCoordinateCutFamily

end

end
end PCP.MRLowDegree
