import PCP.MRLowDegree.Section8.Chart.FaithfulReading

/-!
# Common-neighbour witnesses for going up one dimension

The going-up common-neighbour chart datum `PlowDimFixedCoreSection8GoingUpCommonNeighborChartData`
(`PCP.MRLowDegree.Section8.Spotting.GeometryAssembly`) expresses, in the represented-hyperplane
setting, the "Going Up One Dimension" step of Section 8 of Moshkovitz–Raz (MR), *Sub-constant
error low degree test of almost-linear size*. For every distinct nonedge `(i, j)` and every
coordinate `a` of the intersection chart `C` it asks for:

* `commonNeighbor`: a third represented hyperplane `w = w(i, j, a)`, in the paper one of the
  list-decoded polynomials `Q₁, …, Q_t` of Lemma 7.4;
* `commonNeighbor_mem`: the carrier of `w` contains the intersection point `C.point a` (the
  §8.1 incidence `C.point a ∈ s₁ ∩ s₂ ⊆ w`);
* `commonNeighbor_event`: `(i, w)` and `(w, j)` are edges of the off-diagonal consistency
  graph (the event `E` of Lemma 8.2);
* `left_reading`: the value of `B` at `C.point a` matches the left local decoder (the
  single-point reading `T(p₃)(x) = T(p₁)(x)` of Raz–Safra, *A sub-constant error-probability
  low-degree test*, Claim 3).

This file defines `PlowDimFixedCoreSection8GoingUpCommonNeighborWitness`, which asks for the same
hyperplane `w` with the graph edges replaced by the facts they consist of (`i ≠ w`, `w ≠ j`,
`Consistent i w`, `Consistent w j`), and builds the chart datum from it
(`PlowDimFixedCoreSection8GoingUpCommonNeighborWitness.toGoingUpCommonNeighborChartData`), with
family versions over all degree-bounded local decoder families.

The witness requires a common neighbour at every chart coordinate, while the probabilistic
Lemma 8.2 gives one only on a `γ² − 3δ` fraction of points. Since the chart datum forces `i` and
`j` to be consistent (see `PlowDimFixedCoreSection8GoingUpCommonNeighborChartData`), the witness
holds only when there is no distinct nonedge.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {n : ℕ}

variable {B : ManifoldAmbient F (n + 2) → F}
variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F (n + 1) →
    MvPolynomial (Fin (n + 1)) F}

/-!
## The per-coordinate witness

For each distinct nonedge `(i, j)` and chart coordinate `a`, the witness gives a hyperplane `w`
with:

* `commonNeighbor_ne_left`  : `i ≠ w`;
* `commonNeighbor_ne_right` : `w ≠ j`;
* `commonNeighbor_mem`      : `C.point a ∈ w.carrier` (§8.1 incidence);
* `commonNeighbor_consistent_left`  : `Consistent i w` (§8.2 event `E`, left);
* `commonNeighbor_consistent_right` : `Consistent w j` (§8.2 event `E`, right);
* `left_reading`            : `B (C.point a) = leftLocalValue a` (RS97 Claim 3).
-/

/--
A going-up common-neighbour witness: for every distinct nonedge `(i, j)` and every chart
coordinate `a`, a represented hyperplane `w` different from `i` and `j`, passing through the
chart point `C.point a`, consistent with both `i` and `j`, such that `B (C.point a)` equals the
left local value at `a`.

It implies the chart datum, so it holds only when there is no distinct nonedge.
-/
structure PlowDimFixedCoreSection8GoingUpCommonNeighborWitness
    (B : ManifoldAmbient F (n + 2) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F)
    (hcanon :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 1) localPolynomial) where
  commonNeighbor :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      i ≠ j →
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j →
      ManifoldAmbient F n →
        PlowDimRepresentedHyperplaneIndex K F (n + 1)
  /-- The common neighbour differs from the left endpoint. -/
  commonNeighbor_ne_left :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial i j) →
      ∀ a : ManifoldAmbient F n,
        i ≠ commonNeighbor i j hne hnonedge a
  /-- The common neighbour differs from the right endpoint. -/
  commonNeighbor_ne_right :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial i j) →
      ∀ a : ManifoldAmbient F n,
        commonNeighbor i j hne hnonedge a ≠ j
  /-- §8.1 incidence: the carrier of `w` contains the chart intersection point. -/
  commonNeighbor_mem :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial i j) →
      ∀ a : ManifoldAmbient F n,
        (Section8.DistinctNonedge.chart (K := K) (F := F)
            (Section8.DistinctNonedge.direction_ne_of_nonedge_of_sameCarrierConsistent
              (K := K) (F := F) hcanon hne hnonedge)).point a ∈
          (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
            (commonNeighbor i j hne hnonedge a)).carrier
  /-- §8.2 event `E` (left): `i` and `w` are consistent. -/
  commonNeighbor_consistent_left :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial i j) →
      ∀ a : ManifoldAmbient F n,
        plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := n + 1) localPolynomial i
          (commonNeighbor i j hne hnonedge a)
  /-- §8.2 event `E` (right): `w` and `j` are consistent. -/
  commonNeighbor_consistent_right :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial i j) →
      ∀ a : ManifoldAmbient F n,
        plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := n + 1) localPolynomial
          (commonNeighbor i j hne hnonedge a) j
  /-- RS97 Claim 3 single-point reading: `B` at the chart point equals the left local value. -/
  left_reading :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial i j) →
      ∀ a : ManifoldAmbient F n,
        B ((Section8.DistinctNonedge.chart (K := K) (F := F)
              (Section8.DistinctNonedge.direction_ne_of_nonedge_of_sameCarrierConsistent
                (K := K) (F := F) hcanon hne hnonedge)).point a) =
          (Section8.DistinctNonedge.chart (K := K) (F := F)
              (Section8.DistinctNonedge.direction_ne_of_nonedge_of_sameCarrierConsistent
                (K := K) (F := F) hcanon hne hnonedge)).leftLocalValue
            localPolynomial a

/--
The chart datum given by a witness. Since an off-diagonal edge is `u ≠ v ∧ Consistent u v`, the
common-neighbour event `commonNeighborEvent E i j w = E i w ∧ E w j` is
`⟨⟨i ≠ w, Consistent i w⟩, ⟨w ≠ j, Consistent w j⟩⟩`; the other fields are those of the
witness.
-/
def PlowDimFixedCoreSection8GoingUpCommonNeighborWitness.toGoingUpCommonNeighborChartData
    {hcanon :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 1) localPolynomial}
    (W :
      PlowDimFixedCoreSection8GoingUpCommonNeighborWitness
        (K := K) (F := F) (n := n) (B := B)
        (localPolynomial := localPolynomial) hcanon) :
    PlowDimFixedCoreSection8GoingUpCommonNeighborChartData
      (K := K) (F := F) (n := n) (B := B)
      (localPolynomial := localPolynomial) hcanon where
  commonNeighbor := W.commonNeighbor
  commonNeighbor_mem := W.commonNeighbor_mem
  commonNeighbor_event := by
    intro i j hne hnonedge a
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact W.commonNeighbor_ne_left i j hne hnonedge a
    · exact W.commonNeighbor_consistent_left i j hne hnonedge a
    · exact W.commonNeighbor_ne_right i j hne hnonedge a
    · exact W.commonNeighbor_consistent_right i j hne hnonedge a
  left_reading := W.left_reading

/-!
## Family version

The witness family gives the chart-data family
`PlowDimFixedCoreSection8GoingUpCommonNeighborChartDataFamily`
(`PCP.MRLowDegree.Section8.Chart.FaithfulReading`) by applying
`toGoingUpCommonNeighborChartData` at every degree-bounded local decoder family.
-/

/--
A going-up common-neighbour witness for every family of local polynomials of total degree at
most `(n + 1) * d0`, together with the same-carrier consistency of that family.
-/
def PlowDimFixedCoreSection8GoingUpCommonNeighborWitnessFamily
    (B : ManifoldAmbient F (n + 2) → F) (d0 : ℕ) : Type _ :=
  ∀ localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F,
    (∀ i : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (localPolynomial i).totalDegree ≤ (n + 1) * d0) →
      (hcanon :
        Section8.DistinctNonedge.sameCarrierConsistent
          (K := K) (F := F) (k := n + 1) localPolynomial) ×'
        PlowDimFixedCoreSection8GoingUpCommonNeighborWitness
          (K := K) (F := F) (n := n) (B := B)
          (localPolynomial := localPolynomial) hcanon

/--
The chart-data family given by a witness family, by `toGoingUpCommonNeighborChartData` at each
local decoder family.
-/
def PlowDimFixedCoreSection8GoingUpCommonNeighborChartDataFamily.ofWitnessFamily
    {B : ManifoldAmbient F (n + 2) → F} {d0 : ℕ}
    (W :
      PlowDimFixedCoreSection8GoingUpCommonNeighborWitnessFamily
        (K := K) (F := F) (n := n) (B := B) (d0 := d0)) :
    PlowDimFixedCoreSection8GoingUpCommonNeighborChartDataFamily
      (K := K) (F := F) (n := n) (B := B) (d0 := d0) :=
  fun localPolynomial hdegree =>
    ⟨(W localPolynomial hdegree).1,
      (W localPolynomial hdegree).2.toGoingUpCommonNeighborChartData⟩

/-!
## The chart-reading family
-/

/--
The single-point chart-reading family given by a witness family: first the chart-data family,
then
`PlowDimFixedCoreSection8FaithfulCommonNeighborChartReadingFamily.ofGoingUpCommonNeighborChartDataFamily`.
-/
def PlowDimFixedCoreSection8FaithfulCommonNeighborChartReadingFamily.ofWitnessFamily
    {B : ManifoldAmbient F (n + 2) → F} {d0 : ℕ}
    (W :
      PlowDimFixedCoreSection8GoingUpCommonNeighborWitnessFamily
        (K := K) (F := F) (n := n) (B := B) (d0 := d0)) :
    PlowDimFixedCoreSection8FaithfulCommonNeighborChartReadingFamily
      (K := K) (F := F) (n := n) (B := B) (d0 := d0) :=
  PlowDimFixedCoreSection8FaithfulCommonNeighborChartReadingFamily.ofGoingUpCommonNeighborChartDataFamily
    (K := K) (F := F) (n := n) (B := B) (d0 := d0)
    (PlowDimFixedCoreSection8GoingUpCommonNeighborChartDataFamily.ofWitnessFamily
      (K := K) (F := F) (n := n) (B := B) (d0 := d0) W)

end

end
end PCP.MRLowDegree
