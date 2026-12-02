import PCP.MRLowDegree.Section8.GoingUp.PrimitiveConstruction

/-!
# Common-neighbour witnesses from the §8.2 graph event

In `PCP.MRLowDegree.Section8.GoingUp.PrimitiveConstruction`, the witness
`PlowDimFixedCoreSection8GoingUpCommonNeighborWitness` asks, for every distinct nonedge `(i, j)`
and chart coordinate `a`, for a hyperplane `w` with six properties: `i ≠ w`, `w ≠ j`,
`Consistent i w`, `Consistent w j` (the event `E` of §8.2 of Moshkovitz–Raz, *Sub-constant error
low degree test of almost-linear size*), the §8.1 incidence `C.point a ∈ w.carrier`, and the
single-point reading `B (C.point a) = leftLocalValue a` of Raz–Safra, *A sub-constant
error-probability low-degree test* (RS97), Claim 3.

The first four are the unfolding of the common-neighbour event of the off-diagonal graph:

```
commonNeighborEvent E i j w = (E i w) ∧ (E w j)
                            = (i ≠ w ∧ Consistent i w) ∧ (w ≠ j ∧ Consistent w j)
```

This file defines `PlowDimFixedCoreSection8GoingUpCommonNeighborRawWitness`, which asks for `w`,
the event `commonNeighborEvent (offDiagonalRelation Consistent) i j w`, the incidence and the
reading, and builds the six-property witness from it (`toWitness`), hence the going-up chart
datum and the chart-reading family. The fields of the raw witness are those of
`PlowDimFixedCoreSection8GoingUpCommonNeighborChartData`, so it holds only when there is no
distinct nonedge.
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
## The raw common-neighbour witness
-/

/--
The raw going-up common-neighbour witness. For every distinct nonedge `(i, j)` and chart
coordinate `a` it gives:

* `commonNeighbor`: a represented hyperplane `w`;
* `commonNeighbor_event`: the off-diagonal common-neighbour event
  `commonNeighborEvent (offDiagonalRelation Consistent) i j w` (the §8.2 event `E`);
* `commonNeighbor_mem`: the §8.1 incidence `C.point a ∈ w.carrier`; and
* `left_reading`: the RS97 Claim 3 reading `B (C.point a) = leftLocalValue a`.
-/
structure PlowDimFixedCoreSection8GoingUpCommonNeighborRawWitness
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
  /-- §8.2 event `E`: the off-diagonal common-neighbour event for `w`. -/
  commonNeighbor_event :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial i j) →
      ∀ a : ManifoldAmbient F n,
        commonNeighborEvent
          (plowDimFixedCoreSection8OffDiagonalRelation
            (K := K) (F := F) (k := n + 1) localPolynomial)
          i j (commonNeighbor i j hne hnonedge a)
  /-- §8.1 incidence: `w`'s carrier contains the chart intersection point. -/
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

/-!
## Unfolding the common-neighbour event

`commonNeighborEvent E i j w = (E i w) ∧ (E w j)`, and each `E u v` is
`offDiagonalRelation Consistent u v = u ≠ v ∧ Consistent u v`. The four lemmas below are the four
projections.
-/

omit [DecidableEq F] [Fintype Fˣ] in
/-- The common-neighbour event gives `i ≠ w`. -/
theorem ne_left_of_commonNeighborEvent
    {i j w : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (h :
      commonNeighborEvent
        (plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial)
        i j w) :
    i ≠ w :=
  h.1.1

omit [DecidableEq F] [Fintype Fˣ] in
/-- The common-neighbour event gives `w ≠ j`. -/
theorem ne_right_of_commonNeighborEvent
    {i j w : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (h :
      commonNeighborEvent
        (plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial)
        i j w) :
    w ≠ j :=
  h.2.1

omit [DecidableEq F] [Fintype Fˣ] in
/-- The common-neighbour event gives `Consistent i w`. -/
theorem consistent_left_of_commonNeighborEvent
    {i j w : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (h :
      commonNeighborEvent
        (plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial)
        i j w) :
    plowDimFixedCoreSection8Consistent
      (K := K) (F := F) (k := n + 1) localPolynomial i w :=
  h.1.2

omit [DecidableEq F] [Fintype Fˣ] in
/-- The common-neighbour event gives `Consistent w j`. -/
theorem consistent_right_of_commonNeighborEvent
    {i j w : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (h :
      commonNeighborEvent
        (plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial)
        i j w) :
    plowDimFixedCoreSection8Consistent
      (K := K) (F := F) (k := n + 1) localPolynomial w j :=
  h.2.2

/-!
## From the raw witness to the six-property witness
-/

/--
The six-property going-up witness given by a raw witness: `commonNeighbor`, `commonNeighbor_mem`
and `left_reading` are those of the raw witness, and the two distinctness and two consistency
facts are the projections of `commonNeighbor_event`.
-/
def PlowDimFixedCoreSection8GoingUpCommonNeighborRawWitness.toWitness
    {hcanon :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 1) localPolynomial}
    (W :
      PlowDimFixedCoreSection8GoingUpCommonNeighborRawWitness
        (K := K) (F := F) (n := n) (B := B)
        (localPolynomial := localPolynomial) hcanon) :
    PlowDimFixedCoreSection8GoingUpCommonNeighborWitness
      (K := K) (F := F) (n := n) (B := B)
      (localPolynomial := localPolynomial) hcanon where
  commonNeighbor := W.commonNeighbor
  commonNeighbor_ne_left := fun i j hne hnonedge a =>
    ne_left_of_commonNeighborEvent
      (K := K) (F := F) (n := n) (localPolynomial := localPolynomial)
      (W.commonNeighbor_event i j hne hnonedge a)
  commonNeighbor_ne_right := fun i j hne hnonedge a =>
    ne_right_of_commonNeighborEvent
      (K := K) (F := F) (n := n) (localPolynomial := localPolynomial)
      (W.commonNeighbor_event i j hne hnonedge a)
  commonNeighbor_mem := W.commonNeighbor_mem
  commonNeighbor_consistent_left := fun i j hne hnonedge a =>
    consistent_left_of_commonNeighborEvent
      (K := K) (F := F) (n := n) (localPolynomial := localPolynomial)
      (W.commonNeighbor_event i j hne hnonedge a)
  commonNeighbor_consistent_right := fun i j hne hnonedge a =>
    consistent_right_of_commonNeighborEvent
      (K := K) (F := F) (n := n) (localPolynomial := localPolynomial)
      (W.commonNeighbor_event i j hne hnonedge a)
  left_reading := W.left_reading

/--
The going-up chart datum given by a raw witness (`toWitness` followed by
`toGoingUpCommonNeighborChartData`).
-/
def PlowDimFixedCoreSection8GoingUpCommonNeighborRawWitness.toGoingUpCommonNeighborChartData
    {hcanon :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 1) localPolynomial}
    (W :
      PlowDimFixedCoreSection8GoingUpCommonNeighborRawWitness
        (K := K) (F := F) (n := n) (B := B)
        (localPolynomial := localPolynomial) hcanon) :
    PlowDimFixedCoreSection8GoingUpCommonNeighborChartData
      (K := K) (F := F) (n := n) (B := B)
      (localPolynomial := localPolynomial) hcanon :=
  W.toWitness.toGoingUpCommonNeighborChartData

/-!
## Family versions

Raw witnesses for every degree-bounded local decoder family give the going-up chart-data family
`PlowDimFixedCoreSection8GoingUpCommonNeighborChartDataFamily` and the chart-reading family.
-/

/--
A raw going-up common-neighbour witness for every family of local polynomials of total degree at
most `(n + 1) * d0`, together with the same-carrier consistency of that family.
-/
def PlowDimFixedCoreSection8GoingUpCommonNeighborRawWitnessFamily
    (B : ManifoldAmbient F (n + 2) → F) (d0 : ℕ) : Type _ :=
  ∀ localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F,
    (∀ i : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (localPolynomial i).totalDegree ≤ (n + 1) * d0) →
      (hcanon :
        Section8.DistinctNonedge.sameCarrierConsistent
          (K := K) (F := F) (k := n + 1) localPolynomial) ×'
        PlowDimFixedCoreSection8GoingUpCommonNeighborRawWitness
          (K := K) (F := F) (n := n) (B := B)
          (localPolynomial := localPolynomial) hcanon

/--
The six-property witness family given by a raw witness family, by `toWitness` at each local
decoder family.
-/
def PlowDimFixedCoreSection8GoingUpCommonNeighborWitnessFamily.ofRawWitnessFamily
    {B : ManifoldAmbient F (n + 2) → F} {d0 : ℕ}
    (W :
      PlowDimFixedCoreSection8GoingUpCommonNeighborRawWitnessFamily
        (K := K) (F := F) (n := n) (B := B) (d0 := d0)) :
    PlowDimFixedCoreSection8GoingUpCommonNeighborWitnessFamily
      (K := K) (F := F) (n := n) (B := B) (d0 := d0) :=
  fun localPolynomial hdegree =>
    ⟨(W localPolynomial hdegree).1,
      (W localPolynomial hdegree).2.toWitness⟩

/--
The going-up chart-data family given by a raw witness family (`ofRawWitnessFamily` followed by
`PlowDimFixedCoreSection8GoingUpCommonNeighborChartDataFamily.ofWitnessFamily`).
-/
def PlowDimFixedCoreSection8GoingUpCommonNeighborChartDataFamily.ofRawWitnessFamily
    {B : ManifoldAmbient F (n + 2) → F} {d0 : ℕ}
    (W :
      PlowDimFixedCoreSection8GoingUpCommonNeighborRawWitnessFamily
        (K := K) (F := F) (n := n) (B := B) (d0 := d0)) :
    PlowDimFixedCoreSection8GoingUpCommonNeighborChartDataFamily
      (K := K) (F := F) (n := n) (B := B) (d0 := d0) :=
  PlowDimFixedCoreSection8GoingUpCommonNeighborChartDataFamily.ofWitnessFamily
    (K := K) (F := F) (n := n) (B := B) (d0 := d0)
    (PlowDimFixedCoreSection8GoingUpCommonNeighborWitnessFamily.ofRawWitnessFamily
      (K := K) (F := F) (n := n) (B := B) (d0 := d0) W)

/--
The single-point chart-reading family given by a raw witness family (`ofRawWitnessFamily`
followed by `PlowDimFixedCoreSection8FaithfulCommonNeighborChartReadingFamily.ofWitnessFamily`).
-/
def PlowDimFixedCoreSection8FaithfulCommonNeighborChartReadingFamily.ofRawWitnessFamily
    {B : ManifoldAmbient F (n + 2) → F} {d0 : ℕ}
    (W :
      PlowDimFixedCoreSection8GoingUpCommonNeighborRawWitnessFamily
        (K := K) (F := F) (n := n) (B := B) (d0 := d0)) :
    PlowDimFixedCoreSection8FaithfulCommonNeighborChartReadingFamily
      (K := K) (F := F) (n := n) (B := B) (d0 := d0) :=
  PlowDimFixedCoreSection8FaithfulCommonNeighborChartReadingFamily.ofWitnessFamily
    (K := K) (F := F) (n := n) (B := B) (d0 := d0)
    (PlowDimFixedCoreSection8GoingUpCommonNeighborWitnessFamily.ofRawWitnessFamily
      (K := K) (F := F) (n := n) (B := B) (d0 := d0) W)

end

end
end PCP.MRLowDegree
