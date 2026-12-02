import PCP.MRLowDegree.Section7.Hyperplane.DirectionQuotient
import PCP.MRLowDegree.Section8.Relation

/-!
# The Section 8 large-clique statement from the Lemma 7.3 geometry

The large-clique statement used in Section 8 is the formal version of §7.3 ("Graph-Based List
Decoding") of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*, the
list-decoding step behind Theorem 18 of Moshkovitz–Raz, "Two Query PCP with Sub-Constant Error":
for every degree-bounded family of local polynomials and every component partition of a
graph-deletion descendant of the off-diagonal consistency graph, every *large* part admits a
single low-degree ambient polynomial `P` that pairwise-explains every vertex in the part.

This file proves that statement from the geometric data of Lemma 7.3 (the selection of
linearly independent frames and the resulting coordinate-agreement equations):

* `PlowDimLargeCliqueDecodingGeometry` collects these inputs: the slice normalisation
  `sliceEquiv`, the chart equivalence `coordEquiv`, the target polynomials, the Lemma 7.3
  density threshold, and, for every large part, a selected rich transverse family with
  `CoordinateAgreementData`.
* `plowDimFixedCoreSection8_largeClique_holds` derives the large-clique statement from such a
  record: it transports degrees, passes from `largeCliquePolynomialExplains` to
  `plowDimFixedCoreSection8PairExplains`, and handles the off-diagonal relation and the
  component partition.

The field `PlowDimLargeCliqueDecodingGeometry.coordinateAgreement` is the content of the
interpolation and Schwartz–Zippel argument of Lemma 7.3, which produces the coordinate-agreement
data from consistency on a clique; here it is a hypothesis.
-/

namespace PCP.MRLowDegree
section
open Section8.FixedCore.FlatIndexed
open DHK

open PCP.Graph PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F]
variable {n d0 : ℕ}

/--
The geometric inputs of Lemma 7.3 (Moshkovitz–Raz §7.3) needed for the Section 8 large-clique
statement, for represented hyperplane indices in dimension `k = n + 1`.
`plowDimFixedCoreSection8_largeClique_holds` derives the large-clique statement from this record.

* `Slice` / `sliceEquiv` identify each direction's frame/base fiber with one finite type
  `Slice`, so that vertices become pairs (direction, slice).
* `coordEquiv` is the two-axis chart equivalence
  `LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (k+1)`, transporting clique-chart
  polynomials to ambient variables.
* `targetPoly` gives, for each vertex, its local polynomial expressed in the clique chart.
* `targetChart` says that `targetPoly` is compatible with `localPolynomial` along the
  represented-hyperplane chart; it holds automatically when the local polynomials are the
  pullbacks of the transported targets
  (`representedHyperplaneLargeCliqueTargetChart_of_pullbackPolynomial`).
* `polyDeg_le` bounds the interpolation degree `polyDeg` by `(n+1)·d0`.
* `cliqueThreshold` is the Lemma 7.3 density threshold
  `2·polyDeg/|Slice| + 1/|Direction| < δPair/4`.
* `coordinateAgreement` is the core of Lemma 7.3, taken as a hypothesis: for every large part,
  consistency of all distinct pairs in the part yields one rich transverse family with
  coordinate-agreement data.
-/
structure PlowDimLargeCliqueDecodingGeometry
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F)
    (Efinal :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        PlowDimRepresentedHyperplaneIndex K F (n + 1) → Prop)
    (δPair : ℝ) where
  /-- Uniform finite slice type for the represented-direction fibers. -/
  Slice : Type*
  [sliceFintype : Fintype Slice]
  [sliceNonempty : Nonempty Slice]
  [sliceDecEq : DecidableEq Slice]
  /-- The coordinates of the clique chart other than the two transverse axes. -/
  Rest : Type*
  [restDecEq : DecidableEq Rest]
  /-- Identification of each direction's frame/base fiber with `Slice`. -/
  sliceEquiv :
    ∀ d : RepresentedHyperplaneDirection K F (n + 1),
      RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := n + 1) d ≃ Slice
  /-- Two-axis clique chart to ambient coordinates. -/
  coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (n + 1 + 1)
  /-- Degree bound for the interpolating polynomials. -/
  polyDeg : ℕ
  /-- The interpolation degree fits in the candidate degree bound. -/
  polyDeg_le : polyDeg ≤ (n + 1) * d0
  /-- The target polynomial of each vertex, in clique-chart coordinates. -/
  targetPoly :
    RepresentedHyperplaneDirection K F (n + 1) × Slice →
      MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F
  /-- Compatibility of the targets with the chosen local decoder polynomials. -/
  targetChart :
    ComponentLargeClique.RepresentedHyperplaneLargeCliqueTargetChart
      (K := K) (F := F)
      (Direction := RepresentedHyperplaneDirection K F (n + 1)) (Slice := Slice)
      (Rest := Rest) (k := n + 1)
      (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
        (K := K) (F := F) (k := n + 1) sliceEquiv)
      coordEquiv localPolynomial targetPoly
  /-- Lemma 7.3 density threshold. -/
  cliqueThreshold :
    ((2 * polyDeg : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
        1 / (Fintype.card (RepresentedHyperplaneDirection K F (n + 1)) : ℝ) <
      δPair / 4
  /-- Core of Lemma 7.3: coordinate-agreement data for each large part whose distinct vertices
  are pairwise consistent. -/
  coordinateAgreement :
    ∀ i : Finset (PlowDimRepresentedHyperplaneIndex K F (n + 1)),
      i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
        (∀ u v : RepresentedHyperplaneDirection K F (n + 1) × Slice,
          u ∈ i.image
            (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
              (K := K) (F := F) (k := n + 1) sliceEquiv).toEmbedding →
          v ∈ i.image
            (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
              (K := K) (F := F) (k := n + 1) sliceEquiv).toEmbedding →
          u ≠ v →
            plowDimFixedCoreSection8Consistent
              (K := K) (F := F) (k := n + 1) localPolynomial
              ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                (K := K) (F := F) (k := n + 1) sliceEquiv).symm u)
              ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                (K := K) (F := F) (k := n + 1) sliceEquiv).symm v)) →
          Nonempty (SelectedRichTransverseFamilies.CoordinateAgreementSource
            (K := F) (V := ManifoldAmbient F (n + 1 + 1)) (Rest := Rest)
            (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1))
            (i.image
              (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                (K := K) (F := F) (k := n + 1) sliceEquiv).toEmbedding)
            polyDeg targetPoly)

attribute [instance] PlowDimLargeCliqueDecodingGeometry.sliceFintype
attribute [instance] PlowDimLargeCliqueDecodingGeometry.sliceNonempty
attribute [instance] PlowDimLargeCliqueDecodingGeometry.sliceDecEq
attribute [instance] PlowDimLargeCliqueDecodingGeometry.restDecEq

/-- `polyDeg ≤ (n+1)·d0` implies `2·polyDeg ≤ 2·(n+1)·d0`. -/
theorem plowDimLargeClique_two_polyDeg_le_two_mul (n d0 polyDeg : ℕ)
    (h : polyDeg ≤ (n + 1) * d0) :
    2 * polyDeg ≤ 2 * (n + 1) * d0 := by
  have hmul : 2 * polyDeg ≤ 2 * ((n + 1) * d0) := Nat.mul_le_mul_left 2 h
  have hassoc : 2 * ((n + 1) * d0) = 2 * (n + 1) * d0 := by ring
  rw [hassoc] at hmul
  exact hmul

/--
The large-clique statement of Moshkovitz–Raz §7.3, from the Lemma 7.3 geometry.

Given a record `PlowDimLargeCliqueDecodingGeometry` for `localPolynomial`, `Efinal` and
`δPair`, and a component partition of `Efinal`, every part `i` of mass at least `δPair / 4`
admits one polynomial `P` with `CandidateDegreeBound (n+1) d0 P` (total degree at most
`2·(n+1)·d0`) that pairwise-explains every vertex of the part.

The hypothesis `_hdesc` (that `Efinal` is a graph-deletion descendant of the off-diagonal
consistency graph) is not used by the proof; it is part of the statement so that the statement
has the form of the large-clique hypothesis of Section 8.
-/
theorem plowDimFixedCoreSection8_largeClique_holds
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F (n + 1))]
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F)
    {Efinal :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        PlowDimRepresentedHyperplaneIndex K F (n + 1) → Prop}
    {α δPair : ℝ}
    (geom :
      PlowDimLargeCliqueDecodingGeometry
        (K := K) (F := F) (n := n) (d0 := d0) localPolynomial Efinal δPair)
    (_hdesc :
      ConcreteGraphDeletionDescendant α
        (plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial)
        Efinal)
    (R :
      ComponentGraphPartitionResult
        (plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial)
        Efinal α) :
    ∀ i : Finset (PlowDimRepresentedHyperplaneIndex K F (n + 1)),
      i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
        ∃ P : MvPolynomial (Fin (n + 1 + 1)) F,
          CandidateDegreeBound
              (F := F) (n + 1) d0 P ∧
            ∀ v : PlowDimRepresentedHyperplaneIndex K F (n + 1),
              graphComponentPart Efinal v = i →
                plowDimFixedCoreSection8PairExplains
                  (K := K) (F := F) (k := n + 1) localPolynomial P v := by
  classical
  set vertexEquiv :=
    plowDimRepresentedHyperplaneIndexEquivDirectionProduct
      (K := K) (F := F) (k := n + 1) geom.sliceEquiv with hvertexEquiv
  -- The off-diagonal relation of the chosen `Consistent` *is* the field relation.
  have hOffDiag :
      plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial =
        offDiagonalRelation
          (plowDimFixedCoreSection8Consistent
            (K := K) (F := F) (k := n + 1) localPolynomial) := rfl
  -- The component partition result, retargeted to `offDiagonalRelation Consistent`.
  have R' :
      ComponentGraphPartitionResult
        (offDiagonalRelation
          (plowDimFixedCoreSection8Consistent
            (K := K) (F := F) (k := n + 1) localPolynomial))
        Efinal α := by
    rw [← hOffDiag]; exact R
  -- Degree transport: clique degree `≤ 2·polyDeg` implies the Section 8
  -- candidate degree bound.
  have hdeg :
      ∀ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord geom.Rest)) F,
        Q.totalDegree ≤ 2 * geom.polyDeg →
          CandidateDegreeBound
            (F := F) (n + 1) d0
            (ComponentLargeClique.representedHyperplaneLargeCliqueToAmbient
              (F := F) (Rest := geom.Rest) (k := n + 1) geom.coordEquiv Q) := by
    intro Q hQ
    exact ComponentLargeClique.representedHyperplaneLargeCliqueToAmbient_candidateDegreeBound
      (F := F) (Rest := geom.Rest) (k := n + 1) (d0 := d0) (polyDeg := geom.polyDeg)
      geom.coordEquiv
      (plowDimLargeClique_two_polyDeg_le_two_mul n d0 geom.polyDeg geom.polyDeg_le)
      Q hQ
  -- `largeCliquePolynomialExplains` implies `plowDimFixedCoreSection8PairExplains`, by the
  -- target-chart compatibility.
  have hexplains :
      ∀ (Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord geom.Rest)) F)
        (h : PlowDimRepresentedHyperplaneIndex K F (n + 1)),
        largeCliquePolynomialExplains (Rest := geom.Rest) geom.targetPoly Q (vertexEquiv h) →
          plowDimFixedCoreSection8PairExplains
            (K := K) (F := F) (k := n + 1) localPolynomial
            (ComponentLargeClique.representedHyperplaneLargeCliqueToAmbient
              (F := F) (Rest := geom.Rest) (k := n + 1) geom.coordEquiv Q) h :=
    ComponentLargeClique.representedHyperplaneLargeCliqueExplains_toPairExplains_of_targetChart
      (K := K) (F := F)
      (Direction := RepresentedHyperplaneDirection K F (n + 1)) (Slice := geom.Slice)
      (Rest := geom.Rest) (k := n + 1)
      vertexEquiv geom.coordEquiv localPolynomial geom.targetPoly geom.targetChart
  -- The large-clique candidate theorem for represented hyperplanes (direction-quotient form).
  exact
    ComponentLargeClique.representedHyperplane_largeCliqueCandidateProvider_with_degree_directionQuotient
      (K := K) (F := F) (Slice := geom.Slice) (Rest := geom.Rest)
      (k := n + 1) (d0 := d0) (polyDeg := geom.polyDeg) (α := α)
      vertexEquiv localPolynomial geom.targetPoly
      (ComponentLargeClique.representedHyperplaneLargeCliqueToAmbient
        (F := F) (Rest := geom.Rest) (k := n + 1) geom.coordEquiv)
      hdeg hexplains
      (plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := n + 1) localPolynomial)
      (fun _u _v huv =>
        plowDimFixedCoreSection8Consistent_symm
          (K := K) (F := F) (k := n + 1) huv)
      geom.cliqueThreshold
      geom.coordinateAgreement
      R'

end

end
end PCP.MRLowDegree
