import PCP.MRLowDegree.Section7.ListDecoding.Geometry

/-!
# §7.3 decoding geometry for a given local-decoder family

`plowDimLargeCliqueDecodingGeometry_of_data` (`PCP.MRLowDegree.Section7.ListDecoding.Geometry`)
builds the `PlowDimLargeCliqueDecodingGeometry` record when the represented local polynomials
are defined as pullbacks
`fun h => pullback h (toAmbient coordEquiv (targetPoly (vertexEquiv h)))`, which makes the
`targetChart` field automatic.

The Section 9 plane-oracle argument of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*, works with a fixed `localPolynomial` (the decoder selected in §6/§7.1).
This module builds the record for an arbitrary given `localPolynomial`
(`plowDimLargeCliqueDecodingGeometry_of_localPolynomial`), taking the record fields as
arguments; the two with §7.3 content are:

* `htargetChart`: the chart compatibility
  `RepresentedHyperplaneLargeCliqueTargetChart … localPolynomial targetPoly`, i.e. each local
  decoder is the represented-chart restriction of the corresponding `targetPoly`;
* `coordinateAgreement`: the per-large-part coordinate-agreement data of the §7.3
  interpolation and line-propagation argument.

The structure `PlowDimLargeCliqueLemma73Data` collects these arguments, and
`PlowDimLargeCliqueLemma73Data.toGeometry` turns it into the record.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F]
variable {n d0 : ℕ}

/--
The §7.3 decoding geometry record for a given `localPolynomial`.

Unlike `plowDimLargeCliqueDecodingGeometry_of_data`, the local-decoder family is
an arbitrary argument, and the chart compatibility `htargetChart` (each local decoder is the
represented-chart restriction of `targetPoly`) is a hypothesis. The other fields are the
arguments `sliceEquiv`, `coordEquiv`, `polyDeg`/`hpolyDeg`, `hthreshold` and
`coordinateAgreement`.
-/
def plowDimLargeCliqueDecodingGeometry_of_localPolynomial
    (Slice Rest : Type*)
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice] [DecidableEq Rest]
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F)
    (sliceEquiv :
      ∀ d : RepresentedHyperplaneDirection K F (n + 1),
        RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := n + 1) d ≃ Slice)
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (n + 1 + 1))
    (Efinal :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        PlowDimRepresentedHyperplaneIndex K F (n + 1) → Prop)
    (δPair : ℝ) (polyDeg : ℕ)
    (hpolyDeg : polyDeg ≤ (n + 1) * d0)
    (hthreshold :
      ((2 * polyDeg : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card (RepresentedHyperplaneDirection K F (n + 1)) : ℝ) <
        δPair / 4)
    (targetPoly :
      RepresentedHyperplaneDirection K F (n + 1) × Slice →
        MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F)
    (htargetChart :
      ComponentLargeClique.RepresentedHyperplaneLargeCliqueTargetChart
        (K := K) (F := F)
        (Direction := RepresentedHyperplaneDirection K F (n + 1)) (Slice := Slice)
        (Rest := Rest) (k := n + 1)
        (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
          (K := K) (F := F) (k := n + 1) sliceEquiv)
        coordEquiv localPolynomial targetPoly)
    (coordinateAgreement :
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
              polyDeg targetPoly)) :
    PlowDimLargeCliqueDecodingGeometry
      (K := K) (F := F) (n := n) (d0 := d0)
      localPolynomial Efinal δPair where
  Slice := Slice
  Rest := Rest
  sliceEquiv := sliceEquiv
  coordEquiv := coordEquiv
  polyDeg := polyDeg
  polyDeg_le := hpolyDeg
  targetPoly := targetPoly
  targetChart := htargetChart
  cliqueThreshold := hthreshold
  coordinateAgreement := coordinateAgreement

/--
The §7.3 data for a fixed `localPolynomial` from which the decoding geometry record is built:
the slice normalisation, the interpolation degree bound, the sampling threshold, the family
`targetPoly` with its chart compatibility, and the per-large-part coordinate-agreement data.
`PlowDimLargeCliqueLemma73Data.toGeometry` converts it into a
`PlowDimLargeCliqueDecodingGeometry`.

In the paper, `sliceEquiv` comes from the frame-base fiber uniformity of §4,
`targetPoly`/`targetChart` from the §7.3 interpolation, and `coordinateAgreement` from
Schwartz–Zippel line propagation through the chart.
-/
structure PlowDimLargeCliqueLemma73Data
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F)
    (Efinal :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        PlowDimRepresentedHyperplaneIndex K F (n + 1) → Prop)
    (δPair : ℝ) where
  /-- Uniform finite slice type for the represented-direction frame/base fibers. -/
  Slice : Type*
  [sliceFintype : Fintype Slice]
  [sliceNonempty : Nonempty Slice]
  [sliceDecEq : DecidableEq Slice]
  /-- Spare clique-chart variables. -/
  Rest : Type*
  [restDecEq : DecidableEq Rest]
  /-- §4 frame/base fiber uniformity normalisation. -/
  sliceEquiv :
    ∀ d : RepresentedHyperplaneDirection K F (n + 1),
      RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := n + 1) d ≃ Slice
  /-- Two-axis clique chart to ambient coordinates. -/
  coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (n + 1 + 1)
  /-- §7.3 interpolation degree and its bound `polyDeg ≤ (n + 1)·d0`. -/
  polyDeg : ℕ
  polyDeg_le : polyDeg ≤ (n + 1) * d0
  /-- Lemma 7.3 sampling threshold `2·polyDeg/|Slice| + 1/|Direction| < δPair/4`. -/
  threshold :
    ((2 * polyDeg : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
        1 / (Fintype.card (RepresentedHyperplaneDirection K F (n + 1)) : ℝ) <
      δPair / 4
  /-- The §7.3 target polynomials, one per represented direction × slice. -/
  targetPoly :
    RepresentedHyperplaneDirection K F (n + 1) × Slice →
      MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F
  /-- Each local decoder is the chart restriction of the corresponding target polynomial,
  stated through the represented chart. -/
  targetChart :
    ComponentLargeClique.RepresentedHyperplaneLargeCliqueTargetChart
      (K := K) (F := F)
      (Direction := RepresentedHyperplaneDirection K F (n + 1)) (Slice := Slice)
      (Rest := Rest) (k := n + 1)
      (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
        (K := K) (F := F) (k := n + 1) sliceEquiv)
      coordEquiv localPolynomial targetPoly
  /-- The per-large-part §7.3 coordinate-agreement data. -/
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

attribute [instance] PlowDimLargeCliqueLemma73Data.sliceFintype
attribute [instance] PlowDimLargeCliqueLemma73Data.sliceNonempty
attribute [instance] PlowDimLargeCliqueLemma73Data.sliceDecEq
attribute [instance] PlowDimLargeCliqueLemma73Data.restDecEq

/--
The decoding geometry record built from `PlowDimLargeCliqueLemma73Data`.
-/
def PlowDimLargeCliqueLemma73Data.toGeometry
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F}
    {Efinal :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        PlowDimRepresentedHyperplaneIndex K F (n + 1) → Prop}
    {δPair : ℝ}
    (data :
      PlowDimLargeCliqueLemma73Data (K := K) (F := F) (n := n) (d0 := d0)
        localPolynomial Efinal δPair) :
    PlowDimLargeCliqueDecodingGeometry
      (K := K) (F := F) (n := n) (d0 := d0)
      localPolynomial Efinal δPair :=
  plowDimLargeCliqueDecodingGeometry_of_localPolynomial
    (K := K) (F := F) (n := n) (d0 := d0)
    data.Slice data.Rest localPolynomial
    data.sliceEquiv data.coordEquiv Efinal δPair data.polyDeg data.polyDeg_le
    data.threshold data.targetPoly data.targetChart data.coordinateAgreement

end

end
end PCP.MRLowDegree
