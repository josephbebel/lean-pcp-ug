import PCP.MRLowDegree.Section7.Frame.SelectionDatum
import PCP.MRLowDegree.Section7.Hyperplane.DirectionQuotient
import PCP.MRLowDegree.Section7.Selection.RichFamilies
import PCP.LDT.Graph.ComponentPartition

/-!
# §7.3 large-clique frame geometry: the frame-selection datum (Lemma 7.3)

This module builds the `PlowDimLargeCliqueFrameSelectionDatum` of
`PCP.MRLowDegree.Section7.Frame.SelectionDatum` from the `SelectedRichTransverseFamilies`
selection (`PCP.MRLowDegree.Section7.Selection.RichFamilies`) and
the §7.3 incidence geometry of Lemma 7.3 of Moshkovitz–Raz (MR), *Sub-constant error low degree
test of almost-linear size*. The proof of Lemma 7.3 via represented carriers constructs the
corresponding frame directly in `Lemma73Carrier.exists_cliqueFrame`.

## Paper proof

Lemma 7.3 ("from large clique to polynomial") proceeds in three stages.

* **Stage 1: Prop 3.2 basis extraction.** From a large
  clique `U` with `|U| > (2d/|F| + 1/|H|)·|V|`, the Markov bound
  produces, by Proposition 3.2, a basis `y₁,…,y_k ∈ H^k` and `2·(2d+1)` scalars
  `c₀,…,c_{2d}, c₀',…,c_{2d}' ∈ F` so that the two parallel families
  `sᵢ = affine(cᵢ·y_k; y₁,…,y_{k-1}) ∈ U` and
  `sᵢ' = affine(cᵢ'·y₁; y₂,…,y_k) ∈ U` are selected and jointly transverse.
  This is the `SelectedRichTransverseFamilies` structure.

* **Stage 2: Lagrange interpolation / frame coordinates.**
  A polynomial `Q` of degree `≤ 2d` is built by Lagrange interpolation on the
  first `d+1` selected hyperplanes; the frame node scalars are the distinct
  Lagrange abscissae `cᵢ`/`cᵢ'`. These give the injective frame coordinates
  `firstCoord`/`secondCoord : Slice → F` and the slice-chart
  rename maps `fρ`/`sρ`.

* **Stage 3: Schwartz–Zippel propagation.** `Q` agrees
  with the oracle on both transverse families, and (by joint transversality)
  on every clique hyperplane. In the represented model this is exactly the
  coincident ambient point on the two carriers whose chart coordinate in each
  carrier is the matching renamed clique vector.

## Main definitions

The Schwartz–Zippel pull-back (Stage 3, the equation algebra) is
in `PCP.MRLowDegree.Section7.Frame.SelectionDatum`
(`eval_rename_eq_of_consistent_of_pointCoincidence`,
`eval_targetPoly_eq_of_consistent_of_chart_of_pointCoincidence`,
`PlowDimLargeCliqueFrameSelectionDatum.ofGeometry`). This file defines:

* `PlowDimLargeCliqueFrameExtraction`, the §7.3 frame-extraction output
  (`firstCoord`/`secondCoord` with injectivity, `fρ`/`sρ`, and the two coincident-point
  existence facts `hselGeom`/`hcutGeom`);
* `largeCliqueFrameSelectionDatum_of_incidence`, which turns such an extraction into the
  datum by calling `ofGeometry`;
* `PlowDimLargeCliqueFrameSelectionSource`, a chosen selection together with its datum.

The construction takes a chosen
`PlowDimLargeCliqueFrameExtraction`; it does not assert that
arbitrary pre-fixed node scalars and rename maps are realizable.
-/

namespace PCP.MRLowDegree
section

open DHK
open PCP.Graph

noncomputable section

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F]
variable {n : ℕ}

/-! ## The §7.3 frame-extraction output -/

/--
The frame extracted in the proof of Lemma 7.3: the output of the Prop 3.2 basis extraction
(Stage 1) and Lagrange interpolation (Stage 2), bundled with the §7.3 transverse-line incidence
(Stage 3). Each field is a component of the proof of Lemma 7.3:

* `firstCoord`/`secondCoord` are the distinct Lagrange node scalars `cᵢ`/`cᵢ'`,
  hence injective;
* `fρ`/`sρ` are the slice-chart rename maps onto the two-axis clique chart;
* `hselGeom` is the §7.3 selected-line incidence: for each selected slice pair
  and line parameter, a coincident ambient point on both represented carriers
  whose chart coordinate in each carrier is the matching renamed clique vector;
* `hcutGeom` is the analogous §7.3 clique-cut incidence,
  disjunctive on which transverse family meets the clique vertex.
-/
structure PlowDimLargeCliqueFrameExtraction
    {Slice Rest : Type*}
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice] [DecidableEq Rest]
    (sliceEquiv :
      ∀ d : RepresentedHyperplaneDirection K F (n + 1),
        RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := n + 1) d ≃ Slice)
    (polyDeg : ℕ)
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (n + 1 + 1))
    (i : Finset (PlowDimRepresentedHyperplaneIndex K F (n + 1)))
    (Fsel : SelectedRichTransverseFamilies
        (K := F) (V := ManifoldAmbient F (n + 1 + 1))
        (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1))
        (i.image
          (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
            (K := K) (F := F) (k := n + 1) sliceEquiv).toEmbedding)
        (2 * polyDeg)) where
  /-- First-axis Lagrange node scalars `cᵢ`. -/
  firstCoord : Slice → F
  /-- Second-axis Lagrange node scalars `cᵢ'`. -/
  secondCoord : Slice → F
  /-- Distinct Lagrange abscissae ⇒ injective on the selected slices: the paper only
  requires the `2d+1` node scalars to be distinct on `Fsel.firstSlices`, and that
  `Set.InjOn` is exactly what the model builder uses. -/
  firstCoord_inj : Set.InjOn firstCoord Fsel.firstSlices
  /-- Distinct Lagrange abscissae ⇒ injective on the selected slices. -/
  secondCoord_inj : Set.InjOn secondCoord Fsel.secondSlices
  /-- First-axis slice-chart rename map. -/
  fρ : Fin (n + 1) → LargeCliqueCoord Rest
  /-- Second-axis slice-chart rename map. -/
  sρ : Fin (n + 1) → LargeCliqueCoord Rest
  /-- §7.3 selected-line incidence: a coincident ambient point on both selected
  carriers whose chart coordinate in each is the matching renamed clique vector. -/
  hselGeom :
    ∀ (a : Slice), a ∈ Fsel.firstSlices →
      ∀ (b : Slice), b ∈ Fsel.secondSlices →
        ∀ rest : Rest → F,
          ∃ (x : ManifoldAmbient F (n + 1 + 1))
            (hxi : x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
              ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.first, a))).carrier)
            (hxj : x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
              ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.second, b))).carrier),
            (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                  (K := K) (F := F) (k := n + 1) sliceEquiv).symm
                  (Fsel.first, a))).coordinateEquivCarrier.symm ⟨x, hxi⟩ =
              (fun s => largeCliquePoint rest (secondCoord b) (fρ s)) ∧
            (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                  (K := K) (F := F) (k := n + 1) sliceEquiv).symm
                  (Fsel.second, b))).coordinateEquivCarrier.symm ⟨x, hxj⟩ =
              (fun s => largeCliquePoint rest (firstCoord a) (sρ s))
  /-- §7.3 clique-cut incidence: a coincident point identifying the clique-vertex
  target through the chart, disjunctive on which transverse family is met. -/
  hcutGeom :
    ∀ v : RepresentedHyperplaneDirection K F (n + 1) × Slice,
      v ∈ i.image
        (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
          (K := K) (F := F) (k := n + 1) sliceEquiv).toEmbedding →
        (∀ (a : Slice), a ∈ Fsel.firstSlices →
          ∀ (rest : Rest → F) (inner : F),
            ∃ (x : ManifoldAmbient F (n + 1 + 1))
              (hxi : x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                  (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.first, a))).carrier)
              (hxv : x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                  (K := K) (F := F) (k := n + 1) sliceEquiv).symm v)).carrier),
              (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                  ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                    (K := K) (F := F) (k := n + 1) sliceEquiv).symm
                    (Fsel.first, a))).coordinateEquivCarrier.symm ⟨x, hxi⟩ =
                (fun s => largeCliquePoint rest inner (fρ s)) ∧
              largeCliquePoint (largeCliquePoint rest inner) (firstCoord a) =
                (fun c : LargeCliqueCoord (LargeCliqueCoord Rest) =>
                  (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
                      ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                        (K := K) (F := F) (k := n + 1) sliceEquiv).symm v)).point
                    ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                        ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                          (K := K) (F := F) (k := n + 1) sliceEquiv).symm
                          v)).coordinateEquivCarrier.symm ⟨x, hxv⟩)
                    (coordEquiv c))) ∨
        (∀ (b : Slice), b ∈ Fsel.secondSlices →
          ∀ (rest : Rest → F) (outer : F),
            ∃ (x : ManifoldAmbient F (n + 1 + 1))
              (hxj : x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                  (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.second, b))).carrier)
              (hxv : x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                  (K := K) (F := F) (k := n + 1) sliceEquiv).symm v)).carrier),
              (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                  ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                    (K := K) (F := F) (k := n + 1) sliceEquiv).symm
                    (Fsel.second, b))).coordinateEquivCarrier.symm ⟨x, hxj⟩ =
                (fun s => largeCliquePoint rest outer (sρ s)) ∧
              largeCliquePoint (largeCliquePoint rest (secondCoord b)) outer =
                (fun c : LargeCliqueCoord (LargeCliqueCoord Rest) =>
                  (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
                      ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                        (K := K) (F := F) (k := n + 1) sliceEquiv).symm v)).point
                    ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                        ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                          (K := K) (F := F) (k := n + 1) sliceEquiv).symm
                          v)).coordinateEquivCarrier.symm ⟨x, hxv⟩)
                    (coordEquiv c)))

/--
A §7.3 selection for one large clique/component: a choice of selected rich transverse
families `Fsel` together with a frame-selection datum built for it.

The paper chooses the selected families and the frame-selection
datum together. This structure records the one chosen `Fsel` and its datum;
it does not assert that arbitrary selected families admit
the same frame coordinates and incidence witnesses.
-/
structure PlowDimLargeCliqueFrameSelectionSource
    {Slice Rest : Type*}
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice] [DecidableEq Rest]
    (sliceEquiv :
      ∀ d : RepresentedHyperplaneDirection K F (n + 1),
        RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := n + 1) d ≃ Slice)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F)
    (polyDeg : ℕ)
    (targetPoly :
      RepresentedHyperplaneDirection K F (n + 1) × Slice →
        MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F)
    (i : Finset (PlowDimRepresentedHyperplaneIndex K F (n + 1))) where
  Fsel : SelectedRichTransverseFamilies
    (K := F) (V := ManifoldAmbient F (n + 1 + 1))
    (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1))
    (i.image
      (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
        (K := K) (F := F) (k := n + 1) sliceEquiv).toEmbedding)
    (2 * polyDeg)
  datum : PlowDimLargeCliqueFrameSelectionDatum
    (K := K) (F := F) (n := n) (Slice := Slice) (Rest := Rest)
    sliceEquiv localPolynomial polyDeg targetPoly i Fsel

/-! ## The datum from explicit §7.3 incidence -/
/-- The frame-selection datum built from a frame extraction `ext`, by
`PlowDimLargeCliqueFrameSelectionDatum.ofGeometry` applied to the frame coordinates, rename maps
and the two §7.3 coincident-point existence facts of `ext`. All Schwartz–Zippel algebra is done
inside `ofGeometry` (via `eval_rename_eq_of_consistent_of_pointCoincidence`). -/
def largeCliqueFrameSelectionDatum_of_incidence
    {Slice Rest : Type*}
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice] [DecidableEq Rest]
    (sliceEquiv :
      ∀ d : RepresentedHyperplaneDirection K F (n + 1),
        RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := n + 1) d ≃ Slice)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F)
    (polyDeg : ℕ)
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (n + 1 + 1))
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
    (i : Finset (PlowDimRepresentedHyperplaneIndex K F (n + 1)))
    (Fsel : SelectedRichTransverseFamilies
        (K := F) (V := ManifoldAmbient F (n + 1 + 1))
        (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1))
        (i.image
          (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
            (K := K) (F := F) (k := n + 1) sliceEquiv).toEmbedding)
        (2 * polyDeg))
    (ext : PlowDimLargeCliqueFrameExtraction
        (K := K) (F := F) (n := n) (Slice := Slice) (Rest := Rest)
        sliceEquiv polyDeg coordEquiv i Fsel) :
    PlowDimLargeCliqueFrameSelectionDatum
      (K := K) (F := F) (n := n) (Slice := Slice) (Rest := Rest)
      sliceEquiv localPolynomial polyDeg targetPoly i Fsel :=
  PlowDimLargeCliqueFrameSelectionDatum.ofGeometry
    (K := K) (F := F) (n := n) (Slice := Slice) (Rest := Rest)
    sliceEquiv localPolynomial polyDeg coordEquiv targetPoly htargetChart i Fsel
    ext.firstCoord ext.secondCoord ext.firstCoord_inj ext.secondCoord_inj
    ext.fρ ext.sρ ext.hselGeom ext.hcutGeom

/-! ## The §7.3 frame extraction (Prop 3.2 + Prop 4.2 incidence)

This is the geometric content of the proof of Lemma 7.3:
from the selected rich transverse families `Fsel`, the Prop 3.2 basis extraction
produces a basis `y₁,…,y_k ∈ H^k` and the
`2·(2d+1)` distinct Lagrange node scalars `cᵢ`/`cᵢ'`; the Lagrange interpolation
of Stage 2 fixes the frame coordinates and rename maps; and the Schwartz–Zippel
propagation, using Prop 4.2 flatness uniformity
(`SubfieldAffineFlat.exists_frameMultiplicity_const`) for the carrier-intersection
cardinality, yields the coincident ambient points `hselGeom`/`hcutGeom`.

The deepest geometric sub-step is:

> For a selected pair / clique vertex and a line parameter, the intersection of
> the two transverse represented carriers carries a common ambient point whose
> chart coordinate in each carrier is the matching renamed clique vector.

This is the §7.3 transverse-line incidence: two distinct codimension-one
directions are jointly transverse (this much is `Fsel.transverse_to_target`), so
their carriers meet in a flat of codimension `≤ 2`; by Prop 4.2 uniformity that
flat is non-degenerate, so the requested coordinate values are realised by an
ambient point. Assembling the basis extraction, the Lagrange node
distinctness, and this incidence gives a `PlowDimLargeCliqueFrameExtraction`.
The incidence statements below take that extraction as input; in the proof of Lemma 7.3 it is
produced from the selected clique by `Lemma73Carrier.exists_cliqueFrame`. -/

/-! ### Node scalars

The §7.3 frame node scalars `cᵢ`/`cᵢ'` need only be distinct on the selected
slices, i.e. `Set.InjOn firstCoord Fsel.firstSlices`, the hypothesis used by
`cliqueCoordinateAgreementModel_of_frameGeometry`.
Since `Fsel.firstSlices.card = n + 1`
(`SelectedRichTransverseFamilies.firstSlices_card`), such node scalars exist whenever
`n + 1 ≤ |F|` (the field is large in Lemma 7.3).

The lemma below constructs the node scalars: an embedding of the `n+1`-element
selected-slice set into `F`, extended to a total map. -/
theorem exists_injOn_node_scalars
    {Slice : Type*} [DecidableEq Slice]
    (T : Finset Slice) (hcard : T.card ≤ Fintype.card F) :
    ∃ f : Slice → F, Set.InjOn f (T : Set Slice) := by
  classical
  have hcard' : Fintype.card (T : Set Slice) ≤ Fintype.card F := by
    simpa [Fintype.card_coe] using hcard
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard'
  refine ⟨fun s => if h : s ∈ T then g ⟨s, h⟩ else 0, ?_⟩
  intro a ha b hb hab
  simp only [Finset.mem_coe] at ha hb
  simp only [dite_eq_left ha, dite_eq_left hb] at hab
  exact congrArg Subtype.val (g.injective hab)

/-! ### Chosen §7.3 transverse-line incidence

The selected-line and clique-cut facts are projections from a chosen
`PlowDimLargeCliqueFrameExtraction`.  This matches the paper: the proof of Lemma 7.3
chooses the frame, node scalars, rename maps, and incidence together.
-/

/-- §7.3 selected-line incidence, projected from a chosen frame extraction. -/
theorem selectedLineIncidence_of_frameExtraction
    {Slice Rest : Type*}
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice] [DecidableEq Rest]
    (sliceEquiv :
      ∀ d : RepresentedHyperplaneDirection K F (n + 1),
        RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := n + 1) d ≃ Slice)
    (polyDeg : ℕ)
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (n + 1 + 1))
    (i : Finset (PlowDimRepresentedHyperplaneIndex K F (n + 1)))
    (Fsel : SelectedRichTransverseFamilies
        (K := F) (V := ManifoldAmbient F (n + 1 + 1))
        (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1))
        (i.image
          (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
            (K := K) (F := F) (k := n + 1) sliceEquiv).toEmbedding)
        (2 * polyDeg))
    (ext : PlowDimLargeCliqueFrameExtraction
        (K := K) (F := F) (n := n) (Slice := Slice) (Rest := Rest)
        sliceEquiv polyDeg coordEquiv i Fsel) :
    ∀ (a : Slice), a ∈ Fsel.firstSlices →
      ∀ (b : Slice), b ∈ Fsel.secondSlices →
        ∀ rest : Rest → F,
          ∃ (x : ManifoldAmbient F (n + 1 + 1))
            (hxi : x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
              ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.first, a))).carrier)
            (hxj : x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
              ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.second, b))).carrier),
            (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                  (K := K) (F := F) (k := n + 1) sliceEquiv).symm
                  (Fsel.first, a))).coordinateEquivCarrier.symm ⟨x, hxi⟩ =
              (fun s => largeCliquePoint rest (ext.secondCoord b) (ext.fρ s)) ∧
            (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                  (K := K) (F := F) (k := n + 1) sliceEquiv).symm
                  (Fsel.second, b))).coordinateEquivCarrier.symm ⟨x, hxj⟩ =
              (fun s => largeCliquePoint rest (ext.firstCoord a) (ext.sρ s)) :=
  ext.hselGeom

/-- §7.3 clique-cut incidence, projected from a chosen frame extraction. -/
theorem cliqueCutIncidence_of_frameExtraction
    {Slice Rest : Type*}
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice] [DecidableEq Rest]
    (sliceEquiv :
      ∀ d : RepresentedHyperplaneDirection K F (n + 1),
        RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := n + 1) d ≃ Slice)
    (polyDeg : ℕ)
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (n + 1 + 1))
    (i : Finset (PlowDimRepresentedHyperplaneIndex K F (n + 1)))
    (Fsel : SelectedRichTransverseFamilies
        (K := F) (V := ManifoldAmbient F (n + 1 + 1))
        (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1))
        (i.image
          (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
            (K := K) (F := F) (k := n + 1) sliceEquiv).toEmbedding)
        (2 * polyDeg))
    (ext : PlowDimLargeCliqueFrameExtraction
        (K := K) (F := F) (n := n) (Slice := Slice) (Rest := Rest)
        sliceEquiv polyDeg coordEquiv i Fsel) :
    ∀ v : RepresentedHyperplaneDirection K F (n + 1) × Slice,
      v ∈ i.image
        (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
          (K := K) (F := F) (k := n + 1) sliceEquiv).toEmbedding →
        (∀ (a : Slice), a ∈ Fsel.firstSlices →
          ∀ (rest : Rest → F) (inner : F),
            ∃ (x : ManifoldAmbient F (n + 1 + 1))
              (hxi : x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                  (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.first, a))).carrier)
              (hxv : x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                  (K := K) (F := F) (k := n + 1) sliceEquiv).symm v)).carrier),
              (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                  ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                    (K := K) (F := F) (k := n + 1) sliceEquiv).symm
                    (Fsel.first, a))).coordinateEquivCarrier.symm ⟨x, hxi⟩ =
                (fun s => largeCliquePoint rest inner (ext.fρ s)) ∧
              largeCliquePoint (largeCliquePoint rest inner) (ext.firstCoord a) =
                (fun c : LargeCliqueCoord (LargeCliqueCoord Rest) =>
                  (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
                      ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                        (K := K) (F := F) (k := n + 1) sliceEquiv).symm v)).point
                    ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                        ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                          (K := K) (F := F) (k := n + 1) sliceEquiv).symm
                          v)).coordinateEquivCarrier.symm ⟨x, hxv⟩)
                    (coordEquiv c))) ∨
        (∀ (b : Slice), b ∈ Fsel.secondSlices →
          ∀ (rest : Rest → F) (outer : F),
            ∃ (x : ManifoldAmbient F (n + 1 + 1))
              (hxj : x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                  (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.second, b))).carrier)
              (hxv : x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                  (K := K) (F := F) (k := n + 1) sliceEquiv).symm v)).carrier),
              (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                  ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                    (K := K) (F := F) (k := n + 1) sliceEquiv).symm
                    (Fsel.second, b))).coordinateEquivCarrier.symm ⟨x, hxj⟩ =
                (fun s => largeCliquePoint rest outer (ext.sρ s)) ∧
              largeCliquePoint (largeCliquePoint rest (ext.secondCoord b)) outer =
                (fun c : LargeCliqueCoord (LargeCliqueCoord Rest) =>
                  (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
                      ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                        (K := K) (F := F) (k := n + 1) sliceEquiv).symm v)).point
                    ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                        ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                          (K := K) (F := F) (k := n + 1) sliceEquiv).symm
                          v)).coordinateEquivCarrier.symm ⟨x, hxv⟩)
                    (coordEquiv c))) :=
  ext.hcutGeom

end

end
end PCP.MRLowDegree
