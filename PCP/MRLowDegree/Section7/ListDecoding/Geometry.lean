import PCP.MRLowDegree.Section7.Selection.FieldDischarge
import PCP.MRLowDegree.Section7.Selection.AgreementExtractor
import PCP.MRLowDegree.Section7.Hyperplane.Component
import PCP.MRLowDegree.Section7.Interpolation.SelectedCandidate
import PCP.MRLowDegree.Section7.ListDecoding.GeometryHelpers
import PCP.Polynomial.SchwartzZippel

/-!
# Assembling the large-clique decoding geometry record (§7.3)

This module assembles the `PlowDimLargeCliqueDecodingGeometry` record
(`PCP.MRLowDegree.Section7.Selection.FieldDischarge`), used in the graph-based list decoding of
§7.3 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*, from
per-family `CliqueCoordinateAgreementModel`s that are given as inputs. The record asserts
selected-cut equations for a whole family of target views, which is more than Lemma 7.3 itself
states; Lemma 7.3 is proved in `PCP.MRLowDegree.Section7.Lemma73.Carrier`.

The record fields are obtained separately:

* **`coordEquiv`.** The two-axis clique chart
  `LargeCliqueCoord (LargeCliqueCoord (Fin n)) ≃ Fin (n+1+1)` is
  `largeCliqueCoordEquivFin`, a finite-type cardinality equivalence.
* **`cliqueThreshold`.** The Lemma 7.3 sampling threshold
  `2·polyDeg/|Slice| + 1/|Direction| < δPair/4` (`cliqueThreshold_of_lt`), with the
  monotonicity in `|Slice|` given by `cliqueThreshold_of_card_bounds`.
* **`targetChart`.** When `localPolynomial` is the pullback of the transported `targetPoly`, the
  chart compatibility is `targetChart_of_pullback`, a restatement of
  `representedHyperplaneLargeCliqueTargetChart_of_pullbackPolynomial`.
* **`coordinateAgreement`.** The record's `CoordinateAgreementData` is obtained from per-family
  models by `coordinateAgreement_of_cliqueModels`, through
  `CliqueCoordinateAgreementModel.toCoordinateAgreementData`.

`plowDimLargeCliqueDecodingGeometry_of_data` builds the record from the slice normalisation,
the threshold, and the per-family models, with `localPolynomial` the pullback of `targetPoly`.
The geometric content is in the fields of the models.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F]
variable {n d0 : ℕ}

/-! ## 1. Coordinate chart equivalence -/

/--
The two-axis clique chart equivalence.

`LargeCliqueCoord (LargeCliqueCoord (Fin n)) = (Fin n ⊕ Unit) ⊕ Unit`, which is
a finite type of cardinality `n + 1 + 1`; the chart is the canonical equivalence
of that finite type with `Fin (n + 1 + 1)`.
-/
def largeCliqueCoordEquivFin (n : ℕ) :
    LargeCliqueCoord (LargeCliqueCoord (Fin n)) ≃ Fin (n + 1 + 1) := by
  classical
  refine (Fintype.equivFinOfCardEq ?_)
  -- `(Fin n ⊕ Unit) ⊕ Unit` has cardinality `(n + 1) + 1`.
  simp [LargeCliqueCoord, Fintype.card_sum]

/-! ## 2. Sampling threshold -/

/--
The Lemma 7.3 sampling threshold in the form of the record field `cliqueThreshold` (the
hypothesis is returned unchanged).
-/
theorem cliqueThreshold_of_lt {Slice : Type*} [Fintype Slice]
    (polyDeg : ℕ) (δPair : ℝ)
    (h :
      ((2 * polyDeg : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card (RepresentedHyperplaneDirection K F (n + 1)) : ℝ) <
        δPair / 4) :
    ((2 * polyDeg : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
        1 / (Fintype.card (RepresentedHyperplaneDirection K F (n + 1)) : ℝ) <
      δPair / 4 :=
  h

/--
The sampling threshold is monotone in the slice cardinality: if `0 < m ≤ |Slice|` and
`2·polyDeg/m + 1/|Direction| < δPair/4`, then the same holds with `|Slice|` in place of `m`.
This allows proving the threshold from a lower bound on the fiber size.
-/
theorem cliqueThreshold_of_card_bounds {Slice : Type*} [Fintype Slice]
    (polyDeg m : ℕ) (δPair : ℝ)
    (hm : 0 < m) (hcard : m ≤ Fintype.card Slice)
    (h :
      ((2 * polyDeg : ℕ) : ℝ) / (m : ℝ) +
          1 / (Fintype.card (RepresentedHyperplaneDirection K F (n + 1)) : ℝ) <
        δPair / 4) :
    ((2 * polyDeg : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
        1 / (Fintype.card (RepresentedHyperplaneDirection K F (n + 1)) : ℝ) <
      δPair / 4 := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcardR : (m : ℝ) ≤ (Fintype.card Slice : ℝ) := by exact_mod_cast hcard
  have hcardposR : (0 : ℝ) < (Fintype.card Slice : ℝ) := lt_of_lt_of_le hmR hcardR
  have hnum : (0 : ℝ) ≤ ((2 * polyDeg : ℕ) : ℝ) := by positivity
  have hmono :
      ((2 * polyDeg : ℕ) : ℝ) / (Fintype.card Slice : ℝ) ≤
        ((2 * polyDeg : ℕ) : ℝ) / (m : ℝ) :=
    div_le_div_of_nonneg_left hnum hmR hcardR
  linarith

/-! ## 3. Target-chart compatibility for pulled-back local polynomials -/

/--
Chart compatibility when `localPolynomial` is the pullback of the transported
`targetPoly` along the represented-hyperplane chart (each local decoder is the
restriction of the global polynomial, as in §7.3).

This is `representedHyperplaneLargeCliqueTargetChart_of_pullbackPolynomial`,
restated for the vertex equivalence `plowDimRepresentedHyperplaneIndexEquivDirectionProduct`
and the chart `coordEquiv` used by the record.
-/
theorem targetChart_of_pullback {Slice Rest : Type*}
    (sliceEquiv :
      ∀ d : RepresentedHyperplaneDirection K F (n + 1),
        RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := n + 1) d ≃ Slice)
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (n + 1 + 1))
    (targetPoly :
      RepresentedHyperplaneDirection K F (n + 1) × Slice →
        MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F) :
    ComponentLargeClique.RepresentedHyperplaneLargeCliqueTargetChart
      (K := K) (F := F)
      (Direction := RepresentedHyperplaneDirection K F (n + 1)) (Slice := Slice)
      (Rest := Rest) (k := n + 1)
      (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
        (K := K) (F := F) (k := n + 1) sliceEquiv)
      coordEquiv
      (fun h : PlowDimRepresentedHyperplaneIndex K F (n + 1) =>
        plowDimRepresentedHyperplanePullbackPolynomial
          (K := K) (F := F) (k := n + 1) h
          (ComponentLargeClique.representedHyperplaneLargeCliqueToAmbient
            (F := F) (Rest := Rest) (k := n + 1) coordEquiv
            (targetPoly
              ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                (K := K) (F := F) (k := n + 1) sliceEquiv) h))))
      targetPoly :=
  ComponentLargeClique.representedHyperplaneLargeCliqueTargetChart_of_pullbackPolynomial
    (K := K) (F := F)
    (Direction := RepresentedHyperplaneDirection K F (n + 1)) (Slice := Slice)
    (Rest := Rest) (k := n + 1)
    (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
      (K := K) (F := F) (k := n + 1) sliceEquiv)
    coordEquiv targetPoly

/-! ## 4. Coordinate-agreement lift -/

/--
The `coordinateAgreement` record field from per-family models: each
`CliqueCoordinateAgreementModel` (whose two geometric fields carry the §7.3
Schwartz–Zippel content) gives the record's `CoordinateAgreementData` by
`CliqueCoordinateAgreementModel.toCoordinateAgreementData`.

`models i hi Fsel` is the model for the large part `i` and the selected families `Fsel`.
-/
theorem coordinateAgreement_of_cliqueModels {Slice Rest : Type*}
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice] [DecidableEq Rest]
    (sliceEquiv :
      ∀ d : RepresentedHyperplaneDirection K F (n + 1),
        RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := n + 1) d ≃ Slice)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F)
    (Efinal :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        PlowDimRepresentedHyperplaneIndex K F (n + 1) → Prop)
    (δPair : ℝ) (polyDeg : ℕ)
    (hthreshold :
      ((2 * polyDeg : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card (RepresentedHyperplaneDirection K F (n + 1)) : ℝ) <
        δPair / 4)
    (targetPoly :
      RepresentedHyperplaneDirection K F (n + 1) × Slice →
        MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F)
    (models :
      ∀ i : Finset (PlowDimRepresentedHyperplaneIndex K F (n + 1)),
        i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
          ∀ Fsel : SelectedRichTransverseFamilies
              (K := F) (V := ManifoldAmbient F (n + 1 + 1))
              (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1))
              (i.image
                (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                  (K := K) (F := F) (k := n + 1) sliceEquiv).toEmbedding)
              (2 * polyDeg),
            SelectedRichTransverseFamilies.CliqueCoordinateAgreementModel
              (K := F) (V := ManifoldAmbient F (n + 1 + 1)) (Rest := Rest)
              Fsel targetPoly
              (fun u v : RepresentedHyperplaneDirection K F (n + 1) × Slice =>
                plowDimFixedCoreSection8Consistent
                  (K := K) (F := F) (k := n + 1) localPolynomial
                  ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                    (K := K) (F := F) (k := n + 1) sliceEquiv).symm u)
                  ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                    (K := K) (F := F) (k := n + 1) sliceEquiv).symm v))) :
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
            polyDeg targetPoly) := by
  intro i hi hraw
  let vertexEquiv :=
    plowDimRepresentedHyperplaneIndexEquivDirectionProduct
      (K := K) (F := F) (k := n + 1) sliceEquiv
  let EfinalProd :
      RepresentedHyperplaneDirection K F (n + 1) × Slice →
        RepresentedHyperplaneDirection K F (n + 1) × Slice → Prop :=
    ComponentLargeClique.representedHyperplaneProductGraph
      (K := K) (F := F) (k := n + 1) vertexEquiv Efinal
  have hiProd :
      i.image vertexEquiv.toEmbedding ∈
        largePartFinset (graphComponentPart EfinalProd) (δPair / 4) := by
    simpa [EfinalProd, vertexEquiv] using
      ComponentLargeClique.mem_largePartFinset_representedHyperplaneProductGraph_image
        (K := K) (F := F) (k := n + 1) vertexEquiv Efinal hi
  match ComponentLargeClique.exists_selectedRichTransverseFamilies_of_component_delta_largePart
      (K := F) (V := ManifoldAmbient F (n + 1 + 1))
      (Direction := RepresentedHyperplaneDirection K F (n + 1)) (Slice := Slice)
      (Efinal := EfinalProd) (i := i.image vertexEquiv.toEmbedding)
      (d := polyDeg) (δ := δPair)
      (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1))
      (RepresentedHyperplaneDirection.dir_codim_one (K := K) (F := F) (k := n + 1))
      (RepresentedHyperplaneDirection.dir_injective (K := K) (F := F) (k := n + 1))
      hthreshold hiProd with
  | ⟨Fsel⟩ => exact ⟨{
      Fsel := Fsel
      data := (models i hi Fsel).toCoordinateAgreementData hraw
    }⟩

/-!
### Algebraic interpolation step

The selected-rich-family algebra is in
`PCP.MRLowDegree.Section7.Interpolation.SelectedPolynomial`. The lemmas below
restate it for a `CliqueCoordinateAgreementModel`: given coordinates, local slice
polynomials, degree bounds, and selected-intersection agreement, a polynomial `Q` of degree
`≤ 2d` exists.
-/

/--
MR Lemma 7.3 selected-family interpolation from a clique-coordinate model: if every selected
first/second pair is `Consistent`, there is a polynomial of degree `≤ 2d` agreeing with all
selected first and second slice polynomials.
-/
theorem selectedFamilyInterpolant_of_cliqueCoordinateAgreementModel
    {K V Direction Slice Rest : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest] [Fintype K] [DecidableEq K]
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    {Fsel : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d)}
    {targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K}
    {Consistent : Direction × Slice → Direction × Slice → Prop}
    (M :
      SelectedRichTransverseFamilies.CliqueCoordinateAgreementModel
        (K := K) (V := V) (Rest := Rest) Fsel targetPoly Consistent)
    (hselected :
      ∀ (i : Slice), i ∈ Fsel.firstSlices →
        ∀ (j : Slice), j ∈ Fsel.secondSlices →
          Consistent (Fsel.first, i) (Fsel.second, j)) :
    ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
      Q.totalDegree ≤ 2 * d ∧
        (∀ (i : Slice), i ∈ Fsel.firstSlices →
          ∀ (rest : Rest → K) (u : K),
            MvPolynomial.eval
                (largeCliquePoint (largeCliquePoint rest u) (M.firstCoord i)) Q =
              MvPolynomial.eval (largeCliquePoint rest u) (M.firstSlicePoly i)) ∧
        (∀ (j : Slice), j ∈ Fsel.secondSlices →
          ∀ (rest : Rest → K) (t : K),
            MvPolynomial.eval
                (largeCliquePoint (largeCliquePoint rest (M.secondCoord j)) t) Q =
              MvPolynomial.eval (largeCliquePoint rest t) (M.secondSlicePoly j)) := by
  exact
    SelectedRichTransverseFamilies.exists_largeCliqueInterpolatingPolynomial_agrees_with_selectedFamilies
      (K := K) (V := V) (Direction := Direction) (Slice := Slice) (Rest := Rest)
      Fsel M.firstCoord M.secondCoord M.firstSlicePoly M.secondSlicePoly
      M.first_coord_inj M.second_coord_inj M.first_degree M.second_degree
      (fun i hi j hj rest =>
        M.selected_intersection_of_consistent i hi j hj (hselected i hi j hj) rest)

/--
MR Lemma 7.3 candidate construction from a clique-coordinate model.

If every selected first/second pair is `Consistent` and any two distinct vertices of `U` are
`Consistent`, there is one polynomial of degree `≤ 2d` that agrees at every point with every
target view in `U` (`largeCliquePolynomialExplains`). The proof combines the interpolation with
the final parallel-slice propagation
(`exists_largeCliqueCandidate_of_selectedFamilies_coordinateAgreement`).
-/
theorem largeCliqueCandidate_of_cliqueCoordinateAgreementModel
    {K V Direction Slice Rest : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest] [Fintype K] [DecidableEq K]
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    {Fsel : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d)}
    {targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K}
    {Consistent : Direction × Slice → Direction × Slice → Prop}
    (M :
      SelectedRichTransverseFamilies.CliqueCoordinateAgreementModel
        (K := K) (V := V) (Rest := Rest) Fsel targetPoly Consistent)
    (hselected :
      ∀ (i : Slice), i ∈ Fsel.firstSlices →
        ∀ (j : Slice), j ∈ Fsel.secondSlices →
          Consistent (Fsel.first, i) (Fsel.second, j))
    (hcomponent :
      ∀ v : Direction × Slice, v ∈ U →
        ∀ u : Direction × Slice, u ∈ U → u ≠ v → Consistent u v) :
    ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
      Q.totalDegree ≤ 2 * d ∧
        ∀ v : Direction × Slice, v ∈ U →
          largeCliquePolynomialExplains (Rest := Rest) targetPoly Q v := by
  exact
    SelectedRichTransverseFamilies.exists_largeCliqueCandidate_of_selectedFamilies_coordinateAgreement
      (K := K) (V := V) (Direction := Direction) (Slice := Slice) (Rest := Rest)
      Fsel M.firstCoord M.secondCoord M.firstSlicePoly M.secondSlicePoly targetPoly
      M.first_coord_inj M.second_coord_inj M.first_degree M.second_degree M.target_degree
      (fun i hi j hj rest =>
        M.selected_intersection_of_consistent i hi j hj (hselected i hi j hj) rest)
      (fun v hv => M.target_cuts_of_component_consistency v hv (hcomponent v hv))

/-! ## 5. Full assembly of the decoding geometry record -/

/--
**The §7.3 decoding geometry record.**

From
* a slice normalisation `sliceEquiv` (fiber uniformity, §7.3);
* a two-axis chart `coordEquiv` (for `Rest = Fin n`, `largeCliqueCoordEquivFin` is one);
* a target family `targetPoly`, whose pullbacks serve as the local polynomials (so
  `targetChart` is `targetChart_of_pullback`);
* the degree bound `polyDeg ≤ (n+1)·d0`;
* the sampling threshold `hthreshold`;
* the per-family clique models `models`,

this builds the `PlowDimLargeCliqueDecodingGeometry` record used by
`plowDimFixedCoreSection8_largeClique_holds`.
-/
def plowDimLargeCliqueDecodingGeometry_of_data
    (Slice Rest : Type*)
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice] [DecidableEq Rest]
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
    (models :
      ∀ i : Finset (PlowDimRepresentedHyperplaneIndex K F (n + 1)),
        i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
          ∀ Fsel : SelectedRichTransverseFamilies
              (K := F) (V := ManifoldAmbient F (n + 1 + 1))
              (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1))
              (i.image
                (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                  (K := K) (F := F) (k := n + 1) sliceEquiv).toEmbedding)
              (2 * polyDeg),
            SelectedRichTransverseFamilies.CliqueCoordinateAgreementModel
              (K := F) (V := ManifoldAmbient F (n + 1 + 1)) (Rest := Rest)
              Fsel targetPoly
              (fun u v : RepresentedHyperplaneDirection K F (n + 1) × Slice =>
                plowDimFixedCoreSection8Consistent
                  (K := K) (F := F) (k := n + 1)
                  (fun h : PlowDimRepresentedHyperplaneIndex K F (n + 1) =>
                    plowDimRepresentedHyperplanePullbackPolynomial
                      (K := K) (F := F) (k := n + 1) h
                      (ComponentLargeClique.representedHyperplaneLargeCliqueToAmbient
                        (F := F) (Rest := Rest) (k := n + 1) coordEquiv
                        (targetPoly
                          ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                            (K := K) (F := F) (k := n + 1) sliceEquiv) h))))
                  ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                    (K := K) (F := F) (k := n + 1) sliceEquiv).symm u)
                  ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                    (K := K) (F := F) (k := n + 1) sliceEquiv).symm v))) :
    PlowDimLargeCliqueDecodingGeometry
      (K := K) (F := F) (n := n) (d0 := d0)
      (fun h : PlowDimRepresentedHyperplaneIndex K F (n + 1) =>
        plowDimRepresentedHyperplanePullbackPolynomial
          (K := K) (F := F) (k := n + 1) h
          (ComponentLargeClique.representedHyperplaneLargeCliqueToAmbient
            (F := F) (Rest := Rest) (k := n + 1) coordEquiv
            (targetPoly
              ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                (K := K) (F := F) (k := n + 1) sliceEquiv) h))))
      Efinal δPair where
  Slice := Slice
  Rest := Rest
  sliceEquiv := sliceEquiv
  coordEquiv := coordEquiv
  polyDeg := polyDeg
  polyDeg_le := hpolyDeg
  targetPoly := targetPoly
  targetChart :=
    targetChart_of_pullback (K := K) (F := F) (n := n)
      (Slice := Slice) (Rest := Rest) sliceEquiv coordEquiv targetPoly
  cliqueThreshold := hthreshold
  coordinateAgreement :=
    coordinateAgreement_of_cliqueModels (K := K) (F := F) (n := n)
      (Slice := Slice) (Rest := Rest) sliceEquiv
      (fun h : PlowDimRepresentedHyperplaneIndex K F (n + 1) =>
        plowDimRepresentedHyperplanePullbackPolynomial
          (K := K) (F := F) (k := n + 1) h
          (ComponentLargeClique.representedHyperplaneLargeCliqueToAmbient
            (F := F) (Rest := Rest) (k := n + 1) coordEquiv
            (targetPoly
              ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                (K := K) (F := F) (k := n + 1) sliceEquiv) h))))
      Efinal δPair polyDeg hthreshold targetPoly models

end

end
end PCP.MRLowDegree
