import PCP.MRLowDegree.Section7.Frame.ExtractionGeometry
import PCP.MRLowDegree.Section7.Hyperplane.DirectionQuotient
import PCP.MRLowDegree.Section8.Relation

/-!
# The §7.3 frame-selection datum

Part of the formalization of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*, §7.3 (proof of Lemma 7.3). This file defines the structure
`PlowDimLargeCliqueFrameSelectionDatum`, which collects the outputs of the §7.3
random-frame geometry used by
`SelectedRichTransverseFamilies.cliqueCoordinateAgreementModel_of_frameGeometry`:

* the frame node scalars `firstCoord` / `secondCoord` and their injectivity;
* the slice-chart rename maps `fρ` / `sρ`;
* the two Schwartz–Zippel agreement facts `hsel` / `hcut` in the form of the model fields.

The slice degree bounds and the target degree bound are not fields: they follow from a
source-degree hypothesis (`localPolynomial` of total degree `≤ polyDeg`) and a
target-degree hypothesis supplied with the datum.

The file also reduces `hsel` / `hcut` to the existence of ambient points common to two
carriers (`PlowDimLargeCliqueFrameSelectionDatum.ofGeometry`) and converts a datum into a
`CliqueCoordinateAgreementModel` and into `CoordinateAgreementData`.

No existence theorem for the datum is stated here. Such a datum for an arbitrary
`targetPoly` would be stronger than Lemma 7.3: the paper constructs a global candidate
polynomial from a large clique and proves that this candidate explains the clique views;
it does not assert that arbitrary target views satisfy the selected-cut equations. The
candidate itself is constructed in `PCP.MRLowDegree.Section7.Lemma73.Basic` and
`PCP.MRLowDegree.Section7.Lemma73.QuotientPropagation`.
-/

namespace PCP.MRLowDegree
section

open DHK

noncomputable section

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F]
variable {n : ℕ}

/--
**§7.3 frame-selection datum.**

The output of the §7.3 random-frame geometry for one large part `i` and one
selected rich transverse family `Fsel`, with the source decoders taken to be the local
oracle restrictions of the represented hyperplanes (so the model's slice polynomials are
`rename fρ (localPolynomial …)`). The fields are

* `firstCoord` / `secondCoord`: the frame node scalars along the two selected
  axes;
* `firstCoord_inj` / `secondCoord_inj`: their injectivity on the selected slices;
* `fρ` / `sρ`: the slice-chart rename maps onto the two-axis clique chart;
* `hsel`: agreement of the renamed polynomials of consistent selected pairs;
* `hcut`: agreement of the target polynomial with one of the two families.
-/
structure PlowDimLargeCliqueFrameSelectionDatum {Slice Rest : Type*}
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
    (i : Finset (PlowDimRepresentedHyperplaneIndex K F (n + 1)))
    (Fsel : SelectedRichTransverseFamilies
        (K := F) (V := ManifoldAmbient F (n + 1 + 1))
        (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1))
        (i.image
          (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
            (K := K) (F := F) (k := n + 1) sliceEquiv).toEmbedding)
        (2 * polyDeg)) where
  /-- Frame node scalars along the first selected axis. -/
  firstCoord : Slice → F
  /-- Frame node scalars along the second selected axis. -/
  secondCoord : Slice → F
  /-- The first node scalars are injective on the selected slices: the `2d+1`
  Lagrange node scalars `cᵢ` are distinct. Injectivity is required only on the selected
  slices (`Set.InjOn`), as in the paper. -/
  firstCoord_inj : Set.InjOn firstCoord Fsel.firstSlices
  /-- The second node-scalar readout is injective on the selected slices. -/
  secondCoord_inj : Set.InjOn secondCoord Fsel.secondSlices
  /-- Slice-chart rename map for the first axis. -/
  fρ : Fin (n + 1) → LargeCliqueCoord Rest
  /-- Slice-chart rename map for the second axis. -/
  sρ : Fin (n + 1) → LargeCliqueCoord Rest
  /-- Selected-family agreement: for consistent selected slices `a` (first family) and `b`
  (second family) and every `rest`, the renamed polynomial of `a` at
  `largeCliquePoint rest (secondCoord b)` equals the renamed polynomial of `b` at
  `largeCliquePoint rest (firstCoord a)`. -/
  hsel :
    ∀ (a : Slice), a ∈ Fsel.firstSlices →
      ∀ (b : Slice), b ∈ Fsel.secondSlices →
        plowDimFixedCoreSection8Consistent
            (K := K) (F := F) (k := n + 1) localPolynomial
            ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
              (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.first, a))
            ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
              (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.second, b)) →
          ∀ rest : Rest → F,
            MvPolynomial.eval (largeCliquePoint rest (secondCoord b))
                (MvPolynomial.rename fρ
                  (localPolynomial
                    ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                      (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.first, a)))) =
              MvPolynomial.eval (largeCliquePoint rest (firstCoord a))
                (MvPolynomial.rename sρ
                  (localPolynomial
                    ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                      (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.second, b))))
  /-- Clique-cut agreement: if a vertex `v` of the large part is consistent with every other
  vertex of the part, then `targetPoly v` agrees with every renamed first-family
  polynomial along the inner coordinate (at outer coordinate `firstCoord a`), or with every
  renamed second-family polynomial along the outer coordinate (at inner coordinate
  `secondCoord b`). -/
  hcut :
    ∀ v : RepresentedHyperplaneDirection K F (n + 1) × Slice,
      v ∈ i.image
        (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
          (K := K) (F := F) (k := n + 1) sliceEquiv).toEmbedding →
        (∀ u : RepresentedHyperplaneDirection K F (n + 1) × Slice,
          u ∈ i.image
            (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
              (K := K) (F := F) (k := n + 1) sliceEquiv).toEmbedding →
            u ≠ v →
              plowDimFixedCoreSection8Consistent
                (K := K) (F := F) (k := n + 1) localPolynomial
                ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                  (K := K) (F := F) (k := n + 1) sliceEquiv).symm u)
                ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                  (K := K) (F := F) (k := n + 1) sliceEquiv).symm v)) →
          (∀ (a : Slice), a ∈ Fsel.firstSlices →
            ∀ (rest : Rest → F) (inner : F),
              MvPolynomial.eval (largeCliquePoint rest inner)
                  (MvPolynomial.rename fρ
                    (localPolynomial
                      ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                        (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.first, a)))) =
                MvPolynomial.eval
                  (largeCliquePoint (largeCliquePoint rest inner) (firstCoord a))
                  (targetPoly v)) ∨
          (∀ (b : Slice), b ∈ Fsel.secondSlices →
            ∀ (rest : Rest → F) (outer : F),
              MvPolynomial.eval (largeCliquePoint rest outer)
                  (MvPolynomial.rename sρ
                    (localPolynomial
                      ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                        (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.second, b)))) =
                MvPolynomial.eval
                  (largeCliquePoint (largeCliquePoint rest (secondCoord b)) outer)
                  (targetPoly v))

/-! ## The datum from its component fields -/

/--
Assemble a `PlowDimLargeCliqueFrameSelectionDatum` from its fields, as a named function.
-/
def PlowDimLargeCliqueFrameSelectionDatum.mk' {Slice Rest : Type*}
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
    (i : Finset (PlowDimRepresentedHyperplaneIndex K F (n + 1)))
    (Fsel : SelectedRichTransverseFamilies
        (K := F) (V := ManifoldAmbient F (n + 1 + 1))
        (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1))
        (i.image
          (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
            (K := K) (F := F) (k := n + 1) sliceEquiv).toEmbedding)
        (2 * polyDeg))
    (firstCoord secondCoord : Slice → F)
    (firstCoord_inj : Set.InjOn firstCoord Fsel.firstSlices)
    (secondCoord_inj : Set.InjOn secondCoord Fsel.secondSlices)
    (fρ sρ : Fin (n + 1) → LargeCliqueCoord Rest)
    (hsel :
      ∀ (a : Slice), a ∈ Fsel.firstSlices →
        ∀ (b : Slice), b ∈ Fsel.secondSlices →
          plowDimFixedCoreSection8Consistent
              (K := K) (F := F) (k := n + 1) localPolynomial
              ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.first, a))
              ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.second, b)) →
            ∀ rest : Rest → F,
              MvPolynomial.eval (largeCliquePoint rest (secondCoord b))
                  (MvPolynomial.rename fρ
                    (localPolynomial
                      ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                        (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.first, a)))) =
                MvPolynomial.eval (largeCliquePoint rest (firstCoord a))
                  (MvPolynomial.rename sρ
                    (localPolynomial
                      ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                        (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.second, b)))))
    (hcut :
      ∀ v : RepresentedHyperplaneDirection K F (n + 1) × Slice,
        v ∈ i.image
          (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
            (K := K) (F := F) (k := n + 1) sliceEquiv).toEmbedding →
          (∀ u : RepresentedHyperplaneDirection K F (n + 1) × Slice,
            u ∈ i.image
              (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                (K := K) (F := F) (k := n + 1) sliceEquiv).toEmbedding →
              u ≠ v →
                plowDimFixedCoreSection8Consistent
                  (K := K) (F := F) (k := n + 1) localPolynomial
                  ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                    (K := K) (F := F) (k := n + 1) sliceEquiv).symm u)
                  ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                    (K := K) (F := F) (k := n + 1) sliceEquiv).symm v)) →
            (∀ (a : Slice), a ∈ Fsel.firstSlices →
              ∀ (rest : Rest → F) (inner : F),
                MvPolynomial.eval (largeCliquePoint rest inner)
                    (MvPolynomial.rename fρ
                      (localPolynomial
                        ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                          (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.first, a)))) =
                  MvPolynomial.eval
                    (largeCliquePoint (largeCliquePoint rest inner) (firstCoord a))
                    (targetPoly v)) ∨
            (∀ (b : Slice), b ∈ Fsel.secondSlices →
              ∀ (rest : Rest → F) (outer : F),
                MvPolynomial.eval (largeCliquePoint rest outer)
                    (MvPolynomial.rename sρ
                      (localPolynomial
                        ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                          (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.second, b)))) =
                  MvPolynomial.eval
                    (largeCliquePoint (largeCliquePoint rest (secondCoord b)) outer)
                    (targetPoly v))) :
    PlowDimLargeCliqueFrameSelectionDatum
      (K := K) (F := F) (n := n) (Slice := Slice) (Rest := Rest)
      sliceEquiv localPolynomial polyDeg targetPoly i Fsel where
  firstCoord := firstCoord
  secondCoord := secondCoord
  firstCoord_inj := firstCoord_inj
  secondCoord_inj := secondCoord_inj
  fρ := fρ
  sρ := sρ
  hsel := hsel
  hcut := hcut


/-! ## Deriving the Schwartz–Zippel fields from common ambient points

The fields `hsel`/`hcut` of the datum follow from geometry. Suppose that, for the relevant
slices and `rest`/`inner`/`outer` parameters, there is an ambient point lying on both
represented carriers whose chart coordinate in each carrier equals the corresponding
renamed clique coordinate vector. Then the agreement equation follows from the
consistency `plowDimFixedCoreSection8Consistent` (agreement of values on the carrier
intersection) and `MvPolynomial.eval_rename`.

The lemmas below carry out this reduction; the remaining geometric input is the existence
of the common ambient point (the §7.3 transverse-line geometry). -/

omit [Fintype K] [Fintype F] in
/--
Pull a renamed clique-chart evaluation back to a represented local-polynomial
evaluation on the carrier coordinate: `eval (largeCliquePoint rest c) (rename ρ P)`
equals `eval (fun s => largeCliquePoint rest c (ρ s)) P`. -/
theorem eval_rename_largeCliquePoint {Rest σ : Type*}
    (P : MvPolynomial σ F) (ρ : σ → LargeCliqueCoord Rest)
    (rest : Rest → F) (c : F) :
    MvPolynomial.eval (largeCliquePoint rest c) (MvPolynomial.rename ρ P) =
      MvPolynomial.eval (fun s => largeCliquePoint rest c (ρ s)) P := by
  rw [MvPolynomial.eval_rename]; rfl

/--
**One §7.3 selected-line agreement from consistency.**

Given two represented indices `i`, `j` and an ambient point `x` on both
carriers whose chart coordinate in `i` (resp. `j`) is the renamed clique vector
`fun s => largeCliquePoint rest c₁ (fρ s)` (resp. with `c₂`/`sρ`), consistency
of `i` and `j` gives the selected-line agreement equation. -/
theorem eval_rename_eq_of_consistent_of_pointCoincidence {Rest : Type*}
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F)
    (i j : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (fρ sρ : Fin (n + 1) → LargeCliqueCoord Rest)
    (rest : Rest → F) (c₁ c₂ : F)
    (hconsistent :
      plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := n + 1) localPolynomial i j)
    (x : ManifoldAmbient F (n + 1 + 1))
    (hxi : x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier)
    (hxj : x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier)
    (hcoordi :
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).coordinateEquivCarrier.symm
          ⟨x, hxi⟩ =
        fun s => largeCliquePoint rest c₁ (fρ s))
    (hcoordj :
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).coordinateEquivCarrier.symm
          ⟨x, hxj⟩ =
        fun s => largeCliquePoint rest c₂ (sρ s)) :
    MvPolynomial.eval (largeCliquePoint rest c₁) (MvPolynomial.rename fρ (localPolynomial i)) =
      MvPolynomial.eval (largeCliquePoint rest c₂) (MvPolynomial.rename sρ (localPolynomial j)) := by
  rw [eval_rename_largeCliquePoint, eval_rename_largeCliquePoint, ← hcoordi, ← hcoordj]
  exact hconsistent x hxi hxj

/--
**One §7.3 clique-cut agreement from consistency and the chart.**

Compares a renamed source evaluation with a `targetPoly` evaluation. The target
side is identified through the represented chart `htargetChart` with the local
polynomial of the represented index `hv` underlying the target vertex `v`; consistency
of the source index `i` with `hv` at a common ambient point then gives the equation.
This is the shape of one disjunct of the field `hcut`. -/
theorem eval_targetPoly_eq_of_consistent_of_chart_of_pointCoincidence
    {Direction Slice Rest : Type*}
    (vertexEquiv :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) ≃ Direction × Slice)
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (n + 1 + 1))
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F)
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F)
    (htargetChart :
      ComponentLargeClique.RepresentedHyperplaneLargeCliqueTargetChart
        (K := K) (F := F) (Direction := Direction) (Slice := Slice) (Rest := Rest)
        (k := n + 1) vertexEquiv coordEquiv localPolynomial targetPoly)
    (i : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (v : Direction × Slice)
    (ρ : Fin (n + 1) → LargeCliqueCoord Rest)
    (rest : Rest → F) (c₁ : F)
    (cliqueArg : LargeCliqueCoord (LargeCliqueCoord Rest) → F)
    (hconsistent :
      plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := n + 1) localPolynomial
        i (vertexEquiv.symm v))
    (x : ManifoldAmbient F (n + 1 + 1))
    (hxi : x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier)
    (hxv :
      x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
          (vertexEquiv.symm v)).carrier)
    (hcoordi :
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).coordinateEquivCarrier.symm
          ⟨x, hxi⟩ =
        fun s => largeCliquePoint rest c₁ (ρ s))
    (hcoordv :
      cliqueArg =
        fun c : LargeCliqueCoord (LargeCliqueCoord Rest) =>
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
              (vertexEquiv.symm v)).point
            ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                (vertexEquiv.symm v)).coordinateEquivCarrier.symm ⟨x, hxv⟩)
            (coordEquiv c)) :
    MvPolynomial.eval (largeCliquePoint rest c₁) (MvPolynomial.rename ρ (localPolynomial i)) =
      MvPolynomial.eval cliqueArg (targetPoly v) := by
  rw [eval_rename_largeCliquePoint, ← hcoordi]
  have hcons := hconsistent x hxi hxv
  simp only [plowDimFixedCoreSection8LocalValue] at hcons
  rw [hcons]
  have hv := htargetChart (vertexEquiv.symm v)
    ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
      (vertexEquiv.symm v)).coordinateEquivCarrier.symm ⟨x, hxv⟩)
  rw [Equiv.apply_symm_apply] at hv
  rw [hv, hcoordv]

/--
**The §7.3 frame-selection datum from the geometry.**

This constructor reduces the datum's two Schwartz–Zippel fields to the existence of
common ambient points on the relevant carrier intersections (the §7.3
transverse-line geometry). The hypotheses `hselGeom`/`hcutGeom` give,
for each relevant slice pair / clique vertex and line parameter, an ambient point
lying on both carriers whose chart coordinate in each carrier is the matching
renamed clique-coordinate vector. The agreement equations are then
derived via `eval_rename_eq_of_consistent_of_pointCoincidence` and
`eval_targetPoly_eq_of_consistent_of_chart_of_pointCoincidence`. -/
def PlowDimLargeCliqueFrameSelectionDatum.ofGeometry {Slice Rest : Type*}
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
    (firstCoord secondCoord : Slice → F)
    (firstCoord_inj : Set.InjOn firstCoord Fsel.firstSlices)
    (secondCoord_inj : Set.InjOn secondCoord Fsel.secondSlices)
    (fρ sρ : Fin (n + 1) → LargeCliqueCoord Rest)
    -- §7.3 selected-line geometry: a common ambient point for each selected pair.
    (hselGeom :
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
                (fun s => largeCliquePoint rest (firstCoord a) (sρ s)))
    -- §7.3 clique-cut geometry: a common point identifying the target through the chart.
    (hcutGeom :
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
                      (coordEquiv c)))) :
    PlowDimLargeCliqueFrameSelectionDatum
      (K := K) (F := F) (n := n) (Slice := Slice) (Rest := Rest)
      sliceEquiv localPolynomial polyDeg targetPoly i Fsel where
  firstCoord := firstCoord
  secondCoord := secondCoord
  firstCoord_inj := firstCoord_inj
  secondCoord_inj := secondCoord_inj
  fρ := fρ
  sρ := sρ
  hsel := by
    intro a ha b hb hconsistent rest
    obtain ⟨x, hxi, hxj, hcoordi, hcoordj⟩ := hselGeom a ha b hb rest
    exact eval_rename_eq_of_consistent_of_pointCoincidence
      (K := K) (F := F) (n := n) localPolynomial _ _ fρ sρ rest
      (secondCoord b) (firstCoord a) hconsistent x hxi hxj hcoordi hcoordj
  hcut := by
    intro v hv hclique
    rcases hcutGeom v hv with hfirst | hsecond
    · left
      intro a ha rest inner
      obtain ⟨x, hxi, hxv, hcoordi, hcoordv⟩ := hfirst a ha rest inner
      have hcons :
          plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := n + 1) localPolynomial
            ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
              (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.first, a))
            ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
              (K := K) (F := F) (k := n + 1) sliceEquiv).symm v) := by
        by_cases heq : (Fsel.first, a) = v
        · subst heq; intro y hy hy'; rfl
        · exact hclique (Fsel.first, a) (Fsel.firstSlices_mem a ha) heq
      exact eval_targetPoly_eq_of_consistent_of_chart_of_pointCoincidence
        (K := K) (F := F) (n := n)
        (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
          (K := K) (F := F) (k := n + 1) sliceEquiv)
        coordEquiv localPolynomial targetPoly htargetChart _ v fρ rest inner _
        hcons x hxi hxv hcoordi hcoordv
    · right
      intro b hb rest outer
      obtain ⟨x, hxj, hxv, hcoordj, hcoordv⟩ := hsecond b hb rest outer
      have hcons :
          plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := n + 1) localPolynomial
            ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
              (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.second, b))
            ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
              (K := K) (F := F) (k := n + 1) sliceEquiv).symm v) := by
        by_cases heq : (Fsel.second, b) = v
        · subst heq; intro y hy hy'; rfl
        · exact hclique (Fsel.second, b) (Fsel.secondSlices_mem b hb) heq
      exact eval_targetPoly_eq_of_consistent_of_chart_of_pointCoincidence
        (K := K) (F := F) (n := n)
        (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
          (K := K) (F := F) (k := n + 1) sliceEquiv)
        coordEquiv localPolynomial targetPoly htargetChart _ v sρ rest outer _
        hcons x hxj hxv hcoordj hcoordv

/-! ## From the datum to the clique-coordinate model

Given the §7.3 frame-selection datum, the `CliqueCoordinateAgreementModel` is obtained
from `cliqueCoordinateAgreementModel_of_frameGeometry`: the two Schwartz–Zippel fields
are those of the datum, and the degree and injectivity fields come from the source-degree
hypothesis `hdeg`, the injectivity in the datum, and the target-degree hypothesis `htd`.

The source decoders are the represented local restrictions
`fun a => localPolynomial ((…).symm (Fsel.first, a))` (and likewise on the second
axis), the form used by the datum's `hsel`/`hcut`. -/

/--
**The §7.3 `CliqueCoordinateAgreementModel` of a frame-selection datum.**

`hdeg` is the total-degree bound `≤ polyDeg` on the represented local polynomials
(`localPolynomial`) and `htd` the same bound on the candidate (`targetPoly`). The
injective frame coordinates, the slice-chart rename maps, and the two
Schwartz–Zippel agreement facts are taken from the datum.
-/
def PlowDimLargeCliqueFrameSelectionDatum.toCliqueCoordinateAgreementModel
    {Slice Rest : Type*}
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice] [DecidableEq Rest]
    (sliceEquiv :
      ∀ d : RepresentedHyperplaneDirection K F (n + 1),
        RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := n + 1) d ≃ Slice)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F)
    (polyDeg : ℕ)
    (hdeg :
      ∀ h : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (localPolynomial h).totalDegree ≤ polyDeg)
    (targetPoly :
      RepresentedHyperplaneDirection K F (n + 1) × Slice →
        MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F)
    (i : Finset (PlowDimRepresentedHyperplaneIndex K F (n + 1)))
    (Fsel : SelectedRichTransverseFamilies
        (K := F) (V := ManifoldAmbient F (n + 1 + 1))
        (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1))
        (i.image
          (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
            (K := K) (F := F) (k := n + 1) sliceEquiv).toEmbedding)
        (2 * polyDeg))
    (htd :
      ∀ v : RepresentedHyperplaneDirection K F (n + 1) × Slice,
        v ∈ i.image
          (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
            (K := K) (F := F) (k := n + 1) sliceEquiv).toEmbedding →
          (targetPoly v).totalDegree ≤ polyDeg)
    (datum :
      PlowDimLargeCliqueFrameSelectionDatum
        (K := K) (F := F) (n := n) (Slice := Slice) (Rest := Rest)
        sliceEquiv localPolynomial polyDeg targetPoly i Fsel) :
    SelectedRichTransverseFamilies.CliqueCoordinateAgreementModel
      (K := F) (V := ManifoldAmbient F (n + 1 + 1)) (Rest := Rest)
      Fsel targetPoly
      (fun u v : RepresentedHyperplaneDirection K F (n + 1) × Slice =>
        plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := n + 1) localPolynomial
          ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
            (K := K) (F := F) (k := n + 1) sliceEquiv).symm u)
          ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
            (K := K) (F := F) (k := n + 1) sliceEquiv).symm v)) :=
  SelectedRichTransverseFamilies.cliqueCoordinateAgreementModel_of_frameGeometry
    (F := Fsel) (targetPoly := targetPoly)
    (firstCoord := datum.firstCoord) (secondCoord := datum.secondCoord)
    (firstSrc := fun a =>
      localPolynomial
        ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
          (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.first, a)))
    (secondSrc := fun b =>
      localPolynomial
        ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
          (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.second, b)))
    (fρ := datum.fρ) (sρ := datum.sρ)
    (hfci := datum.firstCoord_inj) (hsci := datum.secondCoord_inj)
    (hfsrc := fun _ _ => hdeg _)
    (hssrc := fun _ _ => hdeg _)
    (htd := htd)
    (hsel := datum.hsel)
    (hcut := datum.hcut)

/--
**A frame-selection datum as `CoordinateAgreementData`.**

The datum gives the frame coordinates, rename maps, and agreement equations; the caller
gives the source/target degree bounds and the clique consistency on the large part.
-/
def PlowDimLargeCliqueFrameSelectionDatum.toCoordinateAgreementData
    {Slice Rest : Type*}
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice] [DecidableEq Rest]
    (sliceEquiv :
      ∀ d : RepresentedHyperplaneDirection K F (n + 1),
        RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := n + 1) d ≃ Slice)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F)
    (polyDeg : ℕ)
    (hdeg :
      ∀ h : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (localPolynomial h).totalDegree ≤ polyDeg)
    (targetPoly :
      RepresentedHyperplaneDirection K F (n + 1) × Slice →
        MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F)
    (i : Finset (PlowDimRepresentedHyperplaneIndex K F (n + 1)))
    (Fsel : SelectedRichTransverseFamilies
        (K := F) (V := ManifoldAmbient F (n + 1 + 1))
        (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1))
        (i.image
          (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
            (K := K) (F := F) (k := n + 1) sliceEquiv).toEmbedding)
        (2 * polyDeg))
    (htd :
      ∀ v : RepresentedHyperplaneDirection K F (n + 1) × Slice,
        v ∈ i.image
          (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
            (K := K) (F := F) (k := n + 1) sliceEquiv).toEmbedding →
          (targetPoly v).totalDegree ≤ polyDeg)
    (datum :
      PlowDimLargeCliqueFrameSelectionDatum
        (K := K) (F := F) (n := n) (Slice := Slice) (Rest := Rest)
        sliceEquiv localPolynomial polyDeg targetPoly i Fsel)
    (hraw :
      ∀ u v : RepresentedHyperplaneDirection K F (n + 1) × Slice,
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
              (K := K) (F := F) (k := n + 1) sliceEquiv).symm v)) :
    SelectedRichTransverseFamilies.CoordinateAgreementData
      (K := F) (V := ManifoldAmbient F (n + 1 + 1)) (Rest := Rest)
      Fsel targetPoly :=
  (datum.toCliqueCoordinateAgreementModel
    (K := K) (F := F) (n := n) (Slice := Slice) (Rest := Rest)
    sliceEquiv localPolynomial polyDeg hdeg targetPoly i Fsel htd).toCoordinateAgreementData hraw

end

end
end PCP.MRLowDegree
