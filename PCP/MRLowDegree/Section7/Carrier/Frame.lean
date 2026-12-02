import PCP.MRLowDegree.Section7.Carrier.FamilyAgreement
import PCP.MRLowDegree.Section7.Frame.ChartAlignment

/-!
# Frame geometry for the second-family agreement in Lemma 7.3

This file supplies the frame geometry used by
`largeCliqueAmbientCandidate_pairExplains_secondFamily_of_intersections`
(`PCP.MRLowDegree.Section7.Carrier.FamilyAgreement`), the second-family step of the proof of
Lemma 7.3 of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*.

Recall the first half of the proof of Lemma 7.3: for random linearly
independent `y₁,…,y_{k-1} ∈ ℍ^k` the fraction `X` of `U`-hyperplanes among the
`|𝔽|` induced parallel hyperplanes has `E[X] = |U|/|V| > 2d/|𝔽| + 1/|ℍ|`, so by
Markov `Pr[X > 2d/|𝔽|] > 1/|ℍ|`, and Proposition 3.2 then provides a full basis
`y₁,…,y_k` together with the `2·(2d+1)` node scalars `c₀,…,c_{2d}, c'₀,…,c'_{2d}`
whose induced family members `sᵢ, s'ᵢ` all lie in `U`.

## Terminology

A represented hyperplane index is determined by an ordered `K`-frame and an ambient base
(`indexOfFrameBase frame base`).  Choosing the frame and base of an index is called
*installing* it; declaration names use `install` in this sense.  A *chart readout* is an
identity stating what a chart coordinate of an installed index reads in the ambient
coordinates; the hypotheses `hchart`, `hlocal` and `hQline` of `mk_of_readouts` are of this
kind.  The *carrier* of an index is the set of ambient points of its flat.

## Main results

* `carrierTransverseCoord_hlineInj`: the distinct node scalars `cᵢ`.  The carrier
  transverse coordinate `carrierTransverseCoord` of
  `PCP.MRLowDegree.Section7.Frame.ChartAlignment` is injective on the direction fiber
  (`carrierTransverseCoord_injective`), so it serves as the injective node-scalar map
  `lineCoord`, and any node finset of size `> d` gives the hypotheses `hcard`/`hlineInj`.
* `hpoint_of_transverseLine_mem_dir`, `transverseLine_mem_dir_of_alignedChart`,
  `hpoint_of_alignedChart`: the intersection witness `hpoint` (one node) reduces to the
  ambient condition `s'.point (update b c t) - (c₀ + t • A) ∈ dir`, which follows from three
  per-axis conditions on the frame of `s'` against the transverse data `(A, c₀)`:
  `s'.base - c₀ ∈ dir`, `column c - A ∈ dir`, and `column i ∈ dir` for `i ≠ c`
  (`column i := embeddedSubfieldVector (s'.direction i)`).
* `exists_alignedSecondFrameColumns` constructs such columns, and
  `exists_secondFamilyIndex_hpoint` installs them and proves `hpoint`.
  `exists_secondFamilyIndex_hpoint_carrier`
  (`PCP.MRLowDegree.Section7.Carrier.FrameRealization`) also identifies the carrier of the
  installed index with a selected second-family carrier.
* `LargeCliqueCarrierFrame` records the node set and the geometric hypotheses of the
  second-family agreement; `LargeCliqueCarrierFrame.pairExplains_secondFamily` derives
  `hcard`/`hlineInj` from the facts above and concludes that `Q` explains `s'`.
* `LargeCliqueCarrierFrame.mk_of_readouts` builds the structure from chart readouts: its six
  fields are the inputs `nodes`, `card_gt`, `hconsistent`, `hpoint`, together with `hdeg`
  (from `largeCliqueAmbientCandidate_carrierDifference_coordinateLineRestriction_natDegree_le`
  and `hlocalDeg`/`hQline`) and `hexplains` (from
  `largeCliqueAmbientCandidate_pairExplains_node` and the per-node `chartParam`/`hchart`/
  `hlocal`).  `pairExplains_secondFamily_of_readouts` combines the two.
* `exists_installedSecondFamilyIndex_pairExplains` installs `s'` by
  `exists_secondFamilyIndex_hpoint`, so that only the chart readouts
  `hchart`/`hlocal`/`hlocalDeg`/`hQline` and the clique edges `hconsistent` remain as
  hypotheses.
* `hQline_sharedBasis`, `hQline_sharedBasis_linearReadouts`, `hchart_firstFamily`,
  `firstFamilyInstall_pairExplains` and `sharedBasisInstall_pairExplains` prove the chart
  readouts for axis-aligned installs in one shared global basis.

## Why the chart readouts are hypotheses

The readouts `hchart`/`hlocal`/`hQline` are not consequences of the `hpoint` install:

* `hQline` (via `coordinateLineRestriction_pullback_eq_lineRestriction_of_chartSubstitution`
  and `chartSubstitution_eq_lineCoordinatePolynomial_of_pointwise`) says that in the chart of
  `s'` the `c`-axis chart coordinate polynomial reads the transverse line parameter `X` and
  the remaining abstract coordinates read constant base values.  Because
  `coordinateLineSubstitution c b` varies only the chart coordinate `c` and the constant part
  must vanish for all base points `b`, this forces the frame columns of `s'` to be
  coordinate-axis-aligned in the ambient `Fin (k+1)` chart picked by `coordEquiv`: the
  `c`-column is the ambient unit vector at `coordEquiv transverseCoord` and the other columns
  hit disjoint ambient coordinates.  The aligned install of `exists_secondFamilyIndex_hpoint`
  makes the `c`-column the clique transverse generator `A` of a generic clique direction
  `dir`, which is not a coordinate axis, and since `coordEquiv` is only a relabelling no
  choice of it makes a generic `A` axis-aligned.  So `hQline` and `hpoint` require different
  frames on the same `s'` unless the clique geometry is already coordinate-aligned.
* `hchart`/`hlocal` are stated for `representative a.1` (chosen by `Classical.choose` for
  the first-family carrier vertex), whose stored frame is not determined by the install.

The paper works throughout in one global basis `y₁,…,y_k` of the whole space, in which the
first family, the second family and `Q` are all described in coordinates; every chart is then
axis-aligned and the readouts are computations.  In the represented encoding this means
installing all clique members (first-family nodes and `s'`) with frames drawn from one shared
global basis, and replacing the `Classical.choose` representatives by those installs, which
requires `localPolynomial` to depend only on the carrier (`sameCarrier`; see
`sameCarrierConsistent_of_carrierValue`).  The last sections of this file prove the readouts
for such installs.
-/

namespace PCP.MRLowDegree
section

open DHK

noncomputable section

open scoped BigOperators

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {n : ℕ}

/-! ## Node-set geometry from the carrier transverse coordinate

The carrier transverse coordinate `carrierTransverseCoord d A c₀ hA` is an
`F`-valued injective function on the direction fiber over `d`
(`carrierTransverseCoord_injective`).  Used as the node-scalar map `lineCoord`, it gives the
hypotheses `hlineInj`/`hcard` of the second-family agreement for any node finset of the
required size. -/

open PCP.MRLowDegree.PlowDimFixedCoreSection8CarrierDirectionFiber PCP.MRLowDegree.ReedMuller
omit [DecidableEq F] [Fintype Fˣ] in
/--
**Node-scalar injectivity** (the distinct `cᵢ` in the proof of Lemma 7.3).

The carrier transverse coordinate is injective on any node finset of the
direction fiber, which is exactly the `hlineInj` input of
`largeCliqueAmbientCandidate_pairExplains_secondFamily_of_intersections`.
-/
theorem carrierTransverseCoord_hlineInj
    (d : RepresentedHyperplaneDirection K F (n + 1))
    (A c₀ : ManifoldAmbient F (n + 1 + 1))
    (hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d)
    (nodes : Finset (PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) d)) :
    Set.InjOn
      (carrierTransverseCoord (K := K) (F := F) (n := n) d A c₀ hA)
      (nodes : Set (PlowDimFixedCoreSection8CarrierDirectionFiber
        (K := K) (F := F) (k := n + 1) d)) :=
  carrierTransverseCoord_injOn (K := K) (F := F) (n := n) d A c₀ hA _

/-! ## Reducing the intersection witness `hpoint` to a transverse-coset fact

The `hpoint` field of `LargeCliqueCarrierFrame` (in the proof of Lemma 7.3, the
"`y_k`-line of `s'` crosses each `sᵢ` once") asks, for a fixed second-family
member `s'`, chart axis `c`, and node `a` of the direction fiber over `dir`,
that the `s'`-chart point along the `c`-line at the node's transverse coordinate
`carrierTransverseCoord dir A c₀ hA a` is a chart point of node `a`'s carrier.

Node `a`'s carrier is the coset `representativeBase dir a + dir`
(`carrier_representative_eq_base_add_dir`), and `carrierTransverseCoord` is the
unique `t` with `c₀ + t • A - representativeBase dir a ∈ dir`
(`carrierTransverseCoord_spec`).  Substituting, the membership
`s'.point (update b c t) ∈ (repr a).carrier` is equivalent to the
ambient condition

  `s'.point (update b c t) - (c₀ + t • A) ∈ dir`.

`hpoint_of_transverseLine_mem_dir` proves this reduction: it produces the chart witness
`xi`, leaving the single hypothesis `s'.point (update b c t) - (c₀ + t • A) ∈ dir`, i.e.
that the `c`-axis of the chart of `s'` is the transverse axis `A` modulo `dir` and its
remaining axes lie in `dir`. -/

open PCP.MRLowDegree.PlowDimFixedCoreSection8CarrierDirectionFiber PCP.MRLowDegree.ReedMuller
omit [DecidableEq F] [Fintype Fˣ] in
/--
**Intersection witness from a transverse-coset membership** (proof of Lemma 7.3).

For a fixed node `a` of the direction fiber over `dir`, if the `s'`-chart point
`s'.point (update b c t)` at the node's transverse coordinate
`t = carrierTransverseCoord dir A c₀ hA a` differs from the transverse-line point
`c₀ + t • A` by an element of `dir`, then it is a chart point of node `a`'s
carrier.  This is the `hpoint` existential of the second-family agreement.
-/
theorem hpoint_of_transverseLine_mem_dir
    (s' : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (c : Fin (n + 1))
    (dir : RepresentedHyperplaneDirection K F (n + 1))
    (A c₀ : ManifoldAmbient F (n + 1 + 1))
    (hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dir)
    (b : Fin (n + 1) → F)
    (a : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) dir)
    (hmem :
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s').point
          (Function.update b c
            (carrierTransverseCoord (K := K) (F := F) (n := n) dir A c₀ hA a)) -
        (c₀ + carrierTransverseCoord (K := K) (F := F) (n := n) dir A c₀ hA a • A) ∈
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dir) :
    ∃ xi : Fin (n + 1) → F,
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s').point
          (Function.update b c
            (carrierTransverseCoord (K := K) (F := F) (n := n) dir A c₀ hA a)) =
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
          (PlowDimFixedCoreSection8CarrierVertex.representative
            (K := K) (F := F) (k := n + 1) a.1)).point xi := by
  classical
  set t := carrierTransverseCoord (K := K) (F := F) (n := n) dir A c₀ hA a with ht
  set P := (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s').point
      (Function.update b c t) with hP
  -- the node carrier as the coset `representativeBase dir a + dir`
  have hcar :=
    carrier_representative_eq_base_add_dir (K := K) (F := F) (k := n + 1) dir a
  -- the transverse-coordinate coset membership
  have hspec := carrierTransverseCoord_spec (K := K) (F := F) (n := n) dir A c₀ hA a
  -- `c₀ + t • A - representativeBase dir a ∈ dir`
  rw [← ht] at hspec
  -- combine: `P - representativeBase dir a ∈ dir`
  have hbase :
      P - representativeBase (K := K) (F := F) (k := n + 1) dir a ∈
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dir := by
    have :=
      (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dir).add_mem
        hmem hspec
    have hrw :
        (P - (c₀ + t • A)) + (c₀ + t • A - representativeBase (K := K) (F := F) (k := n + 1) dir a)
          = P - representativeBase (K := K) (F := F) (k := n + 1) dir a := by abel_nf
    rwa [hrw] at this
  -- `P` lies in the node carrier coset, hence in the node carrier
  have hPmem : P ∈ a.1.1 := by
    rw [hcar]
    exact ⟨P - representativeBase (K := K) (F := F) (k := n + 1) dir a, hbase, by abel_nf⟩
  -- transfer to the represented carrier of the representative index and extract `xi`
  have hcarrier :
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
        (PlowDimFixedCoreSection8CarrierVertex.representative
          (K := K) (F := F) (k := n + 1) a.1)).carrier = a.1.1 :=
    PlowDimFixedCoreSection8CarrierVertex.carrier_representative
      (K := K) (F := F) (k := n + 1) a.1
  have hPcar :
      P ∈ (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
        (PlowDimFixedCoreSection8CarrierVertex.representative
          (K := K) (F := F) (k := n + 1) a.1)).carrier := by
    rw [show (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
        (PlowDimFixedCoreSection8CarrierVertex.representative
          (K := K) (F := F) (k := n + 1) a.1)) =
      plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
        (PlowDimFixedCoreSection8CarrierVertex.representative
          (K := K) (F := F) (k := n + 1) a.1) from rfl, hcarrier]
    exact hPmem
  obtain ⟨xi, hxi⟩ := hPcar
  exact ⟨xi, hxi.symm⟩

/-! ## The transverse-coset condition from aligned chart axes of `s'`

Expanding the chart point
`s'.point a = s'.base + Σ_i a_i • column_i` (with
`column_i := embeddedSubfieldVector (s'.direction i)`) and isolating the
`t`-dependence at axis `c`, the condition `s'.point (update b c t) - (c₀ + t • A) ∈ dir`
follows from three per-axis facts:

* `s'.base - c₀ ∈ dir`           (the base of `s'` lies on the `c₀`-coset);
* `column c - A ∈ dir`           (the `c`-axis of the chart of `s'` is the transverse axis
  `A` modulo `dir`);
* `column i ∈ dir` for `i ≠ c`   (the remaining chart axes lie in `dir`).

This is `transverseLine_mem_dir_of_alignedChart`; the frame-alignment requirement of
Proposition 3.2 is these three conditions. -/

omit [DecidableEq F] [Fintype Fˣ] in
/--
**Transverse-coset membership from aligned chart axes of `s'`.**

If the base of `s'` lies on the `c₀`-coset, its `c`-axis equals the transverse
axis `A` modulo `dir`, and all its other axes lie in `dir`, then for every chart
parameter `b` and transverse value `t` the chart point `s'.point (update b c t)`
differs from the transverse-line point `c₀ + t • A` by an element of `dir`. -/
theorem transverseLine_mem_dir_of_alignedChart
    (s' : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (c : Fin (n + 1))
    (dir : RepresentedHyperplaneDirection K F (n + 1))
    (A c₀ : ManifoldAmbient F (n + 1 + 1))
    (hbase :
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s').base - c₀ ∈
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dir)
    (haxis :
      embeddedSubfieldVector (K := K) (F := F)
          ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s').direction c) -
          A ∈
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dir)
    (hrest : ∀ i : Fin (n + 1), i ≠ c →
      embeddedSubfieldVector (K := K) (F := F)
          ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s').direction i) ∈
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dir)
    (b : Fin (n + 1) → F) (t : F) :
    (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s').point
        (Function.update b c t) -
      (c₀ + t • A) ∈
    RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dir := by
  classical
  set s := plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s' with hs
  set D := RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dir with hD
  set col := fun i : Fin (n + 1) =>
    embeddedSubfieldVector (K := K) (F := F) (s.direction i) with hcol
  -- expand the chart point as `base + Σ_i (update b c t)_i • col i`
  have hpt :
      s.point (Function.update b c t) =
        s.base + ∑ i : Fin (n + 1), (Function.update b c t i) • col i := by
    rw [SubfieldAffineFlat.point, SubfieldAffineFlat.directionVector_eq_sum]
  -- split the sum at the axis `c`
  have hsum :
      ∑ i : Fin (n + 1), (Function.update b c t i) • col i =
        t • col c + ∑ i ∈ Finset.univ.erase c, b i • col i := by
    have hsplit := Finset.sum_erase_add (Finset.univ)
      (f := fun i : Fin (n + 1) => (Function.update b c t i) • col i) (Finset.mem_univ c)
    have herase :
        ∑ i ∈ Finset.univ.erase c, (Function.update b c t i) • col i =
          ∑ i ∈ Finset.univ.erase c, b i • col i := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [← hsplit, herase]
    simp only [Function.update_self]
    exact add_comm _ _
  -- rewrite the goal difference into a sum of `dir` members
  have hgoal :
      s.point (Function.update b c t) - (c₀ + t • A) =
        (s.base - c₀) + t • (col c - A) + ∑ i ∈ Finset.univ.erase c, b i • col i := by
    rw [hpt, hsum, smul_sub]
    abel
  rw [hgoal]
  refine D.add_mem (D.add_mem hbase ?_) ?_
  · exact D.smul_mem t haxis
  · refine D.sum_mem ?_
    intro i hi
    exact D.smul_mem (b i) (hrest i (Finset.ne_of_mem_erase hi))

open PCP.MRLowDegree.PlowDimFixedCoreSection8CarrierDirectionFiber PCP.MRLowDegree.ReedMuller
omit [DecidableEq F] [Fintype Fˣ] in
/--
**The `hpoint` field from aligned chart axes of `s'`** (proof of Lemma 7.3).

Given the three per-axis alignment conditions on `s'` relative to the transverse data
`(A, c₀)` of direction `dir`, the intersection witness `hpoint` holds for every node of the
fiber and every chart parameter `b`.  The proof combines
`transverseLine_mem_dir_of_alignedChart` with `hpoint_of_transverseLine_mem_dir`. -/
theorem hpoint_of_alignedChart
    (s' : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (c : Fin (n + 1))
    (dir : RepresentedHyperplaneDirection K F (n + 1))
    (A c₀ : ManifoldAmbient F (n + 1 + 1))
    (hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dir)
    (hbase :
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s').base - c₀ ∈
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dir)
    (haxis :
      embeddedSubfieldVector (K := K) (F := F)
          ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s').direction c) -
          A ∈
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dir)
    (hrest : ∀ i : Fin (n + 1), i ≠ c →
      embeddedSubfieldVector (K := K) (F := F)
          ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s').direction i) ∈
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dir) :
    ∀ (b : Fin (n + 1) → F) (a : PlowDimFixedCoreSection8CarrierDirectionFiber
        (K := K) (F := F) (k := n + 1) dir),
      ∃ xi : Fin (n + 1) → F,
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s').point
            (Function.update b c
              (carrierTransverseCoord (K := K) (F := F) (n := n) dir A c₀ hA a)) =
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
            (PlowDimFixedCoreSection8CarrierVertex.representative
              (K := K) (F := F) (k := n + 1) a.1)).point xi := by
  intro b a
  exact hpoint_of_transverseLine_mem_dir (K := K) (F := F) (n := n) s' c dir A c₀ hA b a
    (transverseLine_mem_dir_of_alignedChart (K := K) (F := F) (n := n) s' c dir A c₀
      hbase haxis hrest b _)

/-! ## Realizing an aligned `s'` as a represented index built from a chosen frame

The stored direction frame of a represented hyperplane index can be chosen freely:
`PlowDimRepresentedHyperplaneIndex` is in bijection with `Frame × base` via
`plowDimRepresentedHyperplaneIndexEquivFrameBase` (an ordered `K`-frame together with an
ambient base), and `plowDimRepresentedHyperplaneOfIndex` decodes the index back to the flat
`frame.toRepresentedHyperplane base` with `.direction = frame.1` and `.base = base`
definitionally.

So the aligned frame of Proposition 3.2 can be installed as the stored frame of a
represented index: pick the `K`-rational aligned columns (from
`exists_alignedKRationalFrame`: `n` shared columns spanning the meet `⊆ dir`, and the
`c`-axis column the transverse `A`) and any base on the `c₀`-coset, build the
index `indexOfFrameBase frame base`, and `hpoint` then holds by
`hpoint_of_alignedChart`. -/

omit [Fintype Fˣ] in
/--
**Index from a chosen frame and base.**  Reassemble a represented hyperplane index
from an ordered `K`-frame and an ambient base via the finite frame/base
decomposition `plowDimRepresentedHyperplaneIndexEquivFrameBase`.  Its decoded flat
has the chosen frame and base definitionally (`ofIndex_indexOfFrameBase`). -/
def indexOfFrameBase
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (base : ManifoldAmbient F (n + 1 + 1)) :
    PlowDimRepresentedHyperplaneIndex K F (n + 1) :=
  (plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := n + 1)).symm
    (frame, base)

omit [DecidableEq F] [Fintype Fˣ] in
/-- The decoded flat of `indexOfFrameBase frame base` is
`frame.toRepresentedHyperplane base` — the stored frame and base are exactly the
chosen ones. -/
@[simp]
theorem ofIndex_indexOfFrameBase
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (base : ManifoldAmbient F (n + 1 + 1)) :
    plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
        (indexOfFrameBase (K := K) (F := F) (n := n) frame base) =
      frame.toRepresentedHyperplane (K := K) (F := F) base := by
  classical
  unfold indexOfFrameBase plowDimRepresentedHyperplaneOfIndex
    plowDimRepresentedHyperplaneIndexEquivFrameBase
  rw [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  rfl

omit [DecidableEq F] [Fintype Fˣ] in
/-- The stored direction of `indexOfFrameBase frame base` is the chosen frame. -/
@[simp]
theorem direction_indexOfFrameBase
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (base : ManifoldAmbient F (n + 1 + 1)) :
    (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
        (indexOfFrameBase (K := K) (F := F) (n := n) frame base)).direction = frame.1 := by
  rw [ofIndex_indexOfFrameBase]; rfl

omit [DecidableEq F] [Fintype Fˣ] in
/-- The stored base of `indexOfFrameBase frame base` is the chosen base. -/
@[simp]
theorem base_indexOfFrameBase
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (base : ManifoldAmbient F (n + 1 + 1)) :
    (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
        (indexOfFrameBase (K := K) (F := F) (n := n) frame base)).base = base := by
  rw [ofIndex_indexOfFrameBase]; rfl

open PCP.MRLowDegree.PlowDimFixedCoreSection8CarrierDirectionFiber PCP.MRLowDegree.ReedMuller
omit [DecidableEq F] [Fintype Fˣ] in
/--
**`hpoint` from an installed aligned frame** (proof of Lemma 7.3).

Let `frame` be an ordered `K`-frame and `base` an ambient base whose induced columns satisfy
the three per-axis alignment conditions against the first family's transverse data `(A, c₀)`
of direction `dir` (base on the `c₀`-coset, `c`-axis column `≡ A (mod dir)`, all other
columns `∈ dir`).  Then the index `s' := indexOfFrameBase frame base` satisfies the full
`hpoint` field.

The conditions are stated on the columns of `frame` and on `base`, which are definitionally
the stored direction and base of `s'` (`direction_indexOfFrameBase`,
`base_indexOfFrameBase`). -/
theorem hpoint_of_indexOfFrameBase_aligned
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (base : ManifoldAmbient F (n + 1 + 1))
    (c : Fin (n + 1))
    (dir : RepresentedHyperplaneDirection K F (n + 1))
    (A c₀ : ManifoldAmbient F (n + 1 + 1))
    (hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dir)
    (hbase :
      base - c₀ ∈
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dir)
    (haxis :
      embeddedSubfieldVector (K := K) (F := F) (frame.1 c) - A ∈
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dir)
    (hrest : ∀ i : Fin (n + 1), i ≠ c →
      embeddedSubfieldVector (K := K) (F := F) (frame.1 i) ∈
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dir) :
    ∀ (b : Fin (n + 1) → F) (a : PlowDimFixedCoreSection8CarrierDirectionFiber
        (K := K) (F := F) (k := n + 1) dir),
      ∃ xi : Fin (n + 1) → F,
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
            (indexOfFrameBase (K := K) (F := F) (n := n) frame base)).point
            (Function.update b c
              (carrierTransverseCoord (K := K) (F := F) (n := n) dir A c₀ hA a)) =
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
            (PlowDimFixedCoreSection8CarrierVertex.representative
              (K := K) (F := F) (k := n + 1) a.1)).point xi := by
  refine hpoint_of_alignedChart (K := K) (F := F) (n := n)
    (indexOfFrameBase (K := K) (F := F) (n := n) frame base) c dir A c₀ hA ?_ ?_ ?_
  · rw [base_indexOfFrameBase]; exact hbase
  · rw [direction_indexOfFrameBase]; exact haxis
  · intro i hi
    rw [direction_indexOfFrameBase]; exact hrest i hi

/-! ## The aligned second-family frame columns (Proposition 3.2)

`hpoint_of_indexOfFrameBase_aligned` reduces `hpoint` to a `K`-frame whose
columns satisfy three per-axis conditions against the first family's direction
`dir = d` (with transverse axis `A` from `exists_alignedKRationalFrame`).  Following the
paper, such a frame comes from the `K`-rational block decomposition
(`exists_alignedKRationalBlocks`): the aligned second-family frame is

  `Fin.snoc (basis of Vshared) A_K`

with `A_K` a generator of the `A`-line `VA`.  Its first `n` columns lie in the
shared block `Vshared ⊆ d.dir`, and its last column is `A_K`, the
transverse axis (`A := embeddedSubfieldVector A_K ∉ d.dir`).  So with `c := Fin.last n`:

* `embeddedSubfieldVector (column c) - A = 0 ∈ d.dir`        (the `c`-axis is `A`);
* `embeddedSubfieldVector (column i) ∈ d.dir` for `i ≠ c`    (shared columns `⊆ d.dir`);
* `A ∉ d.dir`                                                (transverse).

This is the random frame of Proposition 3.2 for the second family, in the
represented encoding.  Combined with `indexOfFrameBase` and any base on the
`c₀`-coset, it gives an index `s'` satisfying `hpoint`; for `s'` to be a clique member
the base must also lie on a clique carrier (see `exists_secondFamilyIndex_hpoint`). -/

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
**Aligned second-family frame columns** (proof of Lemma 7.3).

For two distinct represented directions `d ≠ e`, there is a `K`-frame
`frame : PlowDimRepresentedHyperplaneFrame K F (n + 1)` together with a transverse
axis `A` such that, taking the chart axis `c := Fin.last n`:

* `A ∉ d.dir`                                              (transverse to `d`);
* `embeddedSubfieldVector (frame.1 c) - A ∈ d.dir`         (`c`-axis is `A` mod `d`);
* `embeddedSubfieldVector (frame.1 i) ∈ d.dir` for `i ≠ c` (other axes in `d`);
* `A ∈ e.dir`.

The first three are the column hypotheses of `hpoint_of_indexOfFrameBase_aligned`.
The frame constructed in the proof also spans `e.dir` (`A ∈ e.dir`, shared block
`⊆ d.dir ⊓ e.dir`), so an index built from it has direction `e`; this is stated in
`exists_alignedSecondFrameColumns_dir`. -/
theorem exists_alignedSecondFrameColumns
    {d e : RepresentedHyperplaneDirection K F (n + 1)} (hde : d ≠ e) :
    ∃ (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
      (A : ManifoldAmbient F (n + 1 + 1)),
      A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d ∧
      embeddedSubfieldVector (K := K) (F := F) (frame.1 (Fin.last n)) - A ∈
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d ∧
      (∀ i : Fin (n + 1), i ≠ Fin.last n →
        embeddedSubfieldVector (K := K) (F := F) (frame.1 i) ∈
          RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d) ∧
      A ∈ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) e := by
  classical
  obtain ⟨Vshared, VB, VA, hVshared, hVBsup, hVAsup, hfshared, hfB, hfA, hdisjB, hdisjA⟩ :=
    exists_alignedKRationalBlocks (K := K) (F := F) (d := d) (e := e) hde
  -- shared-block ambient basis (the first `n` columns) and the `A`-line generator
  obtain ⟨bS, hSind, hSsp⟩ := exists_basis_image_of_finrank_eq (K := K) Vshared hfshared
  obtain ⟨Avec, hAvec_ne, hAvec_sp⟩ := exists_spanning_vector_of_finrank_one (K := K) VA hfA
  have hAvec_in_VA : Avec ∈ VA := by
    rw [← hAvec_sp]; exact Submodule.mem_span_singleton_self Avec
  -- the snoc frame: shared block then the `A`-axis
  set frameE : Fin (n + 1) → (ManifoldAmbient K (n + 1 + 1)) := Fin.snoc bS Avec with hframeE
  -- `Avec ∉ span (range bS) = Vshared`
  have hAvec_notin : Avec ∉ Submodule.span K (Set.range bS) := by
    rw [hSsp]
    intro hmem
    have : Avec ∈ Vshared ⊓ VA := ⟨hmem, hAvec_in_VA⟩
    rw [hdisjA, Submodule.mem_bot] at this
    exact hAvec_ne this
  have hKind : LinearIndependent K frameE := hSind.finSnoc hAvec_notin
  have hFind : LinearIndependent F
      (fun i => embeddedSubfieldVector (K := K) (F := F) (frameE i)) :=
    linearIndependent_embeddedSubfieldVector_of_linearIndependent (K := K) (F := F) hKind
  refine ⟨⟨frameE, hFind⟩, embeddedSubfieldVector (K := K) (F := F) Avec, ?_, ?_, ?_, ?_⟩
  -- `A ∉ d.dir`
  · intro hmem
    have hmeet : embeddedSubfieldVector (K := K) (F := F) Avec ∈
        baseChangeSpan (F := F) Vshared := by
      rw [hVshared]
      refine ⟨hmem, ?_⟩
      rw [← hVAsup]
      exact embeddedSubfieldVector_mem_baseChangeSpan (Submodule.mem_sup_right hAvec_in_VA)
    have hinVA : embeddedSubfieldVector (K := K) (F := F) Avec ∈ baseChangeSpan (F := F) VA :=
      embeddedSubfieldVector_mem_baseChangeSpan hAvec_in_VA
    have hbot : embeddedSubfieldVector (K := K) (F := F) Avec ∈
        baseChangeSpan (F := F) Vshared ⊓ baseChangeSpan (F := F) VA := ⟨hmeet, hinVA⟩
    rw [← baseChangeSpan_inf, hdisjA, baseChangeSpan_bot, Submodule.mem_bot] at hbot
    have : Avec = 0 := by
      have hz : embeddedSubfieldVector (K := K) (F := F) Avec =
          embeddedSubfieldVector (K := K) (F := F) (0 : ManifoldAmbient K (n + 1 + 1)) := by
        rw [embeddedSubfieldVector_zero]; exact hbot
      exact embeddedSubfieldVector_injective hz
    exact hAvec_ne this
  -- `c`-axis column is `Avec`, so the difference is `0 ∈ d.dir`
  · have hlast : frameE (Fin.last n) = Avec := by simp [hframeE, Fin.snoc_last]
    show embeddedSubfieldVector (K := K) (F := F) (frameE (Fin.last n)) -
        embeddedSubfieldVector (K := K) (F := F) Avec ∈ _
    rw [hlast, sub_self]
    exact Submodule.zero_mem _
  -- the other columns are shared, hence in `d.dir`
  · intro i hi
    -- `i ≠ Fin.last n`, so `i = Fin.castSucc j` for some `j`, and `frameE i = bS j ∈ Vshared`
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
    have hcol : frameE (Fin.castSucc j) = bS j := by simp [hframeE, Fin.snoc_castSucc]
    show embeddedSubfieldVector (K := K) (F := F) (frameE (Fin.castSucc j)) ∈ _
    rw [hcol]
    have hbS_in : bS j ∈ Vshared := by
      rw [← hSsp]; exact Submodule.subset_span ⟨j, rfl⟩
    have : embeddedSubfieldVector (K := K) (F := F) (bS j) ∈
        baseChangeSpan (F := F) Vshared :=
      embeddedSubfieldVector_mem_baseChangeSpan hbS_in
    rw [hVshared] at this
    exact this.1
  -- `A ∈ e.dir`
  · rw [← hVAsup]
    exact embeddedSubfieldVector_mem_baseChangeSpan (Submodule.mem_sup_right hAvec_in_VA)

open PCP.MRLowDegree.PlowDimFixedCoreSection8CarrierDirectionFiber PCP.MRLowDegree.ReedMuller
omit [DecidableEq F] [Fintype Fˣ] in
/--
**A second-family index `s'` satisfying `hpoint`** (proof of Lemma 7.3).

For distinct represented directions `d ≠ e` and any base `base`, there exist a represented
index `s'` (the aligned frame of `exists_alignedSecondFrameColumns` installed at `base`), a
transverse axis `A ∉ d.dir` with `A ∈ e.dir`, such that the full `hpoint` field holds for
the direction `dir := d`, the anchor `c₀ := base`, and the chart axis `c := Fin.last n`.

The carrier of `s'` is `base + e.dir`.  For `s'` to be a clique member, `base` must be
chosen on a clique carrier of direction `e` (a member of `Fsel.secondSlices`). -/
theorem exists_secondFamilyIndex_hpoint
    {d e : RepresentedHyperplaneDirection K F (n + 1)} (hde : d ≠ e)
    (base : ManifoldAmbient F (n + 1 + 1)) :
    ∃ (s' : PlowDimRepresentedHyperplaneIndex K F (n + 1))
      (A : ManifoldAmbient F (n + 1 + 1))
      (hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d),
      A ∈ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) e ∧
      ∀ (b : Fin (n + 1) → F) (a : PlowDimFixedCoreSection8CarrierDirectionFiber
          (K := K) (F := F) (k := n + 1) d),
        ∃ xi : Fin (n + 1) → F,
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s').point
              (Function.update b (Fin.last n)
                (carrierTransverseCoord (K := K) (F := F) (n := n) d A base hA a)) =
            (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
              (PlowDimFixedCoreSection8CarrierVertex.representative
                (K := K) (F := F) (k := n + 1) a.1)).point xi := by
  classical
  obtain ⟨frame, A, hAnotin, haxis, hrest, hAin⟩ :=
    exists_alignedSecondFrameColumns (K := K) (F := F) (n := n) (d := d) (e := e) hde
  refine ⟨indexOfFrameBase (K := K) (F := F) (n := n) frame base, A, hAnotin, hAin, ?_⟩
  refine hpoint_of_indexOfFrameBase_aligned (K := K) (F := F) (n := n)
    frame base (Fin.last n) d A base hAnotin ?_ haxis hrest
  -- base on the `c₀ = base` coset is automatic
  simp

/-! ## The structure `LargeCliqueCarrierFrame`

`LargeCliqueCarrierFrame` records, for one second-family member `s'`, a first-family node set
together with the geometric hypotheses (`hpoint`/`hexplains`/`hconsistent`/`hdeg`) of the
second-family agreement.  `LargeCliqueCarrierFrame.pairExplains_secondFamily` derives the
node-set hypotheses (`hcard`/`hlineInj`) from the carrier transverse coordinate and applies
`largeCliqueAmbientCandidate_pairExplains_secondFamily_of_intersections`.

The data `coordEquiv`/`firstNodes`/`firstCoord`/`firstSlicePoly` of the ambient
candidate `Q` (built in `PCP.MRLowDegree.Section7.Carrier.Lagrange`) are parameters. -/

variable {Rest : Type*} [DecidableEq K] [DecidableEq Rest]

open PCP.MRLowDegree.ComponentLargeClique PCP.MRLowDegree.ReedMuller

/-! ## An explicit chart coordinate equivalence

The chart coordinate equivalence of the candidate `Q`,
`coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (n + 1 + 1)`, is a
relabelling identifying the abstract two-axis large-clique chart
`((Rest ⊕ Unit) ⊕ Unit)` with the ambient `Fin (n + 1 + 1)` coordinates.

With `Rest := Fin n`, `largeCliqueCoordEquivLast` places the outer transverse axis
`transverseCoord = Sum.inr ()` (the `y_k` interpolation axis of `Q`) at the
ambient axis `Fin.last (n + 1)`.  The ambient is `Fin (n + 1 + 1)`, the chart
of the represented hyperplane is `Fin (n + 1)`, and the ambient transverse axis
is `Fin.last (n + 1)`.  The lemmas below record where each abstract coordinate
lands; they are used to prove `hchart` and `hQline`. -/

/--
**Canonical chart coordinate equivalence** placing the outer transverse axis last.

The abstract two-axis chart `((Fin n ⊕ Unit) ⊕ Unit)` is identified with the
ambient `Fin (n + 1 + 1)` by appending the inner `Unit` then the outer `Unit`,
so the outer transverse axis `transverseCoord` lands at `Fin.last (n + 1)`. -/
noncomputable def largeCliqueCoordEquivLast (n : ℕ) :
    LargeCliqueCoord (LargeCliqueCoord (Fin n)) ≃ Fin (n + 1 + 1) :=
  (Equiv.sumCongr
    ((Equiv.sumCongr (Equiv.refl (Fin n)) finOneEquiv.symm).trans finSumFinEquiv)
    finOneEquiv.symm).trans finSumFinEquiv

/-- The outer transverse axis lands at the ambient last coordinate. -/
@[simp]
theorem largeCliqueCoordEquivLast_transverseCoord (n : ℕ) :
    largeCliqueCoordEquivLast n (transverseCoord (Base := LargeCliqueCoord (Fin n))) =
      Fin.last (n + 1) := by
  unfold largeCliqueCoordEquivLast transverseCoord
  simp [Equiv.sumCongr_apply, finSumFinEquiv_apply_right]
  rfl

/-- The base coordinates `Sum.inl (Sum.inl j)` land at the doubly-`castSucc` positions. -/
@[simp]
theorem largeCliqueCoordEquivLast_base (n : ℕ) (j : Fin n) :
    largeCliqueCoordEquivLast n (Sum.inl (Sum.inl j)) =
      Fin.castSucc (Fin.castSucc j) := by
  unfold largeCliqueCoordEquivLast
  simp [Equiv.sumCongr_apply, finSumFinEquiv_apply_left]
  rfl

/-- The inner transverse axis `Sum.inl (Sum.inr ())` lands at `castSucc (Fin.last n)`. -/
@[simp]
theorem largeCliqueCoordEquivLast_innerTransverse (n : ℕ) :
    largeCliqueCoordEquivLast n (Sum.inl (Sum.inr ())) =
      Fin.castSucc (Fin.last n) := by
  unfold largeCliqueCoordEquivLast
  simp [Equiv.sumCongr_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  rfl

/-- **Inner chart equivalence** `LargeCliqueCoord (Fin n) ≃ Fin (n + 1)` placing the
inner base axes `Sum.inl j` at `Fin.castSucc j` and the inner-transverse `Sum.inr ()`
at `Fin.last n`.  This is the inner factor of `largeCliqueCoordEquivLast`; it is the
chart equivalence of a first-family node's carrier (its `n + 1` chart coordinates). -/
noncomputable def innerChartEquiv (n : ℕ) :
    LargeCliqueCoord (Fin n) ≃ Fin (n + 1) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) finOneEquiv.symm).trans finSumFinEquiv

@[simp]
theorem innerChartEquiv_inl (n : ℕ) (j : Fin n) :
    innerChartEquiv n (Sum.inl j) = Fin.castSucc j := by
  simp only [innerChartEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.refl_apply,
    Sum.map_inl, finSumFinEquiv_apply_left]
  rfl

@[simp]
theorem innerChartEquiv_inr (n : ℕ) :
    innerChartEquiv n (Sum.inr ()) = Fin.last n := by
  simp only [innerChartEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    finSumFinEquiv_apply_right]
  rfl

/-! ## Reducing `hQline` to per-coordinate chart substitutions

The `hQline` hypothesis of `mk_of_readouts` asks that the chart `c`-line
restriction of the pullback of the ambient candidate `Q` along the chart of `s'` equals
the abstract transverse-line restriction of the interpolant
(`largeCliqueLineRestrictionPolynomial base (interpolant)`).

Since `Q := renameEquiv coordEquiv (interpolant)` and the pullback is
`aeval (pointCoordPoly s')`, `hQline` reduces to a per-abstract-coordinate identity on the
chart coordinate polynomials of `s'`:

* `coordinateLineRestriction_pullback_eq_lineRestriction_of_chartSubstitution`:
  `hQline` holds provided the per-coordinate substitution
  `cc ↦ aeval (coordLineSubst c b) (pointCoordPoly s' (coordEquiv cc))` equals the
  abstract line coordinate polynomial `largeCliqueLineCoordinatePolynomial base`;
* `chartSubstitution_eq_lineCoordinatePolynomial_of_pointwise`: that function
  equality follows from two pointwise facts: the transverse abstract axis maps
  to `Polynomial.X`, and each base abstract axis maps to a constant
  `Polynomial.C (base ·)`.

So the geometric content of `hQline` is: in the chart of `s'`, the `c`-axis chart
coordinate polynomial is the transverse line parameter (its
`coordEquiv transverseCoord`-component is `X`), and the remaining abstract coordinates read
constant base values.  For an install whose `c`-column is the ambient unit vector at
`coordEquiv transverseCoord` these hold by computation; such an install is in general
incompatible with the `hpoint` alignment (see the module docstring). -/

omit [DecidableEq F] [DecidableEq K] [DecidableEq Rest] [Fintype Fˣ] in
/--
**`hQline` from a chart-substitution function equality** (proof of Lemma 7.3).

The chart `c`-line restriction of the pullback of the ambient candidate equals the
abstract transverse-line restriction of the interpolant at `base`, provided the
per-coordinate chart substitution function equals the abstract line coordinate polynomial
`largeCliqueLineCoordinatePolynomial base`. -/
theorem coordinateLineRestriction_pullback_eq_lineRestriction_of_chartSubstitution
    {Node : Type*} [DecidableEq Node]
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (n + 1 + 1))
    (firstNodes : Finset Node)
    (firstCoord : Node → K)
    (firstSlicePoly :
      Node →
        MvPolynomial (LargeCliqueCoord Rest) F)
    (s' : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (c : Fin (n + 1)) (b : Fin (n + 1) → F)
    (base : LargeCliqueCoord Rest → F)
    (hsub : (fun cc : LargeCliqueCoord (LargeCliqueCoord Rest) =>
        MvPolynomial.aeval (coordinateLineSubstitution (F := F) (k := n + 1) c b)
          (plowDimRepresentedHyperplanePointCoordinatePolynomial (K := K) (F := F) (k := n + 1)
            s' (coordEquiv cc))) =
      largeCliqueLineCoordinatePolynomial base) :
    coordinateLineRestriction (F := F) (k := n + 1) c b
        (plowDimRepresentedHyperplanePullbackPolynomial (K := K) (F := F) (k := n + 1) s'
          (largeCliqueAmbientCandidate (F := F) (Rest := Rest) (k := n + 1)
            coordEquiv firstNodes firstCoord firstSlicePoly)) =
      largeCliqueLineRestrictionPolynomial base
        (largeCliqueInterpolatingPolynomial firstNodes
          (fun i => algebraMap K F (firstCoord i)) firstSlicePoly) := by
  unfold coordinateLineRestriction largeCliqueAmbientCandidate
    plowDimRepresentedHyperplanePullbackPolynomial representedHyperplaneLargeCliqueToAmbient
    largeCliqueLineRestrictionPolynomial
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.aeval_rename, MvPolynomial.comp_aeval_apply]
  have hfun :
      (fun i => MvPolynomial.aeval (coordinateLineSubstitution (F := F) (k := n + 1) c b)
        ((plowDimRepresentedHyperplanePointCoordinatePolynomial (K := K) (F := F) (k := n + 1)
          s' ∘ ⇑coordEquiv) i)) =
        largeCliqueLineCoordinatePolynomial base := by
    rw [← hsub]; rfl
  rw [hfun]

omit [DecidableEq F] [DecidableEq K] [DecidableEq Rest] [Fintype Fˣ] in
/--
**Chart-substitution function equality from pointwise facts.**

The per-coordinate chart substitution function equals the abstract line coordinate
polynomial provided the transverse abstract axis substitutes to `Polynomial.X` and
each base abstract axis substitutes to the constant `Polynomial.C (base ·)`. -/
theorem chartSubstitution_eq_lineCoordinatePolynomial_of_pointwise
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (n + 1 + 1))
    (s' : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (c : Fin (n + 1)) (b : Fin (n + 1) → F)
    (base : LargeCliqueCoord Rest → F)
    (htransverse :
      MvPolynomial.aeval (coordinateLineSubstitution (F := F) (k := n + 1) c b)
        (plowDimRepresentedHyperplanePointCoordinatePolynomial (K := K) (F := F) (k := n + 1)
          s' (coordEquiv transverseCoord)) = Polynomial.X)
    (hbase : ∀ r : LargeCliqueCoord Rest,
      MvPolynomial.aeval (coordinateLineSubstitution (F := F) (k := n + 1) c b)
        (plowDimRepresentedHyperplanePointCoordinatePolynomial (K := K) (F := F) (k := n + 1)
          s' (coordEquiv (Sum.inl r))) = Polynomial.C (base r)) :
    (fun cc : LargeCliqueCoord (LargeCliqueCoord Rest) =>
        MvPolynomial.aeval (coordinateLineSubstitution (F := F) (k := n + 1) c b)
          (plowDimRepresentedHyperplanePointCoordinatePolynomial (K := K) (F := F) (k := n + 1)
            s' (coordEquiv cc))) =
      largeCliqueLineCoordinatePolynomial base := by
  funext cc
  rcases cc with r | u
  · exact hbase r
  · cases u
    rw [show (Sum.inr () : LargeCliqueCoord (LargeCliqueCoord Rest)) = transverseCoord from rfl,
      htransverse]
    rfl

omit [DecidableEq F] [DecidableEq K] [DecidableEq Rest] [Fintype Fˣ] in
/--
**`hQline` from the pointwise chart facts.**

From the two pointwise chart-substitution facts (transverse abstract axis `↦ X`, base
abstract axes `↦ C (base ·)`) we obtain the hypothesis `hQline` of `mk_of_readouts`,
`∃ base, coordinateLineRestriction … = largeCliqueLineRestrictionPolynomial base …`,
with the supplied base as witness. -/
theorem hQline_of_pointwise_chartSubstitution
    {Node : Type*} [DecidableEq Node]
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (n + 1 + 1))
    (firstNodes : Finset Node)
    (firstCoord : Node → K)
    (firstSlicePoly :
      Node →
        MvPolynomial (LargeCliqueCoord Rest) F)
    (s' : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (c : Fin (n + 1)) (b : Fin (n + 1) → F)
    (base : LargeCliqueCoord Rest → F)
    (htransverse :
      MvPolynomial.aeval (coordinateLineSubstitution (F := F) (k := n + 1) c b)
        (plowDimRepresentedHyperplanePointCoordinatePolynomial (K := K) (F := F) (k := n + 1)
          s' (coordEquiv transverseCoord)) = Polynomial.X)
    (hbase : ∀ r : LargeCliqueCoord Rest,
      MvPolynomial.aeval (coordinateLineSubstitution (F := F) (k := n + 1) c b)
        (plowDimRepresentedHyperplanePointCoordinatePolynomial (K := K) (F := F) (k := n + 1)
          s' (coordEquiv (Sum.inl r))) = Polynomial.C (base r)) :
    ∃ base : LargeCliqueCoord Rest → F,
      coordinateLineRestriction (F := F) (k := n + 1) c b
          (plowDimRepresentedHyperplanePullbackPolynomial (K := K) (F := F) (k := n + 1) s'
            (largeCliqueAmbientCandidate (F := F) (Rest := Rest) (k := n + 1)
              coordEquiv firstNodes firstCoord firstSlicePoly)) =
        largeCliqueLineRestrictionPolynomial base
          (largeCliqueInterpolatingPolynomial firstNodes
            (fun i => algebraMap K F (firstCoord i)) firstSlicePoly) :=
  ⟨base, coordinateLineRestriction_pullback_eq_lineRestriction_of_chartSubstitution
    coordEquiv firstNodes firstCoord firstSlicePoly s' c b base
    (chartSubstitution_eq_lineCoordinatePolynomial_of_pointwise
      coordEquiv s' c b base htransverse hbase)⟩

/-! ## The shared-global-basis install: `hQline` by construction

The paper works in one global ordered `K`-basis `y₁,…,y_k` of the ambient,
in which the first family, the second family and `Q` are all described in coordinates.  In
the represented encoding the ambient is `F^{n+2}` and a member's stored frame is the basis
with its normal axis removed; every stored column is an ambient coordinate unit vector.

This section builds such an install for the second-family member `s'`.  The
chart-axis-to-ambient-axis map is `sharedAxisOf`: the transverse chart axis `Fin.last n`
lands at the ambient last axis `Fin.last (n+1)` (the `coordEquiv transverseCoord` of
`largeCliqueCoordEquivLast`), and the `n` remaining chart axes `castSucc j` land at
the doubly-`castSucc` ambient positions (the `coordEquiv (Sum.inl (Sum.inl j))`
positions).  The one ambient axis not covered by the frame columns
(`castSucc (Fin.last n)`, the `coordEquiv` image of the inner transverse axis) is
absorbed into the affine base; the point map of `s'` reads a constant there.

For this install the two pointwise chart-substitution facts of
`hQline_of_pointwise_chartSubstitution` (transverse abstract axis `↦ Polynomial.X`,
each base abstract axis `↦ Polynomial.C`) are direct computations of the represented
point-coordinate polynomial, so `hQline` holds. -/

/-- **Shared-basis chart-axis map.**  The transverse chart axis `Fin.last n` lands
at the ambient last axis; each base chart axis `castSucc j` lands at
`castSucc (castSucc j)`.  Injective; its image misses exactly the ambient axis
`castSucc (Fin.last n)`. -/
def sharedAxisOf (n : ℕ) : Fin (n + 1) → Fin (n + 1 + 1) :=
  fun i => if h : i = Fin.last n then Fin.last (n + 1)
    else Fin.castSucc (Fin.castSucc (i.castPred h))

@[simp]
theorem sharedAxisOf_last (n : ℕ) : sharedAxisOf n (Fin.last n) = Fin.last (n + 1) := by
  simp [sharedAxisOf]

@[simp]
theorem sharedAxisOf_castSucc (n : ℕ) (j : Fin n) :
    sharedAxisOf n (Fin.castSucc j) = Fin.castSucc (Fin.castSucc j) := by
  have hne : (Fin.castSucc j) ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
  simp only [sharedAxisOf, dite_eq_right hne, Fin.castPred_castSucc]

theorem sharedAxisOf_injective (n : ℕ) : Function.Injective (sharedAxisOf n) := by
  intro a b hab
  rcases Fin.eq_castSucc_or_eq_last a with ⟨ja, rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last b with ⟨jb, rfl⟩ | rfl
  · rw [sharedAxisOf_castSucc, sharedAxisOf_castSucc] at hab
    have hval : (ja : ℕ) = jb := by
      have := congrArg (Fin.val) hab; simpa using this
    exact congrArg Fin.castSucc (Fin.ext hval)
  · rw [sharedAxisOf_castSucc, sharedAxisOf_last] at hab
    exfalso; have := congrArg Fin.val hab; simp at this; omega
  · rw [sharedAxisOf_last, sharedAxisOf_castSucc] at hab
    exfalso; have := congrArg Fin.val hab; simp at this; omega
  · rfl

/-- The ambient axis `castSucc (Fin.last n)` is not in the range of
`sharedAxisOf` (it is the axis absorbed into the affine base). -/
theorem sharedAxisOf_ne_innerTransverse (n : ℕ) (i : Fin (n + 1)) :
    sharedAxisOf n i ≠ Fin.castSucc (Fin.last n) := by
  intro hi
  rcases Fin.eq_castSucc_or_eq_last i with ⟨ji, rfl⟩ | rfl
  · rw [sharedAxisOf_castSucc] at hi
    have := congrArg Fin.val hi; simp at this; omega
  · rw [sharedAxisOf_last] at hi
    have := congrArg Fin.val hi; simp at this

omit [DecidableEq F] [Fintype Fˣ] [DecidableEq K] [DecidableEq Rest] in
/-- The represented point-coordinate polynomial of an `indexOfFrameBase` install:
`C(base j) + Σᵢ C(frame.1 i j) Xᵢ`. -/
theorem pointCoordPoly_indexOfFrameBase
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (base : ManifoldAmbient F (n + 1 + 1)) (j : Fin (n + 1 + 1)) :
    plowDimRepresentedHyperplanePointCoordinatePolynomial (K := K) (F := F) (k := n + 1)
        (indexOfFrameBase (K := K) (F := F) (n := n) frame base) j =
      MvPolynomial.C (base j) +
        ∑ i : Fin (n + 1), MvPolynomial.C (algebraMap K F (frame.1 i j)) * MvPolynomial.X i := by
  unfold plowDimRepresentedHyperplanePointCoordinatePolynomial
  simp only [ofIndex_indexOfFrameBase]; rfl

omit [DecidableEq F] [Fintype Fˣ] [DecidableEq K] [DecidableEq Rest] in
/-- The chart-line substitution of an install's point-coordinate polynomial. -/
theorem aeval_lineSubst_pointCoordPoly
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (base : ManifoldAmbient F (n + 1 + 1))
    (c : Fin (n + 1)) (b : Fin (n + 1) → F) (j : Fin (n + 1 + 1)) :
    MvPolynomial.aeval (coordinateLineSubstitution (F := F) (k := n + 1) c b)
        (plowDimRepresentedHyperplanePointCoordinatePolynomial (K := K) (F := F) (k := n + 1)
          (indexOfFrameBase (K := K) (F := F) (n := n) frame base) j) =
      Polynomial.C (base j) +
        ∑ i : Fin (n + 1), Polynomial.C (algebraMap K F (frame.1 i j)) *
          (coordinateLineSubstitution (F := F) (k := n + 1) c b i) := by
  rw [pointCoordPoly_indexOfFrameBase]
  simp only [map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Polynomial.algebraMap_eq]

omit [DecidableEq F] [Fintype Fˣ] [DecidableEq K] [DecidableEq Rest] in
/-- **Transverse-axis pointwise fact.**  For an axis-aligned (unit-column) install
whose line axis `c` maps to ambient axis `axisOf c`, with the base vanishing there,
the chart-line substitution of `pointCoordPoly` at `axisOf c` is `Polynomial.X`. -/
theorem aeval_lineSubst_transverse_eq_X
    (frameFun : Fin (n + 1) → ManifoldAmbient K (n + 1 + 1))
    (hframe : LinearIndependent F
      (fun i => embeddedSubfieldVector (K := K) (F := F) (frameFun i)))
    (base : ManifoldAmbient F (n + 1 + 1))
    (axisOf : Fin (n + 1) → Fin (n + 1 + 1)) (haxis : Function.Injective axisOf)
    (hcol : ∀ i, frameFun i = Pi.single (axisOf i) 1)
    (c : Fin (n + 1)) (b : Fin (n + 1) → F)
    (hbasezero : base (axisOf c) = 0) :
    MvPolynomial.aeval (coordinateLineSubstitution (F := F) (k := n + 1) c b)
        (plowDimRepresentedHyperplanePointCoordinatePolynomial (K := K) (F := F) (k := n + 1)
          (indexOfFrameBase (K := K) (F := F) (n := n) ⟨frameFun, hframe⟩ base) (axisOf c)) =
      Polynomial.X := by
  rw [aeval_lineSubst_pointCoordPoly, Finset.sum_eq_single c]
  · simp only [hcol, Pi.single_eq_same, map_one, one_mul]
    rw [coordinateLineSubstitution, ite_eq_left rfl]
    show Polynomial.C (base (axisOf c)) + Polynomial.X = Polynomial.X
    rw [hbasezero, map_zero, zero_add]
  · intro i _ hi
    have hz : (frameFun i) (axisOf c) = 0 := by
      rw [hcol, Pi.single_eq_of_ne (fun h => hi (haxis h).symm)]
    show Polynomial.C (algebraMap K F ((frameFun i) (axisOf c))) *
      coordinateLineSubstitution (F := F) (k := n + 1) c b i = 0
    rw [hz, map_zero, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ c) h

omit [DecidableEq F] [Fintype Fˣ] [DecidableEq K] [DecidableEq Rest] in
/-- **Covered-base-axis pointwise fact.**  For a base chart axis `r ≠ c` mapping to
ambient axis `axisOf r` (base vanishing there), the chart-line substitution of
`pointCoordPoly` at `axisOf r` is the constant `Polynomial.C (b r)`. -/
theorem aeval_lineSubst_baseAxis_eq_C
    (frameFun : Fin (n + 1) → ManifoldAmbient K (n + 1 + 1))
    (hframe : LinearIndependent F
      (fun i => embeddedSubfieldVector (K := K) (F := F) (frameFun i)))
    (base : ManifoldAmbient F (n + 1 + 1))
    (axisOf : Fin (n + 1) → Fin (n + 1 + 1)) (haxis : Function.Injective axisOf)
    (hcol : ∀ i, frameFun i = Pi.single (axisOf i) 1)
    (c : Fin (n + 1)) (b : Fin (n + 1) → F)
    (r : Fin (n + 1)) (hrc : r ≠ c) (hbasezero : base (axisOf r) = 0) :
    MvPolynomial.aeval (coordinateLineSubstitution (F := F) (k := n + 1) c b)
        (plowDimRepresentedHyperplanePointCoordinatePolynomial (K := K) (F := F) (k := n + 1)
          (indexOfFrameBase (K := K) (F := F) (n := n) ⟨frameFun, hframe⟩ base) (axisOf r)) =
      Polynomial.C (b r) := by
  rw [aeval_lineSubst_pointCoordPoly, Finset.sum_eq_single r]
  · simp only [hcol, Pi.single_eq_same, map_one, one_mul]
    rw [coordinateLineSubstitution, ite_eq_right hrc]
    show Polynomial.C (base (axisOf r)) + Polynomial.C (b r) = Polynomial.C (b r)
    rw [hbasezero, map_zero, zero_add]
  · intro i _ hi
    have hz : (frameFun i) (axisOf r) = 0 := by
      rw [hcol, Pi.single_eq_of_ne (fun h => hi (haxis h).symm)]
    show Polynomial.C (algebraMap K F ((frameFun i) (axisOf r))) *
      coordinateLineSubstitution (F := F) (k := n + 1) c b i = 0
    rw [hz, map_zero, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ r) h

omit [DecidableEq F] [Fintype Fˣ] [DecidableEq K] [DecidableEq Rest] in
/-- **Missed-base-axis pointwise fact.**  For an ambient axis `j` hit by no
frame column, the chart-line substitution of `pointCoordPoly` at `j` is the
constant `Polynomial.C (base j)`. -/
theorem aeval_lineSubst_missedAxis_eq_C
    (frameFun : Fin (n + 1) → ManifoldAmbient K (n + 1 + 1))
    (hframe : LinearIndependent F
      (fun i => embeddedSubfieldVector (K := K) (F := F) (frameFun i)))
    (base : ManifoldAmbient F (n + 1 + 1))
    (axisOf : Fin (n + 1) → Fin (n + 1 + 1))
    (hcol : ∀ i, frameFun i = Pi.single (axisOf i) 1)
    (c : Fin (n + 1)) (b : Fin (n + 1) → F)
    (j : Fin (n + 1 + 1)) (hmiss : ∀ i, axisOf i ≠ j) :
    MvPolynomial.aeval (coordinateLineSubstitution (F := F) (k := n + 1) c b)
        (plowDimRepresentedHyperplanePointCoordinatePolynomial (K := K) (F := F) (k := n + 1)
          (indexOfFrameBase (K := K) (F := F) (n := n) ⟨frameFun, hframe⟩ base) j) =
      Polynomial.C (base j) := by
  rw [aeval_lineSubst_pointCoordPoly]
  have hzero : (∑ i : Fin (n + 1), Polynomial.C (algebraMap K F ((⟨frameFun, hframe⟩ :
      PlowDimRepresentedHyperplaneFrame K F (n + 1)).1 i j)) *
        (coordinateLineSubstitution (F := F) (k := n + 1) c b i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hz : (frameFun i) j = 0 := by
      rw [hcol, Pi.single_eq_of_ne (Ne.symm (hmiss i))]
    show Polynomial.C (algebraMap K F ((frameFun i) j)) *
      coordinateLineSubstitution (F := F) (k := n + 1) c b i = 0
    rw [hz, map_zero, map_zero, zero_mul]
  rw [hzero, add_zero]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] [DecidableEq K]
  [DecidableEq Rest] in
/-- **Shared-basis frame independence.**  The unit-vector columns
`Pi.single (sharedAxisOf n i) 1` are `F`-linearly independent (the `sharedAxisOf`
positions are distinct). -/
theorem sharedBasisFrame_independent :
    LinearIndependent F
      (fun i : Fin (n + 1) => embeddedSubfieldVector (K := K) (F := F)
        (Pi.single (sharedAxisOf n i) (1 : K))) := by
  have hbase : LinearIndependent F
      (fun i : Fin (n + 1) => (Pi.single (sharedAxisOf n i) (1 : F) : Fin (n + 1 + 1) → F)) := by
    have hb := (Pi.basisFun F (Fin (n + 1 + 1))).linearIndependent.comp (sharedAxisOf n)
      (sharedAxisOf_injective n)
    have heq : ((Pi.basisFun F (Fin (n + 1 + 1))) ∘ (sharedAxisOf n)) =
        (fun i : Fin (n + 1) => (Pi.single (sharedAxisOf n i) (1 : F) : Fin (n + 1 + 1) → F)) := by
      funext i; simp [Pi.basisFun_apply]
    rwa [heq] at hb
  have hcongr : (fun i : Fin (n + 1) => embeddedSubfieldVector (K := K) (F := F)
        (Pi.single (sharedAxisOf n i) (1 : K))) =
      (fun i : Fin (n + 1) => (Pi.single (sharedAxisOf n i) (1 : F))) := by
    funext i j
    simp only [embeddedSubfieldVector, Pi.single_apply]
    by_cases h : sharedAxisOf n i = j <;> simp [h]
  rw [hcongr]; exact hbase

/-- **The shared-basis second-family frame.**  The represented direction frame whose
columns are the ambient unit vectors at the `sharedAxisOf` positions. -/
def sharedBasisFrame (n : ℕ) : PlowDimRepresentedHyperplaneFrame K F (n + 1) :=
  ⟨fun i => Pi.single (sharedAxisOf n i) (1 : K),
    sharedBasisFrame_independent (K := K) (F := F)⟩

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] [DecidableEq K] in
@[simp]
theorem sharedBasisFrame_column (n : ℕ) (i : Fin (n + 1)) :
    (sharedBasisFrame (K := K) (F := F) n).1 i = Pi.single (sharedAxisOf n i) (1 : K) := rfl

/-! ## Point-level chart readouts of the shared-basis install (`hchart`)

The chart readout `hchart` is the pointwise analogue of the line-substitution facts above:
it reads the `s'`-chart point `(ofIndex s').point x j` at ambient axis `j`.

By `eval_plowDimRepresentedHyperplanePointCoordinatePolynomial` and
`pointCoordPoly_indexOfFrameBase`, an install `indexOfFrameBase frame base` has

  `(ofIndex (indexOfFrameBase frame base)).point x j = base j + Σᵢ frame.1 i j • x i`,

so for an axis-aligned frame the three pointwise facts mirror the
`aeval_lineSubst_*` lemmas with `Polynomial.X ↦ x c` and `Polynomial.C ↦` the value:
a covered axis reads the chart coordinate, the missed axis reads the base. -/

omit [DecidableEq F] [Fintype Fˣ] [DecidableEq K] [DecidableEq Rest] in
/-- The represented point of an `indexOfFrameBase` install, read at ambient axis `j`:
`base j + Σᵢ algebraMap (frame.1 i j) · x i`. -/
theorem point_indexOfFrameBase_apply
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (base : ManifoldAmbient F (n + 1 + 1)) (x : Fin (n + 1) → F) (j : Fin (n + 1 + 1)) :
    (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
        (indexOfFrameBase (K := K) (F := F) (n := n) frame base)).point x j =
      base j + ∑ i : Fin (n + 1), algebraMap K F (frame.1 i j) * x i := by
  rw [← eval_plowDimRepresentedHyperplanePointCoordinatePolynomial,
    pointCoordPoly_indexOfFrameBase]
  simp only [map_add, MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X]

omit [DecidableEq F] [Fintype Fˣ] [DecidableEq K] [DecidableEq Rest] in
/-- **Transverse-axis point fact.**  For the axis-aligned (unit-column) install whose
chart axis `c` maps to ambient axis `axisOf c` (base vanishing there), the chart
point at `axisOf c` is the chart coordinate `x c`. -/
theorem point_indexOfFrameBase_transverse_eq
    (frameFun : Fin (n + 1) → ManifoldAmbient K (n + 1 + 1))
    (hframe : LinearIndependent F
      (fun i => embeddedSubfieldVector (K := K) (F := F) (frameFun i)))
    (base : ManifoldAmbient F (n + 1 + 1))
    (axisOf : Fin (n + 1) → Fin (n + 1 + 1)) (haxis : Function.Injective axisOf)
    (hcol : ∀ i, frameFun i = Pi.single (axisOf i) 1)
    (c : Fin (n + 1)) (x : Fin (n + 1) → F)
    (hbasezero : base (axisOf c) = 0) :
    (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
        (indexOfFrameBase (K := K) (F := F) (n := n) ⟨frameFun, hframe⟩ base)).point x
        (axisOf c) =
      x c := by
  rw [point_indexOfFrameBase_apply, Finset.sum_eq_single c]
  · show base (axisOf c) + algebraMap K F ((frameFun c) (axisOf c)) * x c = x c
    rw [hcol, Pi.single_eq_same, map_one, one_mul, hbasezero, zero_add]
  · intro i _ hi
    have hz : (frameFun i) (axisOf c) = 0 := by
      rw [hcol, Pi.single_eq_of_ne (fun h => hi (haxis h).symm)]
    show algebraMap K F ((frameFun i) (axisOf c)) * x i = 0
    rw [hz, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ c) h

omit [DecidableEq F] [Fintype Fˣ] [DecidableEq K] [DecidableEq Rest] in
/-- **Covered-base-axis point fact.**  For a base chart axis `r ≠ c` mapping to
ambient axis `axisOf r` (base vanishing there), the chart point at `axisOf r` is the
chart coordinate `x r`. -/
theorem point_indexOfFrameBase_baseAxis_eq
    (frameFun : Fin (n + 1) → ManifoldAmbient K (n + 1 + 1))
    (hframe : LinearIndependent F
      (fun i => embeddedSubfieldVector (K := K) (F := F) (frameFun i)))
    (base : ManifoldAmbient F (n + 1 + 1))
    (axisOf : Fin (n + 1) → Fin (n + 1 + 1)) (haxis : Function.Injective axisOf)
    (hcol : ∀ i, frameFun i = Pi.single (axisOf i) 1)
    (x : Fin (n + 1) → F)
    (r : Fin (n + 1)) (hbasezero : base (axisOf r) = 0) :
    (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
        (indexOfFrameBase (K := K) (F := F) (n := n) ⟨frameFun, hframe⟩ base)).point x
        (axisOf r) =
      x r := by
  rw [point_indexOfFrameBase_apply, Finset.sum_eq_single r]
  · show base (axisOf r) + algebraMap K F ((frameFun r) (axisOf r)) * x r = x r
    rw [hcol, Pi.single_eq_same, map_one, one_mul, hbasezero, zero_add]
  · intro i _ hi
    have hz : (frameFun i) (axisOf r) = 0 := by
      rw [hcol, Pi.single_eq_of_ne (fun h => hi (haxis h).symm)]
    show algebraMap K F ((frameFun i) (axisOf r)) * x i = 0
    rw [hz, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ r) h

omit [DecidableEq F] [Fintype Fˣ] [DecidableEq K] [DecidableEq Rest] in
/-- **Missed-base-axis point fact.**  For an ambient axis `j` hit by no frame
column, the chart point at `j` is the constant base value `base j`. -/
theorem point_indexOfFrameBase_missedAxis_eq
    (frameFun : Fin (n + 1) → ManifoldAmbient K (n + 1 + 1))
    (hframe : LinearIndependent F
      (fun i => embeddedSubfieldVector (K := K) (F := F) (frameFun i)))
    (base : ManifoldAmbient F (n + 1 + 1))
    (axisOf : Fin (n + 1) → Fin (n + 1 + 1))
    (hcol : ∀ i, frameFun i = Pi.single (axisOf i) 1)
    (x : Fin (n + 1) → F)
    (j : Fin (n + 1 + 1)) (hmiss : ∀ i, axisOf i ≠ j) :
    (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
        (indexOfFrameBase (K := K) (F := F) (n := n) ⟨frameFun, hframe⟩ base)).point x j =
      base j := by
  rw [point_indexOfFrameBase_apply]
  have hzero : (∑ i : Fin (n + 1), algebraMap K F ((⟨frameFun, hframe⟩ :
      PlowDimRepresentedHyperplaneFrame K F (n + 1)).1 i j) * x i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hz : (frameFun i) j = 0 := by
      rw [hcol, Pi.single_eq_of_ne (Ne.symm (hmiss i))]
    show algebraMap K F ((frameFun i) j) * x i = 0
    rw [hz, map_zero, zero_mul]
  rw [hzero, add_zero]

omit [DecidableEq F] [Fintype Fˣ] [DecidableEq K] [DecidableEq Rest] in
/-- **Missed-axis point fact for an arbitrary frame.**  If all columns of the frame vanish at
the ambient axis `j` (`hcolzero`), the chart point at `j` is the constant base value
`base j`; unlike `point_indexOfFrameBase_missedAxis_eq`, the columns need not be unit
vectors.  For an aligned first-family install, `j` is the ambient coordinate transverse to
`dFirst`, so `Q` reads the constant offset there whatever the inner `dFirst.dir`-spanning
columns are. -/
theorem point_indexOfFrameBase_missedAxis_eq_of_columns_zero
    (frameFun : Fin (n + 1) → ManifoldAmbient K (n + 1 + 1))
    (hframe : LinearIndependent F
      (fun i => embeddedSubfieldVector (K := K) (F := F) (frameFun i)))
    (base : ManifoldAmbient F (n + 1 + 1))
    (x : Fin (n + 1) → F)
    (j : Fin (n + 1 + 1)) (hcolzero : ∀ i, frameFun i j = 0) :
    (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
        (indexOfFrameBase (K := K) (F := F) (n := n) ⟨frameFun, hframe⟩ base)).point x j =
      base j := by
  rw [point_indexOfFrameBase_apply]
  have hzero : (∑ i : Fin (n + 1), algebraMap K F ((⟨frameFun, hframe⟩ :
      PlowDimRepresentedHyperplaneFrame K F (n + 1)).1 i j) * x i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    show algebraMap K F ((frameFun i) j) * x i = 0
    rw [hcolzero i, map_zero, zero_mul]
  rw [hzero, add_zero]

/-! ## The first-family shared-basis install (`hchart`/`hlocal`)

The first-family construction nodes `s_i` of the proof of Lemma 7.3 lie in the
transverse slice `{α_k = c_i}` (offset `c_i` along the outer `y_k` axis).  So
the chart readout of the candidate `Q` at such a node is
`largeCliquePoint (chartParam x) (firstCoord node)`: the outer transverse
abstract axis reads the constant `firstCoord node` and both inner abstract
axes (the `Fin n` base and the inner transverse `Unit`) read chart coordinates
(the paper's Lagrange formula reads `Q` at `Σ αⱼ yⱼ` with `α_k` fixed to `c_i`).

This differs from the second family `s'`, whose `c`-line is the `y_k` axis.  The
axis-aligned first-family install therefore covers the inner `n + 1` ambient axes
`Fin.castSucc i` (base and inner transverse) and misses the outer axis `Fin.last (n + 1)`,
which is absorbed into the affine base as the constant transverse value `c_i`.  The
chart-axis map is `Fin.castSucc`. -/

/-- The first-family chart-axis map `Fin.castSucc : Fin (n + 1) → Fin (n + 1 + 1)` is
injective.  Its range misses the outer ambient axis `Fin.last (n + 1)` (the `y_k` axis),
which carries the constant offset `c_i`. -/
theorem firstAxisOf_injective (n : ℕ) :
    Function.Injective (Fin.castSucc : Fin (n + 1) → Fin (n + 1 + 1)) :=
  Fin.castSucc_injective _

/-- The outer ambient axis `Fin.last (n + 1)` is not in the range of `Fin.castSucc`. -/
theorem castSucc_ne_last (n : ℕ) (i : Fin (n + 1)) :
    (Fin.castSucc i : Fin (n + 1 + 1)) ≠ Fin.last (n + 1) :=
  (Fin.castSucc_lt_last i).ne

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
  [DecidableEq K] [DecidableEq Rest] in
/-- A finite coordinate function is the sum of its coordinate unit vectors. -/
theorem function_eq_sum_single {σ : Type*} [Fintype σ] [DecidableEq σ] (x : σ → F) :
    x = ∑ i : σ, x i • Pi.single i (1 : F) := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hij), smul_eq_mul, mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ j))

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
  [DecidableEq K] [DecidableEq Rest] in
/-- Coordinate polynomial of an `F`-linear map between finite coordinate spaces. -/
def linearCoordinatePolynomial {σ τ : Type*} [Fintype σ] [DecidableEq σ]
    (L : (σ → F) →ₗ[F] (τ → F)) (j : τ) : MvPolynomial σ F :=
  ∑ i : σ, MvPolynomial.C (L (Pi.single i (1 : F)) j) * MvPolynomial.X i

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
  [DecidableEq K] [DecidableEq Rest] in
/-- Evaluating the coordinate polynomial of a linear map gives the corresponding coordinate. -/
theorem eval_linearCoordinatePolynomial {σ τ : Type*} [Fintype σ] [DecidableEq σ]
    (L : (σ → F) →ₗ[F] (τ → F)) (x : σ → F) (j : τ) :
    MvPolynomial.eval x (linearCoordinatePolynomial L j) = L x j := by
  unfold linearCoordinatePolynomial
  simp only [map_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hmap :
      L (∑ i : σ, x i • Pi.single i (1 : F)) =
        ∑ i : σ, x i • L (Pi.single i (1 : F)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
  calc
    ∑ i : σ, L (Pi.single i (1 : F)) j * x i =
        (∑ i : σ, x i • L (Pi.single i (1 : F))) j := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = L (∑ i : σ, x i • Pi.single i (1 : F)) j := by
          rw [← hmap]
    _ = L x j := by
          rw [← function_eq_sum_single x]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
  [DecidableEq K] [DecidableEq Rest] in
/--
Chart-line substitution of a linear coordinate polynomial.

Along the represented chart line varying coordinate `c`, a linear chart coordinate
has the expected constant-plus-slope form: its constant term is the value at
`Function.update b c 0`, and its slope is the `c`-column readout.
-/
theorem aeval_coordinateLineSubst_linearCoordinatePolynomial {τ : Type*}
    (L : (Fin (n + 1) → F) →ₗ[F] (τ → F))
    (c : Fin (n + 1)) (b : Fin (n + 1) → F) (j : τ) :
    MvPolynomial.aeval (coordinateLineSubstitution (F := F) (k := n + 1) c b)
        (linearCoordinatePolynomial L j) =
      Polynomial.C (L (Function.update b c 0) j) +
        Polynomial.C (L (Pi.single c (1 : F)) j) * Polynomial.X := by
  unfold linearCoordinatePolynomial
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
  change
    (∑ x : Fin (n + 1),
      Polynomial.C (L (Pi.single x (1 : F)) j) *
        coordinateLineSubstitution (F := F) (k := n + 1) c b x) =
      Polynomial.C (L (Function.update b c 0) j) +
        Polynomial.C (L (Pi.single c (1 : F)) j) * Polynomial.X
  have hsplit := Finset.sum_erase_add (Finset.univ)
    (f := fun i : Fin (n + 1) =>
      Polynomial.C (L (Pi.single i (1 : F)) j) *
        coordinateLineSubstitution (F := F) (k := n + 1) c b i)
    (Finset.mem_univ c)
  rw [← hsplit]
  have herase :
      ∑ x ∈ Finset.univ.erase c,
          Polynomial.C (L (Pi.single x (1 : F)) j) *
            coordinateLineSubstitution (F := F) (k := n + 1) c b x =
        Polynomial.C (L (Function.update b c 0) j) := by
    have hupdate :
        L (Function.update b c 0) j =
          ∑ x ∈ Finset.univ.erase c, L (Pi.single x (1 : F)) j * b x := by
      rw [← eval_linearCoordinatePolynomial L (Function.update b c 0) j]
      unfold linearCoordinatePolynomial
      simp only [MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X]
      rw [← Finset.sum_erase_add (Finset.univ)
        (f := fun i : Fin (n + 1) =>
          L (Pi.single i (1 : F)) j * Function.update b c 0 i) (Finset.mem_univ c)]
      simp only [Function.update_self, mul_zero, add_zero]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hupdate, map_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [coordinateLineSubstitution, ite_eq_right (Finset.ne_of_mem_erase hi), ← map_mul]
  rw [herase]
  simp [coordinateLineSubstitution]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
  [DecidableEq K] [DecidableEq Rest] in
/--
The linear part of an installed represented frame's point map.

For `indexOfFrameBase frame base`, the ambient point coordinate is
`base + frameCoordinateLinearMap frame x`; this map records the linear summand
`Σ_i frame_i x_i` over `F`.
-/
def frameCoordinateLinearMap
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1)) :
    (Fin (n + 1) → F) →ₗ[F] ManifoldAmbient F (n + 1 + 1) where
  toFun x := fun j =>
    ∑ i : Fin (n + 1), algebraMap K F (frame.1 i j) * x i
  map_add' := by
    intro x y
    funext j
    simp only [Pi.add_apply]
    change
      ∑ i : Fin (n + 1), algebraMap K F (frame.1 i j) * (x i + y i) =
        (∑ i : Fin (n + 1), algebraMap K F (frame.1 i j) * x i) +
          ∑ i : Fin (n + 1), algebraMap K F (frame.1 i j) * y i
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp [mul_add]
  map_smul' := by
    intro a x
    funext j
    simp only [Pi.smul_apply, RingHom.id_apply]
    change
      ∑ i : Fin (n + 1), algebraMap K F (frame.1 i j) * (a * x i) =
        a * ∑ i : Fin (n + 1), algebraMap K F (frame.1 i j) * x i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
  [DecidableEq K] [DecidableEq Rest] in
/-- Evaluating the installed frame's linear coordinate map on a unit vector reads
the corresponding frame column. -/
theorem frameCoordinateLinearMap_single
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (i : Fin (n + 1)) (j : Fin (n + 1 + 1)) :
    frameCoordinateLinearMap (K := K) (F := F) (n := n) frame (Pi.single i (1 : F)) j =
      algebraMap K F (frame.1 i j) := by
  unfold frameCoordinateLinearMap
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · simp
  · intro t _ hti
    simp [hti]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i))

omit [DecidableEq F] [Fintype Fˣ]
  [DecidableEq K] [DecidableEq Rest] in
/-- The point-coordinate polynomial of an install is its base constant plus the
linear coordinate polynomial of the installed frame. -/
theorem pointCoordPoly_indexOfFrameBase_eq_base_add_linearCoordinatePolynomial
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (base : ManifoldAmbient F (n + 1 + 1)) (j : Fin (n + 1 + 1)) :
    plowDimRepresentedHyperplanePointCoordinatePolynomial (K := K) (F := F) (k := n + 1)
        (indexOfFrameBase (K := K) (F := F) (n := n) frame base) j =
      MvPolynomial.C (base j) +
        linearCoordinatePolynomial (F := F)
          (frameCoordinateLinearMap (K := K) (F := F) (n := n) frame) j := by
  rw [pointCoordPoly_indexOfFrameBase]
  unfold linearCoordinatePolynomial
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [frameCoordinateLinearMap_single]

omit [DecidableEq F] [Fintype Fˣ] [DecidableEq K] [DecidableEq Rest] in
/--
**`hQline` from linear shared-chart readouts** (proof of Lemma 7.3).

For an installed frame, the chart-line pullback of the ambient Lagrange candidate
is the abstract transverse-line restriction once the installed `c`-column reads as
the abstract transverse unit (`slope = 1`) and every abstract base coordinate has
zero `c`-slope.  The remaining constant terms form the supplied abstract base
chart.  This is the linear-coordinate version of the paper's shared-basis readout
for lines parallel to `y_k`.
-/
theorem hQline_indexOfFrameBase_of_linearReadouts
    {Node : Type*} [DecidableEq Node]
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (n + 1 + 1))
    (firstNodes : Finset Node)
    (firstCoord : Node → K)
    (firstSlicePoly :
      Node →
        MvPolynomial (LargeCliqueCoord Rest) F)
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (base : ManifoldAmbient F (n + 1 + 1))
    (c : Fin (n + 1)) (b : Fin (n + 1) → F)
    (baseChart : LargeCliqueCoord Rest → F)
    (htransConst :
      base (coordEquiv (transverseCoord (Base := LargeCliqueCoord Rest))) +
          frameCoordinateLinearMap (K := K) (F := F) (n := n) frame
            (Function.update b c 0)
            (coordEquiv (transverseCoord (Base := LargeCliqueCoord Rest))) =
        0)
    (htransSlope :
      frameCoordinateLinearMap (K := K) (F := F) (n := n) frame
          (Pi.single c (1 : F))
          (coordEquiv (transverseCoord (Base := LargeCliqueCoord Rest))) =
        1)
    (hbaseConst : ∀ r : LargeCliqueCoord Rest,
      base (coordEquiv (Sum.inl r)) +
          frameCoordinateLinearMap (K := K) (F := F) (n := n) frame
            (Function.update b c 0) (coordEquiv (Sum.inl r)) =
        baseChart r)
    (hbaseSlope : ∀ r : LargeCliqueCoord Rest,
      frameCoordinateLinearMap (K := K) (F := F) (n := n) frame
          (Pi.single c (1 : F)) (coordEquiv (Sum.inl r)) =
        0) :
    ∃ baseChart : LargeCliqueCoord Rest → F,
      coordinateLineRestriction (F := F) (k := n + 1) c b
          (plowDimRepresentedHyperplanePullbackPolynomial (K := K) (F := F) (k := n + 1)
            (indexOfFrameBase (K := K) (F := F) (n := n) frame base)
            (largeCliqueAmbientCandidate (F := F) (Rest := Rest) (k := n + 1)
              coordEquiv firstNodes firstCoord firstSlicePoly)) =
        largeCliqueLineRestrictionPolynomial baseChart
          (largeCliqueInterpolatingPolynomial firstNodes
            (fun i => algebraMap K F (firstCoord i)) firstSlicePoly) := by
  refine hQline_of_pointwise_chartSubstitution
    coordEquiv firstNodes firstCoord firstSlicePoly
    (indexOfFrameBase (K := K) (F := F) (n := n) frame base) c b baseChart ?_ ?_
  · rw [pointCoordPoly_indexOfFrameBase_eq_base_add_linearCoordinatePolynomial]
    simp only [map_add, MvPolynomial.aeval_C]
    rw [aeval_coordinateLineSubst_linearCoordinatePolynomial]
    rw [htransSlope, ← add_assoc, Polynomial.algebraMap_eq, ← map_add, htransConst]
    simp
  · intro r
    rw [pointCoordPoly_indexOfFrameBase_eq_base_add_linearCoordinatePolynomial]
    simp only [map_add, MvPolynomial.aeval_C]
    rw [aeval_coordinateLineSubst_linearCoordinatePolynomial]
    rw [hbaseSlope r, ← add_assoc, Polynomial.algebraMap_eq, ← map_add, hbaseConst r]
    simp

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] [DecidableEq K] in
/-- The shared-basis frame's linear chart map reads the coordinate placed on a
covered shared axis.  This is the linear-map form of the paper's coordinate
readout in the global basis `y₁,…,y_k`. -/
theorem frameCoordinateLinearMap_sharedBasis_axis
    (x : Fin (n + 1) → F) (i : Fin (n + 1)) :
    frameCoordinateLinearMap (K := K) (F := F) (n := n)
        (sharedBasisFrame (K := K) (F := F) n) x (sharedAxisOf n i) =
      x i := by
  unfold frameCoordinateLinearMap
  simp only [sharedBasisFrame_column, Pi.single_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · simp
  · intro t _ hti
    have hne : sharedAxisOf n i ≠ sharedAxisOf n t := by
      intro h
      exact hti ((sharedAxisOf_injective n) h.symm)
    simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i))

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] [DecidableEq K] in
/-- The shared-basis frame has no column on the affine inner-transverse base
axis, so its linear part contributes zero there. -/
theorem frameCoordinateLinearMap_sharedBasis_innerTransverse
    (x : Fin (n + 1) → F) :
    frameCoordinateLinearMap (K := K) (F := F) (n := n)
        (sharedBasisFrame (K := K) (F := F) n) x (Fin.castSucc (Fin.last n)) =
      0 := by
  unfold frameCoordinateLinearMap
  simp only [sharedBasisFrame_column, Pi.single_apply, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_eq_zero
  intro i _
  have hne : Fin.castSucc (Fin.last n) ≠ sharedAxisOf n i := by
    exact Ne.symm (sharedAxisOf_ne_innerTransverse n i)
  simp [hne]

omit [DecidableEq F] [Fintype Fˣ] [DecidableEq K] in
/-- **`hQline` from the linear shared-basis readouts** (proof of Lemma 7.3).

For the shared-basis second-family install, the `c = Fin.last n` column is the
ambient transverse unit and the constant part of every chart-line substitution is
exactly the abstract base chart.  This is the paper's `y_k`-line readout, proved
through `hQline_indexOfFrameBase_of_linearReadouts`. -/
theorem hQline_sharedBasis_linearReadouts
    {Node : Type*} [DecidableEq Node]
    (firstNodes : Finset Node)
    (firstCoord : Node → K)
    (firstSlicePoly : Node →
      MvPolynomial (LargeCliqueCoord (Fin n)) F)
    (base : ManifoldAmbient F (n + 1 + 1))
    (hb1 : base (Fin.last (n + 1)) = 0)
    (hb2 : ∀ j : Fin n, base (Fin.castSucc (Fin.castSucc j)) = 0)
    (b : Fin (n + 1) → F) :
    ∃ baseChart : LargeCliqueCoord (Fin n) → F,
      coordinateLineRestriction (F := F) (k := n + 1) (Fin.last n) b
          (plowDimRepresentedHyperplanePullbackPolynomial (K := K) (F := F) (k := n + 1)
            (indexOfFrameBase (K := K) (F := F) (n := n)
              (sharedBasisFrame (K := K) (F := F) n) base)
            (largeCliqueAmbientCandidate (F := F) (Rest := Fin n) (k := n + 1)
              (largeCliqueCoordEquivLast n) firstNodes firstCoord firstSlicePoly)) =
        largeCliqueLineRestrictionPolynomial baseChart
          (largeCliqueInterpolatingPolynomial firstNodes
            (fun i => algebraMap K F (firstCoord i)) firstSlicePoly) := by
  classical
  refine hQline_indexOfFrameBase_of_linearReadouts
    (K := K) (F := F) (Rest := Fin n) (n := n)
    (largeCliqueCoordEquivLast n) firstNodes firstCoord firstSlicePoly
    (sharedBasisFrame (K := K) (F := F) n) base (Fin.last n) b
    (Sum.elim (fun j => b (Fin.castSucc j))
      (fun _ => base (Fin.castSucc (Fin.last n)))) ?_ ?_ ?_ ?_
  · rw [largeCliqueCoordEquivLast_transverseCoord]
    rw [← sharedAxisOf_last n, frameCoordinateLinearMap_sharedBasis_axis]
    simp [hb1]
  · rw [largeCliqueCoordEquivLast_transverseCoord]
    rw [← sharedAxisOf_last n, frameCoordinateLinearMap_sharedBasis_axis]
    simp
  · intro r
    rcases r with j | u
    · rw [largeCliqueCoordEquivLast_base]
      rw [← sharedAxisOf_castSucc n j, frameCoordinateLinearMap_sharedBasis_axis]
      have hne : Fin.castSucc j ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
      rw [Function.update_of_ne hne, sharedAxisOf_castSucc, hb2 j]
      simp
    · cases u
      rw [largeCliqueCoordEquivLast_innerTransverse,
        frameCoordinateLinearMap_sharedBasis_innerTransverse]
      simp
  · intro r
    rcases r with j | u
    · rw [largeCliqueCoordEquivLast_base]
      rw [← sharedAxisOf_castSucc n j, frameCoordinateLinearMap_sharedBasis_axis]
      have hne : Fin.castSucc j ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
      rw [Pi.single_eq_of_ne hne]
    · cases u
      rw [largeCliqueCoordEquivLast_innerTransverse,
        frameCoordinateLinearMap_sharedBasis_innerTransverse]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
  [DecidableEq K] [DecidableEq Rest] in
/-- Pull a polynomial back along a linear map of coordinate spaces. -/
def linearPullbackPolynomial {σ τ : Type*} [Fintype σ] [DecidableEq σ]
    (L : (σ → F) →ₗ[F] (τ → F)) (P : MvPolynomial τ F) : MvPolynomial σ F :=
  MvPolynomial.aeval (linearCoordinatePolynomial L) P

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
  [DecidableEq K] [DecidableEq Rest] in
/-- Evaluating a linear pullback is evaluation after the linear coordinate map. -/
theorem eval_linearPullbackPolynomial {σ τ : Type*} [Fintype σ] [DecidableEq σ]
    (L : (σ → F) →ₗ[F] (τ → F)) (P : MvPolynomial τ F) (x : σ → F) :
    MvPolynomial.eval x (linearPullbackPolynomial L P) = MvPolynomial.eval (L x) P := by
  unfold linearPullbackPolynomial
  rw [show MvPolynomial.eval x (MvPolynomial.aeval (linearCoordinatePolynomial L) P) =
      MvPolynomial.eval
        (fun j : τ => MvPolynomial.eval x (linearCoordinatePolynomial L j)) P by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left (MvPolynomial.eval x)]
        congr 1
        ext1 a
        simp]
  apply congrArg (fun point : τ → F => MvPolynomial.eval point P)
  funext j
  rw [eval_linearCoordinatePolynomial]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
  [DecidableEq K] [DecidableEq Rest] in
/-- Pull a chart polynomial through a linear equivalence of finite coordinate spaces. -/
def linearEquivPullbackPolynomial {σ τ : Type*} [Fintype τ] [DecidableEq τ]
    (e : (σ → F) ≃ₗ[F] (τ → F)) (P : MvPolynomial σ F) : MvPolynomial τ F :=
  linearPullbackPolynomial e.symm.toLinearMap P

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
  [DecidableEq K] [DecidableEq Rest] in
/-- The linear-equivalence pullback evaluates to the original chart polynomial. -/
theorem eval_linearEquivPullbackPolynomial {σ τ : Type*} [Fintype τ] [DecidableEq τ]
    (e : (σ → F) ≃ₗ[F] (τ → F)) (P : MvPolynomial σ F) (x : σ → F) :
    MvPolynomial.eval (e x) (linearEquivPullbackPolynomial e P) =
      MvPolynomial.eval x P := by
  unfold linearEquivPullbackPolynomial
  rw [eval_linearPullbackPolynomial]
  simp

omit [DecidableEq F] [Fintype Fˣ] [DecidableEq K] [DecidableEq Rest] in
/--
**First-family chart readout from explicit inner coordinates.**

For an install `indexOfFrameBase frame base` whose base reads `firstCoordVal` on the outer
transverse ambient coordinate (`hbOuter`), whose frame columns vanish there (`hcolOuter`),
and whose remaining ambient coordinates are read by a given `chartParam` (`hinner`), the
`hchart` identity required by `largeCliqueAmbientCandidate_pairExplains_node` holds.  Unlike
`hchart_firstFamily`, the frame need not consist of unit vectors and `chartParam` is an
arbitrary function.
-/
theorem hchart_firstFamily_of_innerReadout
    (firstCoordVal : F)
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord (Fin n)) ≃ Fin (n + 1 + 1))
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (base : ManifoldAmbient F (n + 1 + 1))
    (chartParam : (Fin (n + 1) → F) → LargeCliqueCoord (Fin n) → F)
    (hbOuter :
      base (coordEquiv (transverseCoord (Base := LargeCliqueCoord (Fin n)))) = firstCoordVal)
    (hcolOuter :
      ∀ i : Fin (n + 1),
        frame.1 i (coordEquiv (transverseCoord (Base := LargeCliqueCoord (Fin n)))) = 0)
    (hinner : ∀ (x : Fin (n + 1) → F) (r : LargeCliqueCoord (Fin n)),
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
        (indexOfFrameBase (K := K) (F := F) (n := n) frame base)).point x
          (coordEquiv (Sum.inl r)) =
        chartParam x r)
    (x : Fin (n + 1) → F) :
    (fun cc : LargeCliqueCoord (LargeCliqueCoord (Fin n)) =>
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
        (indexOfFrameBase (K := K) (F := F) (n := n) frame base)).point x
          (coordEquiv cc)) =
      largeCliquePoint (chartParam x) firstCoordVal := by
  obtain ⟨frameFun, hfind⟩ := frame
  funext cc
  rcases cc with r | u
  · rw [largeCliquePoint]
    exact hinner x r
  · cases u
    rw [largeCliquePoint]
    exact (point_indexOfFrameBase_missedAxis_eq_of_columns_zero
      (K := K) (F := F) (n := n) frameFun hfind base x
      (coordEquiv (transverseCoord (Base := LargeCliqueCoord (Fin n)))) hcolOuter).trans
      hbOuter

open PCP.MRLowDegree.ComponentLargeClique PCP.MRLowDegree.ReedMuller
omit [DecidableEq F] [Fintype Fˣ] [DecidableEq K] in
/--
**`Q` explains a first-family aligned install from a linear inner chart**
(proof of Lemma 7.3).

This generalizes `firstFamilyInstall_pairExplains`, which uses the relabelling
`innerChartEquiv`: here the inner chart is an arbitrary linear equivalence `chartEquiv` from
the install's chart coordinates to the abstract inner coordinates.  The slice polynomial is
the linear pullback of the install's local decoder through `chartEquiv`, so `hlocal` follows
from `eval_linearEquivPullbackPolynomial`, and `hchart` follows from
`hchart_firstFamily_of_innerReadout`.
-/
theorem firstFamilyInstall_pairExplains_of_linearChart
    {Node : Type*} [DecidableEq Node]
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F)
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord (Fin n)) ≃ Fin (n + 1 + 1))
    (chartEquiv : (Fin (n + 1) → F) ≃ₗ[F] (LargeCliqueCoord (Fin n) → F))
    (firstNodes : Finset Node)
    (firstCoord : Node → K)
    (firstSlicePoly : Node →
      MvPolynomial (LargeCliqueCoord (Fin n)) F)
    (hcoord : Set.InjOn (fun i => algebraMap K F (firstCoord i)) firstNodes)
    (node : Node) (hnode : node ∈ firstNodes)
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (base : ManifoldAmbient F (n + 1 + 1))
    (hbOuter :
      base (coordEquiv (transverseCoord (Base := LargeCliqueCoord (Fin n)))) =
        algebraMap K F (firstCoord node))
    (hcolOuter :
      ∀ i : Fin (n + 1),
        frame.1 i (coordEquiv (transverseCoord (Base := LargeCliqueCoord (Fin n)))) = 0)
    (hinner : ∀ (x : Fin (n + 1) → F) (r : LargeCliqueCoord (Fin n)),
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
        (indexOfFrameBase (K := K) (F := F) (n := n) frame base)).point x
          (coordEquiv (Sum.inl r)) =
        chartEquiv x r)
    (hslice : firstSlicePoly node =
      linearEquivPullbackPolynomial chartEquiv
        (localPolynomial (indexOfFrameBase (K := K) (F := F) (n := n) frame base))) :
    plowDimFixedCoreSection8PairExplains
      (K := K) (F := F) (k := n + 1) localPolynomial
      (largeCliqueAmbientCandidate (F := F) (Rest := Fin n) (k := n + 1)
        coordEquiv firstNodes firstCoord firstSlicePoly)
      (indexOfFrameBase (K := K) (F := F) (n := n) frame base) := by
  refine largeCliqueAmbientCandidate_pairExplains_node
    (K := K) (F := F) (Rest := Fin n) (k := n + 1)
    localPolynomial coordEquiv firstNodes firstCoord firstSlicePoly hcoord
    (indexOfFrameBase (K := K) (F := F) (n := n) frame base)
    node hnode (fun x => chartEquiv x) ?_ ?_
  · intro x
    exact hchart_firstFamily_of_innerReadout (K := K) (F := F) (n := n)
      (algebraMap K F (firstCoord node)) coordEquiv frame base
      (fun x => chartEquiv x) hbOuter hcolOuter hinner x
  · intro x
    rw [hslice, eval_linearEquivPullbackPolynomial]

omit [DecidableEq F] [Fintype Fˣ] [DecidableEq K] [DecidableEq Rest] in
/-- **`hchart` for the first-family shared-basis install** (proof of Lemma 7.3).

The pointwise analogue of `hQline_sharedBasis`, for a first-family install whose columns are
the inner unit vectors `Pi.single (Fin.castSucc i) 1` and whose base is `firstCoordVal` on the
outer axis and zero on the inner axes.  For `coordEquiv = largeCliqueCoordEquivLast n` the
chart readout `hchart` of `mk_of_readouts` holds with `chartParam x := x ∘ innerChartEquiv n`:
every inner abstract axis (the `Fin n` base and the inner transverse axis) reads its chart
coordinate, and the outer transverse abstract axis reads the constant offset
`base (Fin.last (n+1)) = firstCoordVal`. -/
theorem hchart_firstFamily
    (firstCoordVal : F)
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (hcol : ∀ i, frame.1 i = Pi.single (Fin.castSucc i) 1)
    (base : ManifoldAmbient F (n + 1 + 1))
    (hb1 : base (Fin.last (n + 1)) = firstCoordVal)
    (hb2 : ∀ i : Fin (n + 1), base (Fin.castSucc i) = 0)
    (x : Fin (n + 1) → F) :
    (fun cc : LargeCliqueCoord (LargeCliqueCoord (Fin n)) =>
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
        (indexOfFrameBase (K := K) (F := F) (n := n) frame base)).point x
          ((largeCliqueCoordEquivLast n) cc)) =
      largeCliquePoint
        (fun cc : LargeCliqueCoord (Fin n) => x (innerChartEquiv n cc))
        firstCoordVal := by
  obtain ⟨frameFun, hfind⟩ := frame
  funext cc
  rcases cc with c | u
  · -- inner abstract coordinate `Sum.inl c` (covered, reads chart coordinate)
    rcases c with j | u
    · -- base axis `Sum.inl (Sum.inl j)` ↦ ambient `castSucc (castSucc j)`
      rw [largeCliqueCoordEquivLast_base,
        point_indexOfFrameBase_baseAxis_eq frameFun hfind base
        (Fin.castSucc : Fin (n + 1) → Fin (n + 1 + 1)) (firstAxisOf_injective n) hcol x
        (Fin.castSucc j) (hb2 (Fin.castSucc j))]
      show x (Fin.castSucc j) = largeCliquePoint _ firstCoordVal (Sum.inl (Sum.inl j))
      rw [largeCliquePoint]
      show x (Fin.castSucc j) = x (innerChartEquiv n (Sum.inl j))
      rw [innerChartEquiv_inl]
    · -- inner-transverse axis `Sum.inl (Sum.inr ())` ↦ ambient `castSucc (Fin.last n)` (covered)
      cases u
      rw [largeCliqueCoordEquivLast_innerTransverse]
      rw [show (Fin.castSucc (Fin.last n) : Fin (n + 1 + 1)) =
            (Fin.castSucc : Fin (n + 1) → Fin (n + 1 + 1)) (Fin.last n) from rfl,
        point_indexOfFrameBase_baseAxis_eq frameFun hfind base
          (Fin.castSucc : Fin (n + 1) → Fin (n + 1 + 1)) (firstAxisOf_injective n) hcol x
          (Fin.last n) (hb2 (Fin.last n))]
      show x (Fin.last n) = largeCliquePoint _ firstCoordVal (Sum.inl (Sum.inr ()))
      rw [largeCliquePoint]
      show x (Fin.last n) = x (innerChartEquiv n (Sum.inr ()))
      rw [innerChartEquiv_inr]
  · -- outer transverse axis `Sum.inr ()` ↦ ambient `Fin.last (n+1)` (missed = constant offset)
    cases u
    show (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
        (indexOfFrameBase (K := K) (F := F) (n := n) ⟨frameFun, hfind⟩ base)).point x
          ((largeCliqueCoordEquivLast n) (transverseCoord (Base := LargeCliqueCoord (Fin n)))) = _
    rw [largeCliqueCoordEquivLast_transverseCoord,
      point_indexOfFrameBase_missedAxis_eq frameFun hfind base
        (Fin.castSucc : Fin (n + 1) → Fin (n + 1 + 1)) hcol x (Fin.last (n + 1))
        (castSucc_ne_last n), hb1]
    rfl

omit [Fintype K] [Fintype F] [Fintype Fˣ] [DecidableEq F] [DecidableEq K] [DecidableEq Rest] in
/-- Evaluating `rename (innerChartEquiv n).symm P` at `x ∘ innerChartEquiv n` gives
`eval x P`.  With `chartParam x := x ∘ innerChartEquiv n` (as in `hchart_firstFamily`) and the
first-family slice polynomial defined as `rename (innerChartEquiv n).symm` of the install's
local decoder, this is the `hlocal` readout. -/
theorem eval_rename_innerChartEquiv
    (P : MvPolynomial (Fin (n + 1)) F) (x : Fin (n + 1) → F) :
    MvPolynomial.eval (fun cc : LargeCliqueCoord (Fin n) => x (innerChartEquiv n cc))
        (MvPolynomial.rename (innerChartEquiv n).symm P) =
      MvPolynomial.eval x P := by
  rw [MvPolynomial.eval_rename]
  have : (fun cc : LargeCliqueCoord (Fin n) => x (innerChartEquiv n cc)) ∘
      (innerChartEquiv n).symm = x := by
    funext j
    show x (innerChartEquiv n ((innerChartEquiv n).symm j)) = x j
    rw [Equiv.apply_symm_apply]
  rw [this]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] [DecidableEq K]
  [DecidableEq Rest] in
/-- **First-family shared-basis frame independence.**  The inner unit-vector columns
`Pi.single (Fin.castSucc i) 1` are `F`-linearly independent. -/
theorem firstFamilyFrame_independent :
    LinearIndependent F
      (fun i : Fin (n + 1) => embeddedSubfieldVector (K := K) (F := F)
        (Pi.single (Fin.castSucc i) (1 : K))) := by
  have hbase : LinearIndependent F
      (fun i : Fin (n + 1) =>
        (Pi.single (Fin.castSucc i) (1 : F) : Fin (n + 1 + 1) → F)) := by
    have hb := (Pi.basisFun F (Fin (n + 1 + 1))).linearIndependent.comp
      (Fin.castSucc : Fin (n + 1) → Fin (n + 1 + 1)) (firstAxisOf_injective n)
    have heq : ((Pi.basisFun F (Fin (n + 1 + 1))) ∘ Fin.castSucc) =
        (fun i : Fin (n + 1) =>
          (Pi.single (Fin.castSucc i) (1 : F) : Fin (n + 1 + 1) → F)) := by
      funext i; simp [Pi.basisFun_apply]
    rwa [heq] at hb
  have hcongr : (fun i : Fin (n + 1) => embeddedSubfieldVector (K := K) (F := F)
        (Pi.single (Fin.castSucc i) (1 : K))) =
      (fun i : Fin (n + 1) => (Pi.single (Fin.castSucc i) (1 : F))) := by
    funext i j
    simp only [embeddedSubfieldVector, Pi.single_apply]
    by_cases h : (Fin.castSucc i : Fin (n + 1 + 1)) = j <;> simp [h]
  rw [hcongr]; exact hbase

/-- **The first-family shared-basis frame.**  The represented direction frame whose
columns are the inner ambient unit vectors `Pi.single (Fin.castSucc i) 1` — the
axis-aligned install of a first-family construction node (carrier transverse to the
outer `y_k` axis). -/
def firstFamilyFrame (n : ℕ) : PlowDimRepresentedHyperplaneFrame K F (n + 1) :=
  ⟨fun i => Pi.single (Fin.castSucc i) (1 : K),
    firstFamilyFrame_independent (K := K) (F := F)⟩

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] [DecidableEq K] in
@[simp]
theorem firstFamilyFrame_column (n : ℕ) (i : Fin (n + 1)) :
    (firstFamilyFrame (K := K) (F := F) n).1 i = Pi.single (Fin.castSucc i) (1 : K) := rfl

open PCP.MRLowDegree.ComponentLargeClique PCP.MRLowDegree.ReedMuller
omit [DecidableEq F] [Fintype Fˣ] [DecidableEq K] in
/-- **`Q` explains the first-family shared-basis install** (proof of Lemma 7.3).

For the first-family
install `inst := indexOfFrameBase (firstFamilyFrame n) base` of a construction node
`node ∈ firstNodes` with offset `firstCoord node` (the paper's `c_i`), provided the
base carries that offset on the outer/transverse axis (`hb1`) and vanishes on the
inner axes (`hb2`), and the install's local decoder is the chart pullback of the
node's slice polynomial (`hslice`), the ambient Lagrange candidate `Q` explains
`inst` on its carrier.

`hchart` follows from `hchart_firstFamily` (the inner axes read chart
coordinates, the outer transverse axis reads the constant offset `firstCoord node`)
and `hlocal` from `eval_rename_innerChartEquiv` (the slice polynomial is the install's
local decoder pulled back through the inner chart equivalence). -/
theorem firstFamilyInstall_pairExplains
    {Node : Type*} [DecidableEq Node]
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F)
    (firstNodes : Finset Node)
    (firstCoord : Node → K)
    (firstSlicePoly : Node →
      MvPolynomial (LargeCliqueCoord (Fin n)) F)
    (hcoord : Set.InjOn (fun i => algebraMap K F (firstCoord i)) firstNodes)
    (node : Node) (hnode : node ∈ firstNodes)
    (base : ManifoldAmbient F (n + 1 + 1))
    (hb1 : base (Fin.last (n + 1)) = algebraMap K F (firstCoord node))
    (hb2 : ∀ i : Fin (n + 1), base (Fin.castSucc i) = 0)
    (hslice : firstSlicePoly node =
      MvPolynomial.rename (innerChartEquiv n).symm
        (localPolynomial (indexOfFrameBase (K := K) (F := F) (n := n)
          (firstFamilyFrame (K := K) (F := F) n) base))) :
    plowDimFixedCoreSection8PairExplains
      (K := K) (F := F) (k := n + 1) localPolynomial
      (largeCliqueAmbientCandidate (F := F) (Rest := Fin n) (k := n + 1)
        (largeCliqueCoordEquivLast n) firstNodes firstCoord firstSlicePoly)
      (indexOfFrameBase (K := K) (F := F) (n := n) (firstFamilyFrame (K := K) (F := F) n) base) := by
  refine largeCliqueAmbientCandidate_pairExplains_node
    (K := K) (F := F) (Rest := Fin n) (k := n + 1)
    localPolynomial (largeCliqueCoordEquivLast n) firstNodes firstCoord firstSlicePoly hcoord
    (indexOfFrameBase (K := K) (F := F) (n := n) (firstFamilyFrame (K := K) (F := F) n) base)
    node hnode
    (fun x cc => x (innerChartEquiv n cc)) ?_ ?_
  · -- hchart : the install's chart point readout
    intro x
    exact hchart_firstFamily (K := K) (F := F) (algebraMap K F (firstCoord node))
      (firstFamilyFrame (K := K) (F := F) n) (fun i => firstFamilyFrame_column n i) base hb1 hb2 x
  · -- hlocal : the slice polynomial is the chart pullback of the install's local decoder
    intro x
    rw [hslice, eval_rename_innerChartEquiv]

omit [DecidableEq F] [Fintype Fˣ] [DecidableEq K] [DecidableEq Rest] in
/-- **`hQline` for the shared-basis install** (proof of Lemma 7.3).

For `coordEquiv = largeCliqueCoordEquivLast n`, the line axis `c = Fin.last n`, and an
install of a frame whose columns are the `sharedAxisOf` unit vectors at a base `base`
vanishing on the covered axes, the `hQline` hypothesis of `mk_of_readouts` holds: the two
pointwise chart-substitution facts are computations in the axis-aligned basis, where the
transverse column is a coordinate axis. -/
theorem hQline_sharedBasis
    {Node : Type*} [DecidableEq Node]
    (firstNodes : Finset Node)
    (firstCoord : Node → K)
    (firstSlicePoly : Node →
      MvPolynomial (LargeCliqueCoord (Fin n)) F)
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (hcol : ∀ i, frame.1 i = Pi.single (sharedAxisOf n i) 1)
    (base : ManifoldAmbient F (n + 1 + 1))
    (hb1 : base (Fin.last (n + 1)) = 0)
    (hb2 : ∀ j : Fin n, base (Fin.castSucc (Fin.castSucc j)) = 0)
    (b : Fin (n + 1) → F) :
    ∃ baseChart : LargeCliqueCoord (Fin n) → F,
      coordinateLineRestriction (F := F) (k := n + 1) (Fin.last n) b
          (plowDimRepresentedHyperplanePullbackPolynomial (K := K) (F := F) (k := n + 1)
            (indexOfFrameBase (K := K) (F := F) (n := n) frame base)
            (largeCliqueAmbientCandidate (F := F) (Rest := Fin n) (k := n + 1)
              (largeCliqueCoordEquivLast n) firstNodes firstCoord firstSlicePoly)) =
        largeCliqueLineRestrictionPolynomial baseChart
          (largeCliqueInterpolatingPolynomial firstNodes
            (fun i => algebraMap K F (firstCoord i)) firstSlicePoly) := by
  classical
  obtain ⟨frameFun, hfind⟩ := frame
  refine hQline_of_pointwise_chartSubstitution
    (largeCliqueCoordEquivLast n) firstNodes firstCoord firstSlicePoly
    (indexOfFrameBase (K := K) (F := F) (n := n) ⟨frameFun, hfind⟩ base) (Fin.last n) b
    (Sum.elim (fun j => b (Fin.castSucc j))
      (fun _ => base (Fin.castSucc (Fin.last n)))) ?_ ?_
  · rw [largeCliqueCoordEquivLast_transverseCoord]
    have hlast : Fin.last (n + 1) = sharedAxisOf n (Fin.last n) := (sharedAxisOf_last n).symm
    rw [hlast]
    exact aeval_lineSubst_transverse_eq_X frameFun hfind base (sharedAxisOf n)
      (sharedAxisOf_injective n) hcol (Fin.last n) b (by rw [sharedAxisOf_last]; exact hb1)
  · intro r
    rcases r with j | u
    · rw [largeCliqueCoordEquivLast_base]
      have heq : Fin.castSucc (Fin.castSucc j) = sharedAxisOf n (Fin.castSucc j) :=
        (sharedAxisOf_castSucc n j).symm
      rw [heq]
      have hrc : (Fin.castSucc j) ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
      rw [aeval_lineSubst_baseAxis_eq_C frameFun hfind base (sharedAxisOf n)
        (sharedAxisOf_injective n) hcol (Fin.last n) b (Fin.castSucc j) hrc
        (by rw [sharedAxisOf_castSucc]; exact hb2 j)]
      rfl
    · cases u
      rw [largeCliqueCoordEquivLast_innerTransverse]
      rw [aeval_lineSubst_missedAxis_eq_C frameFun hfind base (sharedAxisOf n) hcol
        (Fin.last n) b (Fin.castSucc (Fin.last n)) (sharedAxisOf_ne_innerTransverse n)]
      rfl

/--
**Frame data for the second-family agreement** (proof of Lemma 7.3).

For a fixed second-family member `s'` and chart direction `c`, this structure records a
node set of first-family vertices and the intersection geometry from which the second-family
agreement follows (`LargeCliqueCarrierFrame.pairExplains_secondFamily`).

The nodes are elements of the carrier direction fiber over the first family's direction
`dir`; the node-scalar map is `carrierTransverseCoord`, which is injective, so it needs no
field.  The remaining fields are the finite geometry of the random frame of Proposition 3.2
expressed against the represented charts.
-/
structure LargeCliqueCarrierFrame
    {Node : Type*} [DecidableEq Node]
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F)
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (n + 1 + 1))
    (firstNodes : Finset Node)
    (firstCoord : Node → K)
    (firstSlicePoly :
      Node →
        MvPolynomial (LargeCliqueCoord Rest) F)
    (s' : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (c : Fin (n + 1)) (d : ℕ)
    -- the aligned-frame transverse data of the first family's direction
    (dir : RepresentedHyperplaneDirection K F (n + 1))
    (A c₀ : ManifoldAmbient F (n + 1 + 1))
    (hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dir)
    where
  /-- The `d + 1` first-family construction nodes, as carrier-faithful slices of
  the aligned direction `dir`. -/
  nodes : Finset (PlowDimFixedCoreSection8CarrierDirectionFiber
    (K := K) (F := F) (k := n + 1) dir)
  /-- The node set has the paper's size `> d` (the `d + 1` first-family members). -/
  card_gt : d < nodes.card
  /-- The degree-`≤ d` bound along the chart `c`-line (property (ii) of `Q`; see
  `PCP.MRLowDegree.Section7.Carrier.Lagrange`). -/
  hdeg : ∀ b : Fin (n + 1) → F,
    (coordinateLineRestriction (F := F) (k := n + 1) c b
        (localPolynomial s' -
          plowDimRepresentedHyperplanePullbackPolynomial (K := K) (F := F) (k := n + 1) s'
            (largeCliqueAmbientCandidate (F := F) (Rest := Rest) (k := n + 1)
              coordEquiv firstNodes firstCoord firstSlicePoly))).natDegree ≤ d
  /-- `Q` explains each first-family construction node on its carrier (property (iii)
  of `Q`; see `PCP.MRLowDegree.Section7.Carrier.Lagrange`). -/
  hexplains : ∀ a ∈ nodes,
    plowDimFixedCoreSection8PairExplains
      (K := K) (F := F) (k := n + 1) localPolynomial
      (largeCliqueAmbientCandidate (F := F) (Rest := Rest) (k := n + 1)
        coordEquiv firstNodes firstCoord firstSlicePoly)
      (PlowDimFixedCoreSection8CarrierVertex.representative
        (K := K) (F := F) (k := n + 1) a.1)
  /-- The clique edge between each first-family node and `s'`. -/
  hconsistent : ∀ a ∈ nodes,
    plowDimFixedCoreSection8Consistent
      (K := K) (F := F) (k := n + 1) localPolynomial
      (PlowDimFixedCoreSection8CarrierVertex.representative
        (K := K) (F := F) (k := n + 1) a.1)
      s'
  /-- The intersection witness `l ∩ sᵢ`: the `s'`-line point at the node's transverse
  coordinate is a chart point of that node (each `y_k`-line of `s'` crosses each
  first-family member once). -/
  hpoint : ∀ (b : Fin (n + 1) → F) (a : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) dir),
    a ∈ nodes →
    ∃ xi : Fin (n + 1) → F,
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s').point
          (Function.update b c
            (carrierTransverseCoord (K := K) (F := F) (n := n) dir A c₀ hA a)) =
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
          (PlowDimFixedCoreSection8CarrierVertex.representative
            (K := K) (F := F) (k := n + 1)
            a.1)).point xi

namespace LargeCliqueCarrierFrame

open PCP.MRLowDegree.PlowDimFixedCoreSection8CarrierDirectionFiber PCP.MRLowDegree.ReedMuller

/--
**A `LargeCliqueCarrierFrame` from chart readouts** (proof of Lemma 7.3).

Given

* the `d + 1` first-family carrier-faithful slices `nodes` (size `> d`, as produced by
  `SelectedRichTransverseFamilies.exists_first_construction_subfamily`),
* a node correspondence `nodeOf : fiber → Node` landing in the abstract
  construction-node set `firstNodes` (so each clique slice is one of the
  interpolation nodes `c₀,…,c_d`), with injective node scalars `firstCoord`
  (`hcoord`) and `firstNodes.card = d + 1` (`hcardNodes`),
* per-node chart readouts `chartParam`/`hchart`/`hlocal` connecting the
  represented chart of each node's clique representative to the abstract
  construction chart (these give `hexplains` via
  `largeCliqueAmbientCandidate_pairExplains_node`),
* the per-line degree readouts `hlocalDeg`/`hQline` (these give `hdeg` via
  `largeCliqueAmbientCandidate_carrierDifference_coordinateLineRestriction_natDegree_le`),
* the clique consistency edges `hconsistent`, and
* the intersection witnesses `hpoint` (for instance from
  `hpoint_of_indexOfFrameBase_aligned` or `exists_secondFamilyIndex_hpoint`),

this constructs a `LargeCliqueCarrierFrame`. -/
def mk_of_readouts
    {Node : Type*} [DecidableEq Node]
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F}
    {coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (n + 1 + 1)}
    {firstNodes : Finset Node}
    {firstCoord : Node → K}
    {firstSlicePoly :
      Node →
        MvPolynomial (LargeCliqueCoord Rest) F}
    {s' : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    {c : Fin (n + 1)} {d : ℕ}
    {dir : RepresentedHyperplaneDirection K F (n + 1)}
    {A c₀ : ManifoldAmbient F (n + 1 + 1)}
    {hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dir}
    -- node set + cardinality
    (nodes : Finset (PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) dir))
    (card_gt : d < nodes.card)
    -- node correspondence into the abstract construction nodes
    (nodeOf : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) dir → Node)
    (hnodeOf : ∀ a ∈ nodes, nodeOf a ∈ firstNodes)
    (hcoord : Set.InjOn (fun i => algebraMap K F (firstCoord i)) firstNodes)
    (hcardNodes : firstNodes.card = d + 1)
    -- per-node chart readouts → `hexplains`
    (chartParam : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) dir →
        (Fin (n + 1) → F) → LargeCliqueCoord Rest → F)
    (hchart : ∀ a ∈ nodes, ∀ x : Fin (n + 1) → F,
      (fun cc : LargeCliqueCoord (LargeCliqueCoord Rest) =>
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
          (PlowDimFixedCoreSection8CarrierVertex.representative
            (K := K) (F := F) (k := n + 1) a.1)).point x (coordEquiv cc)) =
        largeCliquePoint (chartParam a x) (algebraMap K F (firstCoord (nodeOf a))))
    (hlocal : ∀ a ∈ nodes, ∀ x : Fin (n + 1) → F,
      MvPolynomial.eval x
        (localPolynomial (PlowDimFixedCoreSection8CarrierVertex.representative
          (K := K) (F := F) (k := n + 1) a.1)) =
        MvPolynomial.eval (chartParam a x) (firstSlicePoly (nodeOf a)))
    -- per-line degree readouts → `hdeg`
    (hlocalDeg : ∀ b : Fin (n + 1) → F,
      (coordinateLineRestriction (F := F) (k := n + 1) c b (localPolynomial s')).natDegree ≤ d)
    (hQline : ∀ b : Fin (n + 1) → F,
      ∃ base : LargeCliqueCoord Rest → F,
        coordinateLineRestriction (F := F) (k := n + 1) c b
            (plowDimRepresentedHyperplanePullbackPolynomial (K := K) (F := F) (k := n + 1) s'
              (largeCliqueAmbientCandidate (F := F) (Rest := Rest) (k := n + 1)
                coordEquiv firstNodes firstCoord firstSlicePoly)) =
          largeCliqueLineRestrictionPolynomial base
            (largeCliqueInterpolatingPolynomial firstNodes
              (fun i => algebraMap K F (firstCoord i)) firstSlicePoly))
    -- clique consistency edges (from the pairwise-consistent clique)
    (hconsistent : ∀ a ∈ nodes,
      plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := n + 1) localPolynomial
        (PlowDimFixedCoreSection8CarrierVertex.representative
          (K := K) (F := F) (k := n + 1) a.1)
        s')
    -- intersection witnesses (installed aligned frame)
    (hpoint : ∀ (b : Fin (n + 1) → F) (a : PlowDimFixedCoreSection8CarrierDirectionFiber
        (K := K) (F := F) (k := n + 1) dir),
      a ∈ nodes →
      ∃ xi : Fin (n + 1) → F,
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s').point
            (Function.update b c
              (carrierTransverseCoord (K := K) (F := F) (n := n) dir A c₀ hA a)) =
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
            (PlowDimFixedCoreSection8CarrierVertex.representative
              (K := K) (F := F) (k := n + 1) a.1)).point xi) :
    LargeCliqueCarrierFrame (K := K) (F := F) (Rest := Rest) (n := n)
      localPolynomial coordEquiv firstNodes firstCoord firstSlicePoly s' c d dir A c₀ hA where
  nodes := nodes
  card_gt := card_gt
  hdeg := by
    intro b
    exact largeCliqueAmbientCandidate_carrierDifference_coordinateLineRestriction_natDegree_le
      (K := K) (F := F) (Rest := Rest) (k := n + 1)
      localPolynomial coordEquiv firstNodes firstCoord firstSlicePoly s' c
      hcoord hcardNodes b (hlocalDeg b) (hQline b)
  hexplains := by
    intro a ha
    exact largeCliqueAmbientCandidate_pairExplains_node
      (K := K) (F := F) (Rest := Rest) (k := n + 1)
      localPolynomial coordEquiv firstNodes firstCoord firstSlicePoly hcoord
      (PlowDimFixedCoreSection8CarrierVertex.representative
        (K := K) (F := F) (k := n + 1) a.1)
      (nodeOf a) (hnodeOf a ha) (chartParam a) (hchart a ha) (hlocal a ha)
  hconsistent := hconsistent
  hpoint := hpoint

omit [DecidableEq Rest] in
/--
**Second-family agreement from a `LargeCliqueCarrierFrame`** (proof of Lemma 7.3).

Given a `LargeCliqueCarrierFrame`, the ambient Lagrange candidate `Q` explains the
second-family member `s'` on its entire carrier.  The node-set hypotheses
(`hcard`/`hlineInj`) come from the carrier transverse coordinate; the remaining fields are
passed to `largeCliqueAmbientCandidate_pairExplains_secondFamily_of_intersections`.
-/
theorem pairExplains_secondFamily
    {Node : Type*} [DecidableEq Node]
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F}
    {coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (n + 1 + 1)}
    {firstNodes : Finset Node}
    {firstCoord : Node → K}
    {firstSlicePoly :
      Node →
        MvPolynomial (LargeCliqueCoord Rest) F}
    {s' : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    {c : Fin (n + 1)} {d : ℕ}
    {dir : RepresentedHyperplaneDirection K F (n + 1)}
    {A c₀ : ManifoldAmbient F (n + 1 + 1)}
    {hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dir}
    (frame : LargeCliqueCarrierFrame (K := K) (F := F) (Rest := Rest) (n := n)
      localPolynomial coordEquiv firstNodes firstCoord firstSlicePoly s' c d dir A c₀ hA) :
    plowDimFixedCoreSection8PairExplains
      (K := K) (F := F) (k := n + 1) localPolynomial
      (largeCliqueAmbientCandidate (F := F) (Rest := Rest) (k := n + 1)
        coordEquiv firstNodes firstCoord firstSlicePoly) s' := by
  classical
  exact largeCliqueAmbientCandidate_pairExplains_secondFamily_of_intersections
    (K := K) (F := F) (Rest := Rest) (k := n + 1)
    (ι := PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := n + 1) dir)
    localPolynomial coordEquiv firstNodes firstCoord firstSlicePoly s' c (d := d)
    frame.nodes
    (carrierTransverseCoord (K := K) (F := F) (n := n) dir A c₀ hA)
    (fun a => PlowDimFixedCoreSection8CarrierVertex.representative
      (K := K) (F := F) (k := n + 1) a.1)
    frame.card_gt
    (carrierTransverseCoord_hlineInj (K := K) (F := F) (n := n) dir A c₀ hA frame.nodes)
    frame.hdeg
    frame.hexplains
    frame.hconsistent
    frame.hpoint

omit [DecidableEq Rest] in
/--
**Second-family agreement from chart readouts** (proof of Lemma 7.3).

Given the node set, the node correspondence into the abstract construction nodes, the
per-node chart readouts, the per-line degree readouts, the clique consistency edges, and the
intersection witnesses, the ambient Lagrange candidate `Q` explains the second-family member
`s'` on its entire carrier.  This is `pairExplains_secondFamily` applied to
`mk_of_readouts`. -/
theorem pairExplains_secondFamily_of_readouts
    {Node : Type*} [DecidableEq Node]
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F}
    {coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (n + 1 + 1)}
    {firstNodes : Finset Node}
    {firstCoord : Node → K}
    {firstSlicePoly :
      Node →
        MvPolynomial (LargeCliqueCoord Rest) F}
    {s' : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    {c : Fin (n + 1)} {d : ℕ}
    {dir : RepresentedHyperplaneDirection K F (n + 1)}
    {A c₀ : ManifoldAmbient F (n + 1 + 1)}
    {hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dir}
    (nodes : Finset (PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) dir))
    (card_gt : d < nodes.card)
    (nodeOf : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) dir → Node)
    (hnodeOf : ∀ a ∈ nodes, nodeOf a ∈ firstNodes)
    (hcoord : Set.InjOn (fun i => algebraMap K F (firstCoord i)) firstNodes)
    (hcardNodes : firstNodes.card = d + 1)
    (chartParam : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) dir →
        (Fin (n + 1) → F) → LargeCliqueCoord Rest → F)
    (hchart : ∀ a ∈ nodes, ∀ x : Fin (n + 1) → F,
      (fun cc : LargeCliqueCoord (LargeCliqueCoord Rest) =>
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
          (PlowDimFixedCoreSection8CarrierVertex.representative
            (K := K) (F := F) (k := n + 1) a.1)).point x (coordEquiv cc)) =
        largeCliquePoint (chartParam a x) (algebraMap K F (firstCoord (nodeOf a))))
    (hlocal : ∀ a ∈ nodes, ∀ x : Fin (n + 1) → F,
      MvPolynomial.eval x
        (localPolynomial (PlowDimFixedCoreSection8CarrierVertex.representative
          (K := K) (F := F) (k := n + 1) a.1)) =
        MvPolynomial.eval (chartParam a x) (firstSlicePoly (nodeOf a)))
    (hlocalDeg : ∀ b : Fin (n + 1) → F,
      (coordinateLineRestriction (F := F) (k := n + 1) c b (localPolynomial s')).natDegree ≤ d)
    (hQline : ∀ b : Fin (n + 1) → F,
      ∃ base : LargeCliqueCoord Rest → F,
        coordinateLineRestriction (F := F) (k := n + 1) c b
            (plowDimRepresentedHyperplanePullbackPolynomial (K := K) (F := F) (k := n + 1) s'
              (largeCliqueAmbientCandidate (F := F) (Rest := Rest) (k := n + 1)
                coordEquiv firstNodes firstCoord firstSlicePoly)) =
          largeCliqueLineRestrictionPolynomial base
            (largeCliqueInterpolatingPolynomial firstNodes
              (fun i => algebraMap K F (firstCoord i)) firstSlicePoly))
    (hconsistent : ∀ a ∈ nodes,
      plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := n + 1) localPolynomial
        (PlowDimFixedCoreSection8CarrierVertex.representative
          (K := K) (F := F) (k := n + 1) a.1)
        s')
    (hpoint : ∀ (b : Fin (n + 1) → F) (a : PlowDimFixedCoreSection8CarrierDirectionFiber
        (K := K) (F := F) (k := n + 1) dir),
      a ∈ nodes →
      ∃ xi : Fin (n + 1) → F,
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1) s').point
            (Function.update b c
              (carrierTransverseCoord (K := K) (F := F) (n := n) dir A c₀ hA a)) =
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
            (PlowDimFixedCoreSection8CarrierVertex.representative
              (K := K) (F := F) (k := n + 1) a.1)).point xi) :
    plowDimFixedCoreSection8PairExplains
      (K := K) (F := F) (k := n + 1) localPolynomial
      (largeCliqueAmbientCandidate (F := F) (Rest := Rest) (k := n + 1)
        coordEquiv firstNodes firstCoord firstSlicePoly) s' :=
  pairExplains_secondFamily
    (mk_of_readouts (K := K) (F := F) (Rest := Rest) (n := n)
      (localPolynomial := localPolynomial) (coordEquiv := coordEquiv)
      (firstNodes := firstNodes) (firstCoord := firstCoord)
      (firstSlicePoly := firstSlicePoly) (s' := s') (c := c) (d := d)
      (dir := dir) (A := A) (c₀ := c₀) (hA := hA)
      nodes card_gt nodeOf hnodeOf hcoord hcardNodes
      chartParam hchart hlocal hlocalDeg hQline hconsistent hpoint)

omit [DecidableEq Rest] in
/--
**Second-family agreement for an installed index** (proof of Lemma 7.3).

Let `dir ≠ e` be represented directions and `base` an ambient base (to be placed on a clique
carrier of direction `e`), and fix the node data `nodes` (with `d < nodes.card`), `nodeOf`,
`firstNodes` (with injective scalars and `d + 1` elements) and `chartParam`.  Then there exist
a second-family index `s'` (from `exists_secondFamilyIndex_hpoint`) and a transverse axis `A`
with `A ∉ dir`, `A ∈ e.dir`, such that the following implication holds: if the per-node chart
readouts `hchart`/`hlocal`, the per-line degree readouts `hlocalDeg`/`hQline`, and the clique
consistency edges `hconsistent` hold for this `s'` (with chart axis `Fin.last n`), then the
ambient Lagrange candidate `Q` explains `s'` on its entire carrier.

The intersection witness `hpoint` is proved here, not assumed. -/
theorem exists_installedSecondFamilyIndex_pairExplains
    {Node : Type*} [DecidableEq Node]
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F}
    {coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (n + 1 + 1)}
    {firstNodes : Finset Node}
    {firstCoord : Node → K}
    {firstSlicePoly :
      Node →
        MvPolynomial (LargeCliqueCoord Rest) F}
    {d : ℕ}
    {dir e : RepresentedHyperplaneDirection K F (n + 1)} (hde : dir ≠ e)
    (base : ManifoldAmbient F (n + 1 + 1))
    (nodes : Finset (PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) dir))
    (card_gt : d < nodes.card)
    (nodeOf : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) dir → Node)
    (hnodeOf : ∀ a ∈ nodes, nodeOf a ∈ firstNodes)
    (hcoord : Set.InjOn (fun i => algebraMap K F (firstCoord i)) firstNodes)
    (hcardNodes : firstNodes.card = d + 1)
    (chartParam : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) dir →
        (Fin (n + 1) → F) → LargeCliqueCoord Rest → F) :
    ∃ (s' : PlowDimRepresentedHyperplaneIndex K F (n + 1))
      (A : ManifoldAmbient F (n + 1 + 1))
      (_hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dir),
      A ∈ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) e ∧
      ((∀ a ∈ nodes, ∀ x : Fin (n + 1) → F,
          (fun cc : LargeCliqueCoord (LargeCliqueCoord Rest) =>
            (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
              (PlowDimFixedCoreSection8CarrierVertex.representative
                (K := K) (F := F) (k := n + 1) a.1)).point x (coordEquiv cc)) =
            largeCliquePoint (chartParam a x) (algebraMap K F (firstCoord (nodeOf a)))) →
        (∀ a ∈ nodes, ∀ x : Fin (n + 1) → F,
          MvPolynomial.eval x
            (localPolynomial (PlowDimFixedCoreSection8CarrierVertex.representative
              (K := K) (F := F) (k := n + 1) a.1)) =
            MvPolynomial.eval (chartParam a x) (firstSlicePoly (nodeOf a))) →
        (∀ b : Fin (n + 1) → F,
          (coordinateLineRestriction (F := F) (k := n + 1) (Fin.last n) b
            (localPolynomial s')).natDegree ≤ d) →
        (∀ b : Fin (n + 1) → F,
          ∃ base' : LargeCliqueCoord Rest → F,
            coordinateLineRestriction (F := F) (k := n + 1) (Fin.last n) b
                (plowDimRepresentedHyperplanePullbackPolynomial (K := K) (F := F) (k := n + 1) s'
                  (largeCliqueAmbientCandidate (F := F) (Rest := Rest) (k := n + 1)
                    coordEquiv firstNodes firstCoord firstSlicePoly)) =
              largeCliqueLineRestrictionPolynomial base'
                (largeCliqueInterpolatingPolynomial firstNodes
                  (fun i => algebraMap K F (firstCoord i)) firstSlicePoly)) →
        (∀ a ∈ nodes,
          plowDimFixedCoreSection8Consistent
            (K := K) (F := F) (k := n + 1) localPolynomial
            (PlowDimFixedCoreSection8CarrierVertex.representative
              (K := K) (F := F) (k := n + 1) a.1)
            s') →
        plowDimFixedCoreSection8PairExplains
          (K := K) (F := F) (k := n + 1) localPolynomial
          (largeCliqueAmbientCandidate (F := F) (Rest := Rest) (k := n + 1)
            coordEquiv firstNodes firstCoord firstSlicePoly) s') := by
  classical
  obtain ⟨s', A, hA, hAin, hpoint⟩ :=
    exists_secondFamilyIndex_hpoint (K := K) (F := F) (n := n)
      (d := dir) (e := e) hde base
  refine ⟨s', A, hA, hAin, ?_⟩
  intro hchart hlocal hlocalDeg hQline hconsistent
  exact pairExplains_secondFamily_of_readouts (K := K) (F := F) (Rest := Rest) (n := n)
    (localPolynomial := localPolynomial) (coordEquiv := coordEquiv)
    (firstNodes := firstNodes) (firstCoord := firstCoord)
    (firstSlicePoly := firstSlicePoly) (s' := s') (c := Fin.last n) (d := d)
    (dir := dir) (A := A) (c₀ := base) (hA := hA)
    nodes card_gt nodeOf hnodeOf hcoord hcardNodes
    chartParam hchart hlocal hlocalDeg hQline hconsistent
    (fun b a ha => hpoint b a)

/-! ## The shared-global-basis install (`hQline` by construction)

`sharedBasisInstall_pairExplains` specializes `pairExplains_secondFamily_of_readouts` to
`Rest := Fin n` and `coordEquiv := largeCliqueCoordEquivLast`.  It installs the second-family
member `s'` with the axis-aligned frame `sharedBasisFrame` at a base `base`, and proves
`hQline` by `hQline_sharedBasis_linearReadouts`.

The remaining hypotheses are:

* `hchart`/`hlocal` relate each first-family node's representative chart to the
  abstract construction chart (these hold once the first family is installed in the
  same shared basis and the `Classical.choose` representatives are replaced by those
  installs, using `sameCarrier`);
* `hlocalDeg` is the degree-`≤ d` bound on the local decoder along the `c`-line;
* `hconsistent` gives the clique edges between each first-family node and `s'`;
* `hpoint` gives the intersection witnesses (for instance from aligned columns against the
  first family's direction `dir`, `hpoint_of_indexOfFrameBase_aligned`). -/

/--
**Second-family agreement for the shared-basis install** (proof of Lemma 7.3).

Let `s' := indexOfFrameBase (sharedBasisFrame n) base` with `base` vanishing on the covered
axes (`hb1`, `hb2`).  Given the node data, the readouts `hchart`/`hlocal`/`hlocalDeg`, the
clique edges `hconsistent` and the intersection witnesses `hpoint`, the ambient Lagrange
candidate `Q` explains `s'` on its carrier; `hQline` is supplied by
`hQline_sharedBasis_linearReadouts`. -/
theorem sharedBasisInstall_pairExplains
    {Node : Type*} [DecidableEq Node]
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F}
    {firstNodes : Finset Node}
    {firstCoord : Node → K}
    {firstSlicePoly :
      Node →
        MvPolynomial (LargeCliqueCoord (Fin n)) F}
    {d : ℕ}
    {dir : RepresentedHyperplaneDirection K F (n + 1)}
    {A c₀ : ManifoldAmbient F (n + 1 + 1)}
    {hA : A ∉ RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) dir}
    (base : ManifoldAmbient F (n + 1 + 1))
    (hb1 : base (Fin.last (n + 1)) = 0)
    (hb2 : ∀ j : Fin n, base (Fin.castSucc (Fin.castSucc j)) = 0)
    (nodes : Finset (PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) dir))
    (card_gt : d < nodes.card)
    (nodeOf : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) dir → Node)
    (hnodeOf : ∀ a ∈ nodes, nodeOf a ∈ firstNodes)
    (hcoord : Set.InjOn (fun i => algebraMap K F (firstCoord i)) firstNodes)
    (hcardNodes : firstNodes.card = d + 1)
    (chartParam : PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := n + 1) dir →
        (Fin (n + 1) → F) → LargeCliqueCoord (Fin n) → F)
    (hchart : ∀ a ∈ nodes, ∀ x : Fin (n + 1) → F,
      (fun cc : LargeCliqueCoord (LargeCliqueCoord (Fin n)) =>
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
          (PlowDimFixedCoreSection8CarrierVertex.representative
            (K := K) (F := F) (k := n + 1) a.1)).point x ((largeCliqueCoordEquivLast n) cc)) =
        largeCliquePoint (chartParam a x) (algebraMap K F (firstCoord (nodeOf a))))
    (hlocal : ∀ a ∈ nodes, ∀ x : Fin (n + 1) → F,
      MvPolynomial.eval x
        (localPolynomial (PlowDimFixedCoreSection8CarrierVertex.representative
          (K := K) (F := F) (k := n + 1) a.1)) =
        MvPolynomial.eval (chartParam a x) (firstSlicePoly (nodeOf a)))
    (hlocalDeg : ∀ b : Fin (n + 1) → F,
      (coordinateLineRestriction (F := F) (k := n + 1) (Fin.last n) b
        (localPolynomial (indexOfFrameBase (K := K) (F := F) (n := n)
          (sharedBasisFrame (K := K) (F := F) n) base))).natDegree ≤ d)
    (hconsistent : ∀ a ∈ nodes,
      plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := n + 1) localPolynomial
        (PlowDimFixedCoreSection8CarrierVertex.representative
          (K := K) (F := F) (k := n + 1) a.1)
        (indexOfFrameBase (K := K) (F := F) (n := n)
          (sharedBasisFrame (K := K) (F := F) n) base))
    (hpoint : ∀ (b : Fin (n + 1) → F) (a : PlowDimFixedCoreSection8CarrierDirectionFiber
        (K := K) (F := F) (k := n + 1) dir),
      a ∈ nodes →
      ∃ xi : Fin (n + 1) → F,
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
            (indexOfFrameBase (K := K) (F := F) (n := n)
              (sharedBasisFrame (K := K) (F := F) n) base)).point
            (Function.update b (Fin.last n)
              (carrierTransverseCoord (K := K) (F := F) (n := n) dir A c₀ hA a)) =
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
            (PlowDimFixedCoreSection8CarrierVertex.representative
              (K := K) (F := F) (k := n + 1) a.1)).point xi) :
    plowDimFixedCoreSection8PairExplains
      (K := K) (F := F) (k := n + 1) localPolynomial
      (largeCliqueAmbientCandidate (F := F) (Rest := Fin n) (k := n + 1)
        (largeCliqueCoordEquivLast n) firstNodes firstCoord firstSlicePoly)
      (indexOfFrameBase (K := K) (F := F) (n := n) (sharedBasisFrame (K := K) (F := F) n) base) :=
  pairExplains_secondFamily_of_readouts (K := K) (F := F) (Rest := Fin n) (n := n)
    (localPolynomial := localPolynomial) (coordEquiv := largeCliqueCoordEquivLast n)
    (firstNodes := firstNodes) (firstCoord := firstCoord)
    (firstSlicePoly := firstSlicePoly)
    (s' := indexOfFrameBase (K := K) (F := F) (n := n) (sharedBasisFrame (K := K) (F := F) n) base)
    (c := Fin.last n) (d := d) (dir := dir) (A := A) (c₀ := c₀) (hA := hA)
    nodes card_gt nodeOf hnodeOf hcoord hcardNodes
    chartParam hchart hlocal hlocalDeg
    (fun b => hQline_sharedBasis_linearReadouts firstNodes firstCoord firstSlicePoly
      base hb1 hb2 b)
    hconsistent hpoint

end LargeCliqueCarrierFrame

end

end
end PCP.MRLowDegree
