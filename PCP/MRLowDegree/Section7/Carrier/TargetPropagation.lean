import PCP.MRLowDegree.Section7.Propagation.ComponentTarget
import PCP.MRLowDegree.Section7.Lemma73.QuotientPropagation
import PCP.MRLowDegree.Section7.Interpolation.SelectedPolynomial
import PCP.MRLowDegree.Section7.Carrier.Product

/-!
# `TargetPropagationData` from interpolation and consistency at selected cuts

This file builds `TargetPropagationData`, the input of the propagation step in the proof of
Lemma 7.3 of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*,
from interpolation and consistency at selected cuts.  Unlike the full-coordinate agreement
required by the field `CoordinateAgreementData.target_cuts`
(`PCP.MRLowDegree.Section7.Selection.ComponentCandidate`), these inputs require
agreement only at family-vs-cut intersections.

## The fields of `TargetPropagationData`

`SelectedRichTransverseFamilies.TargetPropagationData`
(`PCP.MRLowDegree.Section7.Propagation.ComponentTarget`) has four fields:

* `first_distinct` / `second_distinct`: the selected-family representatives are
  pairwise separated modulo their direction.  When the slice type is the carrier fiber
  `PlowDimFixedCoreSection8CarrierDirectionFiber`, these follow from
  `PlowDimFixedCoreSection8CarrierDirectionFiber.representativeBase_sub_not_mem_direction_of_ne`;
  see `carrier_representativeBase_distinct` below.

* `first_eq_on_selected_cuts` / `second_eq_on_selected_cuts`: agreement of the
  candidate `Q` with the target polynomial only at the family-vs-cut
  intersection coordinate `C.selectedFamilyCoordinate hsup (rep …) q s`, with
  the inner `base` free.  `CoordinateAgreementData.target_cuts` instead
  requires full-coordinate agreement with one selected family.

## Main results

The propagation lemma
`TransverseQuotientChart.eval_eq_on_all_parallel_slices_of_eq_on_selected_affine_cosets`
shows that a polynomial `Q` of degree `≤ 2d` and a target of degree `≤ d` that agree on the
`2d + 1` selected cuts agree everywhere; the cut agreements are what this file supplies.
The interpolating polynomial `Q` agrees with the local family polynomial `firstSlicePoly s`
on the slices of the first family, so the `first_eq_on_selected_cuts` field factors as the composite

  `eval … Q   =   eval … (firstSlicePoly s)   =   eval … (targetPoly v)`,

where the first equality is interpolation (the hypothesis `hQ_first`, which
`exists_largeCliqueInterpolatingPolynomial_agrees_with_selectedFamilies` provides from
`selected_intersection`), and the second equality is the
clique-consistency hypothesis `hfirst_consistent`: the local first-family polynomial
and the target polynomial agree at the single intersection coordinate.

* `targetPropagationData_of_interpolation_and_consistency` assembles a
  `TargetPropagationData` from these pieces, and
  `largeCliquePolynomialExplains_of_interpolation_and_consistency` concludes that `Q`
  explains the target pointwise.
* `lemma73QuotientPropagationData_of_first` / `lemma73QuotientPropagationData_of_second`
  build the weaker one-chart data `Lemma73QuotientPropagationData` in the same way.
* `carrier_representativeBase_distinct` proves the distinctness fields for carrier fibers.
-/

namespace PCP.MRLowDegree
section

noncomputable section

variable {K V Direction Slice Rest : Type*}
variable [Field K] [AddCommGroup V] [Module K V]

namespace SelectedRichTransverseFamilies

/-- **Coordinate of the family-vs-cut intersection** for the first family.

The outer scalar `C.selectedFamilyCoordinate hsup (rep F.first) q s` at which
`first_eq_on_selected_cuts` requires agreement: the coordinate of the codimension-2
intersection of the family member with the target cut. -/
def firstCutCoordinate
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    {S : Submodule K V} (C : TransverseQuotientChart (K := K) (dir F.first) S)
    (hsup : dir F.first ⊔ S = ⊤) (rep : Direction → Slice → V) (q : V) (s : Slice) :
    K :=
  C.selectedFamilyCoordinate hsup (rep F.first) q s

/-- **Coordinate of the family-vs-cut intersection** for the second family. -/
def secondCutCoordinate
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    {S : Submodule K V} (C : TransverseQuotientChart (K := K) (dir F.second) S)
    (hsup : dir F.second ⊔ S = ⊤) (rep : Direction → Slice → V) (q : V) (s : Slice) :
    K :=
  C.selectedFamilyCoordinate hsup (rep F.second) q s

/-! ## Factorization of the `*_eq_on_selected_cuts` fields

The interpolation lemma
`exists_largeCliqueInterpolatingPolynomial_agrees_with_selectedFamilies` gives,
from `selected_intersection`, the agreement of `Q` with the
selected local family polynomials.  Its first- and second-family conclusions appear
as the hypotheses `hQ_first`/`hQ_second` below, stated at the chart-coordinate
level. -/

/-- **First-family selected cut from interpolation and consistency.**

`hQ_first` is the interpolation agreement of `Q` with the local first-family
polynomial `firstSlicePoly s` (true by construction of `Q` from
`selected_intersection`).  `hfirst_consistent` is the clique-consistency hypothesis:
`firstSlicePoly s` and `targetPoly v` agree at the single intersection coordinate
`C.selectedFamilyCoordinate hsup (rep F.first) q s`.  Their composite is the
`first_eq_on_selected_cuts` field. -/
theorem first_eq_on_selected_cuts_of_interpolation_and_consistency
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    {S : Submodule K V} (C : TransverseQuotientChart (K := K) (dir F.first) S)
    (hsup : dir F.first ⊔ S = ⊤) (rep : Direction → Slice → V) (q : V)
    (Q target : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (firstSlicePoly : Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (hQ_first :
      ∀ (s : Slice), s ∈ F.firstSlices →
        ∀ base : LargeCliqueCoord Rest → K,
          MvPolynomial.eval
              (largeCliquePoint base
                (C.selectedFamilyCoordinate hsup (rep F.first) q s)) Q =
            MvPolynomial.eval
              (largeCliquePoint base
                (C.selectedFamilyCoordinate hsup (rep F.first) q s)) (firstSlicePoly s))
    (hfirst_consistent :
      ∀ (s : Slice), s ∈ F.firstSlices →
        ∀ base : LargeCliqueCoord Rest → K,
          MvPolynomial.eval
              (largeCliquePoint base
                (C.selectedFamilyCoordinate hsup (rep F.first) q s)) (firstSlicePoly s) =
            MvPolynomial.eval
              (largeCliquePoint base
                (C.selectedFamilyCoordinate hsup (rep F.first) q s)) target) :
    ∀ (s : Slice), s ∈ F.firstSlices →
      ∀ base : LargeCliqueCoord Rest → K,
        MvPolynomial.eval
            (largeCliquePoint base
              (C.selectedFamilyCoordinate hsup (rep F.first) q s)) Q =
          MvPolynomial.eval
            (largeCliquePoint base
              (C.selectedFamilyCoordinate hsup (rep F.first) q s)) target := by
  intro s hs base
  exact (hQ_first s hs base).trans (hfirst_consistent s hs base)

/-- **Second-family selected cut from interpolation and consistency.**  The analogue of
`first_eq_on_selected_cuts_of_interpolation_and_consistency` for the second family. -/
theorem second_eq_on_selected_cuts_of_interpolation_and_consistency
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    {S : Submodule K V} (C : TransverseQuotientChart (K := K) (dir F.second) S)
    (hsup : dir F.second ⊔ S = ⊤) (rep : Direction → Slice → V) (q : V)
    (Q target : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (secondSlicePoly : Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (hQ_second :
      ∀ (s : Slice), s ∈ F.secondSlices →
        ∀ base : LargeCliqueCoord Rest → K,
          MvPolynomial.eval
              (largeCliquePoint base
                (C.selectedFamilyCoordinate hsup (rep F.second) q s)) Q =
            MvPolynomial.eval
              (largeCliquePoint base
                (C.selectedFamilyCoordinate hsup (rep F.second) q s)) (secondSlicePoly s))
    (hsecond_consistent :
      ∀ (s : Slice), s ∈ F.secondSlices →
        ∀ base : LargeCliqueCoord Rest → K,
          MvPolynomial.eval
              (largeCliquePoint base
                (C.selectedFamilyCoordinate hsup (rep F.second) q s)) (secondSlicePoly s) =
            MvPolynomial.eval
              (largeCliquePoint base
                (C.selectedFamilyCoordinate hsup (rep F.second) q s)) target) :
    ∀ (s : Slice), s ∈ F.secondSlices →
      ∀ base : LargeCliqueCoord Rest → K,
        MvPolynomial.eval
            (largeCliquePoint base
              (C.selectedFamilyCoordinate hsup (rep F.second) q s)) Q =
          MvPolynomial.eval
            (largeCliquePoint base
              (C.selectedFamilyCoordinate hsup (rep F.second) q s)) target := by
  intro s hs base
  exact (hQ_second s hs base).trans (hsecond_consistent s hs base)

/-! ## Assembling `TargetPropagationData` -/

/-- A `TargetPropagationData` for `Q`/`target`, built from:

* the distinctness hypotheses `hfirst_distinct`/`hsecond_distinct`;
* the interpolation agreements `hQ_first`/`hsecond_Q` (true by construction
  of `Q` from `selected_intersection`);
* the clique-consistency hypotheses `hfirst_consistent`/`hsecond_consistent` (agreement
  of the local family polynomial with the target at the intersection coordinate
  only).

The consistency hypotheses are stated only at the `selectedFamilyCoordinate`, not at a free
outer scalar; agreement of a family polynomial with the target at every outer scalar would be
a much stronger requirement, false in general. -/
def targetPropagationData_of_interpolation_and_consistency
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    (S : Submodule K V) (rep : Direction → Slice → V) (q : V)
    (Q target : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (firstSlicePoly secondSlicePoly :
      Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (hfirst_distinct :
      ∀ ⦃s t : Slice⦄, s ∈ F.firstSlices → t ∈ F.firstSlices → s ≠ t →
        rep F.first s - rep F.first t ∉ dir F.first)
    (hsecond_distinct :
      ∀ ⦃s t : Slice⦄, s ∈ F.secondSlices → t ∈ F.secondSlices → s ≠ t →
        rep F.second s - rep F.second t ∉ dir F.second)
    (hQ_first :
      ∀ (C : TransverseQuotientChart (K := K) (dir F.first) S)
        (hsup : dir F.first ⊔ S = ⊤),
        ∀ (s : Slice), s ∈ F.firstSlices →
          ∀ base : LargeCliqueCoord Rest → K,
            MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.first) q s)) Q =
              MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.first) q s)) (firstSlicePoly s))
    (hsecond_Q :
      ∀ (C : TransverseQuotientChart (K := K) (dir F.second) S)
        (hsup : dir F.second ⊔ S = ⊤),
        ∀ (s : Slice), s ∈ F.secondSlices →
          ∀ base : LargeCliqueCoord Rest → K,
            MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.second) q s)) Q =
              MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.second) q s)) (secondSlicePoly s))
    (hfirst_consistent :
      ∀ (C : TransverseQuotientChart (K := K) (dir F.first) S)
        (hsup : dir F.first ⊔ S = ⊤),
        ∀ (s : Slice), s ∈ F.firstSlices →
          ∀ base : LargeCliqueCoord Rest → K,
            MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.first) q s)) (firstSlicePoly s) =
              MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.first) q s)) target)
    (hsecond_consistent :
      ∀ (C : TransverseQuotientChart (K := K) (dir F.second) S)
        (hsup : dir F.second ⊔ S = ⊤),
        ∀ (s : Slice), s ∈ F.secondSlices →
          ∀ base : LargeCliqueCoord Rest → K,
            MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.second) q s)) (secondSlicePoly s) =
              MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.second) q s)) target) :
    TargetPropagationData
      (K := K) (V := V) (Rest := Rest) F S rep q Q target where
  first_distinct := hfirst_distinct
  second_distinct := hsecond_distinct
  first_eq_on_selected_cuts := by
    intro C hsup s hs base
    exact first_eq_on_selected_cuts_of_interpolation_and_consistency
      F C hsup rep q Q target firstSlicePoly
      (hQ_first C hsup) (hfirst_consistent C hsup) s hs base
  second_eq_on_selected_cuts := by
    intro C hsup s hs base
    exact second_eq_on_selected_cuts_of_interpolation_and_consistency
      F C hsup rep q Q target secondSlicePoly
      (hsecond_Q C hsup) (hsecond_consistent C hsup) s hs base

/-! ## Pointwise explanation from the assembled data -/

/-- **`largeCliquePolynomialExplains` from interpolation and cut consistency.**

The candidate `Q` explains `target` pointwise, given only the interpolation agreements and
the consistency at intersection coordinates.  The proof applies
`TargetPropagationData.largeCliquePolynomialExplains` to
`targetPropagationData_of_interpolation_and_consistency`. -/
theorem largeCliquePolynomialExplains_of_interpolation_and_consistency
    [FiniteDimensional K V]
    [DecidableEq Direction] [DecidableEq Slice]
    [DecidableEq Rest] [Fintype K] [DecidableEq K]
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    (S : Submodule K V) (rep : Direction → Slice → V) (q : V)
    (Q target : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (firstSlicePoly secondSlicePoly :
      Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (hdir_codim : ∀ D : Direction, Module.finrank K (V ⧸ dir D) = 1)
    (hS : Module.finrank K (V ⧸ S) = 1)
    (hQdeg : Q.totalDegree ≤ 2 * d)
    (htarget_deg : target.totalDegree ≤ d)
    (hfirst_distinct :
      ∀ ⦃s t : Slice⦄, s ∈ F.firstSlices → t ∈ F.firstSlices → s ≠ t →
        rep F.first s - rep F.first t ∉ dir F.first)
    (hsecond_distinct :
      ∀ ⦃s t : Slice⦄, s ∈ F.secondSlices → t ∈ F.secondSlices → s ≠ t →
        rep F.second s - rep F.second t ∉ dir F.second)
    (hQ_first :
      ∀ (C : TransverseQuotientChart (K := K) (dir F.first) S)
        (hsup : dir F.first ⊔ S = ⊤),
        ∀ (s : Slice), s ∈ F.firstSlices →
          ∀ base : LargeCliqueCoord Rest → K,
            MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.first) q s)) Q =
              MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.first) q s)) (firstSlicePoly s))
    (hsecond_Q :
      ∀ (C : TransverseQuotientChart (K := K) (dir F.second) S)
        (hsup : dir F.second ⊔ S = ⊤),
        ∀ (s : Slice), s ∈ F.secondSlices →
          ∀ base : LargeCliqueCoord Rest → K,
            MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.second) q s)) Q =
              MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.second) q s)) (secondSlicePoly s))
    (hfirst_consistent :
      ∀ (C : TransverseQuotientChart (K := K) (dir F.first) S)
        (hsup : dir F.first ⊔ S = ⊤),
        ∀ (s : Slice), s ∈ F.firstSlices →
          ∀ base : LargeCliqueCoord Rest → K,
            MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.first) q s)) (firstSlicePoly s) =
              MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.first) q s)) target)
    (hsecond_consistent :
      ∀ (C : TransverseQuotientChart (K := K) (dir F.second) S)
        (hsup : dir F.second ⊔ S = ⊤),
        ∀ (s : Slice), s ∈ F.secondSlices →
          ∀ base : LargeCliqueCoord Rest → K,
            MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.second) q s)) (secondSlicePoly s) =
              MvPolynomial.eval
                (largeCliquePoint base
                  (C.selectedFamilyCoordinate hsup (rep F.second) q s)) target) :
    ∀ point : LargeCliqueCoord (LargeCliqueCoord Rest) → K,
      MvPolynomial.eval point Q = MvPolynomial.eval point target :=
  (targetPropagationData_of_interpolation_and_consistency
      F S rep q Q target firstSlicePoly secondSlicePoly
      hfirst_distinct hsecond_distinct
      hQ_first hsecond_Q hfirst_consistent hsecond_consistent).largeCliquePolynomialExplains
    hdir_codim hS hQdeg htarget_deg

/-! ## Propagation data for one chosen chart

`Lemma73QuotientPropagationData` (`PCP.MRLowDegree.Section7.Lemma73.QuotientPropagation`)
is a weaker alternative: its field `chosen_target_cuts` is a disjunction over a single chosen
`TransverseQuotientChart` of the first or second family, whereas `TargetPropagationData`
quantifies over all charts.  The two definitions below build it from one chosen chart and
the same composite of interpolation and consistency at intersection coordinates. -/

/-- **Second-family inner cut from interpolation and consistency.**

The analogue of `first_eq_on_selected_cuts_of_interpolation_and_consistency` in the
inner large-clique coordinate shape used by the second disjunct of
`Lemma73QuotientPropagationData.chosen_target_cuts`: the second-family selected
coordinate fixes the inner axis (`largeCliquePoint (largeCliquePoint rest
(selCoord s)) outer`), with `rest` and `outer` free. -/
theorem second_eq_on_inner_cuts_of_interpolation_and_consistency
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    {S : Submodule K V} (C : TransverseQuotientChart (K := K) (dir F.second) S)
    (hsup : dir F.second ⊔ S = ⊤) (rep : Direction → Slice → V) (q : V)
    (Q target : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (secondSlicePoly : Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (hQ_second :
      ∀ (s : Slice), s ∈ F.secondSlices →
        ∀ (rest : Rest → K) (outer : K),
          MvPolynomial.eval
              (largeCliquePoint (largeCliquePoint rest
                (C.selectedFamilyCoordinate hsup (rep F.second) q s)) outer) Q =
            MvPolynomial.eval
              (largeCliquePoint (largeCliquePoint rest
                (C.selectedFamilyCoordinate hsup (rep F.second) q s)) outer) (secondSlicePoly s))
    (hsecond_consistent :
      ∀ (s : Slice), s ∈ F.secondSlices →
        ∀ (rest : Rest → K) (outer : K),
          MvPolynomial.eval
              (largeCliquePoint (largeCliquePoint rest
                (C.selectedFamilyCoordinate hsup (rep F.second) q s)) outer) (secondSlicePoly s) =
            MvPolynomial.eval
              (largeCliquePoint (largeCliquePoint rest
                (C.selectedFamilyCoordinate hsup (rep F.second) q s)) outer) target) :
    ∀ (s : Slice), s ∈ F.secondSlices →
      ∀ (rest : Rest → K) (outer : K),
        MvPolynomial.eval
            (largeCliquePoint (largeCliquePoint rest
              (C.selectedFamilyCoordinate hsup (rep F.second) q s)) outer) Q =
          MvPolynomial.eval
            (largeCliquePoint (largeCliquePoint rest
              (C.selectedFamilyCoordinate hsup (rep F.second) q s)) outer) target := by
  intro s hs rest outer
  exact (hQ_second s hs rest outer).trans (hsecond_consistent s hs rest outer)

/-- **One-chart propagation data from the first family.**

A `Lemma73QuotientPropagationData` whose `chosen_target_cuts` is proved by its first
disjunct, for a single chosen first-family chart `C`, from interpolation `hQ_first` and
consistency at intersection coordinates `hfirst_consistent`. -/
def lemma73QuotientPropagationData_of_first
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    (S : Submodule K V) (rep : Direction → Slice → V) (q : V)
    (Q target : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (firstSlicePoly : Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (hfirst_distinct :
      ∀ ⦃s t : Slice⦄, s ∈ F.firstSlices → t ∈ F.firstSlices → s ≠ t →
        rep F.first s - rep F.first t ∉ dir F.first)
    (hsecond_distinct :
      ∀ ⦃s t : Slice⦄, s ∈ F.secondSlices → t ∈ F.secondSlices → s ≠ t →
        rep F.second s - rep F.second t ∉ dir F.second)
    (C : TransverseQuotientChart (K := K) (dir F.first) S)
    (hsup : dir F.first ⊔ S = ⊤)
    (hQ_first :
      ∀ (s : Slice), s ∈ F.firstSlices →
        ∀ base : LargeCliqueCoord Rest → K,
          MvPolynomial.eval
              (largeCliquePoint base
                (C.selectedFamilyCoordinate hsup (rep F.first) q s)) Q =
            MvPolynomial.eval
              (largeCliquePoint base
                (C.selectedFamilyCoordinate hsup (rep F.first) q s)) (firstSlicePoly s))
    (hfirst_consistent :
      ∀ (s : Slice), s ∈ F.firstSlices →
        ∀ base : LargeCliqueCoord Rest → K,
          MvPolynomial.eval
              (largeCliquePoint base
                (C.selectedFamilyCoordinate hsup (rep F.first) q s)) (firstSlicePoly s) =
            MvPolynomial.eval
              (largeCliquePoint base
                (C.selectedFamilyCoordinate hsup (rep F.first) q s)) target) :
    Lemma73QuotientPropagationData
      (K := K) (V := V) (Rest := Rest) F rep S q Q target where
  first_distinct := hfirst_distinct
  second_distinct := hsecond_distinct
  chosen_target_cuts :=
    Or.inl ⟨C, hsup,
      first_eq_on_selected_cuts_of_interpolation_and_consistency
        F C hsup rep q Q target firstSlicePoly hQ_first hfirst_consistent⟩

/-- **One-chart propagation data from the second family.**  The analogue of
`lemma73QuotientPropagationData_of_first`, proving the second disjunct of
`chosen_target_cuts` by `second_eq_on_inner_cuts_of_interpolation_and_consistency`. -/
def lemma73QuotientPropagationData_of_second
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    (S : Submodule K V) (rep : Direction → Slice → V) (q : V)
    (Q target : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (secondSlicePoly : Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (hfirst_distinct :
      ∀ ⦃s t : Slice⦄, s ∈ F.firstSlices → t ∈ F.firstSlices → s ≠ t →
        rep F.first s - rep F.first t ∉ dir F.first)
    (hsecond_distinct :
      ∀ ⦃s t : Slice⦄, s ∈ F.secondSlices → t ∈ F.secondSlices → s ≠ t →
        rep F.second s - rep F.second t ∉ dir F.second)
    (C : TransverseQuotientChart (K := K) (dir F.second) S)
    (hsup : dir F.second ⊔ S = ⊤)
    (hQ_second :
      ∀ (s : Slice), s ∈ F.secondSlices →
        ∀ (rest : Rest → K) (outer : K),
          MvPolynomial.eval
              (largeCliquePoint (largeCliquePoint rest
                (C.selectedFamilyCoordinate hsup (rep F.second) q s)) outer) Q =
            MvPolynomial.eval
              (largeCliquePoint (largeCliquePoint rest
                (C.selectedFamilyCoordinate hsup (rep F.second) q s)) outer) (secondSlicePoly s))
    (hsecond_consistent :
      ∀ (s : Slice), s ∈ F.secondSlices →
        ∀ (rest : Rest → K) (outer : K),
          MvPolynomial.eval
              (largeCliquePoint (largeCliquePoint rest
                (C.selectedFamilyCoordinate hsup (rep F.second) q s)) outer) (secondSlicePoly s) =
            MvPolynomial.eval
              (largeCliquePoint (largeCliquePoint rest
                (C.selectedFamilyCoordinate hsup (rep F.second) q s)) outer) target) :
    Lemma73QuotientPropagationData
      (K := K) (V := V) (Rest := Rest) F rep S q Q target where
  first_distinct := hfirst_distinct
  second_distinct := hsecond_distinct
  chosen_target_cuts :=
    Or.inr ⟨C, hsup,
      second_eq_on_inner_cuts_of_interpolation_and_consistency
        F C hsup rep q Q target secondSlicePoly hQ_second hsecond_consistent⟩

end SelectedRichTransverseFamilies

/-! ## The distinctness fields for carrier fibers

When the slice type is the carrier fiber `PlowDimFixedCoreSection8CarrierDirectionFiber` and
`rep` is `representativeBase`, the `*_distinct` fields hold unconditionally: distinct carrier
slices in the same direction fiber have representative bases separated modulo that direction
(`representativeBase_sub_not_mem_direction_of_ne`).  The following corollary states this in
the distinctness shape used above, for a single fixed carrier direction. -/

open DHK
open PlowDimFixedCoreSection8CarrierDirectionFiber in
/-- **Distinctness for carrier fibers.**  For the carrier fiber over a fixed direction `d`,
with `rep := representativeBase`, the distinctness hypothesis of
`targetPropagationData_of_interpolation_and_consistency` holds on every finite slice family;
it is `representativeBase_sub_not_mem_direction_of_ne`. -/
theorem carrier_representativeBase_distinct
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] {k : ℕ}
    (d : RepresentedHyperplaneDirection K F k)
    (T : Finset (PlowDimFixedCoreSection8CarrierDirectionFiber
      (K := K) (F := F) (k := k) d)) :
    ∀ ⦃s t : PlowDimFixedCoreSection8CarrierDirectionFiber
        (K := K) (F := F) (k := k) d⦄,
      s ∈ T → t ∈ T → s ≠ t →
        representativeBase (K := K) (F := F) (k := k) d s -
            representativeBase (K := K) (F := F) (k := k) d t ∉
          RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) d := by
  intro s t _hs _ht hne
  exact representativeBase_sub_not_mem_direction_of_ne (K := K) (F := F) (k := k) d hne

end

end
end PCP.MRLowDegree
