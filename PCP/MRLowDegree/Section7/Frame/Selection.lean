import PCP.MRLowDegree.Section7.ListDecoding.GeometryHelpers
import PCP.MRLowDegree.Section7.Selection.Averaging

/-!
# Degree transfer, coordinate injectivity and Schwartz–Zippel reductions for §7.3

This file collects supporting lemmas for §7.3 (Lemma 7.3) of Moshkovitz–Raz,
*Sub-constant error low degree test of almost-linear size*, used by
`PCP.MRLowDegree.Section7.Lemma73.Basic` and
`PCP.MRLowDegree.Section7.Lemma73.QuotientPropagation`:

* degree transfer for a polynomial pulled back through a coordinate map
  (`MvPolynomial.rename`), and injectivity of node coordinates on a selected finset;
* Schwartz–Zippel consequences: two degree-`≤ d` polynomials that agree along a
  coordinate line at more than `d` distinct values agree at every value of that line
  (variants along the outer and the inner coordinate of a two-axis polynomial);
* the conversion of an event probability `> n/|Ω|` into an agreement set of more than
  `n` points;
* `cliqueCoordinateAgreementModel_of_renamed_data`, which builds a
  `CliqueCoordinateAgreementModel` from renamed source polynomials.

The Schwartz–Zippel lemmas are stated for the same transverse coordinate on both sides.
The fields `hsel` and `hcut` of `CliqueCoordinateAgreementModel` compare evaluations at
different coordinates, so deriving them needs the additional geometry of §7.3.
-/

namespace PCP.MRLowDegree
section



noncomputable section

open scoped BigOperators
open Probability

variable {K Base Rest Slice : Type*}
variable [Field K] [Fintype K] [DecidableEq K]

/-! ## Degree transfer through a coordinate pullback

A per-slice oracle polynomial is obtained by pulling back the local decoder
through the slice chart (`sliceEquiv`), which on the polynomial side is an
`MvPolynomial.rename` along an equivalence of coordinate index types. Renaming
along any map does not increase total degree, and along an equivalence it preserves
it. These transfer the degree bound `≤ d` to the pulled-back slice polynomial. -/

omit [Fintype K] [DecidableEq K] in
/--
**Degree transfer under coordinate rename.**

Renaming the coordinate index of a multivariate polynomial along any map does
not increase its total degree, so a degree bound `≤ d` is inherited by the
pulled-back slice polynomial (in §7.3: each `A(sᵢ)` has degree `≤ d`, and so does its
slice chart pullback).
-/
theorem totalDegree_rename_le_of_totalDegree_le
    {σ τ : Type*} (f : σ → τ) (P : MvPolynomial σ K) {d : ℕ}
    (hP : P.totalDegree ≤ d) :
    (MvPolynomial.rename f P).totalDegree ≤ d :=
  (MvPolynomial.totalDegree_rename_le f P).trans hP

omit [Fintype K] [DecidableEq K] in
/--
**Degree transfer under a coordinate equivalence.**

A degree bound `≤ d` is inherited by the rename along an equivalence; the proof uses
that renaming along an equivalence preserves total degree exactly
(`MvPolynomial.totalDegree_renameEquiv`). -/
theorem totalDegree_renameEquiv_le_of_totalDegree_le
    {σ τ : Type*} (e : σ ≃ τ) (P : MvPolynomial σ K) {d : ℕ}
    (hP : P.totalDegree ≤ d) :
    (MvPolynomial.rename e P).totalDegree ≤ d := by
  have heq : (MvPolynomial.rename (e : σ → τ) P).totalDegree = P.totalDegree :=
    MvPolynomial.totalDegree_renameEquiv e P
  rw [heq]
  exact hP

/-! ## Node-coordinate injectivity

The frame supplies a scalar coordinate `cᵢ ∈ F` to each sampled hyperslice
`sᵢ`. Distinct hyperslices receive distinct scalars: the
coordinate map is the composition of the slice-to-hyperplane embedding with an
injective field-coordinate readout, so its injectivity on the
selected finset reduces to injectivity of that readout. -/

omit [Field K] [Fintype K] [DecidableEq K] in
/--
**Node-coordinate injectivity from a globally injective coordinate map.**

If the transverse coordinate map `coord : Slice → K` is injective, then it is
injective on any finset of slices; this gives the fields `first_coord_inj` /
`second_coord_inj` of `CliqueCoordinateAgreementModel`. -/
theorem injOn_of_injective {coord : Slice → K} (hcoord : Function.Injective coord)
    (T : Finset Slice) :
    Set.InjOn coord (T : Set Slice) :=
  hcoord.injOn

omit [Field K] [Fintype K] [DecidableEq K] in
/--
**Node-coordinate injectivity from an injective composite.**

The frame coordinate is typically `coord = readout ∘ embed` where `embed` maps a
slice to its hyperplane and `readout` extracts the transverse scalar.  If both
are injective on the relevant set, the composite is injective there, giving the
model's coordinate-injectivity field. -/
theorem injOn_comp_of_injOn {α : Type*} {embed : Slice → α} {readout : α → K}
    (T : Finset Slice)
    (hembed : Set.InjOn embed (T : Set Slice))
    (hreadout : Set.InjOn readout (embed '' (T : Set Slice))) :
    Set.InjOn (readout ∘ embed) (T : Set Slice) :=
  hreadout.comp hembed (Set.mapsTo_image embed _)

/-! ## Schwartz–Zippel reductions

The two Schwartz–Zippel fields of the §7.3 model both have the shape "two
`LargeCliqueCoord`-evaluations agree for all transverse values". Each follows from
`mvPolynomial_eval_largeCliquePoint_eq_of_totalDegree_le_of_agree_on_finset`
given degree bounds and agreement on a finite set of size `> d`. The
lemmas below state that reduction in the shapes of the fields, so the geometric
argument only has to produce the finite agreement set.

### `hsel`: selected-family intersection agreement

The field asks, for fixed `firstSlicePoly i`, `secondSlicePoly j` and any base
point `rest`, that
`eval (largeCliquePoint rest (secondCoord j)) (firstSlicePoly i)` equals
`eval (largeCliquePoint rest (firstCoord i)) (secondSlicePoly j)`.

This is not a transverse-line agreement of one polynomial pair: the two
sides evaluate different polynomials at different transverse coordinates, so a
coordinate-compatibility argument is needed before the same-coordinate agreement lemma
below applies. -/

/--
**Same-coordinate Schwartz–Zippel agreement for two slice polynomials.**

Let `P, Q` have total degree `≤ d` and fix the base point `base`. If
`eval (largeCliquePoint base t) P = eval (largeCliquePoint base t) Q` for every `t` in a
set `S` with `d < |S|`, then the equality holds for every `t`. This compares the two
polynomials at the same transverse parameter; it is not the field `hsel`, which compares
them at the parameters `secondCoord j` and `firstCoord i`. -/
theorem selected_intersection_agreement_of_finset_agreement
    {P Q : MvPolynomial (LargeCliqueCoord Base) K} {d : ℕ} {base : Base → K}
    {S : Finset K} [DecidableEq Base]
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d) (hcard : d < S.card)
    (hagree :
      ∀ t : K, t ∈ S →
        MvPolynomial.eval (largeCliquePoint base t) P =
          MvPolynomial.eval (largeCliquePoint base t) Q) :
    ∀ t : K,
      MvPolynomial.eval (largeCliquePoint base t) P =
        MvPolynomial.eval (largeCliquePoint base t) Q :=
  mvPolynomial_eval_largeCliquePoint_eq_of_totalDegree_le_of_agree_on_finset
    hP hQ hcard hagree

/--
**Schwartz–Zippel agreement along the outer coordinate of two target-shaped
polynomials.**

For `P, Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K` of total degree
`≤ d`, agreement at `largeCliquePoint (largeCliquePoint rest u) outer` for all `outer` in a
set of more than `d` values implies agreement for every `outer`. This is Schwartz–Zippel on
the outer transverse coordinate, with `Base := LargeCliqueCoord Rest` and
`base := largeCliquePoint rest u`.

In §7.3 it is applied to the field `hcut`, which compares the interpolated target
`targetPoly v` with a slice polynomial along the slice's transverse line, once both are
written in common coordinates and the intersection count supplies the agreement set. -/
theorem target_cut_outer_agreement_of_finset_agreement
    {P Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K} {d : ℕ}
    {rest : Rest → K} {u : K} {S : Finset K} [DecidableEq Rest]
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d) (hcard : d < S.card)
    (hagree :
      ∀ outer : K, outer ∈ S →
        MvPolynomial.eval (largeCliquePoint (largeCliquePoint rest u) outer) P =
          MvPolynomial.eval (largeCliquePoint (largeCliquePoint rest u) outer) Q) :
    ∀ outer : K,
      MvPolynomial.eval (largeCliquePoint (largeCliquePoint rest u) outer) P =
        MvPolynomial.eval (largeCliquePoint (largeCliquePoint rest u) outer) Q :=
  mvPolynomial_eval_largeCliquePoint_eq_of_totalDegree_le_of_agree_on_finset
    (Base := LargeCliqueCoord Rest) (base := largeCliquePoint rest u)
    hP hQ hcard hagree

/--
**Schwartz–Zippel agreement along the inner transverse coordinate of the target.**

The inner-axis version of `target_cut_outer_agreement_of_finset_agreement`: evaluate at
`largeCliquePoint (largeCliquePoint rest inner) c`, varying `inner` with the outer
coordinate fixed to `c`. Agreement at more than `d` values of `inner` implies agreement at
all of them. This is the relevant line when the cut runs through `firstCoord i`.

The proof applies Schwartz–Zippel to the inner line-restriction polynomials, using
`eval_largeCliqueInnerLineRestrictionPolynomial` and the inner-restriction degree
bound. -/
theorem target_cut_inner_agreement_of_finset_agreement
    {P Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K} {d : ℕ}
    {rest : Rest → K} {c : K} {S : Finset K} [DecidableEq Rest]
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d) (hcard : d < S.card)
    (hagree :
      ∀ inner : K, inner ∈ S →
        MvPolynomial.eval (largeCliquePoint (largeCliquePoint rest inner) c) P =
          MvPolynomial.eval (largeCliquePoint (largeCliquePoint rest inner) c) Q) :
    ∀ inner : K,
      MvPolynomial.eval (largeCliquePoint (largeCliquePoint rest inner) c) P =
        MvPolynomial.eval (largeCliquePoint (largeCliquePoint rest inner) c) Q := by
  classical
  -- Restrict both polynomials to the inner-coordinate line through `(rest, c)`.
  have hPdeg :
      (largeCliqueInnerLineRestrictionPolynomial rest c P).natDegree ≤ d :=
    (largeCliqueInnerLineRestrictionPolynomial_natDegree_le_totalDegree rest c P).trans hP
  have hQdeg :
      (largeCliqueInnerLineRestrictionPolynomial rest c Q).natDegree ≤ d :=
    (largeCliqueInnerLineRestrictionPolynomial_natDegree_le_totalDegree rest c Q).trans hQ
  have hagree' :
      ∀ t : K, t ∈ S →
        Polynomial.eval t (largeCliqueInnerLineRestrictionPolynomial rest c P) =
          Polynomial.eval t (largeCliqueInnerLineRestrictionPolynomial rest c Q) := by
    intro t ht
    rw [eval_largeCliqueInnerLineRestrictionPolynomial,
      eval_largeCliqueInnerLineRestrictionPolynomial]
    exact hagree t ht
  have hfull :=
    polynomial_eval_eq_of_natDegree_le_of_eq_on_finset
      (p := largeCliqueInnerLineRestrictionPolynomial rest c P)
      (q := largeCliqueInnerLineRestrictionPolynomial rest c Q)
      (S := S) (d := d) hPdeg hQdeg hcard hagree'
  intro inner
  have := hfull inner
  rwa [eval_largeCliqueInnerLineRestrictionPolynomial,
    eval_largeCliqueInnerLineRestrictionPolynomial] at this

/-! ## From the §7.3 density to a Schwartz–Zippel point count

Schwartz–Zippel needs a finite agreement set of size `> d`. In §7.3 that count is
the intersection cardinality `> 2d/|F|` against `2d + 1` sampled hyperslices.
The lemma below converts a density `> n/|Ω|` into the count `n < |agreement set|` used by
the reductions above, specialising `card_lt_filter_card_of_card_div_lt_eventProb`. -/

/--
**Density gives a Schwartz–Zippel point count.**

If the event `E` has probability greater than `n / |Ω|`, then `eventFinset E` has more
than `n` elements, the hypothesis `d < S.card` of the reductions above with `d = n`. -/
theorem szPointCount_of_eventProb_gt
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (E : Ω → Prop) {n : ℕ}
    (hprob : (n : ℝ) / (Fintype.card Ω : ℝ) < eventProb E) :
    n < (eventFinset E).card :=
  card_lt_filter_card_of_card_div_lt_eventProb (Ω := Ω) E hprob

/-! ## Building the clique-coordinate model from renamed polynomials

A constructor for the §7.3 clique model when the per-slice oracle
polynomials are renames of degree-`≤ d` local decoders through coordinate maps (the
slice-chart pullback). The slice degree fields follow from the source bounds via
`totalDegree_rename_le_of_totalDegree_le`, so the caller gives the source polynomials,
their degree bounds, the injective coordinate maps, the target degree bound and the two
Schwartz–Zippel agreement facts. Otherwise it is `cliqueCoordinateAgreementModel_of_data`
with `firstSlicePoly := rename fρ ∘ firstSrc` and `secondSlicePoly := rename sρ ∘ secondSrc`.
-/

variable {V Direction : Type*} [AddCommGroup V] [Module K V]

/--
**The §7.3 clique-coordinate model from renamed polynomials.**

Given source decoders `firstSrc i`, `secondSrc j : MvPolynomial σ K` of total
degree `≤ d`, rename maps `fρ`, `sρ : σ → LargeCliqueCoord Rest` (the slice-chart
pullbacks), injective frame coordinates, a target degree bound, and the two
Schwartz–Zippel agreement facts `hsel`, `hcut` for the renamed polynomials, this is the
`CliqueCoordinateAgreementModel` with slice polynomials `rename fρ (firstSrc i)` and
`rename sρ (secondSrc j)`; the slice degree fields come from
`totalDegree_rename_le_of_totalDegree_le`. -/
def cliqueCoordinateAgreementModel_of_renamed_data
    {σ : Type*}
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    {F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d)}
    {targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K}
    {Consistent : Direction × Slice → Direction × Slice → Prop}
    (firstCoord secondCoord : Slice → K)
    (firstSrc secondSrc : Slice → MvPolynomial σ K)
    (fρ sρ : σ → LargeCliqueCoord Rest)
    (hfsrc : ∀ i : Slice, i ∈ F.firstSlices → (firstSrc i).totalDegree ≤ d)
    (hssrc : ∀ j : Slice, j ∈ F.secondSlices → (secondSrc j).totalDegree ≤ d)
    (hfc : Set.InjOn firstCoord F.firstSlices)
    (hsc : Set.InjOn secondCoord F.secondSlices)
    (htd : ∀ v : Direction × Slice, v ∈ U → (targetPoly v).totalDegree ≤ d)
    (hsel :
      ∀ (i : Slice), i ∈ F.firstSlices →
        ∀ (j : Slice), j ∈ F.secondSlices →
          Consistent (F.first, i) (F.second, j) →
            ∀ rest : Rest → K,
              MvPolynomial.eval (largeCliquePoint rest (secondCoord j))
                  (MvPolynomial.rename fρ (firstSrc i)) =
                MvPolynomial.eval (largeCliquePoint rest (firstCoord i))
                  (MvPolynomial.rename sρ (secondSrc j)))
    (hcut :
      ∀ v : Direction × Slice, v ∈ U →
        (∀ u : Direction × Slice, u ∈ U → u ≠ v → Consistent u v) →
          (∀ (i : Slice), i ∈ F.firstSlices →
            ∀ (rest : Rest → K) (inner : K),
              MvPolynomial.eval (largeCliquePoint rest inner)
                  (MvPolynomial.rename fρ (firstSrc i)) =
                MvPolynomial.eval
                  (largeCliquePoint (largeCliquePoint rest inner) (firstCoord i))
                  (targetPoly v)) ∨
          (∀ (j : Slice), j ∈ F.secondSlices →
            ∀ (rest : Rest → K) (outer : K),
              MvPolynomial.eval (largeCliquePoint rest outer)
                  (MvPolynomial.rename sρ (secondSrc j)) =
                MvPolynomial.eval
                  (largeCliquePoint (largeCliquePoint rest (secondCoord j)) outer)
                  (targetPoly v))) :
    SelectedRichTransverseFamilies.CliqueCoordinateAgreementModel
      (K := K) (V := V) (Rest := Rest) F targetPoly Consistent :=
  SelectedRichTransverseFamilies.cliqueCoordinateAgreementModel_of_data
    (F := F) (targetPoly := targetPoly)
    (firstCoord := firstCoord) (secondCoord := secondCoord)
    (firstSlicePoly := fun i => MvPolynomial.rename fρ (firstSrc i))
    (secondSlicePoly := fun j => MvPolynomial.rename sρ (secondSrc j))
    (hfc := hfc) (hsc := hsc)
    (hfd := fun i hi =>
      totalDegree_rename_le_of_totalDegree_le fρ (firstSrc i) (hfsrc i hi))
    (hsd := fun j hj =>
      totalDegree_rename_le_of_totalDegree_le sρ (secondSrc j) (hssrc j hj))
    (htd := htd) (hsel := hsel) (hcut := hcut)

end

end
end PCP.MRLowDegree
