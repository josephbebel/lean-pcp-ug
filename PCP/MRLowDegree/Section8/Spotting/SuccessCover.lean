import PCP.MRLowDegree.Section8.Spotting.DistinctNonedge
import PCP.MRLowDegree.Section8.Spotting.PointConstruction

/-!
# Section 8 spotting success-cover constructors

This file proves the reductions behind the `success_cover` field of
`Section8.DistinctNonedge.SpottingGeometry`, in Section 8 of Moshkovitz–Raz (MR),
*Sub-constant error low degree test of almost-linear size*.

The cover statement is the per-fiber disjunction
`Section8.DistinctNonedge.fiberCover`: every successful pair fiber is
either in the chart-tangent bad case (`fiberBadGeometry`) or the chosen
spotting point zeros the chart discrepancy polynomial.

Because `eval a (discrepancyPolynomial localPolynomial) =
leftLocalValue localPolynomial a - rightLocalValue localPolynomial a`
(`PlowDimFixedCoreSection8IntersectionChart.eval_discrepancyPolynomial`), the
"discrepancy vanishes at the spotted point" case is *exactly* "the two
restricted local views agree at the spotted chart coordinate".  This file proves:

* `fiberCover_of_eval_zero` / `fiberCover_of_localValue_agree`: the cover
  reduction: any spotting point that zeroes the discrepancy (equivalently, makes
  the two local views agree) on every successful non-bad fiber gives the cover.
* `fiberCover_of_consistent`: the cover holds for *any* spotting point on a
  raw-consistent pair (the discrepancy vanishes identically), so the only
  geometric work is on inconsistent nonedges.

The remaining input, a chart coordinate on each inconsistent transverse fiber at which a
*successful* fiber forces the two local views to agree, is the hypothesis of
`fiberCover_of_localValue_agree`. It does not follow from the definition of
`plowDimFixedCoreSection8FiberSuccess`; the note at the end of the file explains why.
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

omit [DecidableEq F] [Fintype Fˣ] in
/--
Cover reduction.  If on every successful fiber the chosen spotting point zeroes
the chart discrepancy polynomial, the distinct-nonedge fiber cover holds (taking the
right disjunct everywhere).
-/
theorem fiberCover_of_eval_zero
    {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hdir :
      RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := n + 1) i ≠
        RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := n + 1) j)
    (spotPoint :
      PlowDimFixedCoreSection8PairFiber K F (n + 1) → ManifoldAmbient F n)
    (hzero :
      ∀ fiber : PlowDimFixedCoreSection8PairFiber K F (n + 1),
        plowDimFixedCoreSection8FiberSuccess
            (K := K) (F := F) (k := n + 1) B localPolynomial i j fiber →
          MvPolynomial.eval (spotPoint fiber)
            ((Section8.DistinctNonedge.chart (K := K) (F := F) hdir).discrepancyPolynomial
              localPolynomial) = 0) :
    Section8.DistinctNonedge.fiberCover
      (K := K) (F := F) B localPolynomial hdir spotPoint := by
  intro fiber hsuccess
  exact Or.inr (hzero fiber hsuccess)

omit [DecidableEq F] [Fintype Fˣ] in
/--
Cover reduction via the local-view agreement form.  Since
`eval a (discrepancyPolynomial) = leftLocalValue a - rightLocalValue a`, a
spotting point at which the two restricted local views agree on every successful
fiber discharges the cover.
-/
theorem fiberCover_of_localValue_agree
    {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hdir :
      RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := n + 1) i ≠
        RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := n + 1) j)
    (spotPoint :
      PlowDimFixedCoreSection8PairFiber K F (n + 1) → ManifoldAmbient F n)
    (hagree :
      ∀ fiber : PlowDimFixedCoreSection8PairFiber K F (n + 1),
        plowDimFixedCoreSection8FiberSuccess
            (K := K) (F := F) (k := n + 1) B localPolynomial i j fiber →
          (Section8.DistinctNonedge.chart (K := K) (F := F) hdir).leftLocalValue
              localPolynomial (spotPoint fiber) =
            (Section8.DistinctNonedge.chart (K := K) (F := F) hdir).rightLocalValue
              localPolynomial (spotPoint fiber)) :
    Section8.DistinctNonedge.fiberCover
      (K := K) (F := F) B localPolynomial hdir spotPoint := by
  apply fiberCover_of_eval_zero (K := K) (F := F) hdir spotPoint
  intro fiber hsuccess
  have heval :=
    (Section8.DistinctNonedge.chart (K := K) (F := F) hdir).eval_discrepancyPolynomial
      localPolynomial (spotPoint fiber)
  rw [hagree fiber hsuccess, sub_self] at heval
  exact heval

omit [DecidableEq F] [Fintype Fˣ] in
/--
Consistent-pair cover.  When the represented pair is raw consistent, the two
restricted local views agree at *every* chart coordinate, so the discrepancy
polynomial vanishes everywhere and the cover holds for any spotting point.
This separates the geometric case (inconsistent nonedges) from the trivial consistent one.
-/
theorem fiberCover_of_consistent
    {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hdir :
      RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := n + 1) i ≠
        RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := n + 1) j)
    (hcons :
      plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := n + 1) localPolynomial i j)
    (spotPoint :
      PlowDimFixedCoreSection8PairFiber K F (n + 1) → ManifoldAmbient F n) :
    Section8.DistinctNonedge.fiberCover
      (K := K) (F := F) B localPolynomial hdir spotPoint := by
  apply fiberCover_of_localValue_agree (K := K) (F := F) hdir spotPoint
  intro fiber _hsuccess
  exact
    ((Section8.DistinctNonedge.chart (K := K) (F := F)
        hdir).consistent_iff_forall_chart_leftLocalValue_eq_rightLocalValue
      localPolynomial).1 hcons (spotPoint fiber)

/-!
## The remaining geometric input

The two non-geometric fields of `SpottingGeometry`, the `spotPoint` datum and its
`spotPoint_marginal`, are `spotPointProjection` and `pointMarginalDomination_spotPointProjection`
(`PCP.MRLowDegree.Section8.Spotting.PointConstruction`).  Same-carrier consistency is automatic
for carrier-local families (`CarrierSpottingData`, via `L.represented_sameCarrierConsistent`).

The cover itself reduces (`fiberCover_of_localValue_agree`) to the per-fiber agreement
statement: on every *successful, non-bad* fiber,

  `leftLocalValue (spotPoint fiber) = rightLocalValue (spotPoint fiber)`,

i.e. the two restricted local views agree at the spotted chart coordinate.

This statement does not follow from `plowDimFixedCoreSection8FiberSuccess`.  Unfolding,
`FiberSuccess B lp i j (line, x)` is exactly

  `B (Hᵢ.point x) = eval x (lp i)` ∧ `B (Hⱼ.point x) = eval x (lp j)`,

where `Hᵢ.point x` and `Hⱼ.point x` are points of the *two different*
hyperplanes at the *same* hyperplane-coordinate `x : Fin (n+1) → F`; the line
direction `line` is ignored (`plowDimFixedCoreSection8LinePointSuccess` does not
use it).  The chart point `C.point a` lies in the codimension-2 intersection of both
carriers, but `FiberSuccess` constrains `B` only at `Hᵢ.point x` / `Hⱼ.point x`,
never at a common intersection point.  Hence there is no map from a `FiberSuccess`
hypothesis to a chart coordinate where both views are pinned to a common `B`
value.

The MR spotting geometry (a transverse subfield line through `x` meets the codimension-2
intersection in a point at which a successful fiber forces both local views to equal `B`, so
they agree) requires the line direction to enter the success predicate.  It would follow from a
success predicate that records the line-intersection point; with the present definitions it is
the explicit hypothesis `hagree` of `fiberCover_of_localValue_agree`.
-/

end

end
end PCP.MRLowDegree
