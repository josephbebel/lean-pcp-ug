import PCP.MRLowDegree.Section7.Carrier.CrossFamily
import PCP.MRLowDegree.Section7.Interpolation.SelectedPolynomial

/-!
# The Lagrange candidate `Q` of Lemma 7.3

Lemma 7.3 of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*,
builds, by Lagrange interpolation in the `α_k` (i.e. `y_k`) coordinate, a polynomial
`Q : 𝔽^k → 𝔽` from the first `d + 1` selected parallel hyperplanes `s_0, …, s_d`.  The
explicit formula in the proof is

  `Q(Σ αᵢ yᵢ) = Σ_{i=0}^{d}  [Lagrange basis of αₖ at the nodes c₀,…,c_d]ᵢ
                               · 𝒜(sᵢ)(cᵢ yₖ + Σ_{j<k} αⱼ yⱼ)`,

and the paper records:

> "The degree of `Q` in `αₖ` is at most `d` and its total degree is `deg Q ≤ 2d`."

This file defines the ambient candidate `largeCliqueAmbientCandidate` and proves the three
properties the paper asserts about `Q`.  The frame data are inputs: the chart coordinate
equivalence identifying the abstract two-axis large-clique chart `(Rest ⊕ Unit) ⊕ Unit` with
the ambient `Fin (k+1)` coordinates, the `d + 1` first-family nodes with their distinct node
scalars `c₀,…,c_d`, and the local slice polynomials.  The selection of the frame
(Proposition 3.2) is not part of this file.

The candidate `Q` is the abstract Lagrange interpolant
`largeCliqueInterpolatingPolynomial` (`PCP.MRLowDegree.Section7.Interpolation.Polynomial`)
transported to the ambient coordinates by `representedHyperplaneLargeCliqueToAmbient`
(`PCP.MRLowDegree.Section7.Hyperplane.Geometry`).  The abstract interpolant already
satisfies the two degree bounds the paper needs (total degree `≤ 2d` and degree `≤ d` along
the transverse axis), so the ambient version only has to transport them.

## The three properties

* **(i) total degree `≤ 2d`**: `largeCliqueAmbientCandidate_totalDegree_le`.
* **(ii) degree `≤ d` along the `y_k` axis**:
  `largeCliqueAmbientCandidate_pullback_coordinateLineRestriction_natDegree_le` and
  `largeCliqueAmbientCandidate_carrierDifference_coordinateLineRestriction_natDegree_le`.
  The second is in the shape of the `hdeg` hypothesis of
  `plowDimFixedCoreSection8PairExplains_of_coordinateLine_agreement`
  (`PCP.MRLowDegree.Section7.Carrier.CrossFamily`): the line restriction, in the transverse
  chart coordinate, of the difference between a local decoder and the pullback of `Q` has
  univariate degree `≤ d`.
* **(iii) interpolation**: `largeCliqueAmbientCandidate_pairExplains_node`: for
  each construction node `sᵢ`, `Q` explains `sᵢ` on its carrier (the point set of the flat;
  `plowDimFixedCoreSection8PairExplains`), provided the supplied chart is `sᵢ`'s
  represented chart.

The geometric facts relating the frame to the represented hyperplanes (that the abstract chart
of a construction node coincides with its represented chart, and that the transverse chart axis
is the one the cross-family step varies) appear as explicit hypotheses on each lemma.
-/

namespace PCP.MRLowDegree
section

open DHK

noncomputable section

open scoped BigOperators

variable {K F Rest : Type*}
variable [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F]
variable {k : ℕ}

/-! ## Abstract property (ii): degree `≤ d` along the transverse axis

Before transporting to the ambient chart we record the abstract form of the
paper's "degree of `Q` in `αₖ` is at most `d`": the
restriction of the abstract interpolant `largeCliqueInterpolatingPolynomial` to a
line parallel to the transverse axis is the fiberwise slice interpolant, hence a
univariate polynomial of degree `≤ d`. -/

variable {Base ι : Type*} [DecidableEq ι]

omit [Fintype K] [Field F] [Algebra K F] [Fintype F] [DecidableEq F] in
/--
The transverse-axis line restriction of the abstract interpolating polynomial is
*exactly* the fiberwise slice interpolant `sliceInterpolantSection`, as
univariate polynomials.

This is the polynomial-level (not merely evaluation-level) version of
`eval_largeCliqueInterpolatingPolynomial_eq_sliceInterpolantSection`; it is what
lets us read off the `≤ d` degree in the transverse coordinate.
-/
theorem largeCliqueLineRestrictionPolynomial_interpolatingPolynomial_eq
    (nodes : Finset ι) (coord : ι → K)
    (slicePoly : ι → MvPolynomial Base K) (base : Base → K) :
    largeCliqueLineRestrictionPolynomial base
        (largeCliqueInterpolatingPolynomial nodes coord slicePoly) =
      sliceInterpolantSection nodes coord
        (fun i b => MvPolynomial.eval b (slicePoly i)) base := by
  classical
  rw [largeCliqueInterpolatingPolynomial, largeCliqueLineRestrictionPolynomial,
    map_sum]
  rw [sliceInterpolantSection, Lagrange.interpolate_apply]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [map_mul]
  -- The transverse lift evaluates to the (univariate) Lagrange basis itself.
  have htrans :
      MvPolynomial.aeval (largeCliqueLineCoordinatePolynomial base)
          (liftTransversePolynomial (Base := Base)
            (largeCliqueLagrangeBasis nodes coord i)) =
        largeCliqueLagrangeBasis nodes coord i := by
    rw [liftTransversePolynomial]
    rw [show MvPolynomial.aeval (largeCliqueLineCoordinatePolynomial base)
            ((Polynomial.toMvPolynomial (R := K) (σ := LargeCliqueCoord Base)
              (transverseCoord (Base := Base)))
              (largeCliqueLagrangeBasis nodes coord i)) =
          ((MvPolynomial.aeval (largeCliqueLineCoordinatePolynomial base)).comp
            (Polynomial.toMvPolynomial (transverseCoord (Base := Base))))
            (largeCliqueLagrangeBasis nodes coord i) from rfl]
    rw [MvPolynomial.aeval_comp_toMvPolynomial]
    simp [largeCliqueLineCoordinatePolynomial, transverseCoord]
  -- The base lift evaluates to the constant `eval base (slicePoly i)`.
  have hbase :
      MvPolynomial.aeval (largeCliqueLineCoordinatePolynomial base)
          (liftBasePolynomial (K := K) (slicePoly i)) =
        Polynomial.C (MvPolynomial.eval base (slicePoly i)) := by
    rw [liftBasePolynomial, MvPolynomial.aeval_rename]
    have hcomp :
        ((largeCliqueLineCoordinatePolynomial base) ∘ Sum.inl) =
          (fun b : Base => Polynomial.C (base b)) := by
      funext b; simp [largeCliqueLineCoordinatePolynomial]
    rw [hcomp]
    rw [show (fun b : Base => Polynomial.C (base b)) =
          (fun b : Base => (Polynomial.CAlgHom (R := K) (A := K))
            ((MvPolynomial.aeval (R := K) base) (MvPolynomial.X b))) from by
        funext b; simp]
    rw [← MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
    simp only [MvPolynomial.aeval_X]
    rfl
  rw [htrans, hbase]
  rw [largeCliqueLagrangeBasis, mul_comm]

omit [Fintype K] [Field F] [Algebra K F] [Fintype F] [DecidableEq F] in
/--
**Abstract property (ii)** (proof of Lemma 7.3, "degree in `αₖ` is at most `d`").

The restriction of the abstract interpolating polynomial to any line parallel to
the transverse axis is a univariate polynomial of degree `≤ d`.
-/
theorem largeCliqueInterpolatingPolynomial_transverseLineRestriction_natDegree_le
    (nodes : Finset ι) (coord : ι → K)
    (slicePoly : ι → MvPolynomial Base K) {d : ℕ}
    (hcoord : Set.InjOn coord nodes) (hcard : nodes.card = d + 1)
    (base : Base → K) :
    (largeCliqueLineRestrictionPolynomial base
        (largeCliqueInterpolatingPolynomial nodes coord slicePoly)).natDegree ≤ d := by
  rw [largeCliqueLineRestrictionPolynomial_interpolatingPolynomial_eq]
  exact sliceInterpolantSection_natDegree_le_of_card_eq_succ
    nodes coord (fun i b => MvPolynomial.eval b (slicePoly i)) hcoord hcard base

/-! ## The ambient candidate `Q : 𝔽^(k+1) → 𝔽`

We now transport the abstract interpolant to the ambient `Fin (k+1)` chart and
state the three paper properties against the represented hyperplane geometry.

The construction takes as inputs (the "frame data"):

* a coordinate equivalence `coordEquiv : (Rest ⊕ Unit) ⊕ Unit ≃ Fin (k+1)`
  identifying the abstract two-axis chart with the ambient coordinates;
* the `d + 1` first-family nodes `firstNodes` with an injective node-scalar map
  `firstCoord` (the paper's distinct `c₀,…,c_d`);
* the local slice polynomials `firstSlicePoly`.

The candidate is `Q := renameEquiv coordEquiv (Σ basisᵢ · liftBase (firstSlicePoly i))`. -/

variable [DecidableEq K] [DecidableEq Rest]

open ComponentLargeClique

/--
**The candidate `Q`** (the Lagrange formula in the proof of Lemma 7.3).

The abstract Lagrange interpolant of the first selected family, transported to the
ambient `Fin (k+1)` coordinates by the supplied chart equivalence.
-/
def largeCliqueAmbientCandidate
    {Node : Type*} [DecidableEq Node]
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (k + 1))
    (firstNodes : Finset Node)
    (firstCoord : Node → K)
    (firstSlicePoly :
      Node →
        MvPolynomial (LargeCliqueCoord Rest) F) :
    MvPolynomial (Fin (k + 1)) F :=
  representedHyperplaneLargeCliqueToAmbient (F := F) (Rest := Rest) (k := k) coordEquiv
    (largeCliqueInterpolatingPolynomial firstNodes
      (fun i => algebraMap K F (firstCoord i)) firstSlicePoly)

omit [Fintype K] [DecidableEq K] [Fintype F] [DecidableEq F] [DecidableEq Rest] in
/--
**Property (i): total degree `≤ 2d`** (proof of Lemma 7.3).

If the node scalars are distinct on the `d + 1` first-family nodes and the slice polynomials
have total degree `≤ d`, the ambient candidate has total degree `≤ 2d`.
-/
theorem largeCliqueAmbientCandidate_totalDegree_le
    {Node : Type*} [DecidableEq Node]
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (k + 1))
    (firstNodes : Finset Node)
    (firstCoord : Node → K)
    (firstSlicePoly :
      Node →
        MvPolynomial (LargeCliqueCoord Rest) F)
    {d : ℕ}
    (hcoord : Set.InjOn (fun i => algebraMap K F (firstCoord i)) firstNodes)
    (hcard : firstNodes.card = d + 1)
    (hdeg : ∀ i ∈ firstNodes, (firstSlicePoly i).totalDegree ≤ d) :
    (largeCliqueAmbientCandidate (F := F) (Rest := Rest) (k := k)
      coordEquiv firstNodes firstCoord firstSlicePoly).totalDegree ≤ 2 * d := by
  unfold largeCliqueAmbientCandidate
  rw [representedHyperplaneLargeCliqueToAmbient_totalDegree]
  exact largeCliqueInterpolatingPolynomial_totalDegree_le
    firstNodes (fun i => algebraMap K F (firstCoord i)) firstSlicePoly
    hcoord hcard hdeg

omit [DecidableEq K] [DecidableEq F] [DecidableEq Rest] in
/--
**Property (iii): interpolation at a construction node** (proof of Lemma 7.3,
"for every `0 ≤ i ≤ d`, `(Q ≡ 𝒜)(sᵢ)`").

For a construction node `s` (one of the `d + 1` first-family members, with node
scalar `firstCoord node`), the ambient candidate `Q` explains `s` on its carrier.

The hypotheses are the frame–geometry inputs relating the abstract construction
chart of `s` to its represented chart:

* `hchart`: at every chart point `x` of `s`, the abstract chart coordinates seen
  by `Q` are exactly the base coordinates `chartParam x` together with the
  transverse value `firstCoord node` (i.e. `s` lies on the construction slice
  with transverse value `firstCoord node`); and
* `hlocal`: `s`'s local decoder reads, at `x`, the value of the first-family
  slice polynomial `firstSlicePoly node` at `chartParam x`.

Together with the abstract interpolation identity these give carrier agreement.
-/
theorem largeCliqueAmbientCandidate_pairExplains_node
    {Node : Type*} [DecidableEq Node]
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (k + 1))
    (firstNodes : Finset Node)
    (firstCoord : Node → K)
    (firstSlicePoly :
      Node →
        MvPolynomial (LargeCliqueCoord Rest) F)
    (hcoord : Set.InjOn (fun i => algebraMap K F (firstCoord i)) firstNodes)
    (s : PlowDimRepresentedHyperplaneIndex K F k)
    (node : Node) (hnode : node ∈ firstNodes)
    (chartParam : (Fin k → F) → LargeCliqueCoord Rest → F)
    (hchart : ∀ x : Fin k → F,
      (fun c : LargeCliqueCoord (LargeCliqueCoord Rest) =>
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s).point x
          (coordEquiv c)) =
        largeCliquePoint (chartParam x) (algebraMap K F (firstCoord node)))
    (hlocal : ∀ x : Fin k → F,
      MvPolynomial.eval x (localPolynomial s) =
        MvPolynomial.eval (chartParam x) (firstSlicePoly node)) :
    plowDimFixedCoreSection8PairExplains
      (K := K) (F := F) (k := k) localPolynomial
      (largeCliqueAmbientCandidate (F := F) (Rest := Rest) (k := k)
        coordEquiv firstNodes firstCoord firstSlicePoly) s := by
  classical
  intro x
  -- Evaluate the ambient candidate through the chart: it reads `Q_abstract`
  -- at the abstract chart coordinates `(chartParam x, firstCoord node)`.
  rw [largeCliqueAmbientCandidate,
    eval_representedHyperplaneLargeCliqueToAmbient, hchart x]
  -- Abstract interpolation at the construction node `node`.
  rw [eval_largeCliqueInterpolatingPolynomial_at_node
    firstNodes (fun i => algebraMap K F (firstCoord i)) firstSlicePoly
    hcoord hnode (chartParam x)]
  -- And the local decoder reads the same first-family slice value.
  exact hlocal x

/-! ## Property (ii): degree `≤ d` along the `y_k` axis

The paper's "degree of `Q` in `αₖ` is at most `d`" is used by the
cross-family step `plowDimFixedCoreSection8PairExplains_of_coordinateLine_agreement`
(`PCP.MRLowDegree.Section7.Carrier.CrossFamily`), whose `hdeg` hypothesis asks that
the difference `localPolynomial s' − pullback_{s'} Q`, restricted to the
chart coordinate `c`-line (the represented `y_k` axis inside `s'`), has univariate
degree `≤ d`.

The bound on `Q` is the abstract transverse-axis bound
`largeCliqueInterpolatingPolynomial_transverseLineRestriction_natDegree_le`
proved above; the ambient version transports it through the hypothesis
`hQline` that the represented chart's `c`-line coincides with an abstract
transverse line. -/

omit [DecidableEq K] [DecidableEq F] [DecidableEq Rest] in
/--
**Property (ii) for the candidate's pullback.**

Fix a base chart point `b` and suppose (`hQline`) that the represented pullback of the
ambient candidate, restricted to the chart `c`-line through `b`, equals the abstract
transverse-line restriction of the interpolant at some base point.  Then this restriction
has univariate degree `≤ d`.
-/
theorem largeCliqueAmbientCandidate_pullback_coordinateLineRestriction_natDegree_le
    {Node : Type*} [DecidableEq Node]
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (k + 1))
    (firstNodes : Finset Node)
    (firstCoord : Node → K)
    (firstSlicePoly :
      Node →
        MvPolynomial (LargeCliqueCoord Rest) F)
    (s' : PlowDimRepresentedHyperplaneIndex K F k)
    (c : Fin k) {d : ℕ}
    (hcoord : Set.InjOn (fun i => algebraMap K F (firstCoord i)) firstNodes)
    (hcard : firstNodes.card = d + 1)
    (b : Fin k → F)
    (hQline : ∃ base : LargeCliqueCoord Rest → F,
      coordinateLineRestriction (F := F) (k := k) c b
          (plowDimRepresentedHyperplanePullbackPolynomial (K := K) (F := F) (k := k) s'
            (largeCliqueAmbientCandidate (F := F) (Rest := Rest) (k := k)
              coordEquiv firstNodes firstCoord firstSlicePoly)) =
        largeCliqueLineRestrictionPolynomial base
          (largeCliqueInterpolatingPolynomial firstNodes
            (fun i => algebraMap K F (firstCoord i)) firstSlicePoly)) :
    (coordinateLineRestriction (F := F) (k := k) c b
        (plowDimRepresentedHyperplanePullbackPolynomial (K := K) (F := F) (k := k) s'
          (largeCliqueAmbientCandidate (F := F) (Rest := Rest) (k := k)
            coordEquiv firstNodes firstCoord firstSlicePoly))).natDegree ≤ d := by
  obtain ⟨base, hbase⟩ := hQline
  rw [hbase]
  exact largeCliqueInterpolatingPolynomial_transverseLineRestriction_natDegree_le
    firstNodes (fun i => algebraMap K F (firstCoord i)) firstSlicePoly
    hcoord hcard base

omit [DecidableEq K] [DecidableEq F] [DecidableEq Rest] in
/--
**Property (ii) for the difference with a local decoder.**

Fix a base chart point `b`.  If the local decoder of `s'` restricts on the chart `c`-line
through `b` to degree `≤ d`, and `hQline` holds at `b`, then the difference
`localPolynomial s' − pullback_{s'} Q` restricts on that line to degree `≤ d`.
Quantified over `b`, this is the `hdeg` hypothesis of
`plowDimFixedCoreSection8PairExplains_of_coordinateLine_agreement`.
-/
theorem largeCliqueAmbientCandidate_carrierDifference_coordinateLineRestriction_natDegree_le
    {Node : Type*} [DecidableEq Node]
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (k + 1))
    (firstNodes : Finset Node)
    (firstCoord : Node → K)
    (firstSlicePoly :
      Node →
        MvPolynomial (LargeCliqueCoord Rest) F)
    (s' : PlowDimRepresentedHyperplaneIndex K F k)
    (c : Fin k) {d : ℕ}
    (hcoord : Set.InjOn (fun i => algebraMap K F (firstCoord i)) firstNodes)
    (hcard : firstNodes.card = d + 1)
    (b : Fin k → F)
    (hlocal_deg :
      (coordinateLineRestriction (F := F) (k := k) c b (localPolynomial s')).natDegree ≤ d)
    (hQline : ∃ base : LargeCliqueCoord Rest → F,
      coordinateLineRestriction (F := F) (k := k) c b
          (plowDimRepresentedHyperplanePullbackPolynomial (K := K) (F := F) (k := k) s'
            (largeCliqueAmbientCandidate (F := F) (Rest := Rest) (k := k)
              coordEquiv firstNodes firstCoord firstSlicePoly)) =
        largeCliqueLineRestrictionPolynomial base
          (largeCliqueInterpolatingPolynomial firstNodes
            (fun i => algebraMap K F (firstCoord i)) firstSlicePoly)) :
    (coordinateLineRestriction (F := F) (k := k) c b
        (localPolynomial s' -
          plowDimRepresentedHyperplanePullbackPolynomial (K := K) (F := F) (k := k) s'
            (largeCliqueAmbientCandidate (F := F) (Rest := Rest) (k := k)
              coordEquiv firstNodes firstCoord firstSlicePoly))).natDegree ≤ d := by
  have hQ_deg :
      (coordinateLineRestriction (F := F) (k := k) c b
          (plowDimRepresentedHyperplanePullbackPolynomial (K := K) (F := F) (k := k) s'
            (largeCliqueAmbientCandidate (F := F) (Rest := Rest) (k := k)
              coordEquiv firstNodes firstCoord firstSlicePoly))).natDegree ≤ d :=
    largeCliqueAmbientCandidate_pullback_coordinateLineRestriction_natDegree_le
      coordEquiv firstNodes firstCoord firstSlicePoly s' c hcoord hcard b hQline
  rw [coordinateLineRestriction, map_sub]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact hlocal_deg
  · exact hQ_deg

end

end
end PCP.MRLowDegree
