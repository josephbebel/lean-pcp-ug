import PCP.MRLowDegree.Section8.Chart.DistinctPair
import PCP.MRLowDegree.Section8.Chart.Nonparallel

/-!
# Section 8 geometry for distinct nonedges

Section 8 of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*,
bounds the probability of the bad-polynomial event on successful fibers of nonedges of the
hyperplane consistency graph.  For a distinct nonedge whose represented quotient directions
differ, this file uses the ambient intersection chart of
`PCP.MRLowDegree.Section8.Chart.Nonparallel` and `PCP.MRLowDegree.Section8.Chart.DistinctPair`;
its discrepancy is the pullback difference `discrepancyPolynomial` of
`PCP.MRLowDegree.Section8.Spotting.Geometry`.

The remaining geometric hypothesis (`SpottingGeometry`) is the paper's geometry on a successful
fiber: unless the sampled direction is tangent to the chart, the sampled point is a zero of that
discrepancy polynomial.  From it,
`SpottingGeometry.eventProb_successfulNonedgeBadPoly_le_diag_add_inv_card_add_degree_div_card`
bounds the bad-polynomial probability by `1/#indices + 1/|K| + d/|F|`, and
`Section8.FixedCore.FlatIndexed.Data.ofDistinctNonedgeGeometry` builds the fixed-core Section 8
data from it.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph Probability PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {n : ℕ}

namespace SubfieldAffineFlat

variable {k m : ℕ}

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Two represented affine flats with the same direction carrier and a common
point have the same carrier.

This matches the paper's Section 7/8 graph, whose vertices are actual subspaces: two
hyperplanes with the same direction are either the same subspace or disjoint.
-/
theorem carrier_eq_of_directionCarrier_eq_of_mem_inter
    {s t : SubfieldAffineFlat K F k m}
    (hdir : s.directionCarrier = t.directionCarrier)
    {x : Fin m → F} (hxs : x ∈ s.carrier) (hxt : x ∈ t.carrier) :
    s.carrier = t.carrier := by
  ext y
  constructor
  · intro hys
    have hyx_s : y - x ∈ s.directionCarrier :=
      s.sub_mem_directionCarrier_of_mem_carrier hys hxs
    have hyx_t : y - x ∈ t.directionCarrier := by
      simpa [hdir] using hyx_s
    have hmem : x + (y - x) ∈ t.carrier :=
      t.add_directionCarrier_mem_carrier hxt hyx_t
    have hxy : x + (y - x) = y := by
      ext q
      simp [sub_eq_add_neg]
    simpa [hxy] using hmem
  · intro hyt
    have hyx_t : y - x ∈ t.directionCarrier :=
      t.sub_mem_directionCarrier_of_mem_carrier hyt hxt
    have hyx_s : y - x ∈ s.directionCarrier := by
      simpa [hdir] using hyx_t
    have hmem : x + (y - x) ∈ s.carrier :=
      s.add_directionCarrier_mem_carrier hxs hyx_s
    have hxy : x + (y - x) = y := by
      ext q
      simp [sub_eq_add_neg]
    simpa [hxy] using hmem

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Equal-direction represented affine flats have equal or disjoint carriers. -/
theorem carrier_eq_or_disjoint_of_directionCarrier_eq
    {s t : SubfieldAffineFlat K F k m}
    (hdir : s.directionCarrier = t.directionCarrier) :
    s.carrier = t.carrier ∨ Disjoint s.carrier t.carrier := by
  classical
  by_cases hinter : ∃ x : Fin m → F, x ∈ s.carrier ∧ x ∈ t.carrier
  · rcases hinter with ⟨x, hxs, hxt⟩
    exact Or.inl (carrier_eq_of_directionCarrier_eq_of_mem_inter hdir hxs hxt)
  · right
    rw [Set.disjoint_left]
    intro x hxs hxt
    exact hinter ⟨x, hxs, hxt⟩

end SubfieldAffineFlat

namespace Section8
namespace DistinctNonedge

/-- The represented intersection chart attached to a pair of represented hyperplanes with
distinct quotient directions. -/
def chart
    {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hdir :
      RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := n + 1) i ≠
        RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := n + 1) j) :
    PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j :=
  plowDimFixedCoreSection8IntersectionChartOfDistinctDirection (K := K) (F := F) hdir

/--
The spotting cover on the successful fibers of one distinct nonedge: on every successful fiber,
either the sampled third direction is tangent to the intersection chart
(`fiberBadGeometry`), or the chart discrepancy polynomial vanishes at the spotting point.
-/
def fiberCover
    (B : ManifoldAmbient F (n + 2) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F)
    {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hdir :
      RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := n + 1) i ≠
        RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := n + 1) j)
    (spotPoint :
      PlowDimFixedCoreSection8PairFiber K F (n + 1) → ManifoldAmbient F n) : Prop :=
  ∀ fiber : PlowDimFixedCoreSection8PairFiber K F (n + 1),
    plowDimFixedCoreSection8FiberSuccess
        (K := K) (F := F) (k := n + 1) B localPolynomial i j fiber →
      (chart (K := K) (F := F) hdir).fiberBadGeometry
          fiber ∨
        MvPolynomial.eval (spotPoint fiber)
          ((chart (K := K) (F := F) hdir).discrepancyPolynomial
            localPolynomial) = 0

/--
Canonicality condition aligning represented hyperplane indices with the
paper's graph on actual subspaces: if two represented indices describe the same
ambient carrier, their local views are consistent.
-/
def sameCarrierConsistent
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) : Prop :=
  ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier =
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier →
      plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := k) localPolynomial i j

omit [DecidableEq F] [Fintype Fˣ] in
/-- Equal represented quotient directions give equal direction carriers. -/
theorem directionCarrier_eq_of_ofIndex_eq
    {i j : PlowDimRepresentedHyperplaneIndex K F k}
    (hdir :
      RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) i =
        RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) j) :
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).directionCarrier =
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).directionCarrier := by
  have hsub :
      plowDimRepresentedHyperplaneDirectionSubmodule (K := K) (F := F) i =
        plowDimRepresentedHyperplaneDirectionSubmodule (K := K) (F := F) j := by
    rw [plowDimRepresentedHyperplaneDirectionSubmodule_eq_ofIndex
        (K := K) (F := F) i,
      plowDimRepresentedHyperplaneDirectionSubmodule_eq_ofIndex
        (K := K) (F := F) j,
      hdir]
  rw [SubfieldAffineFlat.directionCarrier_eq_largeDirectionSubmodule
      (K := K) (F := F)
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i),
    SubfieldAffineFlat.directionCarrier_eq_largeDirectionSubmodule
      (K := K) (F := F)
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j)]
  simpa [plowDimRepresentedHyperplaneDirectionSubmodule] using
    congrArg
      (fun W : Submodule F (ManifoldAmbient F (k + 1)) =>
        (W : Set (ManifoldAmbient F (k + 1)))) hsub

omit [DecidableEq F] [Fintype Fˣ] in
/--
Equal represented quotient directions make the two represented hyperplane
carriers either identical or disjoint.
-/
theorem carrier_eq_or_disjoint_of_ofIndex_eq
    {i j : PlowDimRepresentedHyperplaneIndex K F k}
    (hdir :
      RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) i =
        RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) j) :
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier =
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier ∨
      Disjoint
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier :=
  SubfieldAffineFlat.carrier_eq_or_disjoint_of_directionCarrier_eq
    (K := K) (F := F)
    (directionCarrier_eq_of_ofIndex_eq
      (K := K) (F := F) hdir)

omit [DecidableEq F] [Fintype Fˣ] in
/--
Under same-carrier canonicality, equal represented quotient directions imply
consistency.  Hence, under canonicality, the two hyperplanes of a distinct nonedge have
different represented directions.
-/
theorem consistent_of_sameCarrierConsistent_of_ofIndex_eq
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    (hcanon :
      sameCarrierConsistent
        (K := K) (F := F) (k := k) localPolynomial)
    {i j : PlowDimRepresentedHyperplaneIndex K F k}
    (hdir :
      RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) i =
        RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) j) :
    plowDimFixedCoreSection8Consistent
      (K := K) (F := F) (k := k) localPolynomial i j := by
  rcases
      carrier_eq_or_disjoint_of_ofIndex_eq
        (K := K) (F := F) hdir with
    hsame | hdisjoint
  · exact hcanon i j hsame
  · intro x hxi hxj
    exact False.elim ((Set.disjoint_left.mp hdisjoint) hxi hxj)

omit [DecidableEq F] [Fintype Fˣ] in
/--
Under same-carrier canonicality, every distinct represented nonedge has different quotient
directions (so its two hyperplanes are not parallel).
-/
theorem direction_ne_of_nonedge_of_sameCarrierConsistent
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    (hcanon :
      sameCarrierConsistent
        (K := K) (F := F) (k := k) localPolynomial)
    {i j : PlowDimRepresentedHyperplaneIndex K F k}
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial i j) :
    RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) i ≠
      RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) j := by
  intro hdir
  exact hnonedge ⟨hne,
    consistent_of_sameCarrierConsistent_of_ofIndex_eq
      (K := K) (F := F) hcanon hdir⟩

/--
Geometric hypotheses for the Section 8 bad-polynomial event on distinct nonedges.

* `sameCarrierConsistent`: represented indices with the same carrier have consistent local
  views; this matches the paper's graph on actual affine subspaces, and implies that a distinct
  nonedge has different quotient directions;
* `spotPoint`, `spotPoint_marginal`: for each distinct nonedge, a spotting point on each pair
  fiber, with point marginal dominated by the uniform distribution;
* `success_cover`: the spotting cover `fiberCover` against the intersection chart of the
  nonedge.
-/
structure SpottingGeometry
    (B : ManifoldAmbient F (n + 2) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F) where
  sameCarrierConsistent :
    sameCarrierConsistent
      (K := K) (F := F) (k := n + 1) localPolynomial
  spotPoint :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1), i ≠ j →
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j →
        PlowDimFixedCoreSection8PairFiber K F (n + 1) → ManifoldAmbient F n
  spotPoint_marginal :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial i j) →
        PointMarginalDomination (spotPoint i j hne hnonedge)
  success_cover :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial i j) →
        fiberCover
          (K := K) (F := F) B localPolynomial
          (direction_ne_of_nonedge_of_sameCarrierConsistent
            (K := K) (F := F) sameCarrierConsistent hne hnonedge)
          (spotPoint i j hne hnonedge)

namespace SpottingGeometry

variable {B : ManifoldAmbient F (n + 2) → F}
variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F (n + 1) →
    MvPolynomial (Fin (n + 1)) F}
variable (G :
  SpottingGeometry
    (K := K) (F := F) (n := n) B localPolynomial)

/-- The intersection chart of a distinct nonedge, given by its distinct quotient directions. -/
def intersectionChart
    {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j) :
    PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j :=
  DistinctNonedge.chart
    (K := K) (F := F)
    (direction_ne_of_nonedge_of_sameCarrierConsistent
      (K := K) (F := F) G.sameCarrierConsistent hne hnonedge)

omit [Fintype Fˣ] in
/-- The chart discrepancy polynomial of a distinct nonedge is nonzero. -/
theorem chart_discrepancyPolynomial_ne_zero
    {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j) :
    (G.intersectionChart hne hnonedge).discrepancyPolynomial localPolynomial ≠ 0 := by
  have hraw :
      ¬ plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := n + 1) localPolynomial i j :=
    ((not_plowDimFixedCoreSection8OffDiagonalRelation_iff_not_consistent_of_ne
      (K := K) (F := F) (k := n + 1) (localPolynomial := localPolynomial) hne).1
        hnonedge)
  exact (G.intersectionChart hne hnonedge).discrepancyPolynomial_ne_zero_of_not_consistent hraw

omit [DecidableEq F] [Fintype Fˣ] in
/-- The chart discrepancy polynomial has total degree at most the local degree bound `d`. -/
theorem chart_discrepancyPolynomial_totalDegree_le
    {d : ℕ}
    (hdegree :
      ∀ i : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (localPolynomial i).totalDegree ≤ d)
    {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j) :
    ((G.intersectionChart hne hnonedge).discrepancyPolynomial localPolynomial).totalDegree ≤ d :=
  (G.intersectionChart hne hnonedge).discrepancyPolynomial_totalDegree_le
    localPolynomial (hdegree i) (hdegree j)

omit [DecidableEq F] [Fintype Fˣ] in
/-- The chart-tangency event `fiberBadGeometry` has probability at most `1 / |K|`. -/
theorem chart_eventProb_fiberBadGeometry_le_inv_card
    {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j) :
    eventProb (G.intersectionChart hne hnonedge).fiberBadGeometry ≤
      1 / (Fintype.card K : ℝ) :=
  (G.intersectionChart hne hnonedge).eventProb_fiberBadGeometry_le_inv_card

/--
The chart-spotting data (`PlowDimFixedCoreSection8FiberChartSpottingData`) of one distinct
nonedge: its intersection chart, spotting point, marginal and cover.
-/
def fiberChartSpottingData
    {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j) :
    PlowDimFixedCoreSection8FiberChartSpottingData
      (K := K) (F := F) (k := n + 1) B localPolynomial i j where
  chart := G.intersectionChart hne hnonedge
  spotPoint := G.spotPoint i j hne hnonedge
  spotPoint_marginal := G.spotPoint_marginal i j hne hnonedge
  success_cover := by
    intro fiber hsuccess
    exact G.success_cover i j hne hnonedge fiber hsuccess

/-- The chart-spotting family (`PlowDimFixedCoreSection8DistinctNonedgeChartSpottingFamily`)
given by `fiberChartSpottingData` on every distinct nonedge. -/
def chartSpottingFamily :
    PlowDimFixedCoreSection8DistinctNonedgeChartSpottingFamily
      (K := K) (F := F) (k := n + 1) B localPolynomial where
  data := by
    intro i j hne hnonedge
    exact G.fiberChartSpottingData hne hnonedge

omit [Fintype Fˣ] in
/--
Under the spotting geometry, if every local polynomial has total degree `≤ d`, the successful
nonedge bad-polynomial event has probability at most
`1/#indices + (1/|K| + d/|F|)`: diagonal pairs contribute `1/#indices`, and each distinct
nonedge contributes the chart-tangency term `1/|K|` and the Schwartz–Zippel term `d/|F|`.
-/
theorem eventProb_successfulNonedgeBadPoly_le_diag_add_inv_card_add_degree_div_card
    (G :
      SpottingGeometry
        (K := K) (F := F) (n := n) B localPolynomial)
    {d : ℕ}
    (hdegree :
      ∀ i : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (localPolynomial i).totalDegree ≤ d) :
    eventProb
        (plowDimFixedCoreSection8SuccessfulNonedgeBadPoly
          (K := K) (F := F) (k := n + 1) B localPolynomial) ≤
      1 / (Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 1)) : ℝ) +
        (1 / (Fintype.card K : ℝ) + (d : ℝ) / (Fintype.card F : ℝ)) :=
by
  let H :=
    chartSpottingFamily (K := K) (F := F) G
  exact H.eventProb_successfulNonedgeBadPoly_le_diag_add_inv_card_add_degree_div_card hdegree

end SpottingGeometry

end DistinctNonedge
end Section8

namespace Section8.FixedCore.FlatIndexed.Data

/--
The fixed-core Section 8 data built from the distinct-nonedge spotting geometry.

The bad-polynomial mass is not a hypothesis here: it is bounded by
`eventProb_successfulNonedgeBadPoly_le_diag_add_inv_card_add_degree_div_card`.
-/
def ofDistinctNonedgeGeometry
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F (n + 1))]
    [DecidableEq (MvPolynomial (Fin (n + 2)) F)]
    {hk : 2 ≤ n + 1}
    {B : ManifoldAmbient F (n + 2) → F}
    {A : DeterministicSpacePointOracle K F (n + 2) d0}
    {c : PlanePointFixedCore F}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F}
    {lower τ εAT α δPair eps δ : ℝ}
    {d : ℕ}
    (hδ_bound : mrTheorem21DeltaLowerBound K F (n + 2) d0 ≤ δ)
    (hAT :
      AlmostTransitive
        (plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial) εAT)
    (hα_nonneg : 0 ≤ α)
    (hAT_budget : εAT ≤ α ^ (2 : ℕ))
    (hδPair_pos : 0 < δPair)
    (hδPair : 8 * α ≤ δPair)
    (hlarge :
      ∀ Efinal :
          PlowDimRepresentedHyperplaneIndex K F (n + 1) →
            PlowDimRepresentedHyperplaneIndex K F (n + 1) → Prop,
        ConcreteGraphDeletionDescendant α
            (plowDimFixedCoreSection8OffDiagonalRelation
              (K := K) (F := F) (k := n + 1) localPolynomial)
            Efinal →
        ComponentGraphPartitionResult
            (plowDimFixedCoreSection8OffDiagonalRelation
              (K := K) (F := F) (k := n + 1) localPolynomial)
            Efinal α →
          ∀ i : Finset (PlowDimRepresentedHyperplaneIndex K F (n + 1)),
            i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
              ∃ P : MvPolynomial (Fin (n + 2)) F,
                CandidateDegreeBound (F := F) (n + 1) d0 P ∧
                  ∀ v : PlowDimRepresentedHyperplaneIndex K F (n + 1),
                    graphComponentPart Efinal v = i →
                      plowDimFixedCoreSection8PairExplains
                        (K := K) (F := F) (k := n + 1) localPolynomial P v)
    (G :
      PCP.MRLowDegree.Section8.DistinctNonedge.SpottingGeometry
        (K := K) (F := F) (n := n) B localPolynomial)
    (hdegree :
      ∀ i : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (localPolynomial i).totalDegree ≤ d)
    (hε_pos : 0 < eps)
    (hε_le : eps ≤ 1 / (Fintype.card F : ℝ) - τ)
    (hbudget :
      (4 / δPair) * (2 * δ / eps ^ (2 : ℕ)) <
        lower ^ (2 : ℕ) -
          ((δPair + 0) +
            (1 / (Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 1)) : ℝ) +
              (1 / (Fintype.card K : ℝ) + (d : ℝ) / (Fintype.card F : ℝ))))) :
    Section8.FixedCore.FlatIndexed.Data
      (K := K) (F := F) (d0 := d0)
      hk B A c localPolynomial lower τ :=
  ofConsistencyRelationAlmostTransitiveMRTheorem21Budget
    (K := K) (F := F) (d0 := d0) (k := n + 1)
    (hk := hk) (B := B) (A := A) (c := c)
    (localPolynomial := localPolynomial)
    (lower := lower) (τ := τ) (εAT := εAT) (α := α)
    (δPair := δPair) (eps := eps) (βGeom := 0)
    (ζ :=
      1 / (Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 1)) : ℝ) +
        (1 / (Fintype.card K : ℝ) + (d : ℝ) / (Fintype.card F : ℝ)))
    (δ := δ)
    hδ_bound hAT hα_nonneg hAT_budget hδPair_pos hδPair hlarge
    (plowDimFixedCoreSection8NoBadGeom (K := K) (F := F) (k := n + 1))
    hε_pos hε_le
    (by
      rw [eventProb_plowDimFixedCoreSection8NoBadGeom])
    (G.eventProb_successfulNonedgeBadPoly_le_diag_add_inv_card_add_degree_div_card
      hdegree)
    hbudget

end Section8.FixedCore.FlatIndexed.Data

end

end
end PCP.MRLowDegree
