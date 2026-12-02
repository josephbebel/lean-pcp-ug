import PCP.MRLowDegree.Section8.Canonical.CommonNeighborFiber
import PCP.MRLowDegree.Section8.Incidence.CommonNeighbor

/-!
# Pulling back the distribution of common-neighbor fibers

In Section 8, Lemma 7.1 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of
almost-linear size*, is reduced to a map from the sampled common neighbor to the pair fiber of
the distinct-nonedge chart (a fiberization). This file handles the probability: if the
pushforward of the uniform distribution under that fiber map is dominated by the uniform
distribution on pair fibers, then the distinct-nonedge bound `1/|K|` on the bad event and the
marginal condition on the spotting point pull back to the common-neighbor sampler, and the
common-neighbor probability of an inconsistent pair is at most `1/|K| + d/|F|`.

The geometric input of the paper that remains is the construction of a fiber map satisfying
`fiber_marginal` and `common_neighbor_success` for the MR Section 7/8 sampler;
`PlowDimFixedCoreSection8CommonNeighborFiberWitness` records the point-level facts from which
`common_neighbor_success` follows.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph
open PCP.MRLowDegree.Section8.DistinctNonedge PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {n : ℕ}

/--
A map sending, for each distinct off-diagonal nonedge `(i, j)`, every common-neighbor vertex to
a Section 8 pair fiber, the kind of fiber the distinct-nonedge chart geometry uses.
-/
abbrev PlowDimFixedCoreSection8CommonNeighborToPairFiberMap
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F) :=
  ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1), i ≠ j →
    ¬ plowDimFixedCoreSection8OffDiagonalRelation
      (K := K) (F := F) (k := n + 1) localPolynomial i j →
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        PlowDimFixedCoreSection8PairFiber K F (n + 1)

/--
Witness for sending a sampled common-neighbor hyperplane `w` to a Section 8 pair fiber `fiber`
for the endpoint pair `(i,j)`: the chart points of `i` and `j` at `fiber` lie on `w`, and the
point oracle `B` agrees there with the local view of `w`.

The point-oracle facts are stated against the third local view `w`: when the graph edges give
consistency of `(i,w)` and `(w,j)`, they become the successes required by the distinct-nonedge
fiber cover (`fiberSuccess_of_commonNeighbor`).
-/
structure PlowDimFixedCoreSection8CommonNeighborFiberWitness
    (B : ManifoldAmbient F (n + 2) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F)
    (i j w : PlowDimRepresentedHyperplaneIndex K F (n + 1)) where
  fiber : PlowDimFixedCoreSection8PairFiber K F (n + 1)
  left_mem_common :
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point fiber.2 ∈
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).carrier
  right_mem_common :
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).point fiber.2 ∈
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).carrier
  left_third_success :
    B ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point fiber.2) =
      plowDimFixedCoreSection8LocalValue
        (K := K) (F := F) (k := n + 1) localPolynomial w
        ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point fiber.2)
        left_mem_common
  right_third_success :
    B ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).point fiber.2) =
      plowDimFixedCoreSection8LocalValue
        (K := K) (F := F) (k := n + 1) localPolynomial w
        ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).point fiber.2)
        right_mem_common

namespace PlowDimFixedCoreSection8CommonNeighborFiberWitness

variable {B : ManifoldAmbient F (n + 2) → F}
variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F (n + 1) →
    MvPolynomial (Fin (n + 1)) F}
variable {i j w : PlowDimRepresentedHyperplaneIndex K F (n + 1)}

omit [DecidableEq F] [Fintype Fˣ] in
/--
A common-neighbor witness gives `plowDimFixedCoreSection8FiberSuccess`: through the graph edges
`(i,w)` and `(w,j)`, the point-oracle successes against the third view become successes of the
two endpoint local views.
-/
theorem fiberSuccess_of_commonNeighbor
    (W :
      PlowDimFixedCoreSection8CommonNeighborFiberWitness
        (K := K) (F := F) (n := n) B localPolynomial i j w)
    (hcommon :
      commonNeighborEvent
        (plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial)
        i j w) :
    plowDimFixedCoreSection8FiberSuccess
      (K := K) (F := F) (k := n + 1) B localPolynomial i j W.fiber := by
  rcases hcommon with ⟨hiw, hwj⟩
  constructor
  · calc
      B ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point W.fiber.2)
          =
        plowDimFixedCoreSection8LocalValue
          (K := K) (F := F) (k := n + 1) localPolynomial w
          ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point W.fiber.2)
          W.left_mem_common := W.left_third_success
      _ =
        plowDimFixedCoreSection8LocalValue
          (K := K) (F := F) (k := n + 1) localPolynomial i
          ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point W.fiber.2)
          ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point_mem_carrier
            W.fiber.2) := by
          exact (hiw.2
            ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point
              W.fiber.2)
            ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point_mem_carrier
              W.fiber.2)
            W.left_mem_common).symm
      _ = MvPolynomial.eval W.fiber.2 (localPolynomial i) :=
          plowDimFixedCoreSection8LocalValue_point
            (K := K) (F := F) (k := n + 1) localPolynomial i W.fiber.2
  · calc
      B ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).point W.fiber.2)
          =
        plowDimFixedCoreSection8LocalValue
          (K := K) (F := F) (k := n + 1) localPolynomial w
          ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).point W.fiber.2)
          W.right_mem_common := W.right_third_success
      _ =
        plowDimFixedCoreSection8LocalValue
          (K := K) (F := F) (k := n + 1) localPolynomial j
          ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).point W.fiber.2)
          ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).point_mem_carrier
            W.fiber.2) := by
          exact hwj.2
            ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).point
              W.fiber.2)
            W.right_mem_common
            ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).point_mem_carrier
              W.fiber.2)
      _ = MvPolynomial.eval W.fiber.2 (localPolynomial j) :=
          plowDimFixedCoreSection8LocalValue_point
            (K := K) (F := F) (k := n + 1) localPolynomial j W.fiber.2

end PlowDimFixedCoreSection8CommonNeighborFiberWitness

/--
Common-neighbor witnesses for every distinct off-diagonal nonedge and every sampled third
hyperplane.
-/
abbrev PlowDimFixedCoreSection8CommonNeighborFiberWitnessFamily
    (B : ManifoldAmbient F (n + 2) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F) :=
  ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1), i ≠ j →
    ¬ plowDimFixedCoreSection8OffDiagonalRelation
      (K := K) (F := F) (k := n + 1) localPolynomial i j →
      ∀ w : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        PlowDimFixedCoreSection8CommonNeighborFiberWitness
          (K := K) (F := F) (n := n) B localPolynomial i j w

/-- The pair-fiber map obtained by forgetting the proof fields of a witness family. -/
def plowDimFixedCoreSection8CommonNeighborToPairFiberMapOfWitnessFamily
    {B : ManifoldAmbient F (n + 2) → F}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F}
    (W :
      PlowDimFixedCoreSection8CommonNeighborFiberWitnessFamily
        (K := K) (F := F) (n := n) B localPolynomial) :
    PlowDimFixedCoreSection8CommonNeighborToPairFiberMap
      (K := K) (F := F) (n := n) localPolynomial :=
  fun i j hne hnonedge w => (W i j hne hnonedge w).fiber

omit [DecidableEq F] [Fintype Fˣ] in
/--
The witness family instantiates the `common_neighbor_success` field of
`PlowDimFixedCoreSection8CanonicalCommonNeighborFiberDistribution` for its induced
common-neighbor-to-pair-fiber map.
-/
theorem common_neighbor_success_of_witnessFamily
    {B : ManifoldAmbient F (n + 2) → F}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F}
    (W :
      PlowDimFixedCoreSection8CommonNeighborFiberWitnessFamily
        (K := K) (F := F) (n := n) B localPolynomial) :
    ∀ i j w : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial i j) →
      commonNeighborEvent
          (plowDimFixedCoreSection8OffDiagonalRelation
            (K := K) (F := F) (k := n + 1) localPolynomial)
          i j w →
        plowDimFixedCoreSection8FiberSuccess
          (K := K) (F := F) (k := n + 1) B localPolynomial i j
          (plowDimFixedCoreSection8CommonNeighborToPairFiberMapOfWitnessFamily
            (K := K) (F := F) (n := n) W i j hne hnonedge w) := by
  intro i j w hne hnonedge hcommon
  exact
    (W i j hne hnonedge w).fiberSuccess_of_commonNeighbor
      (K := K) (F := F) (n := n) hcommon

/--
A witness family together with the marginal condition `fiber_marginal` for the induced
pair-fiber map; this gives
`PlowDimFixedCoreSection8CanonicalCommonNeighborFiberDistribution`, whose success field is
derived from `witness`.
-/
structure PlowDimFixedCoreSection8CommonNeighborFiberWitnessDistribution
    (B : ManifoldAmbient F (n + 2) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F) where
  witness :
    PlowDimFixedCoreSection8CommonNeighborFiberWitnessFamily
      (K := K) (F := F) (n := n) B localPolynomial
  fiber_marginal :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial i j) →
        PointMarginalDomination
          (plowDimFixedCoreSection8CommonNeighborToPairFiberMapOfWitnessFamily
            (K := K) (F := F) (n := n) witness i j hne hnonedge)

namespace PlowDimFixedCoreSection8CanonicalCommonNeighborFiber

variable {B : ManifoldAmbient F (n + 2) → F}
variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F (n + 1) →
    MvPolynomial (Fin (n + 1)) F}
variable (G :
  SpottingGeometry
    (K := K) (F := F) (n := n) B localPolynomial)
variable (fiber :
  PlowDimFixedCoreSection8CommonNeighborToPairFiberMap
    (K := K) (F := F) (n := n) localPolynomial)

/--
The pulled-back polynomial-zero event of MR Lemma 7.1: at the pair fiber assigned to the common
neighbor `w`, the distinct-nonedge spotting point is a zero of the discrepancy polynomial of
the pair.
-/
def zero
    (i j : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j)
    (w : PlowDimRepresentedHyperplaneIndex K F (n + 1)) : Prop :=
  MvPolynomial.eval
    (spotPoint (K := K) (F := F) (n := n) G fiber i j hne hnonedge w)
    ((G.intersectionChart hne hnonedge).discrepancyPolynomial localPolynomial) = 0

omit [DecidableEq F] [Fintype Fˣ] in
/--
If the fiber map's pushforward distribution is dominated by the uniform pair-fiber
distribution, the pulled-back bad event has probability at most `1/|K|`.
-/
theorem bad_event_bound_of_fiber_marginal
    {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j)
    (hfiber :
      PointMarginalDomination (fiber i j hne hnonedge)) :
    eventProb (bad (K := K) (F := F) (n := n) G fiber i j hne hnonedge) ≤
      1 / (Fintype.card K : ℝ) := by
  exact
    (hfiber (G.intersectionChart hne hnonedge).fiberBadGeometry).trans
      (G.chart_eventProb_fiberBadGeometry_le_inv_card hne hnonedge)

omit [DecidableEq F] [Fintype Fˣ] in
/--
The marginal condition of the distinct-nonedge spotting point pulls back along a fiber map whose
pushforward distribution is dominated by the uniform one.
-/
theorem spotPoint_marginal_of_fiber_marginal
    {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j)
    (hfiber :
      PointMarginalDomination (fiber i j hne hnonedge)) :
    PointMarginalDomination
      (spotPoint (K := K) (F := F) (n := n) G fiber i j hne hnonedge) := by
  intro E
  exact
    (hfiber (fun pairFiber =>
      E (G.spotPoint i j hne hnonedge pairFiber))).trans
      (G.spotPoint_marginal i j hne hnonedge E)

omit [Fintype Fˣ] in
/--
If every local polynomial has total degree at most `d` and the fiber map is dominated, the
pulled-back polynomial-zero event has probability at most `d/|F|` (Schwartz–Zippel).
-/
theorem zero_event_bound_of_fiber_marginal
    {d : ℕ}
    (hdegree :
      ∀ i : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (localPolynomial i).totalDegree ≤ d)
    {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j)
    (hfiber :
      PointMarginalDomination (fiber i j hne hnonedge)) :
    eventProb (zero (K := K) (F := F) (n := n) G fiber i j hne hnonedge) ≤
      (d : ℝ) / (Fintype.card F : ℝ) := by
  exact
    eventProb_polynomial_spotting_failure_le_degree_div_card
      (K := F)
      (point := spotPoint (K := K) (F := F) (n := n) G fiber i j hne hnonedge)
      (spotPoint_marginal_of_fiber_marginal
        (K := K) (F := F) (n := n) G fiber hne hnonedge hfiber)
      (zero (K := K) (F := F) (n := n) G fiber i j hne hnonedge)
      ((G.intersectionChart hne hnonedge).discrepancyPolynomial localPolynomial)
      (G.chart_discrepancyPolynomial_ne_zero hne hnonedge)
      (G.chart_discrepancyPolynomial_totalDegree_le hdegree hne hnonedge)
      (fun w hw => hw)

omit [DecidableEq F] [Fintype Fˣ] in
/--
If the fiber map sends every graph common neighbor to a successful Section 8
pair fiber, then each common neighbor lies in the pulled-back bad event
or in the pulled-back polynomial-zero event.
-/
theorem common_neighbor_cover_of_success
    {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j)
    (hsuccess :
      ∀ w : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        commonNeighborEvent
            (plowDimFixedCoreSection8OffDiagonalRelation
              (K := K) (F := F) (k := n + 1) localPolynomial)
            i j w →
          plowDimFixedCoreSection8FiberSuccess
            (K := K) (F := F) (k := n + 1) B localPolynomial i j
            (fiber i j hne hnonedge w)) :
    ∀ w : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      commonNeighborEvent
          (plowDimFixedCoreSection8OffDiagonalRelation
            (K := K) (F := F) (k := n + 1) localPolynomial)
          i j w →
        bad (K := K) (F := F) (n := n) G fiber i j hne hnonedge w ∨
          zero (K := K) (F := F) (n := n) G fiber i j hne hnonedge w := by
  intro w hcommon
  exact G.success_cover i j hne hnonedge (fiber i j hne hnonedge w) (hsuccess w hcommon)

omit [Fintype Fˣ] in
/--
MR Lemma 7.1 for one nonedge: if the fiber map sends every common neighbor of the distinct
nonedge `(i, j)` to a successful fiber and is dominated by the uniform distribution, and every
local polynomial has total degree at most `d`, then the common-neighbor probability of `(i, j)`
is at most `1/|K| + d/|F|`. The proof is the union bound over the pulled-back bad event and the
pulled-back polynomial-zero event.
-/
theorem commonNeighborProb_le_of_fiber_marginal
    (G :
      SpottingGeometry
        (K := K) (F := F) (n := n) B localPolynomial)
    {d : ℕ}
    (hdegree :
      ∀ i : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (localPolynomial i).totalDegree ≤ d)
    {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j)
    (hsuccess :
      ∀ w : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        commonNeighborEvent
            (plowDimFixedCoreSection8OffDiagonalRelation
              (K := K) (F := F) (k := n + 1) localPolynomial)
            i j w →
          plowDimFixedCoreSection8FiberSuccess
            (K := K) (F := F) (k := n + 1) B localPolynomial i j
            (fiber i j hne hnonedge w))
    (hfiber :
      PointMarginalDomination (fiber i j hne hnonedge)) :
    commonNeighborProb
        (plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial)
        i j ≤
      1 / (Fintype.card K : ℝ) + (d : ℝ) / (Fintype.card F : ℝ) := by
  exact
    commonNeighborProb_le_bad_add_zero
      (plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial)
      i j
      (bad (K := K) (F := F) (n := n) G fiber i j hne hnonedge)
      (zero (K := K) (F := F) (n := n) G fiber i j hne hnonedge)
      (common_neighbor_cover_of_success
        (K := K) (F := F) (n := n) G fiber hne hnonedge hsuccess)
      (bad_event_bound_of_fiber_marginal
        (K := K) (F := F) (n := n) G fiber hne hnonedge hfiber)
      (zero_event_bound_of_fiber_marginal
        (K := K) (F := F) (n := n) G fiber hdegree hne hnonedge hfiber)

end PlowDimFixedCoreSection8CanonicalCommonNeighborFiber

/--
Distributional common-neighbor fiber data: a fiber map `fiber`, the success of every common
neighbor on its fiber (`common_neighbor_success`), and the condition that the induced pair-fiber
distribution is dominated by the uniform pair-fiber distribution (`fiber_marginal`).
-/
structure PlowDimFixedCoreSection8CanonicalCommonNeighborFiberDistribution
    (B : ManifoldAmbient F (n + 2) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F)
    (G :
      SpottingGeometry
        (K := K) (F := F) (n := n) B localPolynomial) where
  fiber :
    PlowDimFixedCoreSection8CommonNeighborToPairFiberMap
      (K := K) (F := F) (n := n) localPolynomial
  common_neighbor_success :
    ∀ i j w : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial i j) →
      commonNeighborEvent
          (plowDimFixedCoreSection8OffDiagonalRelation
            (K := K) (F := F) (k := n + 1) localPolynomial)
          i j w →
        plowDimFixedCoreSection8FiberSuccess
          (K := K) (F := F) (k := n + 1) B localPolynomial i j
          (fiber i j hne hnonedge w)
  fiber_marginal :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial i j) →
        PointMarginalDomination (fiber i j hne hnonedge)

namespace PlowDimFixedCoreSection8CommonNeighborFiberWitnessDistribution

variable {B : ManifoldAmbient F (n + 2) → F}
variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F (n + 1) →
    MvPolynomial (Fin (n + 1)) F}
variable {G :
  SpottingGeometry
    (K := K) (F := F) (n := n) B localPolynomial}
variable (W :
  PlowDimFixedCoreSection8CommonNeighborFiberWitnessDistribution
    (K := K) (F := F) (n := n) B localPolynomial)

omit [DecidableEq F] [Fintype Fˣ] in
/--
The distributional fiber data of a witness family with its marginal condition.
-/
def toCanonicalCommonNeighborFiberDistribution :
    PlowDimFixedCoreSection8CanonicalCommonNeighborFiberDistribution
      (K := K) (F := F) (n := n) B localPolynomial G where
  fiber :=
    plowDimFixedCoreSection8CommonNeighborToPairFiberMapOfWitnessFamily
      (K := K) (F := F) (n := n) W.witness
  common_neighbor_success :=
    common_neighbor_success_of_witnessFamily
      (K := K) (F := F) (n := n) W.witness
  fiber_marginal := W.fiber_marginal

end PlowDimFixedCoreSection8CommonNeighborFiberWitnessDistribution

namespace PlowDimFixedCoreSection8CanonicalCommonNeighborFiberDistribution

variable {B : ManifoldAmbient F (n + 2) → F}
variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F (n + 1) →
    MvPolynomial (Fin (n + 1)) F}
variable {G :
  SpottingGeometry
    (K := K) (F := F) (n := n) B localPolynomial}
variable (D :
  PlowDimFixedCoreSection8CanonicalCommonNeighborFiberDistribution
    (K := K) (F := F) (n := n) B localPolynomial G)

/--
The fiberization at `β = 1/|K|` given by distributional fiber data: the two probabilistic fields
of `PlowDimFixedCoreSection8CanonicalCommonNeighborFiberization` come from the
distinct-nonedge Section 8 bounds.
-/
def toFiberization :
    PlowDimFixedCoreSection8CanonicalCommonNeighborFiberization
      (K := K) (F := F) (n := n) B localPolynomial G
      (1 / (Fintype.card K : ℝ)) where
  fiber := D.fiber
  common_neighbor_success := D.common_neighbor_success
  bad_event_bound := by
    intro i j hne hnonedge
    exact
      PlowDimFixedCoreSection8CanonicalCommonNeighborFiber.bad_event_bound_of_fiber_marginal
        (K := K) (F := F) (n := n) G D.fiber hne hnonedge
        (D.fiber_marginal i j hne hnonedge)
  spotPoint_marginal := by
    intro i j hne hnonedge
    exact
      PlowDimFixedCoreSection8CanonicalCommonNeighborFiber.spotPoint_marginal_of_fiber_marginal
        (K := K) (F := F) (n := n) G D.fiber hne hnonedge
        (D.fiber_marginal i j hne hnonedge)

omit [Fintype Fˣ] in
/--
The incidence form of the MR Lemma 7.1 data, at `β = 1/|K|` and degree `d`, from distributional
fiber data. The incidence sample is the common-neighbor vertex itself; the fiber map supplies the
distinct-nonedge bad event and spotting point, and `common_neighbor_success` turns graph
common-neighbor adjacency into the distinct-nonedge fiber cover.
-/
def toCanonicalCommonNeighborIncidenceGeometry {d : ℕ}
    (hdegree :
      ∀ i : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (localPolynomial i).totalDegree ≤ d) :
    PlowDimFixedCoreSection8CanonicalCommonNeighborIncidenceGeometry
      (K := K) (F := F) (k := n + 1) localPolynomial
      (1 / (Fintype.card K : ℝ)) d where
  sameCarrierConsistent := G.sameCarrierConsistent
  Incidence := by
    intro _ _ _ _
    exact PlowDimRepresentedHyperplaneIndex K F (n + 1)
  incidenceFintype := by
    intro _ _ _ _
    infer_instance
  bad := PlowDimFixedCoreSection8CanonicalCommonNeighborFiber.bad
    (K := K) (F := F) (n := n) G D.fiber
  third := by
    intro _ _ _ _ w
    exact w
  spotPoint := PlowDimFixedCoreSection8CanonicalCommonNeighborFiber.spotPoint
    (K := K) (F := F) (n := n) G D.fiber
  discrepancy := by
    intro i j hne hnonedge
    exact (G.intersectionChart hne hnonedge).discrepancyPolynomial localPolynomial
  third_uniform := by
    intro _ _ _ _ _
    rfl
  bad_event_bound := by
    intro i j hne hnonedge
    exact
      PlowDimFixedCoreSection8CanonicalCommonNeighborFiber.bad_event_bound_of_fiber_marginal
        (K := K) (F := F) (n := n) G D.fiber hne hnonedge
        (D.fiber_marginal i j hne hnonedge)
  spotPoint_marginal := by
    intro i j hne hnonedge
    exact
      PlowDimFixedCoreSection8CanonicalCommonNeighborFiber.spotPoint_marginal_of_fiber_marginal
        (K := K) (F := F) (n := n) G D.fiber hne hnonedge
        (D.fiber_marginal i j hne hnonedge)
  discrepancy_ne_zero := by
    intro i j hne hnonedge
    exact G.chart_discrepancyPolynomial_ne_zero hne hnonedge
  discrepancy_totalDegree_le := by
    intro i j hne hnonedge
    exact G.chart_discrepancyPolynomial_totalDegree_le hdegree hne hnonedge
  incidence_cover := by
    intro i j hne hnonedge w hcommon hnotbad
    have hcover :=
      G.success_cover i j hne hnonedge (D.fiber i j hne hnonedge w)
        (D.common_neighbor_success i j w hne hnonedge hcommon)
    cases hcover with
    | inl hbad =>
        exact False.elim (hnotbad hbad)
    | inr hzero =>
        exact hzero

omit [Fintype Fˣ] in
/--
Lemma 7.1 bound from distributional fiber data: if every local polynomial has total degree at
most `d`, every distinct nonedge has common-neighbor probability at most `1/|K| + d/|F|`.
-/
theorem commonNeighborProb_le
    (D :
      PlowDimFixedCoreSection8CanonicalCommonNeighborFiberDistribution
        (K := K) (F := F) (n := n) B localPolynomial G)
    {d : ℕ}
    (hdegree :
      ∀ i : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (localPolynomial i).totalDegree ≤ d)
    {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j) :
    commonNeighborProb
        (plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial)
        i j ≤
      1 / (Fintype.card K : ℝ) + (d : ℝ) / (Fintype.card F : ℝ) := by
  exact
    PlowDimFixedCoreSection8CanonicalCommonNeighborFiber.commonNeighborProb_le_of_fiber_marginal
      (K := K) (F := F) (n := n) (fiber := D.fiber) (G := G)
      hdegree hne hnonedge
      (fun w hcommon => D.common_neighbor_success i j w hne hnonedge hcommon)
      (D.fiber_marginal i j hne hnonedge)

end PlowDimFixedCoreSection8CanonicalCommonNeighborFiberDistribution

end

end
end PCP.MRLowDegree
