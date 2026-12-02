import Probability.Events.Basic
import PCP.MRLowDegree.Section8.Incidence.PairFiberUniformity
import PCP.MRLowDegree.Section8.Canonical.CommonNeighborFiber
import PCP.MRLowDegree.Section8.Incidence.ChartFibration

/-!
# Conditional deterministic common-neighbour fiber maps

This leaf is a conditional adapter: if a deterministic common-neighbor-to-
pair-fiber map has the singleton-uniformity property recorded by
`PlowDimFixedCoreSection8PairFiberUniformMapFamily`, then it supplies the
`spotPoint_marginal` and `bad_event_bound` fields of
`PlowDimFixedCoreSection8CanonicalCommonNeighborFiberization`.

## The design

Marginal domination requires a constrained fiber map: for an arbitrary map the
`PointMarginalDomination` statement is **false** (a constant map is a
counterexample).  Singleton uniformity over all pair fibers also forces exact
divisibility of the represented sampler cardinality
(`PlowDimFixedCoreSection8PairFiberUniformMap.total_card_eq_pairFiber_mul_floor`).
The paper-faithful Lemma 7.1 route is the incidence sampler in
`DimensionInductionSection8CommonNeighborIncidenceFiberBad` and
`SuccessCoverWired`; this file records the deterministic finite bookkeeping as
a conditional route and does not construct that incidence sampler.

Under the singleton-uniformity assumption, this file lifts the induced map to
the common-neighbour fiberization interface using the following estimates:

* `pointMarginalDomination_fiberCanonical` — the canonical fiber map has
  dominated pair-fiber marginal at every distinct nonedge (Core A / §7.2);
* `pointMarginalDomination_comp` — a generic transfer lemma: a dominated point
  map post-composed with a dominated sample map is dominated (composition of
  pushforward-dominating maps is pushforward-dominating);
* `pointMarginalDomination_spotPointCanonical` — `G.spotPoint ∘ fiberCanonical`
  is dominated, by composing the chart spotting marginal `G.spotPoint_marginal`
  with the canonical-fiber PMD;
* `eventProb_badCanonical_le_inv_card` — the bad-geometry event under the
  canonical fiber has mass `≤ 1/|K|`, via the chart-incidence fibration
  estimate `eventProb_incidenceFiberBadGeometry_le_inv_card`.

-/

namespace PCP.MRLowDegree
open Probability PCP.DHK

open PCP.Graph
open Section8.DistinctNonedge
open ReedMuller (ManifoldAmbient)

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {n : ℕ}

/-! ## Generic PMD composition / transfer lemma -/

/--
**Composition of pushforward-dominating maps is pushforward-dominating.**

If a sample map `sample : Ω → Point` has dominated marginal and a point map
`g : Point → Point'` also has dominated marginal (over the uniform `Point`
measure), then the composite `g ∘ sample` has dominated marginal over `Point'`.

This is the transfer lemma used to push the canonical pair-fiber PMD through
the chart spotting point `G.spotPoint`.
-/
theorem pointMarginalDomination_comp
    {Ω Point Point' : Type*} [Fintype Ω] [Fintype Point] [Fintype Point']
    {sample : Ω → Point} {g : Point → Point'}
    (hsample : PointMarginalDomination sample)
    (hg : PointMarginalDomination g) :
    PointMarginalDomination (fun ω : Ω => g (sample ω)) := by
  intro E'
  -- `eventProb (E' ∘ g ∘ sample) ≤ eventProb_Point (E' ∘ g) ≤ eventProb_Point' E'`.
  calc
    eventProb (fun ω : Ω => E' (g (sample ω)))
        = eventProb (fun ω : Ω => (fun p : Point => E' (g p)) (sample ω)) := rfl
    _ ≤ eventProb (fun p : Point => E' (g p)) :=
          hsample (fun p : Point => E' (g p))
    _ ≤ eventProb E' := hg E'

/-! ## Deterministic common-neighbour fiber map from singleton-uniform data -/

/--
The deterministic common-neighbour fiber map induced by a singleton-uniform
family.  This is a conditional finite adapter, not a zero-input paper theorem.
-/
def fiberCanonical
    (P :
      PlowDimFixedCoreSection8PairFiberUniformMapFamily
        (K := K) (F := F) (n := n))
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F} :
    PlowDimFixedCoreSection8CommonNeighborToPairFiberMap
      (K := K) (F := F) (n := n) localPolynomial :=
  fun i j _hne _hnonedge => (P i j).fiber

omit [DecidableEq F] [Fintype Fˣ] in
/--
The canonical fiber map is definitionally the family's canonical pair-fiber
map.
-/
theorem fiberCanonical_eq
    (P :
      PlowDimFixedCoreSection8PairFiberUniformMapFamily
        (K := K) (F := F) (n := n))
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F} :
    fiberCanonical (K := K) (F := F) (n := n) P (localPolynomial := localPolynomial) =
      plowDimFixedCoreSection8PairFiberUniformCanonicalMap
        (K := K) (F := F) (n := n) (localPolynomial := localPolynomial)
        P :=
  rfl

/-! ## PMD of the deterministic fiber map -/

omit [DecidableEq F] [Fintype Fˣ] in
/--
**The canonical common-neighbour fiber map has dominated pair-fiber marginal.**

This is the TRUE §7.2 statement for the canonical geometric map.  Proved
`sorry`-free from the singleton-uniform Core A boundary.
-/
theorem pointMarginalDomination_fiberCanonical
    (P :
      PlowDimFixedCoreSection8PairFiberUniformMapFamily
        (K := K) (F := F) (n := n))
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F}
    (i j : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j) :
    PointMarginalDomination
      (fiberCanonical (K := K) (F := F) (n := n) P
        (localPolynomial := localPolynomial) i j hne hnonedge) :=
  (P i j).pointMarginalDomination
    (K := K) (F := F) (n := n)

/-! ## The canonical spotting point and its dominated marginal -/

omit [DecidableEq F] [Fintype Fˣ] in
/--
**The canonical spotting point has dominated marginal.**

The spotting point `G.spotPoint i j ∘ fiberCanonical` is the chart spotting
point composed with the canonical fiber map.  Since the canonical fiber map is
dominated (Prop 4.2) and the chart spotting point is dominated
(`G.spotPoint_marginal`), the composite is dominated by
`pointMarginalDomination_comp`.

This discharges the `spotPoint_marginal` field of the canonical common-neighbour
fiberization for the canonical fiber map, `sorry`-free.
-/
theorem pointMarginalDomination_spotPointCanonical
    (P :
      PlowDimFixedCoreSection8PairFiberUniformMapFamily
        (K := K) (F := F) (n := n))
    {B : ManifoldAmbient F (n + 2) → F}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F}
    (G :
      SpottingGeometry
        (K := K) (F := F) (n := n) B localPolynomial)
    (i j : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j) :
    PointMarginalDomination
      (PlowDimFixedCoreSection8CanonicalCommonNeighborFiber.spotPoint
        (K := K) (F := F) (n := n) G
        (fiberCanonical (K := K) (F := F) (n := n) P
          (localPolynomial := localPolynomial))
        i j hne hnonedge) := by
  show
    PointMarginalDomination
      (fun w : PlowDimRepresentedHyperplaneIndex K F (n + 1) =>
        G.spotPoint i j hne hnonedge
          (fiberCanonical (K := K) (F := F) (n := n)
            P (localPolynomial := localPolynomial) i j hne hnonedge w))
  exact
    pointMarginalDomination_comp
      (sample :=
        fiberCanonical (K := K) (F := F) (n := n)
          P (localPolynomial := localPolynomial) i j hne hnonedge)
      (g := G.spotPoint i j hne hnonedge)
      (pointMarginalDomination_fiberCanonical
        (K := K) (F := F) (n := n) P (localPolynomial := localPolynomial)
        i j hne hnonedge)
      (G.spotPoint_marginal i j hne hnonedge)

/-! ## The canonical bad-geometry event bound -/

omit [DecidableEq F] [Fintype Fˣ] in
/--
**The canonical bad-geometry event has mass `≤ 1/|K|`.**

The bad event under the canonical fiber map is the chart bad-geometry event
pulled back through the canonical fiber.  Since the canonical fiber map is
dominated (Prop 4.2), the chart-incidence fibration estimate
`eventProb_incidenceFiberBadGeometry_le_inv_card` (the Section 7.2 tangency
bound) yields the `1/|K|` mass.

This discharges the `bad_event_bound` field (with `β = 1/|K|`) for the
canonical fiber map, `sorry`-free.
-/
theorem eventProb_badCanonical_le_inv_card
    (P :
      PlowDimFixedCoreSection8PairFiberUniformMapFamily
        (K := K) (F := F) (n := n))
    {B : ManifoldAmbient F (n + 2) → F}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F}
    (G :
      SpottingGeometry
        (K := K) (F := F) (n := n) B localPolynomial)
    (i j : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j) :
    eventProb
        (PlowDimFixedCoreSection8CanonicalCommonNeighborFiber.bad
          (K := K) (F := F) (n := n) G
          (fiberCanonical (K := K) (F := F) (n := n) P
            (localPolynomial := localPolynomial))
          i j hne hnonedge) ≤
      1 / (Fintype.card K : ℝ) :=
  (G.intersectionChart hne hnonedge).eventProb_incidenceFiberBadGeometry_le_inv_card
    (fiber :=
      fiberCanonical (K := K) (F := F) (n := n)
        P (localPolynomial := localPolynomial) i j hne hnonedge)
    (pointMarginalDomination_fiberCanonical
      (K := K) (F := F) (n := n) P (localPolynomial := localPolynomial)
      i j hne hnonedge)

/-! ## The canonical common-neighbour fiberization (β = 1/|K|) -/

/--
**The canonical common-neighbour fiberization built from the canonical
geometric fiber map.**

Given the Core A singleton-uniformity theorem and the going-up common-neighbour
success bridge for the *canonical* fiber map, this assembles a
`PlowDimFixedCoreSection8CanonicalCommonNeighborFiberization` at bad-branch
mass `β = 1/|K|`.  Unlike the previous witness-based fiberization, its `.fiber`
field is the genuine canonical geometric map `fiberCanonical`, and both
distributional fields are
discharged from the canonical-map PMD proved above:

* `bad_event_bound` from `eventProb_badCanonical_le_inv_card`;
* `spotPoint_marginal` from `pointMarginalDomination_spotPointCanonical`.

The `common_neighbor_success` field — the §8.2 going-up bridge, orthogonal to
the marginal-domination content — is supplied as the typed input `hsuccess`.
No `sorry`.
-/
def canonicalCommonNeighborFiberization_canonical
    (P :
      PlowDimFixedCoreSection8PairFiberUniformMapFamily
        (K := K) (F := F) (n := n))
    {B : ManifoldAmbient F (n + 2) → F}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F}
    (G :
      SpottingGeometry
        (K := K) (F := F) (n := n) B localPolynomial)
    (hsuccess :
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
            (fiberCanonical (K := K) (F := F) (n := n) P
              (localPolynomial := localPolynomial) i j hne hnonedge w)) :
    PlowDimFixedCoreSection8CanonicalCommonNeighborFiberization
      (K := K) (F := F) (n := n) B localPolynomial G
      (1 / (Fintype.card K : ℝ)) where
  fiber :=
    fiberCanonical (K := K) (F := F) (n := n) P
      (localPolynomial := localPolynomial)
  common_neighbor_success := hsuccess
  bad_event_bound := fun i j hne hnonedge =>
    eventProb_badCanonical_le_inv_card
      (K := K) (F := F) (n := n) P G i j hne hnonedge
  spotPoint_marginal := fun i j hne hnonedge =>
    pointMarginalDomination_spotPointCanonical
      (K := K) (F := F) (n := n) P G i j hne hnonedge

end

end PCP.MRLowDegree
