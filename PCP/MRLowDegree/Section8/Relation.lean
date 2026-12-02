import PCP.MRLowDegree.Section8.FixedCore
import PCP.MRLowDegree.Section8.GoingUp.ConsistencyGraph

/-!
# Fixed-core Section 8 consistency relation

This module chooses the concrete hyperplane-pair relation used by the
represented fixed-core Section 8 data of Moshkovitz–Raz (MR), *Sub-constant error low degree
test of almost-linear size*.  Two represented hyperplanes are
raw-consistent when their selected local decoder polynomials agree at every
ambient point in the intersection of their represented carriers.  The graph
relation to which the MR graph-deletion and list-decoding argument is applied is the
off-diagonal version of this raw consistency predicate.

The sample-level polynomial-bad event is the corresponding successful
off-diagonal nonedge event.  With this choice, the nonedge classification
field of `Section8.FixedCore.FlatIndexed.Data` is immediate, while
the quantitative bound on that event stays a hypothesis of the constructors here; it is
supplied by the Section 7/8 geometry.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph Probability PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k d0 : ℕ}

/-- The represented ambient hyperplane attached to a Section 8 vertex. -/
def plowDimFixedCoreSection8Hyperplane
    (i : PlowDimRepresentedHyperplaneIndex K F k) :
    PlowDimRepresentedHyperplane K F k :=
  plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i

/--
The value of a local decoder polynomial at an ambient point of its represented
hyperplane carrier.
-/
def plowDimFixedCoreSection8LocalValue
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (i : PlowDimRepresentedHyperplaneIndex K F k)
    (x : ManifoldAmbient F (k + 1))
    (hx : x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier) :
    F :=
  MvPolynomial.eval
    ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).coordinateEquivCarrier.symm
      ⟨x, hx⟩)
    (localPolynomial i)

omit [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem plowDimFixedCoreSection8LocalValue_point
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (i : PlowDimRepresentedHyperplaneIndex K F k)
    (x : ManifoldAmbient F k) :
    plowDimFixedCoreSection8LocalValue
        (K := K) (F := F) (k := k) localPolynomial i
        ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point x)
        ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point_mem_carrier x) =
      MvPolynomial.eval x (localPolynomial i) := by
  let h := plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i
  have hpoint :
      h.point ((h.coordinateEquivCarrier).symm ⟨h.point x, h.point_mem_carrier x⟩) =
        h.point x := by
    exact congrArg Subtype.val
      ((h.coordinateEquivCarrier).apply_symm_apply ⟨h.point x, h.point_mem_carrier x⟩)
  have hcoord :
      (h.coordinateEquivCarrier).symm ⟨h.point x, h.point_mem_carrier x⟩ = x :=
    h.point_injective hpoint
  change MvPolynomial.eval
      ((h.coordinateEquivCarrier).symm ⟨h.point x, h.point_mem_carrier x⟩)
      (localPolynomial i) =
    MvPolynomial.eval x (localPolynomial i)
  rw [hcoord]

/--
Raw represented-hyperplane consistency: the two selected local polynomials
agree on the full ambient intersection of the two represented carriers.
-/
def plowDimFixedCoreSection8Consistent
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (i j : PlowDimRepresentedHyperplaneIndex K F k) : Prop :=
  ∀ (x : ManifoldAmbient F (k + 1))
    (hxi : x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier)
    (hxj : x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier),
      plowDimFixedCoreSection8LocalValue
          (K := K) (F := F) (k := k) localPolynomial i x hxi =
        plowDimFixedCoreSection8LocalValue
          (K := K) (F := F) (k := k) localPolynomial j x hxj

omit [DecidableEq F] [Fintype Fˣ] in
theorem plowDimFixedCoreSection8Consistent_symm
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    {i j : PlowDimRepresentedHyperplaneIndex K F k}
    (hij : plowDimFixedCoreSection8Consistent
      (K := K) (F := F) (k := k) localPolynomial i j) :
    plowDimFixedCoreSection8Consistent
      (K := K) (F := F) (k := k) localPolynomial j i := by
  intro x hxj hxi
  exact (hij x hxi hxj).symm

/--
The loopless Section 8 consistency graph on represented hyperplanes: `i` and `j` are adjacent
when `i ≠ j` and they are `plowDimFixedCoreSection8Consistent`.
-/
def plowDimFixedCoreSection8OffDiagonalRelation
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (i j : PlowDimRepresentedHyperplaneIndex K F k) : Prop :=
  offDiagonalRelation
    (plowDimFixedCoreSection8Consistent
      (K := K) (F := F) (k := k) localPolynomial) i j

omit [DecidableEq F] [Fintype Fˣ] in
theorem graphSymmetric_plowDimFixedCoreSection8OffDiagonalRelation
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) :
    GraphSymmetric
      (plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial) := by
  change GraphSymmetric
    (offDiagonalRelation
      (plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := k) localPolynomial))
  exact graphSymmetric_offDiagonalRelation
      (Consistent :=
        plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := k) localPolynomial)
      (fun _i _j hij => plowDimFixedCoreSection8Consistent_symm
        (K := K) (F := F) (k := k) hij)

omit [DecidableEq F] [Fintype Fˣ] in
theorem graphAdjLoopless_plowDimFixedCoreSection8OffDiagonalRelation
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) :
    GraphAdjLoopless
      (plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial) := by
  change GraphAdjLoopless
    (offDiagonalRelation
      (plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := k) localPolynomial))
  exact graphAdjLoopless_offDiagonalRelation
      (Consistent :=
        plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := k) localPolynomial)

omit [DecidableEq F] [Fintype Fˣ] in
theorem not_plowDimFixedCoreSection8OffDiagonalRelation_iff_not_consistent_of_ne
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    {i j : PlowDimRepresentedHyperplaneIndex K F k}
    (hne : i ≠ j) :
    ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial i j ↔
      ¬ plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := k) localPolynomial i j := by
  simpa [plowDimFixedCoreSection8OffDiagonalRelation] using
    (not_offDiagonalRelation_iff_not_consistent_of_ne
      (Consistent :=
        plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := k) localPolynomial)
      hne)

omit [DecidableEq F] [Fintype Fˣ] in
/--
Finite form of MR Lemma 7.1 (almost transitivity) for the represented fixed-core consistency
graph. The geometric `Bad` event and the polynomial-zero/spotting-failure `Zero` event enter as
the two hypotheses.
-/
theorem almostTransitive_plowDimFixedCoreSection8OffDiagonalRelation_of_bad_or_zero
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    {β ζ : ℝ}
    (Bad Zero :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k →
          PlowDimRepresentedHyperplaneIndex K F k → Prop)
    (hcover :
      ∀ i j w : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := k) localPolynomial i j →
        commonNeighborEvent
            (plowDimFixedCoreSection8OffDiagonalRelation
              (K := K) (F := F) (k := k) localPolynomial)
            i j w →
          Bad i j w ∨ Zero i j w)
    (hBad :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := k) localPolynomial i j →
          eventProb (Bad i j) ≤ β)
    (hZero :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := k) localPolynomial i j →
          eventProb (Zero i j) ≤ ζ) :
    AlmostTransitive
      (plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial)
      (β + ζ) := by
  change AlmostTransitive
    (offDiagonalRelation
      (plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := k) localPolynomial))
    (β + ζ)
  exact almostTransitive_offDiagonalRelation_of_raw_bad_or_zero
      (Consistent :=
        plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := k) localPolynomial)
      Bad Zero hcover hBad hZero

/-- The empty sample-level bad-geometry event, used when no geometric exceptions need to be
removed from the line samples. -/
def plowDimFixedCoreSection8NoBadGeom
    (_sample : PlowDimFixedCoreSection8LineSample K F k) : Prop :=
  False

omit [DecidableEq F] [Fintype Fˣ] in
theorem eventProb_plowDimFixedCoreSection8NoBadGeom :
    eventProb (plowDimFixedCoreSection8NoBadGeom (K := K) (F := F) (k := k)) =
      0 := by
  change eventProb (fun _sample : PlowDimFixedCoreSection8LineSample K F k => False) = 0
  exact eventProb_false

/--
Concrete sample-level polynomial-bad event: both represented hyperplane local
views succeed at the sampled point, but the hyperplane pair is an off-diagonal
nonedge of the chosen consistency graph.
-/
def plowDimFixedCoreSection8SuccessfulNonedgeBadPoly
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (sample : PlowDimFixedCoreSection8LineSample K F k) : Prop :=
  twoHyperplaneSuccessEvent
      (plowDimFixedCoreSection8LinePointSuccess
        (K := K) (F := F) (k := k) B localPolynomial) sample ∧
    ¬ plowDimFixedCoreSection8OffDiagonalRelation
      (K := K) (F := F) (k := k) localPolynomial sample.2.1 sample.2.2

omit [DecidableEq F] [Fintype Fˣ] in
theorem plowDimFixedCoreSection8SuccessfulNonedgeBadPoly_of_success_of_nonedge
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (sample : PlowDimFixedCoreSection8LineSample K F k)
    (hsuccess :
      twoHyperplaneSuccessEvent
        (plowDimFixedCoreSection8LinePointSuccess
          (K := K) (F := F) (k := k) B localPolynomial) sample)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial sample.2.1 sample.2.2) :
    plowDimFixedCoreSection8SuccessfulNonedgeBadPoly
      (K := K) (F := F) (k := k) B localPolynomial sample :=
  ⟨hsuccess, hnonedge⟩

namespace Section8.FixedCore.FlatIndexed.Data

variable [DecidableEq (MvPolynomial (Fin (k + 1)) F)]

/--
Build fixed-core Section 8 data using the concrete represented
hyperplane consistency relation and the concrete successful-nonedge
`BadPoly` event.
-/
def ofConsistencyRelationAlmostTransitive
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    {hk : 2 ≤ k}
    {B : ManifoldAmbient F (k + 1) → F}
    {A : DeterministicSpacePointOracle K F (k + 1) d0}
    {c : PlanePointFixedCore F}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    {lower τ εAT α δPair eps βGeom ζ : ℝ}
    (hAT :
      AlmostTransitive
        (plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial) εAT)
    (hα_nonneg : 0 ≤ α)
    (hAT_budget : εAT ≤ α ^ (2 : ℕ))
    (hδPair_pos : 0 < δPair)
    (hδPair : 8 * α ≤ δPair)
    (hlarge :
      ∀ Efinal :
          PlowDimRepresentedHyperplaneIndex K F k →
            PlowDimRepresentedHyperplaneIndex K F k → Prop,
        ConcreteGraphDeletionDescendant α
            (plowDimFixedCoreSection8OffDiagonalRelation
              (K := K) (F := F) (k := k) localPolynomial)
            Efinal →
        ComponentGraphPartitionResult
            (plowDimFixedCoreSection8OffDiagonalRelation
              (K := K) (F := F) (k := k) localPolynomial)
            Efinal α →
          ∀ i : Finset (PlowDimRepresentedHyperplaneIndex K F k),
            i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
              ∃ P : MvPolynomial (Fin (k + 1)) F,
                CandidateDegreeBound (F := F) k d0 P ∧
                  ∀ v : PlowDimRepresentedHyperplaneIndex K F k,
                    graphComponentPart Efinal v = i →
                      plowDimFixedCoreSection8PairExplains
                        (K := K) (F := F) (k := k) localPolynomial P v)
    (BadGeom : PlowDimFixedCoreSection8LineSample K F k → Prop)
    (hε_pos : 0 < eps)
    (hε_le : eps ≤ 1 / (Fintype.card F : ℝ) - τ)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly :
      eventProb
        (plowDimFixedCoreSection8SuccessfulNonedgeBadPoly
          (K := K) (F := F) (k := k) B localPolynomial) ≤ ζ)
    (hbudget :
      (4 / δPair) * (1 / ((Fintype.card K : ℝ) * eps ^ (2 : ℕ))) <
        lower ^ (2 : ℕ) - ((δPair + βGeom) + ζ)) :
    Section8.FixedCore.FlatIndexed.Data
      (K := K) (F := F) (d0 := d0)
      hk B A c localPolynomial lower τ :=
  ofAlmostTransitive
    (K := K) (F := F) (d0 := d0) (k := k)
    (hk := hk) (B := B) (A := A) (c := c)
    (localPolynomial := localPolynomial)
    (lower := lower) (τ := τ) (εAT := εAT) (α := α)
    (δPair := δPair) (eps := eps) (βGeom := βGeom) (ζ := ζ)
    (E := plowDimFixedCoreSection8OffDiagonalRelation
      (K := K) (F := F) (k := k) localPolynomial)
    hAT
    (graphSymmetric_plowDimFixedCoreSection8OffDiagonalRelation
      (K := K) (F := F) (k := k) localPolynomial)
    (graphAdjLoopless_plowDimFixedCoreSection8OffDiagonalRelation
      (K := K) (F := F) (k := k) localPolynomial)
    hα_nonneg hAT_budget hδPair_pos hδPair hlarge
    BadGeom
    (plowDimFixedCoreSection8SuccessfulNonedgeBadPoly
      (K := K) (F := F) (k := k) B localPolynomial)
    hε_pos hε_le
    (fun sample hsuccess hnonedge =>
      plowDimFixedCoreSection8SuccessfulNonedgeBadPoly_of_success_of_nonedge
        (K := K) (F := F) (k := k) B localPolynomial sample hsuccess hnonedge)
    hBadGeom hBadPoly hbudget

/--
Variant of `ofConsistencyRelationAlmostTransitive` in which the subfield-line sampler budget is
expressed through any `δ` at least the MR Theorem 21 lower bound
`mrTheorem21DeltaLowerBound K F (k + 1) d0`.
-/
def ofConsistencyRelationAlmostTransitiveMRTheorem21Budget
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    {hk : 2 ≤ k}
    {B : ManifoldAmbient F (k + 1) → F}
    {A : DeterministicSpacePointOracle K F (k + 1) d0}
    {c : PlanePointFixedCore F}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    {lower τ εAT α δPair eps βGeom ζ δ : ℝ}
    (hδ_bound : mrTheorem21DeltaLowerBound K F (k + 1) d0 ≤ δ)
    (hAT :
      AlmostTransitive
        (plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial) εAT)
    (hα_nonneg : 0 ≤ α)
    (hAT_budget : εAT ≤ α ^ (2 : ℕ))
    (hδPair_pos : 0 < δPair)
    (hδPair : 8 * α ≤ δPair)
    (hlarge :
      ∀ Efinal :
          PlowDimRepresentedHyperplaneIndex K F k →
            PlowDimRepresentedHyperplaneIndex K F k → Prop,
        ConcreteGraphDeletionDescendant α
            (plowDimFixedCoreSection8OffDiagonalRelation
              (K := K) (F := F) (k := k) localPolynomial)
            Efinal →
        ComponentGraphPartitionResult
            (plowDimFixedCoreSection8OffDiagonalRelation
              (K := K) (F := F) (k := k) localPolynomial)
            Efinal α →
          ∀ i : Finset (PlowDimRepresentedHyperplaneIndex K F k),
            i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
              ∃ P : MvPolynomial (Fin (k + 1)) F,
                CandidateDegreeBound (F := F) k d0 P ∧
                  ∀ v : PlowDimRepresentedHyperplaneIndex K F k,
                    graphComponentPart Efinal v = i →
                      plowDimFixedCoreSection8PairExplains
                        (K := K) (F := F) (k := k) localPolynomial P v)
    (BadGeom : PlowDimFixedCoreSection8LineSample K F k → Prop)
    (hε_pos : 0 < eps)
    (hε_le : eps ≤ 1 / (Fintype.card F : ℝ) - τ)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly :
      eventProb
        (plowDimFixedCoreSection8SuccessfulNonedgeBadPoly
          (K := K) (F := F) (k := k) B localPolynomial) ≤ ζ)
    (hbudget :
      (4 / δPair) * (2 * δ / eps ^ (2 : ℕ)) <
        lower ^ (2 : ℕ) - ((δPair + βGeom) + ζ)) :
    Section8.FixedCore.FlatIndexed.Data
      (K := K) (F := F) (d0 := d0)
      hk B A c localPolynomial lower τ :=
  ofAlmostTransitiveMRTheorem21Budget
    (K := K) (F := F) (d0 := d0) (k := k)
    (hk := hk) (B := B) (A := A) (c := c)
    (localPolynomial := localPolynomial)
    (lower := lower) (τ := τ) (εAT := εAT) (α := α)
    (δPair := δPair) (eps := eps) (βGeom := βGeom) (ζ := ζ)
    (δ := δ)
    (E := plowDimFixedCoreSection8OffDiagonalRelation
      (K := K) (F := F) (k := k) localPolynomial)
    hδ_bound hAT
    (graphSymmetric_plowDimFixedCoreSection8OffDiagonalRelation
      (K := K) (F := F) (k := k) localPolynomial)
    (graphAdjLoopless_plowDimFixedCoreSection8OffDiagonalRelation
      (K := K) (F := F) (k := k) localPolynomial)
    hα_nonneg hAT_budget hδPair_pos hδPair hlarge
    BadGeom
    (plowDimFixedCoreSection8SuccessfulNonedgeBadPoly
      (K := K) (F := F) (k := k) B localPolynomial)
    hε_pos hε_le
    (fun sample hsuccess hnonedge =>
      plowDimFixedCoreSection8SuccessfulNonedgeBadPoly_of_success_of_nonedge
        (K := K) (F := F) (k := k) B localPolynomial sample hsuccess hnonedge)
    hBadGeom hBadPoly hbudget

/--
Variant of `ofConsistencyRelationAlmostTransitiveMRTheorem21Budget` with the bad events fixed:
the sample-level `BadGeom` event is empty (`plowDimFixedCoreSection8NoBadGeom`) and `ζ` is the
probability of the concrete successful-nonedge event itself.
-/
def ofConsistencyRelationAlmostTransitiveMRTheorem21ExactBadEvents
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    {hk : 2 ≤ k}
    {B : ManifoldAmbient F (k + 1) → F}
    {A : DeterministicSpacePointOracle K F (k + 1) d0}
    {c : PlanePointFixedCore F}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    {lower τ εAT α δPair eps δ : ℝ}
    (hδ_bound : mrTheorem21DeltaLowerBound K F (k + 1) d0 ≤ δ)
    (hAT :
      AlmostTransitive
        (plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial) εAT)
    (hα_nonneg : 0 ≤ α)
    (hAT_budget : εAT ≤ α ^ (2 : ℕ))
    (hδPair_pos : 0 < δPair)
    (hδPair : 8 * α ≤ δPair)
    (hlarge :
      ∀ Efinal :
          PlowDimRepresentedHyperplaneIndex K F k →
            PlowDimRepresentedHyperplaneIndex K F k → Prop,
        ConcreteGraphDeletionDescendant α
            (plowDimFixedCoreSection8OffDiagonalRelation
              (K := K) (F := F) (k := k) localPolynomial)
            Efinal →
        ComponentGraphPartitionResult
            (plowDimFixedCoreSection8OffDiagonalRelation
              (K := K) (F := F) (k := k) localPolynomial)
            Efinal α →
          ∀ i : Finset (PlowDimRepresentedHyperplaneIndex K F k),
            i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
              ∃ P : MvPolynomial (Fin (k + 1)) F,
                CandidateDegreeBound (F := F) k d0 P ∧
                  ∀ v : PlowDimRepresentedHyperplaneIndex K F k,
                    graphComponentPart Efinal v = i →
                      plowDimFixedCoreSection8PairExplains
                        (K := K) (F := F) (k := k) localPolynomial P v)
    (hε_pos : 0 < eps)
    (hε_le : eps ≤ 1 / (Fintype.card F : ℝ) - τ)
    (hbudget :
      (4 / δPair) * (2 * δ / eps ^ (2 : ℕ)) <
        lower ^ (2 : ℕ) -
          ((δPair + 0) +
            eventProb
              (plowDimFixedCoreSection8SuccessfulNonedgeBadPoly
                (K := K) (F := F) (k := k) B localPolynomial))) :
    Section8.FixedCore.FlatIndexed.Data
      (K := K) (F := F) (d0 := d0)
      hk B A c localPolynomial lower τ :=
  ofConsistencyRelationAlmostTransitiveMRTheorem21Budget
    (K := K) (F := F) (d0 := d0) (k := k)
    (hk := hk) (B := B) (A := A) (c := c)
    (localPolynomial := localPolynomial)
    (lower := lower) (τ := τ) (εAT := εAT) (α := α)
    (δPair := δPair) (eps := eps) (βGeom := 0)
    (ζ :=
      eventProb
        (plowDimFixedCoreSection8SuccessfulNonedgeBadPoly
          (K := K) (F := F) (k := k) B localPolynomial))
    (δ := δ)
    hδ_bound hAT hα_nonneg hAT_budget hδPair_pos hδPair hlarge
    (plowDimFixedCoreSection8NoBadGeom (K := K) (F := F) (k := k))
    hε_pos hε_le
    (by
      rw [eventProb_plowDimFixedCoreSection8NoBadGeom])
    le_rfl
    hbudget

end Section8.FixedCore.FlatIndexed.Data

end

end
end PCP.MRLowDegree
