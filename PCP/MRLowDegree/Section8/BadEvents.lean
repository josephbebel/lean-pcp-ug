import PCP.MRLowDegree.Section8.Relation
import PCP.MRLowDegree.Section8.Spotting.AlmostTransitive

/-!
# Section 8 bad events from geometric covers

Bounds on the two bad events of Section 8 of Moshkovitz–Raz, *Sub-constant error low degree
test of almost-linear size*, for represented hyperplanes, assuming the geometric covers that the
paper's proofs construct:

* for Lemma 7.1 (almost transitivity of the off-diagonal consistency relation), every common
  neighbor of an inconsistent pair is covered by a bad-geometry event or by vanishing of a nonzero
  discrepancy polynomial at a spotting point in the inconsistent intersection;
* for the sample-level `BadPoly` event, every successful off-diagonal nonedge sample is covered,
  fiber by fiber, by a bad-geometry event or by vanishing of the spotting polynomial.

From these covers the file proves the finite union bounds, the lift from fibers to the product
sample space, and the Schwartz–Zippel estimate for the spotting events. The final bound on
`BadPoly` is `1/|K| + d/|F|`.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k : ℕ}

/--
The Section 8 sample fiber left after fixing the two represented hyperplanes:
an independent ambient line direction and a chart point in the left
hyperplane coordinate space.
-/
abbrev PlowDimFixedCoreSection8PairFiber
    (K F : Type*) [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F]
    (k : ℕ) :=
  PlowDimFixedCoreSection8LineCore K k × ManifoldAmbient F k

/-- Two fixed represented hyperplanes both succeed on a Section 8 fiber sample. -/
def plowDimFixedCoreSection8FiberSuccess
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (i j : PlowDimRepresentedHyperplaneIndex K F k)
    (fiber : PlowDimFixedCoreSection8PairFiber K F k) : Prop :=
  twoHyperplaneSuccessEvent
    (plowDimFixedCoreSection8LinePointSuccess
      (K := K) (F := F) (k := k) B localPolynomial)
    (fiber, (i, j))

/-- The event that the discrepancy polynomial of `(i, j)` vanishes at the spotting point chosen
for the common neighbor `w`: the polynomial case of the spotting argument for Lemma 7.1. -/
def plowDimFixedCoreSection8CommonNeighborSpottingZero
    {n : ℕ}
    (spotPoint :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k →
          PlowDimRepresentedHyperplaneIndex K F k → Fin n → F)
    (discrepancy :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin n) F)
    (i j w : PlowDimRepresentedHyperplaneIndex K F k) : Prop :=
  MvPolynomial.eval (spotPoint i j w) (discrepancy i j) = 0

/-- The event that the discrepancy polynomial of `(i, j)` vanishes at the spotting point of the
fiber sample: the polynomial case of the Section 8 `BadPoly` bound for a fixed pair. -/
def plowDimFixedCoreSection8FiberSpottingZero
    {n : ℕ}
    (spotPoint :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k →
          PlowDimFixedCoreSection8PairFiber K F k → Fin n → F)
    (discrepancy :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin n) F)
    (i j : PlowDimRepresentedHyperplaneIndex K F k)
    (fiber : PlowDimFixedCoreSection8PairFiber K F k) : Prop :=
  MvPolynomial.eval (spotPoint i j fiber) (discrepancy i j) = 0

omit [Fintype Fˣ] in
/--
Schwartz–Zippel bound for the common-neighbor spotting event: if the spotting point's
marginal dominates the uniform distribution (`PointMarginalDomination`) and the discrepancy is a
nonzero polynomial of total degree at most `d`, the event has probability at most `d / |F|`.
-/
theorem eventProb_plowDimFixedCoreSection8CommonNeighborSpottingZero_le_degree_div_card
    {n d : ℕ}
    (spotPoint :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k →
          PlowDimRepresentedHyperplaneIndex K F k → Fin n → F)
    (discrepancy :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin n) F)
    {i j : PlowDimRepresentedHyperplaneIndex K F k}
    (hpoint : PointMarginalDomination (spotPoint i j))
    (hdisc_ne : discrepancy i j ≠ 0)
    (hdisc_deg : (discrepancy i j).totalDegree ≤ d) :
    eventProb
        (plowDimFixedCoreSection8CommonNeighborSpottingZero
          (K := K) (F := F) (k := k) spotPoint discrepancy i j) ≤
      (d : ℝ) / (Fintype.card F : ℝ) := by
  exact
    eventProb_polynomial_spotting_failure_le_degree_div_card
      (point := spotPoint i j) hpoint
      (plowDimFixedCoreSection8CommonNeighborSpottingZero
        (K := K) (F := F) (k := k) spotPoint discrepancy i j)
      (discrepancy i j) hdisc_ne hdisc_deg
      (fun w hw => hw)

omit [Fintype Fˣ] in
/--
Lemma 7.1 for represented hyperplanes, in spotting form. Assume that, for every pair `i ≠ j`
that is not consistent, every common neighbor `w` lies in `Bad i j` or in the spotting event,
`Bad i j` has probability at most `β`, the spotting point satisfies `PointMarginalDomination`,
and the discrepancy is nonzero of total degree at most `d`. Then the off-diagonal consistency
relation is `(β + d / |F|)`-almost transitive. The covering hypothesis is the geometric content
of the paper's proof; this theorem supplies the counting and the Schwartz–Zippel step.
-/
theorem almostTransitive_plowDimFixedCoreSection8OffDiagonalRelation_of_commonNeighbor_spotting
    {n d : ℕ} {β : ℝ}
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (Bad :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k →
          PlowDimRepresentedHyperplaneIndex K F k → Prop)
    (spotPoint :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k →
          PlowDimRepresentedHyperplaneIndex K F k → Fin n → F)
    (discrepancy :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin n) F)
    (hcover :
      ∀ i j w : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := k) localPolynomial i j →
        commonNeighborEvent
            (plowDimFixedCoreSection8OffDiagonalRelation
              (K := K) (F := F) (k := k) localPolynomial)
            i j w →
          Bad i j w ∨
            plowDimFixedCoreSection8CommonNeighborSpottingZero
              (K := K) (F := F) (k := k) spotPoint discrepancy i j w)
    (hBad :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := k) localPolynomial i j →
          eventProb (Bad i j) ≤ β)
    (hpoint :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := k) localPolynomial i j →
          PointMarginalDomination (spotPoint i j))
    (hdisc_ne :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := k) localPolynomial i j →
          discrepancy i j ≠ 0)
    (hdisc_deg :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := k) localPolynomial i j →
          (discrepancy i j).totalDegree ≤ d) :
    AlmostTransitive
      (plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial)
      (β + (d : ℝ) / (Fintype.card F : ℝ)) := by
  have hAT :
      AlmostTransitive
        (offDiagonalRelation
          (plowDimFixedCoreSection8Consistent
            (K := K) (F := F) (k := k) localPolynomial))
        (β + (d : ℝ) / (Fintype.card F : ℝ)) :=
    almostTransitive_offDiagonalRelation_of_raw_bad_or_spotting
      (V := PlowDimRepresentedHyperplaneIndex K F k)
      (K := F)
      (Consistent :=
        plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := k) localPolynomial)
      Bad spotPoint discrepancy
      (by
        intro i j w hne hnon hcommon
        exact hcover i j w hne hnon (by
          change commonNeighborEvent
            (offDiagonalRelation
              (plowDimFixedCoreSection8Consistent
                (K := K) (F := F) (k := k) localPolynomial))
            i j w
          exact hcommon))
      hBad hpoint hdisc_ne hdisc_deg
  change AlmostTransitive
    (offDiagonalRelation
      (plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := k) localPolynomial))
    (β + (d : ℝ) / (Fintype.card F : ℝ))
  exact hAT

omit [Fintype Fˣ] in
/--
Counting version of
`almostTransitive_plowDimFixedCoreSection8OffDiagonalRelation_of_commonNeighbor_spotting`:
the bound on `Bad i j` is stated as `|Bad i j| ≤ β · |Index|`, the form closest to the paper's
incidence estimate for bad geometry.
-/
theorem almostTransitive_plowDimFixedCoreSection8OffDiagonalRelation_of_commonNeighbor_spotting_card
    {n d : ℕ} {β : ℝ}
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (Bad :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k →
          PlowDimRepresentedHyperplaneIndex K F k → Prop)
    (spotPoint :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k →
          PlowDimRepresentedHyperplaneIndex K F k → Fin n → F)
    (discrepancy :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin n) F)
    (hcover :
      ∀ i j w : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := k) localPolynomial i j →
        commonNeighborEvent
            (plowDimFixedCoreSection8OffDiagonalRelation
              (K := K) (F := F) (k := k) localPolynomial)
            i j w →
          Bad i j w ∨
            plowDimFixedCoreSection8CommonNeighborSpottingZero
              (K := K) (F := F) (k := k) spotPoint discrepancy i j w)
    (hBad :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := k) localPolynomial i j →
          (vertexEventCard (Bad i j) : ℝ) ≤
            β * (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ))
    (hpoint :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := k) localPolynomial i j →
          PointMarginalDomination (spotPoint i j))
    (hdisc_ne :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := k) localPolynomial i j →
          discrepancy i j ≠ 0)
    (hdisc_deg :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := k) localPolynomial i j →
          (discrepancy i j).totalDegree ≤ d) :
    AlmostTransitive
      (plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial)
      (β + (d : ℝ) / (Fintype.card F : ℝ)) := by
  apply
    almostTransitive_plowDimFixedCoreSection8OffDiagonalRelation_of_commonNeighbor_spotting
      (K := K) (F := F) (k := k)
      (localPolynomial := localPolynomial)
      Bad spotPoint discrepancy hcover ?_ hpoint hdisc_ne hdisc_deg
  intro i j hne hnon
  exact eventProb_vertex_le_of_card_le (Bad i j) (hBad i j hne hnon)

omit [Fintype Fˣ] in
/--
Schwartz–Zippel bound for the fixed-pair spotting event on Section 8 sample fibers: under
`PointMarginalDomination` and a nonzero discrepancy of total degree at most `d`, the event has
probability at most `d / |F|`.
-/
theorem eventProb_plowDimFixedCoreSection8FiberSpottingZero_le_degree_div_card
    {n d : ℕ}
    (spotPoint :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k →
          PlowDimFixedCoreSection8PairFiber K F k → Fin n → F)
    (discrepancy :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin n) F)
    {i j : PlowDimRepresentedHyperplaneIndex K F k}
    (hpoint : PointMarginalDomination (spotPoint i j))
    (hdisc_ne : discrepancy i j ≠ 0)
    (hdisc_deg : (discrepancy i j).totalDegree ≤ d) :
    eventProb
        (plowDimFixedCoreSection8FiberSpottingZero
          (K := K) (F := F) (k := k) spotPoint discrepancy i j) ≤
      (d : ℝ) / (Fintype.card F : ℝ) := by
  exact
    eventProb_polynomial_spotting_failure_le_degree_div_card
      (point := spotPoint i j) hpoint
      (plowDimFixedCoreSection8FiberSpottingZero
        (K := K) (F := F) (k := k) spotPoint discrepancy i j)
      (discrepancy i j) hdisc_ne hdisc_deg
      (fun fiber hfiber => hfiber)

omit [DecidableEq F] [Fintype Fˣ] in
/--
Fiberwise cover bound for the Section 8 successful-nonedge event. If, for every off-diagonal
nonedge `(i, j)`, every successful fiber sample lies in `Bad i j` or in `Zero i j`, with
probabilities at most `β ≥ 0` and `ζ ≥ 0`, then the event on the full product sample space has
probability at most `β + ζ`.
-/
theorem eventProb_plowDimFixedCoreSection8SuccessfulNonedgeBadPoly_le_bad_add_zero_of_fiber_cover
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (Bad Zero :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k →
          PlowDimFixedCoreSection8PairFiber K F k → Prop)
    {β ζ : ℝ}
    (hβ_nonneg : 0 ≤ β) (hζ_nonneg : 0 ≤ ζ)
    (hcover :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          ∀ fiber : PlowDimFixedCoreSection8PairFiber K F k,
            plowDimFixedCoreSection8FiberSuccess
              (K := K) (F := F) (k := k) B localPolynomial i j fiber →
              Bad i j fiber ∨ Zero i j fiber)
    (hBad :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          eventProb (Bad i j) ≤ β)
    (hZero :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          eventProb (Zero i j) ≤ ζ) :
    eventProb
        (plowDimFixedCoreSection8SuccessfulNonedgeBadPoly
          (K := K) (F := F) (k := k) B localPolynomial) ≤
      β + ζ := by
  classical
  let : Nonempty (PlowDimRepresentedHyperplaneIndex K F k) :=
    plowDimRepresentedHyperplaneIndex_nonempty (K := K) (F := F) (k := k)
  apply eventProb_prod_le_of_left_fiber_bound
    (A := PlowDimFixedCoreSection8PairFiber K F k)
    (B :=
      PlowDimRepresentedHyperplaneIndex K F k ×
        PlowDimRepresentedHyperplaneIndex K F k)
    (E := fun sample =>
      plowDimFixedCoreSection8SuccessfulNonedgeBadPoly
        (K := K) (F := F) (k := k) B localPolynomial sample)
  intro pair
  by_cases hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial pair.1 pair.2
  · have hmono :
        eventProb (fun fiber : PlowDimFixedCoreSection8PairFiber K F k =>
            plowDimFixedCoreSection8SuccessfulNonedgeBadPoly
              (K := K) (F := F) (k := k) B localPolynomial (fiber, pair)) ≤
          eventProb (fun fiber : PlowDimFixedCoreSection8PairFiber K F k =>
            Bad pair.1 pair.2 fiber ∨ Zero pair.1 pair.2 fiber) := by
        apply eventProb_mono
        intro fiber hfiber
        exact hcover pair.1 pair.2 hnonedge fiber hfiber.1
    have hor :
        eventProb (fun fiber : PlowDimFixedCoreSection8PairFiber K F k =>
          Bad pair.1 pair.2 fiber ∨ Zero pair.1 pair.2 fiber) ≤
        eventProb (Bad pair.1 pair.2) + eventProb (Zero pair.1 pair.2) :=
      eventProb_or_le (Bad pair.1 pair.2) (Zero pair.1 pair.2)
    exact hmono.trans (hor.trans (by
      nlinarith [hBad pair.1 pair.2 hnonedge, hZero pair.1 pair.2 hnonedge]))
  · have hfalse :
        (fun fiber : PlowDimFixedCoreSection8PairFiber K F k =>
            plowDimFixedCoreSection8SuccessfulNonedgeBadPoly
              (K := K) (F := F) (k := k) B localPolynomial (fiber, pair)) =
          fun _fiber : PlowDimFixedCoreSection8PairFiber K F k => False := by
        funext fiber
        apply propext
        constructor
        · intro hfiber
          exact False.elim (hnonedge hfiber.2)
        · intro h
          exact False.elim h
    rw [hfalse, eventProb_false]
    nlinarith

omit [Fintype Fˣ] in
/--
Section 8 `BadPoly` bound from fiberwise bad geometry of probability at most `β ≥ 0` and a
Schwartz–Zippel spotting polynomial of degree at most `d` for every off-diagonal nonedge: the
successful-nonedge event has probability at most `β + d / |F|`.
-/
theorem eventProb_plowDimFixedCoreSection8SuccessfulNonedgeBadPoly_le_bad_add_degree_div_card_of_fiber_spotting
    {n d : ℕ}
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (Bad :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k →
          PlowDimFixedCoreSection8PairFiber K F k → Prop)
    (spotPoint :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k →
          PlowDimFixedCoreSection8PairFiber K F k → Fin n → F)
    (discrepancy :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin n) F)
    {β : ℝ}
    (hβ_nonneg : 0 ≤ β)
    (hcover :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          ∀ fiber : PlowDimFixedCoreSection8PairFiber K F k,
            plowDimFixedCoreSection8FiberSuccess
              (K := K) (F := F) (k := k) B localPolynomial i j fiber →
              Bad i j fiber ∨
                plowDimFixedCoreSection8FiberSpottingZero
                  (K := K) (F := F) (k := k) spotPoint discrepancy i j fiber)
    (hBad :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          eventProb (Bad i j) ≤ β)
    (hpoint :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          PointMarginalDomination (spotPoint i j))
    (hdisc_ne :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          discrepancy i j ≠ 0)
    (hdisc_deg :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          (discrepancy i j).totalDegree ≤ d) :
    eventProb
        (plowDimFixedCoreSection8SuccessfulNonedgeBadPoly
          (K := K) (F := F) (k := k) B localPolynomial) ≤
      β + (d : ℝ) / (Fintype.card F : ℝ) := by
  have hcardF_pos : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hzero_nonneg : 0 ≤ (d : ℝ) / (Fintype.card F : ℝ) := by
    exact div_nonneg (Nat.cast_nonneg d) (le_of_lt hcardF_pos)
  apply
    eventProb_plowDimFixedCoreSection8SuccessfulNonedgeBadPoly_le_bad_add_zero_of_fiber_cover
      (K := K) (F := F) (k := k)
      B localPolynomial Bad
      (plowDimFixedCoreSection8FiberSpottingZero
        (K := K) (F := F) (k := k) spotPoint discrepancy)
      hβ_nonneg hzero_nonneg hcover hBad
  intro i j hnonedge
  exact
    eventProb_plowDimFixedCoreSection8FiberSpottingZero_le_degree_div_card
      (K := K) (F := F) (k := k)
      spotPoint discrepancy
      (hpoint i j hnonedge) (hdisc_ne i j hnonedge) (hdisc_deg i j hnonedge)

omit [Fintype Fˣ] in
/--
The Section 8 bound with the paper's constants: bad geometry of probability at most `1 / |K|`
and degree-`d` spotting over `F` bound the successful-nonedge event by `1 / |K| + d / |F|`.
-/
theorem eventProb_plowDimFixedCoreSection8SuccessfulNonedgeBadPoly_le_inv_card_add_degree_div_card_of_fiber_spotting
    {n d : ℕ}
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (Bad :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k →
          PlowDimFixedCoreSection8PairFiber K F k → Prop)
    (spotPoint :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k →
          PlowDimFixedCoreSection8PairFiber K F k → Fin n → F)
    (discrepancy :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin n) F)
    (hcover :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          ∀ fiber : PlowDimFixedCoreSection8PairFiber K F k,
            plowDimFixedCoreSection8FiberSuccess
              (K := K) (F := F) (k := k) B localPolynomial i j fiber →
              Bad i j fiber ∨
                plowDimFixedCoreSection8FiberSpottingZero
                  (K := K) (F := F) (k := k) spotPoint discrepancy i j fiber)
    (hBad :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          eventProb (Bad i j) ≤ 1 / (Fintype.card K : ℝ))
    (hpoint :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          PointMarginalDomination (spotPoint i j))
    (hdisc_ne :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          discrepancy i j ≠ 0)
    (hdisc_deg :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          (discrepancy i j).totalDegree ≤ d) :
    eventProb
        (plowDimFixedCoreSection8SuccessfulNonedgeBadPoly
          (K := K) (F := F) (k := k) B localPolynomial) ≤
      1 / (Fintype.card K : ℝ) + (d : ℝ) / (Fintype.card F : ℝ) := by
  have hcardK_pos : 0 < (Fintype.card K : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  exact
    eventProb_plowDimFixedCoreSection8SuccessfulNonedgeBadPoly_le_bad_add_degree_div_card_of_fiber_spotting
      (K := K) (F := F) (k := k)
      B localPolynomial Bad spotPoint discrepancy
      (by positivity)
      hcover hBad hpoint hdisc_ne hdisc_deg

end

end
end PCP.MRLowDegree
