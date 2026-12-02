import PCP.MRLowDegree.Section8.Canonical.SamplerCounting
import PCP.MRLowDegree.Section8.Spotting.CarrierNonedge

/-!
# The Section 8 spotting point and its dominated marginal

This file constructs the probabilistic part of the Section 8 spotting geometry of
Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*.

The distinct-nonedge spotting geometry (`SpottingGeometry`) has, besides same-carrier
consistency, three fields on each distinct represented nonedge fiber:

* `spotPoint`: a chart coordinate at which to test the discrepancy polynomial;
* `spotPoint_marginal`: `PointMarginalDomination` for that point; and
* `success_cover`: MR's transverse-cut geometry: a successful fiber is
  either tangent to the codimension-two intersection chart or makes the
  discrepancy polynomial vanish at the spotted point.

The third field is the geometric content (MR's "spotting" step) and needs chart-level
transverse-intersection data.  This file supplies the first two fields:

1. A general marginal lemma: the first projection of a product sample space pushes the uniform
   distribution forward to the uniform distribution, so its marginal is dominated
   (`pointMarginalDomination_of_prodEquiv_fst`).
2. The spotting point `spotPointProjection`, which drops the last
   ambient coordinate of the left chart point of a Section 8 pair fiber, and a
   proof that it has dominated uniform marginal
   (`pointMarginalDomination_spotPointProjection`).
3. `projectionGeometry`, which builds a full `SpottingGeometry` from
   `Section8.DistinctNonedge.sameCarrierConsistent` together with the one
   remaining geometric hypothesis: the `success_cover` disjunction for the
   projection point.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph
open PCP.MRLowDegree.Section8.DistinctNonedge Probability PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {n : ℕ}

/--
The first projection of a product sample space is measure preserving: the
uniform pushforward of `Prod.fst` is the uniform distribution on the first
factor.  Consequently its marginal is dominated (with equality).
-/
theorem pointMarginalDomination_prod_fst
    {A P : Type*} [Fintype A] [Fintype P] [Nonempty A] :
    PointMarginalDomination (fun x : P × A => x.1) := by
  classical
  refine pointMarginalDomination_of_card_fiber_le_expected
    (sample := fun x : P × A => x.1) (N := Fintype.card A) ?_ ?_
  · rw [Fintype.card_prod]
  · intro point
    -- the preimage of `point` under `Prod.fst` is `{point} × A`, of size `|A|`.
    have hbij :
        (finiteFiberPreimageFinset (fun x : P × A => x.1) point).card =
          Fintype.card A := by
      rw [finiteFiberPreimageFinset]
      rw [Finset.card_filter]
      calc
        (∑ x : P × A, if x.1 = point then 1 else 0)
            = ∑ _a : A, (1 : ℕ) := by
              rw [Fintype.sum_prod_type]
              rw [Finset.sum_eq_single point]
              · simp
              · intro b _hb hbne
                simp [hbne]
              · intro hpoint
                exact absurd (Finset.mem_univ point) hpoint
        _ = Fintype.card A := by simp
    exact le_of_eq hbij

/--
Marginal domination is invariant under reindexing the sample space by an
equivalence: if `sample = point ∘ e` for an equivalence `e`, then `sample` is
dominated whenever `point` is.
-/
theorem pointMarginalDomination_comp_equiv
    {Ω Ω' Point : Type*} [Fintype Ω] [Fintype Ω'] [Fintype Point]
    (e : Ω ≃ Ω') {point : Ω' → Point}
    (hpoint : PointMarginalDomination point) :
    PointMarginalDomination (fun ω : Ω => point (e ω)) := by
  intro E
  have hreindex :
      eventProb (fun ω : Ω => E (point (e ω))) =
        eventProb (fun ω' : Ω' => E (point ω')) := by
    refine eventProb_equiv e (fun ω : Ω => E (point (e ω)))
      (fun ω' : Ω' => E (point ω')) ?_
    intro ω
    rfl
  rw [hreindex]
  exact hpoint E

/--
Marginal domination for any sampler that is the first coordinate of an
equivalence onto a product whose second factor is a nonempty finite type.
-/
theorem pointMarginalDomination_of_prodEquiv_fst
    {Ω P A : Type*} [Fintype Ω] [Fintype P] [Fintype A] [Nonempty A]
    (e : Ω ≃ P × A) :
    PointMarginalDomination (fun ω : Ω => (e ω).1) :=
  pointMarginalDomination_comp_equiv e
    (pointMarginalDomination_prod_fst (P := P) (A := A))

/-!
## The Section 8 spotting point

The Section 8 pair fiber is
`PlowDimFixedCoreSection8LineCore K (n+1) × ManifoldAmbient F (n+1)`, i.e.
`(Fin (n+2) → K) × (Fin (n+1) → F)`.  The chart-discrepancy polynomial lives
over `Fin n` variables (`MvPolynomial (Fin ((n+1)-1)) F`), and `spotPoint`
must produce a point of `ManifoldAmbient F n = Fin n → F`.

We drop the last ambient coordinate of the fiber's left chart point.  Its marginal is uniform
(hence dominated), because it is the first coordinate of a product equivalence.
-/

/--
The Section 8 spotting point: drop the last ambient coordinate of
the left chart point of the pair fiber.
-/
def spotPointProjection
    (fiber : PlowDimFixedCoreSection8PairFiber K F (n + 1)) :
    ManifoldAmbient F n :=
  Fin.init fiber.2

/--
The product reindexing of the Section 8 pair-fiber sample space whose first
coordinate is exactly `spotPointProjection`.  The second factor (line core
times the dropped ambient coordinate) is finite and nonempty.
-/
def spotPointProjectionEquiv :
    PlowDimFixedCoreSection8PairFiber K F (n + 1) ≃
      ManifoldAmbient F n ×
        (PlowDimFixedCoreSection8LineCore K (n + 1) × F) :=
  (Equiv.prodCongr (Equiv.refl (PlowDimFixedCoreSection8LineCore K (n + 1)))
      (Fin.succFunEquiv F n)).trans
    (Equiv.trans (Equiv.prodAssoc _ _ _).symm
      (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl F))
      |>.trans (Equiv.prodAssoc _ _ _))

omit [DecidableEq F] [Fintype Fˣ] in
/-- The product equivalence has `spotPointProjection` as its first coordinate. -/
theorem spotPointProjectionEquiv_fst
    (fiber : PlowDimFixedCoreSection8PairFiber K F (n + 1)) :
    (spotPointProjectionEquiv (K := K) (F := F) (n := n) fiber).1 =
      spotPointProjection (K := K) (F := F) (n := n) fiber := by
  rfl

omit [DecidableEq F] [Fintype Fˣ] in
/--
The Section 8 spotting point `spotPointProjection` has dominated uniform marginal.
-/
theorem pointMarginalDomination_spotPointProjection :
    PointMarginalDomination
      (spotPointProjection (K := K) (F := F) (n := n)) := by
  classical
  have hdom :
      PointMarginalDomination
        (fun fiber : PlowDimFixedCoreSection8PairFiber K F (n + 1) =>
          (spotPointProjectionEquiv (K := K) (F := F) (n := n) fiber).1) :=
    pointMarginalDomination_of_prodEquiv_fst
      (spotPointProjectionEquiv (K := K) (F := F) (n := n))
  have hfun :
      (fun fiber : PlowDimFixedCoreSection8PairFiber K F (n + 1) =>
          (spotPointProjectionEquiv (K := K) (F := F) (n := n) fiber).1) =
        spotPointProjection (K := K) (F := F) (n := n) := by
    funext fiber
    exact spotPointProjectionEquiv_fst (K := K) (F := F) (n := n) fiber
  rwa [hfun] at hdom

/-!
## The distinct-nonedge spotting geometry

With `spotPoint` fixed to the projection (whose marginal is dominated), only one geometric
hypothesis remains: the `success_cover` disjunction for that point.  `projectionGeometry`
builds a full `SpottingGeometry` from

* `Section8.DistinctNonedge.sameCarrierConsistent` (canonicality, automatic for
  carrier-indexed families), and
* the projection-point `success_cover` family.

The hypothesis is MR's chart-dependent transverse-cut geometry: a successful nonedge fiber
is either tangent to the codimension-two intersection chart (`fiberBadGeometry`) or its
discrepancy polynomial vanishes at `spotPointProjection`.
-/

/--
The geometric hypothesis for the projection point: for every distinct represented nonedge,
the distinct-nonedge fiber cover `fiberCover` holds with `spotPoint = spotPointProjection`.
It is a deterministic statement (MR's transverse-cut disjunction).
-/
def SpottingProjectionSuccessCover
    (B : ManifoldAmbient F (n + 2) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F)
    (hcanon :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 1) localPolynomial) : Prop :=
  ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
    (hne : i ≠ j) →
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j) →
      Section8.DistinctNonedge.fiberCover
        (K := K) (F := F) B localPolynomial
        (Section8.DistinctNonedge.direction_ne_of_nonedge_of_sameCarrierConsistent
          (K := K) (F := F) hcanon hne hnonedge)
        (spotPointProjection (K := K) (F := F) (n := n))

/--
The Section 8 distinct-nonedge spotting geometry built from same-carrier
canonicality and the projection-point success cover `hcover`.

The spotting point is the coordinate projection `spotPointProjection`, and its marginal is
`pointMarginalDomination_spotPointProjection`.
-/
def projectionGeometry
    {B : ManifoldAmbient F (n + 2) → F}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F}
    (hcanon :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 1) localPolynomial)
    (hcover :
      SpottingProjectionSuccessCover
        (K := K) (F := F) (n := n) B localPolynomial hcanon) :
    SpottingGeometry
      (K := K) (F := F) (n := n) B localPolynomial where
  sameCarrierConsistent := hcanon
  spotPoint := fun _ _ _ _ => spotPointProjection (K := K) (F := F) (n := n)
  spotPoint_marginal := fun _ _ _ _ =>
    pointMarginalDomination_spotPointProjection (K := K) (F := F) (n := n)
  success_cover := hcover

/--
The `CarrierSpottingData` of a carrier-indexed local family given by the projection-point
success cover; same-carrier consistency is automatic for such a family.
-/
def carrierProjectionData
    {d : ℕ}
    {B : ManifoldAmbient F (n + 2) → F}
    (L : PlowDimFixedCoreSection8CarrierLocalFamily K F (n + 1) d)
    (hcover :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (hne : i ≠ j) →
        (hnonedge :
          ¬ plowDimFixedCoreSection8OffDiagonalRelation
            (K := K) (F := F) (k := n + 1) L.representedLocalPolynomial i j) →
          Section8.DistinctNonedge.fiberCover
            (K := K) (F := F) B L.representedLocalPolynomial
            (Section8.DistinctNonedge.direction_ne_of_nonedge_of_sameCarrierConsistent
              (K := K) (F := F) L.represented_sameCarrierConsistent hne hnonedge)
            (spotPointProjection (K := K) (F := F) (n := n))) :
    CarrierSpottingData
      (K := K) (F := F) (n := n) B L where
  spotPoint := fun _ _ _ _ => spotPointProjection (K := K) (F := F) (n := n)
  spotPoint_marginal := fun _ _ _ _ =>
    pointMarginalDomination_spotPointProjection (K := K) (F := F) (n := n)
  success_cover := hcover

end

end
end PCP.MRLowDegree
