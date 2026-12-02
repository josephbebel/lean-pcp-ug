import PCP.MRLowDegree.Section8.Incidence.TransverseCutCounting
import PCP.MRLowDegree.Section8.Canonical.SamplerCounting

/-!
# Product-factorized regular incidence fiber-bad counting

This file proves a finite counting step for the regular-incidence sampler in the
common-neighbor argument of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size* (Lemma 7.1).  If the view-first incidence samples decompose as

`pair-fiber × multiplicity`,

and the pair-fiber map is projection to the first coordinate under that decomposition, then the
induced pair-fiber marginal is dominated by the uniform pair-fiber distribution.  Combined with
the chart's `1 / |K|` fiber-bad estimate, this gives a
`CommonNeighborRegularIncidenceFiberBadCounting` (`toCounting`).
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller PCP.IncidenceSampler.Incidence PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k : ℕ}

namespace PlowDimFixedCoreSection8IntersectionChart

variable {i j : PlowDimRepresentedHyperplaneIndex K F k}
variable (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)

/--
Regular incidence data with a product factorization over the fixed pair fiber.

The field `equiv` identifies the view-first incidence samples with a pair fiber together with
a residual multiplicity choice.  The field `spotPoint_mem_third` states that, when the projected
pair fiber is not fiber-bad, the sampled chart point lies in the third hyperplane, so the
chart's tangency estimate bounds the bad event after `toCounting`.
-/
structure CommonNeighborRegularIncidenceFiberBadProjectionFactorization where
  I :
    IncidenceSampler.Incidence
      (PlowDimRepresentedHyperplaneIndex K F k) (ManifoldAmbient F (k - 1))
  thirdNonempty : Nonempty (PlowDimRepresentedHyperplaneIndex K F k)
  viewFiberNonempty :
    ∀ view : PlowDimRepresentedHyperplaneIndex K F k,
      Nonempty (I.ViewFiber view)
  pointNonempty : Nonempty (ManifoldAmbient F (k - 1))
  pointFiberNonempty :
    ∀ point : ManifoldAmbient F (k - 1),
      Nonempty (I.PointFiber point)
  viewFiberCard : ℕ
  pointFiberCard : ℕ
  hViewCard :
    ∀ view : PlowDimRepresentedHyperplaneIndex K F k,
      Fintype.card (I.ViewFiber view) = viewFiberCard
  hPointCard :
    ∀ point : ManifoldAmbient F (k - 1),
      Fintype.card (I.PointFiber point) = pointFiberCard
  Multiplicity : Type
  multiplicityFintype : Fintype Multiplicity
  equiv :
    I.ViewSample ≃ PlowDimFixedCoreSection8PairFiber K F k × Multiplicity
  spotPoint_mem_third :
    ∀ sample : I.ViewSample, ¬ C.fiberBadGeometry (equiv sample).1 →
      C.point (I.viewSamplePoint sample) ∈
        (plowDimFixedCoreSection8Hyperplane
          (K := K) (F := F) sample.1).carrier

namespace CommonNeighborRegularIncidenceFiberBadProjectionFactorization

variable {C}

/-- The pair-fiber projection induced by the product decomposition. -/
def fiber
    (data : C.CommonNeighborRegularIncidenceFiberBadProjectionFactorization) :
    data.I.ViewSample → PlowDimFixedCoreSection8PairFiber K F k :=
  fun sample => (data.equiv sample).1

/--
The preimage of a fixed pair fiber is exactly the residual multiplicity type.
-/
def preimageEquivMultiplicity
    (data : C.CommonNeighborRegularIncidenceFiberBadProjectionFactorization)
    (pairFiber : PlowDimFixedCoreSection8PairFiber K F k) :
    {sample : data.I.ViewSample // data.fiber sample = pairFiber} ≃
      data.Multiplicity := by
  classical
  letI := data.multiplicityFintype
  refine
    { toFun := fun sample => (data.equiv sample.1).2
      invFun := fun m => ⟨data.equiv.symm (pairFiber, m), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · simp [fiber]
  · intro sample
    apply Subtype.ext
    apply data.equiv.injective
    have hfst : (data.equiv sample.1).1 = pairFiber := by
      exact sample.2
    ext <;> simp [hfst]
  · intro m
    simp

omit [DecidableEq F] [Fintype Fˣ] in
/-- Exact total cardinality of the product-factorized incidence sample space. -/
theorem total_card
    (data : C.CommonNeighborRegularIncidenceFiberBadProjectionFactorization) :
    Fintype.card data.I.ViewSample =
      Fintype.card (PlowDimFixedCoreSection8PairFiber K F k) *
        @Fintype.card data.Multiplicity data.multiplicityFintype := by
  let := data.multiplicityFintype
  calc
    Fintype.card data.I.ViewSample =
        Fintype.card (PlowDimFixedCoreSection8PairFiber K F k × data.Multiplicity) := by
          exact Fintype.card_congr data.equiv
    _ =
        Fintype.card (PlowDimFixedCoreSection8PairFiber K F k) *
          Fintype.card data.Multiplicity := by
          rw [Fintype.card_prod]

omit [DecidableEq F] [Fintype Fˣ] in
/-- Each pair-fiber preimage has exactly the residual multiplicity. -/
theorem finiteFiberPreimageFinset_card_eq
    (data : C.CommonNeighborRegularIncidenceFiberBadProjectionFactorization)
    (pairFiber : PlowDimFixedCoreSection8PairFiber K F k) :
    (finiteFiberPreimageFinset data.fiber pairFiber).card =
      @Fintype.card data.Multiplicity data.multiplicityFintype := by
  classical
  let := data.multiplicityFintype
  unfold finiteFiberPreimageFinset
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (data.preimageEquivMultiplicity pairFiber)

omit [DecidableEq F] [Fintype Fˣ] in
/--
The projected pair-fiber map has a marginal dominated by the uniform pair-fiber distribution.
-/
theorem fiber_marginal
    (data : C.CommonNeighborRegularIncidenceFiberBadProjectionFactorization) :
    PointMarginalDomination data.fiber := by
  classical
  let := data.multiplicityFintype
  exact
    pointMarginalDomination_of_card_fiber_le_expected
      (sample := data.fiber)
      (N := @Fintype.card data.Multiplicity data.multiplicityFintype)
      data.total_card.ge
      (fun pairFiber => by
        rw [data.finiteFiberPreimageFinset_card_eq pairFiber])

/--
The regular-incidence/fiber-bad counting data determined by product-factorized incidence data.
-/
def toCounting
    (data : C.CommonNeighborRegularIncidenceFiberBadProjectionFactorization) :
    C.CommonNeighborRegularIncidenceFiberBadCounting where
  I := data.I
  thirdNonempty := data.thirdNonempty
  viewFiberNonempty := data.viewFiberNonempty
  viewFiberCard := data.viewFiberCard
  hViewCard := data.hViewCard
  spotPoint_marginal := by
    have : Nonempty (ManifoldAmbient F (k - 1)) := data.pointNonempty
    exact
      IncidenceSampler.Incidence.viewSamplePoint_marginalDomination data.I
        data.pointFiberNonempty
        (pointFiberCard := data.pointFiberCard) data.hPointCard
  fiber := data.fiber
  fiber_marginal := data.fiber_marginal
  spotPoint_mem_third := data.spotPoint_mem_third

end CommonNeighborRegularIncidenceFiberBadProjectionFactorization

section TransverseDirectionCuts

variable {n : ℕ}
variable {i j : PlowDimRepresentedHyperplaneIndex K F (n + 2)}
variable (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)

/--
Product-factorized regular-incidence/fiber-bad data from the transverse-cut geometry of the
chart: the hypothesis `hcut` says that every sample whose pair fiber is not fiber-bad has a
transverse third hyperplane whose chart-coordinate cut contains the sampled point.

This is the product-factorized analogue of
`CommonNeighborRegularIncidenceFiberBadCounting.ofTransverseDirectionCuts`.  The membership of
the sampled point in the ambient third hyperplane is derived from the chart-coordinate cut
theorem.
-/
def CommonNeighborRegularIncidenceFiberBadProjectionFactorization.ofTransverseDirectionCuts
    (I :
      IncidenceSampler.Incidence
        (PlowDimRepresentedHyperplaneIndex K F (n + 2)) (ManifoldAmbient F (n + 1)))
    (thirdNonempty : Nonempty (PlowDimRepresentedHyperplaneIndex K F (n + 2)))
    (viewFiberNonempty :
      ∀ view : PlowDimRepresentedHyperplaneIndex K F (n + 2),
        Nonempty (I.ViewFiber view))
    (pointNonempty : Nonempty (ManifoldAmbient F (n + 1)))
    (pointFiberNonempty :
      ∀ point : ManifoldAmbient F (n + 1),
        Nonempty (I.PointFiber point))
    (viewFiberCard : ℕ)
    (pointFiberCard : ℕ)
    (hViewCard :
      ∀ view : PlowDimRepresentedHyperplaneIndex K F (n + 2),
        Fintype.card (I.ViewFiber view) = viewFiberCard)
    (hPointCard :
      ∀ point : ManifoldAmbient F (n + 1),
        Fintype.card (I.PointFiber point) = pointFiberCard)
    (Multiplicity : Type)
    [Fintype Multiplicity]
    (equiv :
      I.ViewSample ≃
        PlowDimFixedCoreSection8PairFiber K F (n + 2) × Multiplicity)
    (hcut :
      ∀ sample : I.ViewSample, ¬ C.fiberBadGeometry (equiv sample).1 →
        ∃ htrans :
          ¬ C.chart.directionCarrier ⊆
            (plowDimFixedCoreSection8Hyperplane
              (K := K) (F := F) sample.1).directionCarrier,
          I.viewSamplePoint sample ∈
            (C.thirdCoordinateCutOfTransverseDirection
              (K := K) (F := F) sample.1 htrans).carrier) :
    C.CommonNeighborRegularIncidenceFiberBadProjectionFactorization where
  I := I
  thirdNonempty := thirdNonempty
  viewFiberNonempty := viewFiberNonempty
  pointNonempty := pointNonempty
  pointFiberNonempty := pointFiberNonempty
  viewFiberCard := viewFiberCard
  pointFiberCard := pointFiberCard
  hViewCard := hViewCard
  hPointCard := hPointCard
  Multiplicity := Multiplicity
  multiplicityFintype := inferInstance
  equiv := equiv
  spotPoint_mem_third := by
    intro sample hgood
    exact
      C.point_mem_third_of_exists_mem_thirdCoordinateCutOfTransverseDirection
        (K := K) (F := F) (w := sample.1) (a := I.viewSamplePoint sample)
        (hcut sample hgood)

end TransverseDirectionCuts

end PlowDimFixedCoreSection8IntersectionChart

end

end
end PCP.MRLowDegree
