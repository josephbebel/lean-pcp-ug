import PCP.MRLowDegree.SpacePoint.Randomization.Support
import PCP.MRLowDegree.SpacePoint.Randomization.Averaging
import Probability.Events.ProductConditioning
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Fibers, charts and the coordinate loss for SpacePoint randomization

Finite objects for the independent-support counting argument of Appendix B of
Moshkovitz–Raz, "Two Query PCP with Sub-Constant Error": the fibers of the nonzero sampler
over sampled SpacePoint subspaces, independent charts (coordinate frames) of a subspace and
their coordinate equivalences, the factorization of an independent fiber as (chart, coordinate
tuple with `t0 ≠ 0`), and the `1 / |F|` loss from conditioning on `t0 ≠ 0`.  The counting
theorem itself is in `PCP.MRLowDegree.SpacePoint.Randomization.Choice`.
-/

namespace PCP.MRLowDegree
section
open DHK


noncomputable section

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [Fintype Fˣ]
variable {m : ℕ}

/-- The sampled SpacePoint subspace (span of `z, y₁, y₂`) of a nonzero sample, as an element of
the sampled support. -/
def sampledSpacePointSubspaceOfNonzeroSampleCore
    (R : ManifoldLDTNonzeroSample K F m) :
    SampledSpacePointSubspace (K := K) (F := F) (m := m) :=
  ⟨spacePointSubspaceOfView (K := K) (F := F) (m := m)
      (manifoldNonzeroView (K := K) (F := F) (m := m) R),
    spacePointSubspaceOfView_mem_sampledSupport
      (K := K) (F := F) (m := m)
      (manifoldNonzeroView (K := K) (F := F) (m := m) R)⟩

omit [Fintype K] [Fintype F] [Fintype Fˣ] in
/-- Independent sampled-support key associated to an independent nonzero sample. -/
def sampledIndependentSpacePointSubspaceOfNonzeroSampleCore
    (R : ManifoldLDTNonzeroSample K F m)
    (hind : spacePointIndependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂) :
    SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m) :=
  ⟨spacePointSubspaceOfView (K := K) (F := F) (m := m)
      (manifoldNonzeroView (K := K) (F := F) (m := m) R),
    by
      rw [mem_sampledIndependentSpacePointSubspaceSupport_iff]
      exact ⟨manifoldNonzeroView (K := K) (F := F) (m := m) R, by
        refine ⟨?_, rfl⟩
        simpa [manifoldNonzeroView_eq] using hind⟩⟩

omit [Fintype Fˣ] in
/--
The full sampled-support key of an independent nonzero sample is the sampled
view of its independent-support key.
-/
theorem sampledSpacePointSubspaceOfNonzeroSampleCore_eq_toSampled
    (R : ManifoldLDTNonzeroSample K F m)
    (hind : spacePointIndependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂) :
    sampledSpacePointSubspaceOfNonzeroSampleCore (K := K) (F := F) (m := m) R =
      (sampledIndependentSpacePointSubspaceOfNonzeroSampleCore
        (K := K) (F := F) (m := m) R hind).toSampled := by
  ext
  rfl

/-- Nonzero samples conditioned on one sampled SpacePoint subspace fiber. -/
abbrev NonzeroSampleInSampledSubspace
    (S : SampledSpacePointSubspace (K := K) (F := F) (m := m)) :=
  {R : ManifoldLDTNonzeroSample K F m //
    sampledSpacePointSubspaceOfNonzeroSampleCore (K := K) (F := F) (m := m) R = S}

instance (S : SampledSpacePointSubspace (K := K) (F := F) (m := m)) :
    Fintype (NonzeroSampleInSampledSubspace (K := K) (F := F) (m := m) S) := by
  classical
  infer_instance

/-- Forget the conditioning witness on a nonzero sample in a fixed subspace fiber. -/
def NonzeroSampleInSampledSubspace.sample
    {S : SampledSpacePointSubspace (K := K) (F := F) (m := m)}
    (R : NonzeroSampleInSampledSubspace (K := K) (F := F) (m := m) S) :
    ManifoldLDTNonzeroSample K F m :=
  R.1

omit [Fintype Fˣ] in
@[simp]
theorem NonzeroSampleInSampledSubspace.key_eq
    {S : SampledSpacePointSubspace (K := K) (F := F) (m := m)}
    (R : NonzeroSampleInSampledSubspace (K := K) (F := F) (m := m) S) :
    sampledSpacePointSubspaceOfNonzeroSampleCore
        (K := K) (F := F) (m := m) R.sample = S :=
  R.2

/--
A nonzero sample in a fixed sampled subspace fiber gives its query as a point
of that subspace.
-/
def nonzeroSamplePointInSampledSubspace
    (S : SampledSpacePointSubspace (K := K) (F := F) (m := m))
    (R : ManifoldLDTNonzeroSample K F m)
    (hR : sampledSpacePointSubspaceOfNonzeroSampleCore
        (K := K) (F := F) (m := m) R = S) :
    S.1.1 :=
  ⟨manifoldNonzeroQuery (K := K) (F := F) (m := m) R, by
    have hsub :
        (sampledSpacePointSubspaceOfNonzeroSampleCore
          (K := K) (F := F) (m := m) R).1.1 = S.1.1 := by
      simpa using congrArg
        (fun T : SampledSpacePointSubspace (K := K) (F := F) (m := m) => T.1.1) hR
    rw [← hsub]
    change manifoldNonzeroQuery (K := K) (F := F) (m := m) R ∈
      spacePointSpanOfVectors (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂
    change spacePointLinearCombination (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂
        (manifoldNonzeroParam (K := K) (F := F) (m := m) R) ∈
      spacePointSpanOfVectors (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂
    exact spacePointLinearCombination_mem_span (K := K) (F := F)
      R.2.z R.2.y₁ R.2.y₂ (manifoldNonzeroParam (K := K) (F := F) (m := m) R)⟩

omit [Fintype Fˣ] in
/--
The span equality carried by a nonzero sample in an independent-support fiber.
This is the witness used to transport the sample's query coordinates through
a fixed independent chart over the same subspace.
-/
theorem nonzeroSample_span_eq_of_mem_independentSupport
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (R : ManifoldLDTNonzeroSample K F m)
    (hR :
      sampledSpacePointSubspaceOfNonzeroSampleCore
        (K := K) (F := F) (m := m) R =
      S.toSampled (K := K) (F := F) (m := m)) :
    S.1.1 = spacePointSpanOfVectors (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂ := by
  have hsub :
      (S.toSampled (K := K) (F := F) (m := m)).1.1 =
        (sampledSpacePointSubspaceOfNonzeroSampleCore
          (K := K) (F := F) (m := m) R).1.1 := by
    simpa using congrArg
      (fun T : SampledSpacePointSubspace (K := K) (F := F) (m := m) => T.1.1)
      hR.symm
  simpa [sampledSpacePointSubspaceOfNonzeroSampleCore, spacePointSubspaceOfView,
    spacePointSpanOfView] using hsub

omit [Fintype Fˣ] in
/--
The sampled support equality carried by an independent-support fiber identifies
the full sampled subspace (with its membership proof), not only its underlying span.
-/
theorem nonzeroSample_sampledSubspace_eq_of_mem_independentSupport
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (R : ManifoldLDTNonzeroSample K F m)
    (hR :
      sampledSpacePointSubspaceOfNonzeroSampleCore
        (K := K) (F := F) (m := m) R =
      S.toSampled (K := K) (F := F) (m := m)) :
    (sampledSpacePointSubspaceOfNonzeroSampleCore (K := K) (F := F) (m := m) R).1 =
      S.1 := by
  simpa using congrArg
    (fun T : SampledSpacePointSubspace (K := K) (F := F) (m := m) => T.1)
    hR

omit [Fintype Fˣ] in
/--
Every nonzero sample in an independently supported sampled subspace fiber is
itself nondegenerate.  The independent sampled chart gives the fiber subspace
dimension three; any representation of the same subspace by three generators
therefore has full coordinate rank.
-/
theorem nonzeroSample_spacePointIndependent_of_mem_independentSupport
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (R : ManifoldLDTNonzeroSample K F m)
    (hR :
      sampledSpacePointSubspaceOfNonzeroSampleCore
        (K := K) (F := F) (m := m) R =
      S.toSampled (K := K) (F := F) (m := m)) :
    spacePointIndependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂ := by
  classical
  let chart : SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S :=
    Classical.choice inferInstance
  let χ := SampledIndependentSpacePointChartFiber.toChart
    (K := K) (F := F) (m := m) S chart
  have hfinS : Module.finrank F S.1.1 = 3 := by
    have hfin := finrank_span_eq_card (R := F)
      (b := spacePointGenerator (K := K) (F := F) χ.z χ.y₁ χ.y₂) χ.independent
    have hspanχ :
        S.1.1 =
          Submodule.span F
            (Set.range (spacePointGenerator (K := K) (F := F) χ.z χ.y₁ χ.y₂)) := by
      rw [χ.span_eq, spacePointSpanOfVectors_eq_generator_span]
    rw [hspanχ]
    simpa [Fintype.card_fin] using hfin
  have hspanR :
      S.1.1 = spacePointSpanOfVectors (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂ :=
    nonzeroSample_span_eq_of_mem_independentSupport
      (K := K) (F := F) (m := m) S R hR
  have hfinR :
      Module.finrank F
        (Submodule.span F
          (Set.range (spacePointGenerator (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂))) = 3 := by
    rw [← spacePointSpanOfVectors_eq_generator_span]
    rw [← hspanR]
    exact hfinS
  rw [spacePointIndependent]
  rw [linearIndependent_iff_card_eq_finrank_span]
  simpa [Set.finrank, Fintype.card_fin] using hfinR.symm

/--
Coordinates of a nonzero query in a fixed independent chart over the same
sampled independent subspace.
-/
def independentChartCoordsOfNonzeroSample
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (chart : SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S)
    (R : ManifoldLDTNonzeroSample K F m)
    (hR :
      sampledSpacePointSubspaceOfNonzeroSampleCore
        (K := K) (F := F) (m := m) R =
      S.toSampled (K := K) (F := F) (m := m)) :
    Fin 3 → F :=
  (SampledIndependentSpacePointChartFiber.toChart
      (K := K) (F := F) (m := m) S chart).coords
    (IndependentSpacePointChart.combinationPointOfSpanEq
      (K := K) (F := F) (m := m)
      (S := S.1)
      (nonzeroSample_span_eq_of_mem_independentSupport
        (K := K) (F := F) (m := m) S R hR)
      (manifoldNonzeroParam (K := K) (F := F) (m := m) R))

/-- The independent chart canonically represented by an independent nonzero sample. -/
def sampledIndependentChartOfNonzeroSampleCore
    (R : ManifoldLDTNonzeroSample K F m)
    (hind : spacePointIndependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂) :
    SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m)
      (sampledIndependentSpacePointSubspaceOfNonzeroSampleCore
        (K := K) (F := F) (m := m) R hind) :=
  ⟨⟨manifoldNonzeroView (K := K) (F := F) (m := m) R, by
      simpa [manifoldNonzeroView_eq] using hind⟩, rfl⟩

omit [Fintype Fˣ] in
/-- In its own sampled chart, a nonzero sample has its original trivariate coordinates. -/
theorem independentChartCoordsOfNonzeroSample_self
    (R : ManifoldLDTNonzeroSample K F m)
    (hind : spacePointIndependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂) :
    independentChartCoordsOfNonzeroSample
        (K := K) (F := F) (m := m)
        (sampledIndependentSpacePointSubspaceOfNonzeroSampleCore
          (K := K) (F := F) (m := m) R hind)
        (sampledIndependentChartOfNonzeroSampleCore
          (K := K) (F := F) (m := m) R hind)
        R
        (sampledSpacePointSubspaceOfNonzeroSampleCore_eq_toSampled
          (K := K) (F := F) (m := m) R hind) =
      manifoldNonzeroParam (K := K) (F := F) (m := m) R := by
  unfold independentChartCoordsOfNonzeroSample sampledIndependentChartOfNonzeroSampleCore
    SampledIndependentSpacePointChartFiber.toChart
  exact IndependentSpacePointChart.coords_combinationPoint
    (K := K) (F := F) (m := m)
    { z := R.2.z
      y₁ := R.2.y₁
      y₂ := R.2.y₂
      independent := hind
      span_eq := rfl }
    (manifoldNonzeroParam (K := K) (F := F) (m := m) R)

namespace IndependentSpacePointChart

variable {S : SpacePointSubspace K F m}

omit [Fintype K] [Fintype F] [Fintype Fˣ] in
/--
The coordinate combination built from the coordinates of a point is the point
itself.  Together with `coords_combinationPoint`, this is the finite
chart/query bijection used by Appendix B.
-/
theorem combinationPoint_coords
    (chart : IndependentSpacePointChart (K := K) (F := F) S)
    (x : S.1) :
    chart.combinationPoint (chart.coords x) = x := by
  classical
  ext r
  have hlin :=
    chart.independent.linearCombination_repr (chart.toGeneratorSpan x)
  have hcoords :
      Finsupp.equivFunOnFinite.symm (chart.coords x) =
        chart.coordFinsupp x := by
    change
      (Finsupp.linearEquivFunOnFinite F F (Fin 3)).symm
          ((Finsupp.linearEquivFunOnFinite F F (Fin 3)) (chart.coordFinsupp x)) =
        chart.coordFinsupp x
    exact LinearEquiv.symm_apply_apply
      (Finsupp.linearEquivFunOnFinite F F (Fin 3)) (chart.coordFinsupp x)
  have hcomb :=
    finsupp_linearCombination_spacePointGenerator
      (K := K) (F := F) chart.z chart.y₁ chart.y₂ (chart.coords x)
  rw [hcoords] at hcomb
  calc
    (chart.combinationPoint (chart.coords x)).1 r =
        spacePointLinearCombination (K := K) (F := F)
          chart.z chart.y₁ chart.y₂ (chart.coords x) r := rfl
    _ =
        Finsupp.linearCombination F
          (spacePointGenerator (K := K) (F := F) chart.z chart.y₁ chart.y₂)
          (chart.coordFinsupp x) r := by
          rw [hcomb]
    _ = x.1 r := by
          change
            Finsupp.linearCombination F
                (spacePointGenerator (K := K) (F := F) chart.z chart.y₁ chart.y₂)
                (chart.coordFinsupp x) r =
              (chart.toGeneratorSpan x).1 r
          exact congrFun hlin r

omit [Fintype K] [Fintype F] [Fintype Fˣ] in
/-- The finite coordinate equivalence supplied by an independent SpacePoint chart. -/
def coordinateEquiv
    (chart : IndependentSpacePointChart (K := K) (F := F) S) :
    (Fin 3 → F) ≃ S.1 where
  toFun := chart.combinationPoint
  invFun := chart.coords
  left_inv := chart.coords_combinationPoint
  right_inv := chart.combinationPoint_coords

/-- The coordinate-combination map of an independent chart as a linear map. -/
def combinationPointLinearMap
    (chart : IndependentSpacePointChart (K := K) (F := F) S) :
    (Fin 3 → F) →ₗ[F] S.1 where
  toFun := chart.combinationPoint
  map_add' a b := by
    ext r
    simp [combinationPoint, spacePointLinearCombination, Pi.add_apply,
      add_smul, add_assoc]
    abel
  map_smul' c a := by
    ext r
    simp [combinationPoint, spacePointLinearCombination, Pi.smul_apply,
      smul_add, smul_smul]

omit [Fintype K] [Fintype F] [Fintype Fˣ] in
/-- The coordinate-combination linear map is bijective. -/
theorem combinationPointLinearMap_bijective
    (chart : IndependentSpacePointChart (K := K) (F := F) S) :
    Function.Bijective
      (combinationPointLinearMap (K := K) (F := F) (m := m) chart) := by
  simpa [coordinateEquiv, combinationPointLinearMap] using
    (coordinateEquiv (K := K) (F := F) (m := m) chart).bijective

/-- The linear coordinate equivalence supplied by an independent SpacePoint chart. -/
def coordinateLinearEquiv
    (chart : IndependentSpacePointChart (K := K) (F := F) S) :
    (Fin 3 → F) ≃ₗ[F] S.1 :=
  LinearEquiv.ofBijective
    (combinationPointLinearMap (K := K) (F := F) (m := m) chart)
    (combinationPointLinearMap_bijective (K := K) (F := F) (m := m) chart)

end IndependentSpacePointChart

/--
The linear coordinate transition from a source sampled chart to a target
sampled chart over the same sampled independent subspace.
-/
def sampledIndependentChartTransition
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (target source :
      SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S) :
    (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) :=
  (IndependentSpacePointChart.coordinateLinearEquiv
      (K := K) (F := F) (m := m)
      (SampledIndependentSpacePointChartFiber.toChart
        (K := K) (F := F) (m := m) S source)).trans
    (IndependentSpacePointChart.coordinateLinearEquiv
      (K := K) (F := F) (m := m)
      (SampledIndependentSpacePointChartFiber.toChart
        (K := K) (F := F) (m := m) S target)).symm

omit [Fintype Fˣ] in
@[simp]
theorem sampledIndependentChartTransition_apply_combinationPoint
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (target source :
      SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S)
    (a : Fin 3 → F) :
    (SampledIndependentSpacePointChartFiber.toChart
        (K := K) (F := F) (m := m) S target).combinationPoint
      (sampledIndependentChartTransition
        (K := K) (F := F) (m := m) S target source a) =
    (SampledIndependentSpacePointChartFiber.toChart
        (K := K) (F := F) (m := m) S source).combinationPoint a := by
  let targetChart :=
    SampledIndependentSpacePointChartFiber.toChart
      (K := K) (F := F) (m := m) S target
  let sourceChart :=
    SampledIndependentSpacePointChartFiber.toChart
      (K := K) (F := F) (m := m) S source
  change
    (IndependentSpacePointChart.coordinateLinearEquiv
        (K := K) (F := F) (m := m) targetChart)
      ((IndependentSpacePointChart.coordinateLinearEquiv
          (K := K) (F := F) (m := m) targetChart).symm
        ((IndependentSpacePointChart.coordinateLinearEquiv
          (K := K) (F := F) (m := m) sourceChart) a)) =
      (IndependentSpacePointChart.coordinateLinearEquiv
        (K := K) (F := F) (m := m) sourceChart) a
  exact LinearEquiv.apply_symm_apply
    (IndependentSpacePointChart.coordinateLinearEquiv
      (K := K) (F := F) (m := m) targetChart)
    ((IndependentSpacePointChart.coordinateLinearEquiv
      (K := K) (F := F) (m := m) sourceChart) a)

omit [Fintype Fˣ] in
@[simp]
theorem sampledIndependentChartTransition_eq_coords
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (target source :
      SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S)
    (a : Fin 3 → F) :
    (SampledIndependentSpacePointChartFiber.toChart
        (K := K) (F := F) (m := m) S target).coords
      ((SampledIndependentSpacePointChartFiber.toChart
        (K := K) (F := F) (m := m) S source).combinationPoint a) =
    sampledIndependentChartTransition
      (K := K) (F := F) (m := m) S target source a := by
  rw [← sampledIndependentChartTransition_apply_combinationPoint
    (K := K) (F := F) (m := m) S target source a]
  exact IndependentSpacePointChart.coords_combinationPoint
    (K := K) (F := F) (m := m)
    (SampledIndependentSpacePointChartFiber.toChart
      (K := K) (F := F) (m := m) S target)
    (sampledIndependentChartTransition
      (K := K) (F := F) (m := m) S target source a)

omit [Fintype Fˣ] in
instance instFintypeSampledIndependentSpacePointSubspaceCarrier
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m)) :
    Fintype S.1.1 := by
  classical
  let chart : IndependentSpacePointChart (K := K) (F := F) S.1 :=
    SampledIndependentSpacePointChartFiber.toChart
      (K := K) (F := F) (m := m) S
      (Classical.choice
        (inferInstance :
          Nonempty (SampledIndependentSpacePointChartFiber
            (K := K) (F := F) (m := m) S)))
  exact Fintype.ofEquiv (Fin 3 → F)
    (chart.coordinateEquiv (K := K) (F := F) (m := m))

/-- The nonzero sample with `t₀ = 1`, `t₁ = t₂ = 0` and the vectors of the given chart; it lies
in the fiber of the chart's subspace. -/
def nonzeroSampleInSubspaceOfChart
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (chart : SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S) :
    NonzeroSampleInSampledSubspace (K := K) (F := F) (m := m)
      (S.toSampled (K := K) (F := F) (m := m)) :=
  ⟨((1 : Fˣ), (chart.1.1.1, chart.1.1.2.1, chart.1.1.2.2, 0, 0)), by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg Subtype.val chart.2⟩

/-- A nonzero sample from a chart and an explicit coordinate tuple with `t0 ≠ 0`. -/
def nonzeroSampleInSubspaceOfChartParam
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (chart : SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S)
    (a : Fin 3 → F) (ha : a 0 ≠ 0) :
    NonzeroSampleInSampledSubspace (K := K) (F := F) (m := m)
      (S.toSampled (K := K) (F := F) (m := m)) :=
  ⟨(Units.mk0 (a 0) ha, (chart.1.1.1, chart.1.1.2.1, chart.1.1.2.2, a 1, a 2)), by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg Subtype.val chart.2⟩

omit [Fintype Fˣ] in
@[simp]
theorem nonzeroSampleInSubspaceOfChartParam_param
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (chart : SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S)
    (a : Fin 3 → F) (ha : a 0 ≠ 0) :
    manifoldNonzeroParam (K := K) (F := F) (m := m)
        (nonzeroSampleInSubspaceOfChartParam
          (K := K) (F := F) (m := m) S chart a ha).sample =
      a := by
  ext i
  fin_cases i <;>
    simp [nonzeroSampleInSubspaceOfChartParam, NonzeroSampleInSampledSubspace.sample,
      ManifoldLDTRest.t₁, ManifoldLDTRest.t₂]

/-- Independent nonzero samples in the fiber of a fixed sampled independent subspace. -/
abbrev IndependentNonzeroSampleInSampledSubspace
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m)) :=
  {R : NonzeroSampleInSampledSubspace (K := K) (F := F) (m := m)
      (S.toSampled (K := K) (F := F) (m := m)) //
    spacePointIndependent (K := K) (F := F)
      R.sample.2.z R.sample.2.y₁ R.sample.2.y₂}

instance (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m)) :
    Fintype (IndependentNonzeroSampleInSampledSubspace
      (K := K) (F := F) (m := m) S) := by
  classical
  infer_instance

omit [Fintype Fˣ] in
/--
Over an independently supported sampled subspace, the full nonzero fiber is
the same finite type as the independent nonzero fiber.
-/
def nonzeroSampleInIndependentSupportEquiv
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m)) :
    NonzeroSampleInSampledSubspace (K := K) (F := F) (m := m)
        (S.toSampled (K := K) (F := F) (m := m)) ≃
      IndependentNonzeroSampleInSampledSubspace (K := K) (F := F) (m := m) S where
  toFun R :=
    ⟨R,
      nonzeroSample_spacePointIndependent_of_mem_independentSupport
        (K := K) (F := F) (m := m) S R.sample R.key_eq⟩
  invFun R := R.1
  left_inv := by
    intro R
    rfl
  right_inv := by
    intro R
    rfl

/-- Cardinality of the full nonzero fiber over an independently supported subspace. -/
theorem card_nonzeroSampleInSampledSubspace_toSampled_eq_independent
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m)) :
    Fintype.card
        (NonzeroSampleInSampledSubspace (K := K) (F := F) (m := m)
          (S.toSampled (K := K) (F := F) (m := m))) =
      Fintype.card
        (IndependentNonzeroSampleInSampledSubspace (K := K) (F := F) (m := m) S) := by
  exact Fintype.card_congr
    (nonzeroSampleInIndependentSupportEquiv (K := K) (F := F) (m := m) S)

omit [Fintype Fˣ] in
/--
Independent nonzero samples over a sampled independent subspace are exactly a
choice of independent chart over the subspace and a trivariate coordinate
tuple with nonzero first coordinate.
-/
@[reducible] def independentNonzeroSampleFiberEquivChartParam
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m)) :
    IndependentNonzeroSampleInSampledSubspace (K := K) (F := F) (m := m) S ≃
      SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S ×
        {a : Fin 3 → F // a 0 ≠ 0} where
  toFun R :=
    let chart : SampledIndependentSpacePointChartFiber
        (K := K) (F := F) (m := m) S :=
      ⟨⟨manifoldNonzeroView (K := K) (F := F) (m := m) R.1.sample,
          R.2⟩, by
        have hsub :
            (sampledSpacePointSubspaceOfNonzeroSampleCore
              (K := K) (F := F) (m := m) R.1.sample).1 = S.1 := by
          exact nonzeroSample_sampledSubspace_eq_of_mem_independentSupport
            (K := K) (F := F) (m := m) S R.1.sample R.1.key_eq
        exact hsub⟩
    (chart,
      ⟨manifoldNonzeroParam (K := K) (F := F) (m := m) R.1.sample,
        by
          simp [manifoldNonzeroParam_zero]⟩)
  invFun p :=
    ⟨nonzeroSampleInSubspaceOfChartParam
        (K := K) (F := F) (m := m) S p.1 p.2.1 p.2.2,
      by
        simpa [nonzeroSampleInSubspaceOfChartParam,
          NonzeroSampleInSampledSubspace.sample, ManifoldLDTRest.z,
          ManifoldLDTRest.y₁, ManifoldLDTRest.y₂] using p.1.1.2⟩
  left_inv := by
    intro R
    rcases R with ⟨R, hind⟩
    rcases R with ⟨R, hkey⟩
    rcases R with ⟨t, rest⟩
    rcases rest with ⟨z, y₁, y₂, t₁, t₂⟩
    apply Subtype.ext
    apply Subtype.ext
    ext i <;>
      simp [NonzeroSampleInSampledSubspace.sample,
        nonzeroSampleInSubspaceOfChartParam, manifoldNonzeroParam,
        manifoldNonzeroToFull, manifoldParam, ManifoldLDTRest.t₁,
        ManifoldLDTRest.t₂, ManifoldLDTRest.z, ManifoldLDTRest.y₁,
        ManifoldLDTRest.y₂]
  right_inv := by
    intro p
    rcases p with ⟨chart, a, ha⟩
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      rfl
    · apply Subtype.ext
      ext i
      fin_cases i <;>
        simp [nonzeroSampleInSubspaceOfChartParam,
          NonzeroSampleInSampledSubspace.sample, manifoldNonzeroParam,
          manifoldNonzeroToFull, manifoldParam, ManifoldLDTRest.t₁,
          ManifoldLDTRest.t₂]

/-- Cardinality factorization for independent nonzero samples in a fixed subspace fiber. -/
theorem card_independentNonzeroSampleInSampledSubspace
    [DecidableEq F]
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m)) :
    Fintype.card (IndependentNonzeroSampleInSampledSubspace
        (K := K) (F := F) (m := m) S) =
      Fintype.card
          (SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S) *
        Fintype.card {a : Fin 3 → F // a 0 ≠ 0} := by
  rw [Fintype.card_congr
    (independentNonzeroSampleFiberEquivChartParam
      (K := K) (F := F) (m := m) S)]
  rw [Fintype.card_prod]

omit [Fintype Fˣ] in
/--
Under the chart/parameter equivalence, the sampled query is the chart
combination of the transported trivariate parameter.
-/
theorem independentNonzeroSampleFiberEquivChartParam_query
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (R : IndependentNonzeroSampleInSampledSubspace
      (K := K) (F := F) (m := m) S) :
    manifoldNonzeroQuery (K := K) (F := F) (m := m) R.1.sample =
      ((SampledIndependentSpacePointChartFiber.toChart
        (K := K) (F := F) (m := m) S
        ((independentNonzeroSampleFiberEquivChartParam
          (K := K) (F := F) (m := m) S) R).1).combinationPoint
        ((independentNonzeroSampleFiberEquivChartParam
          (K := K) (F := F) (m := m) S) R).2.1).1 := by
  rcases R with ⟨R, hind⟩
  rcases R with ⟨R, hkey⟩
  rcases R with ⟨t, rest⟩
  rcases rest with ⟨z, y₁, y₂, t₁, t₂⟩
  ext i
  rfl

omit [Fintype K] [Fintype F] [Fintype Fˣ] in
/-- The outside-list predicate is geometric: it depends only on the queried point. -/
theorem manifoldNonzeroOutsideList_iff_of_query_eq
    (B : ManifoldAmbient F m → F)
    (candidates : Finset (MvPolynomial (Fin m) F))
    {R R' : ManifoldLDTNonzeroSample K F m}
    (hquery :
      manifoldNonzeroQuery (K := K) (F := F) (m := m) R =
        manifoldNonzeroQuery (K := K) (F := F) (m := m) R') :
    manifoldNonzeroOutsideList (K := K) (F := F) (m := m) B candidates R ↔
      manifoldNonzeroOutsideList (K := K) (F := F) (m := m) B candidates R' := by
  unfold manifoldNonzeroOutsideList outsideLowDegreeList
  rw [hquery]

instance (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m)) :
    Nonempty (NonzeroSampleInSampledSubspace (K := K) (F := F) (m := m)
      (S.toSampled (K := K) (F := F) (m := m))) := by
  classical
  exact ⟨nonzeroSampleInSubspaceOfChart
    (K := K) (F := F) (m := m) S (Classical.choice inferInstance)⟩

/--
The finite chart/query sample after conditioning on an independently supported
SpacePoint subspace: choose an independent chart over the subspace and a
nonzero query sample in the same sampled-subspace fiber.
-/
abbrev ConditionedIndependentChartQuerySample
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m)) :=
  SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S ×
    NonzeroSampleInSampledSubspace (K := K) (F := F) (m := m)
      (S.toSampled (K := K) (F := F) (m := m))

instance (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m)) :
    Fintype (ConditionedIndependentChartQuerySample (K := K) (F := F) (m := m) S) := by
  classical
  infer_instance

instance (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m)) :
    Nonempty (ConditionedIndependentChartQuerySample (K := K) (F := F) (m := m) S) := by
  classical
  infer_instance

/-- Cardinality of the conditioned independent chart/query sample factors as a product. -/
theorem card_conditionedIndependentChartQuerySample
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m)) :
    Fintype.card (ConditionedIndependentChartQuerySample (K := K) (F := F) (m := m) S) =
      Fintype.card
          (SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S) *
        Fintype.card
          (NonzeroSampleInSampledSubspace (K := K) (F := F) (m := m)
            (S.toSampled (K := K) (F := F) (m := m))) := by
  rw [Fintype.card_prod]

/-- Marginal of the uniform conditioned chart/query sample on its chart coordinate. -/
theorem avg_conditionedIndependentChartQuerySample_chart
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (Z : SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S → ℝ) :
    Probability.avg (fun sample :
        ConditionedIndependentChartQuerySample (K := K) (F := F) (m := m) S =>
      Z sample.1) =
    Probability.avg Z := by
  classical
  let Chart := SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S
  let Query := NonzeroSampleInSampledSubspace (K := K) (F := F) (m := m)
    (S.toSampled (K := K) (F := F) (m := m))
  have hsum :
      (∑ sample : Chart × Query, Z sample.1) =
        (Fintype.card Query : ℝ) * ∑ chart : Chart, Z chart := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    calc
      (∑ chart ∈ Finset.univ, ∑ _query ∈ Finset.univ, Z chart) =
          ∑ chart : Chart, (Fintype.card Query : ℝ) * Z chart := by
            apply Finset.sum_congr rfl
            intro chart _hchart
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = (Fintype.card Query : ℝ) * ∑ chart : Chart, Z chart := by
            rw [Finset.mul_sum]
  have hcard :
      (Fintype.card (Chart × Query) : ℝ) =
        (Fintype.card Chart : ℝ) * (Fintype.card Query : ℝ) := by
    rw [Fintype.card_prod]
    norm_num
  have hQuery_ne : (Fintype.card Query : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Query ≠ 0)
  have hChart_ne : (Fintype.card Chart : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Chart ≠ 0)
  unfold Probability.avg
  change (∑ sample : Chart × Query, Z sample.1) / (Fintype.card (Chart × Query) : ℝ) =
    (∑ chart : Chart, Z chart) / (Fintype.card Chart : ℝ)
  rw [hsum, hcard]
  field_simp [hQuery_ne, hChart_ne]

/-- Marginal of the uniform conditioned chart/query sample on its query coordinate. -/
theorem avg_conditionedIndependentChartQuerySample_query
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (Z :
      NonzeroSampleInSampledSubspace (K := K) (F := F) (m := m)
        (S.toSampled (K := K) (F := F) (m := m)) → ℝ) :
    Probability.avg (fun sample :
        ConditionedIndependentChartQuerySample (K := K) (F := F) (m := m) S =>
      Z sample.2) =
    Probability.avg Z := by
  classical
  let Chart := SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S
  let Query := NonzeroSampleInSampledSubspace (K := K) (F := F) (m := m)
    (S.toSampled (K := K) (F := F) (m := m))
  have hsum :
      (∑ sample : Chart × Query, Z sample.2) =
        (Fintype.card Chart : ℝ) * ∑ query : Query, Z query := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    calc
      (∑ chart ∈ Finset.univ, ∑ query ∈ Finset.univ, Z query) =
          ∑ _chart : Chart, ∑ query : Query, Z query := by
            apply Finset.sum_congr rfl
            intro chart _hchart
            rfl
      _ = (Fintype.card Chart : ℝ) * ∑ query : Query, Z query := by
            rw [Finset.sum_const, nsmul_eq_mul]
            simp
  have hcard :
      (Fintype.card (Chart × Query) : ℝ) =
        (Fintype.card Chart : ℝ) * (Fintype.card Query : ℝ) := by
    rw [Fintype.card_prod]
    norm_num
  have hQuery_ne : (Fintype.card Query : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Query ≠ 0)
  have hChart_ne : (Fintype.card Chart : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Chart ≠ 0)
  unfold Probability.avg
  change (∑ sample : Chart × Query, Z sample.2) / (Fintype.card (Chart × Query) : ℝ) =
    (∑ query : Query, Z query) / (Fintype.card Query : ℝ)
  rw [hsum, hcard]
  field_simp [hQuery_ne, hChart_ne]

/--
Every query fiber in the conditioned chart/query product has the same chart
cardinality.  This is the finite product-counting form of the chart-fiber
uniformity used in Appendix B.
-/
theorem chartFiber_card_constant
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    [DecidableEq
      (NonzeroSampleInSampledSubspace (K := K) (F := F) (m := m)
        (S.toSampled (K := K) (F := F) (m := m)))]
    (query :
      NonzeroSampleInSampledSubspace (K := K) (F := F) (m := m)
        (S.toSampled (K := K) (F := F) (m := m))) :
    Fintype.card
        {sample :
          ConditionedIndependentChartQuerySample (K := K) (F := F) (m := m) S //
            sample.2 = query} =
      Fintype.card
        (SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S) := by
  classical
  let Chart := SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S
  let Query := NonzeroSampleInSampledSubspace (K := K) (F := F) (m := m)
    (S.toSampled (K := K) (F := F) (m := m))
  let e : {sample : Chart × Query // sample.2 = query} ≃ Chart :=
    { toFun := fun sample => sample.1.1
      invFun := fun chart => ⟨(chart, query), rfl⟩
      left_inv := by
        intro sample
        cases sample with
        | mk sample hsample =>
          cases sample with
          | mk chart query' =>
            dsimp at hsample
            subst query'
            rfl
      right_inv := by
        intro chart
        rfl }
  exact Fintype.card_congr e

omit [Fintype Fˣ] in
/--
For a fixed independent chart, all-coordinate tuples are in bijection with
points of the sampled subspace.  Thus the query induced by a uniform
all-coordinate tuple is uniform inside the chart.
-/
theorem query_uniform_given_independent_chart
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (chart : SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S) :
    Function.Bijective
      (fun a : Fin 3 → F =>
        (SampledIndependentSpacePointChartFiber.toChart
          (K := K) (F := F) (m := m) S chart).combinationPoint a) := by
  exact (IndependentSpacePointChart.coordinateEquiv
    (K := K) (F := F) (m := m)
    (SampledIndependentSpacePointChartFiber.toChart
      (K := K) (F := F) (m := m) S chart)).bijective

omit [Fintype Fˣ] in
/--
Uniform chart coordinates push forward to the uniform distribution on the
sampled subspace points represented by the chart.
-/
theorem eventProb_query_uniform_given_independent_chart
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (chart : SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S)
    (E : S.1.1 → Prop) :
    eventProb (fun a : Fin 3 → F =>
        E ((SampledIndependentSpacePointChartFiber.toChart
          (K := K) (F := F) (m := m) S chart).combinationPoint a)) =
      eventProb E := by
  let χ :=
    SampledIndependentSpacePointChartFiber.toChart
      (K := K) (F := F) (m := m) S chart
  exact eventProb_equiv (χ.coordinateEquiv (K := K) (F := F) (m := m))
    (fun a : Fin 3 → F => E (χ.combinationPoint a)) E
    (fun _ => Iff.rfl)

omit [Algebra K F] [Fintype Fˣ] in
/-- Product coordinates and trivariate coordinates are equivalent. -/
def finThreeCoordEquivProdRight (F : Type*) : (Fin 3 → F) ≃ F × (F × F) where
  toFun a := (a 0, (a 1, a 2))
  invFun p := fun i =>
    if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2
  left_inv := by
    intro a
    funext i
    fin_cases i <;> simp
  right_inv := by
    intro p
    ext <;> simp

omit [Algebra K F] [Fintype Fˣ] in
/--
For an event `E` on `F × (F × F)`, its probability under the uniform distribution conditioned
on `t0 ≠ 0` is at most its unconditioned probability plus `1 / |F|`.
-/
theorem nonzero_t0_subtype_event_le_prod_event_add_inv_card
    [DecidableEq F] (E : F × (F × F) → Prop) :
    eventProb (fun sample : {sample : F × (F × F) // sample.1 ≠ 0} =>
        E sample.1) ≤
      eventProb E + 1 / (Fintype.card F : ℝ) := by
  exact eventProb_nonzero_subtype_event_le_prod_event_add_inv_card
    (A := F) (B := F × F) E

omit [Fintype Fˣ] in
/--
For a fixed independent chart, the nonzero-`t0` coordinate sampler is
dominated by the uniform point distribution on the sampled subspace, with the
paper's `1 / |F|` forbidden-coordinate loss.
-/
theorem eventProb_nonzero_chart_coords_le_uniform_subspace_add_inv_card
    [DecidableEq F]
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (chart : SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S)
    (E : S.1.1 → Prop) :
    eventProb (fun a : {a : Fin 3 → F // a 0 ≠ 0} =>
        E ((SampledIndependentSpacePointChartFiber.toChart
          (K := K) (F := F) (m := m) S chart).combinationPoint a.1)) ≤
      eventProb E + 1 / (Fintype.card F : ℝ) := by
  classical
  let e := finThreeCoordEquivProdRight F
  let χ :=
    SampledIndependentSpacePointChartFiber.toChart
      (K := K) (F := F) (m := m) S chart
  let Eprod : F × (F × F) → Prop := fun p =>
    E (χ.combinationPoint (e.symm p))
  have hnonzero :
      eventProb (fun a : {a : Fin 3 → F // a 0 ≠ 0} =>
          E (χ.combinationPoint a.1)) =
        eventProb (fun p : {p : F × (F × F) // p.1 ≠ 0} =>
          Eprod p.1) := by
    let esub :
        {a : Fin 3 → F // a 0 ≠ 0} ≃
          {p : F × (F × F) // p.1 ≠ 0} :=
      Equiv.subtypeEquiv e (by
        intro a
        simp [e, finThreeCoordEquivProdRight])
    exact eventProb_equiv esub
      (fun a : {a : Fin 3 → F // a 0 ≠ 0} =>
        E (χ.combinationPoint a.1))
      (fun p : {p : F × (F × F) // p.1 ≠ 0} => Eprod p.1)
      (by
        intro a
        change
          E (χ.combinationPoint a.1) ↔
            E (χ.combinationPoint (e.symm (e a.1)))
        simp)
  have hprod :
      eventProb Eprod = eventProb E := by
    calc
      eventProb Eprod =
          eventProb (fun a : Fin 3 → F => E (χ.combinationPoint a)) := by
            exact eventProb_equiv e.symm
              (fun p : F × (F × F) => Eprod p)
              (fun a : Fin 3 → F => E (χ.combinationPoint a))
              (by
                intro p
                simp [Eprod, e])
      _ = eventProb E :=
            eventProb_query_uniform_given_independent_chart
              (K := K) (F := F) (m := m) S chart E
  rw [hnonzero]
  calc
    eventProb (fun p : {p : F × (F × F) // p.1 ≠ 0} => Eprod p.1)
        ≤ eventProb Eprod + 1 / (Fintype.card F : ℝ) :=
          nonzero_t0_subtype_event_le_prod_event_add_inv_card (F := F) Eprod
    _ = eventProb E + 1 / (Fintype.card F : ℝ) := by
          rw [hprod]

omit [Fintype Fˣ] in
/--
Averaged chart version of
`eventProb_nonzero_chart_coords_le_uniform_subspace_add_inv_card`.
This is the local Fubini form used by Appendix B before the chart-fiber symmetry step.
-/
theorem avg_eventProb_nonzero_chart_coords_le_avg_uniform_subspace_add_inv_card
    [DecidableEq F]
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (E :
      SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S →
        S.1.1 → Prop) :
    Probability.avg (fun chart : SampledIndependentSpacePointChartFiber
        (K := K) (F := F) (m := m) S =>
      eventProb (fun a : {a : Fin 3 → F // a 0 ≠ 0} =>
        E chart ((SampledIndependentSpacePointChartFiber.toChart
          (K := K) (F := F) (m := m) S chart).combinationPoint a.1))) ≤
      Probability.avg (fun chart : SampledIndependentSpacePointChartFiber
          (K := K) (F := F) (m := m) S =>
        eventProb (E chart)) + 1 / (Fintype.card F : ℝ) := by
  have hpoint :
      ∀ chart : SampledIndependentSpacePointChartFiber
          (K := K) (F := F) (m := m) S,
        eventProb (fun a : {a : Fin 3 → F // a 0 ≠ 0} =>
          E chart ((SampledIndependentSpacePointChartFiber.toChart
            (K := K) (F := F) (m := m) S chart).combinationPoint a.1)) ≤
        eventProb (E chart) + 1 / (Fintype.card F : ℝ) := by
    intro chart
    exact eventProb_nonzero_chart_coords_le_uniform_subspace_add_inv_card
      (K := K) (F := F) (m := m) S chart (E chart)
  calc
    Probability.avg (fun chart : SampledIndependentSpacePointChartFiber
        (K := K) (F := F) (m := m) S =>
      eventProb (fun a : {a : Fin 3 → F // a 0 ≠ 0} =>
        E chart ((SampledIndependentSpacePointChartFiber.toChart
          (K := K) (F := F) (m := m) S chart).combinationPoint a.1)))
        ≤ Probability.avg (fun chart : SampledIndependentSpacePointChartFiber
            (K := K) (F := F) (m := m) S =>
          eventProb (E chart) + 1 / (Fintype.card F : ℝ)) :=
          Probability.avg_le_avg' hpoint
    _ = Probability.avg (fun chart : SampledIndependentSpacePointChartFiber
          (K := K) (F := F) (m := m) S =>
        eventProb (E chart)) + 1 / (Fintype.card F : ℝ) := by
          unfold Probability.avg
          rw [Finset.sum_add_distrib]
          simp [Finset.sum_const, nsmul_eq_mul]
          have hcard_ne :
              (Fintype.card (SampledIndependentSpacePointChartFiber
                (K := K) (F := F) (m := m) S) : ℝ) ≠ 0 := by
            exact_mod_cast
              (Fintype.card_ne_zero :
                Fintype.card (SampledIndependentSpacePointChartFiber
                  (K := K) (F := F) (m := m) S) ≠ 0)
          field_simp [hcard_ne]

omit [Algebra K F] [Fintype Fˣ] in
/--
Dropping the `t0 = 0` slice in an all-coordinate product costs at most
`1 / |F|`: the unconditioned probability of `E` is at most its probability conditioned on
`t0 ≠ 0` plus `1 / |F|`.  This compares the all-coordinate chart/query product with the
paper's nonzero-`t0` sampler.
-/
theorem nonzero_t0_conditioning_loss_le_inv_card
    [DecidableEq F] (E : F × (F × F) → Prop) :
    eventProb E ≤
      eventProb (fun sample : {sample : F × (F × F) // sample.1 ≠ 0} =>
        E sample.1) +
        1 / (Fintype.card F : ℝ) := by
  exact eventProb_prod_event_le_nonzero_subtype_event_add_inv_card
    (A := F) (B := F × F) E

end

end
end PCP.MRLowDegree
