import PCP.MRLowDegree.SpacePoint.Randomization.Support
import PCP.MRLowDegree.DimensionInduction.HyperplaneConditioning
import PCP.MRLowDegree.SpacePoint.Randomization.CountingCore
import PCP.MRLowDegree.SpacePoint.Randomization.Oracle
import PCP.MRLowDegree.SpacePoint.Randomization.Averaging
import PCP.MRLowDegree.SpacePoint.Theorem21
import PCP.Composition.Soundness

/-!
# Finite sampled choices for SpacePoint randomization

Appendix B of Moshkovitz–Raz, "Two Query PCP with Sub-Constant Error", randomizes only over
the finite support of subspaces reached by the sampler.  This file defines that finite choice
space, turns each choice of one independent chart per supported independent subspace into a
deterministic SpacePoint oracle, and proves the Appendix-B counting theorem: averaged over
all chart choices, the deterministic oracle's outside-list accepting mass dominates that of
the representation-dependent nonzero tester up to the `1 / |F|` coordinate-slice loss.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability


noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [Fintype Fˣ]
variable {m d0 : ℕ}

/-- Finite Appendix-B choice: one sampled independent chart for each supported subspace. -/
abbrev SampledSpacePointChartChoice :=
  (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m)) →
    SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S

instance : Fintype (SampledSpacePointChartChoice (K := K) (F := F) (m := m)) := by
  classical
  infer_instance

instance : Nonempty (SampledSpacePointChartChoice (K := K) (F := F) (m := m)) := by
  classical
  infer_instance

/-- The sampled support element associated to a nonzero sample. -/
def sampledSpacePointSubspaceOfNonzeroSample
    (R : ManifoldLDTNonzeroSample K F m) :
    SampledSpacePointSubspace (K := K) (F := F) (m := m) :=
  ⟨spacePointSubspaceOfView (K := K) (F := F) (m := m)
      (manifoldNonzeroView (K := K) (F := F) (m := m) R),
    spacePointSubspaceOfView_mem_sampledSupport
      (K := K) (F := F) (m := m)
      (manifoldNonzeroView (K := K) (F := F) (m := m) R)⟩

omit [Fintype Fˣ] in
theorem sampledSpacePointSubspaceOfNonzeroSample_eq_core
    (R : ManifoldLDTNonzeroSample K F m) :
    sampledSpacePointSubspaceOfNonzeroSample
        (K := K) (F := F) (m := m) R =
      sampledSpacePointSubspaceOfNonzeroSampleCore
        (K := K) (F := F) (m := m) R := rfl

omit [Fintype Fˣ] in
/-- The chart-choice sampled-subspace fiber is the same subtype as the counting-core fiber. -/
def sampledNonzeroFiberEquivCore
    (S : SampledSpacePointSubspace (K := K) (F := F) (m := m)) :
    {R : ManifoldLDTNonzeroSample K F m //
      sampledSpacePointSubspaceOfNonzeroSample
        (K := K) (F := F) (m := m) R = S} ≃
      NonzeroSampleInSampledSubspace (K := K) (F := F) (m := m) S where
  toFun R := ⟨R.1, by simpa [sampledSpacePointSubspaceOfNonzeroSample_eq_core] using R.2⟩
  invFun R := ⟨R.1, by simpa [sampledSpacePointSubspaceOfNonzeroSample_eq_core] using R.2⟩
  left_inv := by
    intro R
    rfl
  right_inv := by
    intro R
    rfl

omit [Fintype Fˣ] in
/-- The sampled support membership in the exact subspace shape used by SpacePoint acceptance. -/
theorem spacePointSubspaceOfNonzeroSample_mem_sampledIndependentSupport
    (R : ManifoldLDTNonzeroSample K F m) :
    spacePointIndependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂ →
    spacePointSubspaceOfSample (K := K) (F := F) (m := m)
        (manifoldNonzeroToFull (K := K) (F := F) (m := m) R) ∈
      sampledIndependentSpacePointSubspaceSupport (K := K) (F := F) (m := m) := by
  intro hind
  rw [mem_sampledIndependentSpacePointSubspaceSupport_iff]
  exact ⟨manifoldNonzeroView (K := K) (F := F) (m := m) R, by
    refine ⟨?_, ?_⟩
    · simpa [manifoldNonzeroView_eq] using hind
    · rfl⟩

omit [Fintype Fˣ] in
/-- The sampled support membership in the exact subspace shape used by all nonzero samples. -/
theorem spacePointSubspaceOfNonzeroSample_mem_sampledSupport
    (R : ManifoldLDTNonzeroSample K F m) :
    spacePointSubspaceOfSample (K := K) (F := F) (m := m)
        (manifoldNonzeroToFull (K := K) (F := F) (m := m) R) ∈
      sampledSpacePointSubspaceSupport (K := K) (F := F) (m := m) := by
  change spacePointSubspaceOfView (K := K) (F := F) (m := m)
      (manifoldNonzeroView (K := K) (F := F) (m := m) R) ∈
    sampledSpacePointSubspaceSupport (K := K) (F := F) (m := m)
  exact spacePointSubspaceOfView_mem_sampledSupport
    (K := K) (F := F) (m := m)
    (manifoldNonzeroView (K := K) (F := F) (m := m) R)

/-- The sampled-support key associated to a nonzero sample in SpacePoint-acceptance shape. -/
def sampledSpacePointSubspaceOfNonzeroOracleSample
    (R : ManifoldLDTNonzeroSample K F m) :
    SampledSpacePointSubspace (K := K) (F := F) (m := m) :=
  ⟨spacePointSubspaceOfSample (K := K) (F := F) (m := m)
      (manifoldNonzeroToFull (K := K) (F := F) (m := m) R),
    spacePointSubspaceOfNonzeroSample_mem_sampledSupport
      (K := K) (F := F) (m := m) R⟩

/-- The nonzero sample subspace in the exact shape used by SpacePoint acceptance. -/
def sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
    (R : ManifoldLDTNonzeroSample K F m) :
    spacePointIndependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂ →
    SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m) := fun hind =>
  ⟨spacePointSubspaceOfSample (K := K) (F := F) (m := m)
      (manifoldNonzeroToFull (K := K) (F := F) (m := m) R),
    spacePointSubspaceOfNonzeroSample_mem_sampledIndependentSupport
      (K := K) (F := F) (m := m) R hind⟩

/-- An independent nonzero sample as a chart in the exact SpacePoint-acceptance fiber. -/
def sampledIndependentChartOfNonzeroOracleSample
    (R : ManifoldLDTNonzeroSample K F m)
    (hind : spacePointIndependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂) :
    SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m)
      (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
        (K := K) (F := F) (m := m) R hind) :=
  ⟨⟨manifoldNonzeroView (K := K) (F := F) (m := m) R, by
      simpa [manifoldNonzeroView_eq] using hind⟩, rfl⟩

/--
Payload selected by a finite sampled choice, extended by `none` outside the independent
sampled support.
-/
def sampledChoicePayload
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (choice : SampledSpacePointChartChoice (K := K) (F := F) (m := m))
    (S : SpacePointSubspace K F m) :
    Option (SpacePointChartPolynomial K F m d0 S) := by
  classical
  by_cases hmem :
      S ∈ sampledIndependentSpacePointSubspaceSupport (K := K) (F := F) (m := m)
  · let Sind : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m) :=
      ⟨S, hmem⟩
    let chart := choice Sind
    exact some
      { chart := SampledIndependentSpacePointChartFiber.toChart
          (K := K) (F := F) (m := m) Sind chart
        poly := A chart.1.1
        degree_le := A.degree_le chart.1.1 }
  · exact none

/-- Deterministic SpacePoint oracle induced by a finite sampled chart choice. -/
def deterministicSpacePointOracleOfSampledChoice
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (choice : SampledSpacePointChartChoice (K := K) (F := F) (m := m)) :
    DeterministicSpacePointOracle K F m d0 :=
  DeterministicSpacePointOracle.ofChartPolynomialChoice
    (K := K) (F := F) (m := m) (d0 := d0)
    (sampledChoicePayload (K := K) (F := F) (m := m) (d0 := d0) A choice)

/-- Outside-list accepting score of the deterministic oracle induced by a sampled chart choice. -/
def sampledChoiceOutsideListAcceptScore
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (choice : SampledSpacePointChartChoice (K := K) (F := F) (m := m)) : ℝ :=
  deterministicSpacePointNonzeroOutsideListAcceptProb
    (K := K) (F := F) (m := m) B
      (deterministicSpacePointOracleOfSampledChoice
        (K := K) (F := F) (m := m) (d0 := d0) A choice) candidates

/-- Representation-dependent outside-list accepting event for the nonzero sampler. -/
def sampledFigure8OutsideListEvent
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (R : ManifoldLDTNonzeroSample K F m) : Prop :=
  manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B A R ∧
    manifoldNonzeroOutsideList (K := K) (F := F) (m := m) B candidates R

/-- Outside-list accepting event for the deterministic oracle induced by a sampled choice. -/
def sampledDeterministicOutsideListEvent
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (choice : SampledSpacePointChartChoice (K := K) (F := F) (m := m))
    (R : ManifoldLDTNonzeroSample K F m) : Prop :=
  deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B
      (deterministicSpacePointOracleOfSampledChoice
        (K := K) (F := F) (m := m) (d0 := d0) A choice) R ∧
    manifoldNonzeroOutsideList (K := K) (F := F) (m := m) B candidates R

/--
The Figure-8 outside-list event in chart/coordinate form over one sampled
independent subspace.
-/
def sampledFigure8ChartParamOutsideListEvent
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (chart : SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S)
    (a : {a : Fin 3 → F // a 0 ≠ 0}) : Prop :=
  let point :=
    ((SampledIndependentSpacePointChartFiber.toChart
      (K := K) (F := F) (m := m) S chart).combinationPoint a.1).1
  MvPolynomial.eval a.1 (A chart.1.1) = B point ∧
    ∀ P : MvPolynomial (Fin m) F, P ∈ candidates →
      B point ≠ MvPolynomial.eval point P

/--
The same chart-coordinate event without the `a 0 ≠ 0` restriction.
This is the form needed after transporting a query through another chart:
the original sample still has nonzero first coordinate, but the transported
coordinates in the selected chart need not.
-/
def sampledFigure8ChartFullParamOutsideListEvent
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (chart : SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S)
    (a : Fin 3 → F) : Prop :=
  let point :=
    ((SampledIndependentSpacePointChartFiber.toChart
      (K := K) (F := F) (m := m) S chart).combinationPoint a).1
  MvPolynomial.eval a (A chart.1.1) = B point ∧
    ∀ P : MvPolynomial (Fin m) F, P ∈ candidates →
      B point ≠ MvPolynomial.eval point P

omit [Fintype Fˣ] in
@[simp]
theorem sampledFigure8ChartParamOutsideListEvent_iff_fullParam
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (chart : SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S)
    (a : {a : Fin 3 → F // a 0 ≠ 0}) :
    sampledFigure8ChartParamOutsideListEvent
        (K := K) (F := F) (m := m) (d0 := d0) B A candidates S chart a ↔
      sampledFigure8ChartFullParamOutsideListEvent
        (K := K) (F := F) (m := m) (d0 := d0) B A candidates S chart a.1 := by
  rfl

omit [Fintype Fˣ] in
/--
Fixed-fiber chart/query domination in coordinate form.  For each sampled
independent subspace, the original Figure-8 chart/coordinate event is
dominated by independently choosing the target chart and transporting the
query coordinates, with exactly the paper's `1 / |F|` forbidden-coordinate
loss.
-/
theorem sampledFigure8_chartParam_average_le_transported_average_add_inv_card
    [DecidableEq F]
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m)) :
    Probability.avg (fun chart :
        SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S =>
      eventProb (fun a : {a : Fin 3 → F // a 0 ≠ 0} =>
        sampledFigure8ChartFullParamOutsideListEvent
          (K := K) (F := F) (m := m) (d0 := d0) B A candidates S chart a.1)) ≤
      Probability.avg (fun target :
          SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S =>
        Probability.avg (fun source :
            SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S =>
          eventProb (fun a : {a : Fin 3 → F // a 0 ≠ 0} =>
            sampledFigure8ChartFullParamOutsideListEvent
              (K := K) (F := F) (m := m) (d0 := d0) B A candidates S target
              (sampledIndependentChartTransition
                (K := K) (F := F) (m := m) S target source a.1)))) +
        1 / (Fintype.card F : ℝ) := by
  classical
  let Chart :=
    SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S
  let E :
      Chart → (Fin 3 → F) → Prop := fun chart a =>
    sampledFigure8ChartFullParamOutsideListEvent
      (K := K) (F := F) (m := m) (d0 := d0) B A candidates S chart a
  have htarget :
      ∀ target : Chart,
        eventProb (fun a : {a : Fin 3 → F // a 0 ≠ 0} => E target a.1) ≤
          Probability.avg (fun source : Chart =>
            eventProb (fun a : {a : Fin 3 → F // a 0 ≠ 0} =>
              E target
                (sampledIndependentChartTransition
                  (K := K) (F := F) (m := m) S target source a.1))) +
            1 / (Fintype.card F : ℝ) := by
    intro target
    have hsource :
        ∀ source : Chart,
          eventProb (fun a : {a : Fin 3 → F // a 0 ≠ 0} => E target a.1) ≤
            eventProb (fun a : {a : Fin 3 → F // a 0 ≠ 0} =>
              E target
                (sampledIndependentChartTransition
                  (K := K) (F := F) (m := m) S target source a.1)) +
              1 / (Fintype.card F : ℝ) := by
      intro source
      exact
        FinThreeHyperplaneConditioning.eventProb_coord0_ne_zero_le_linearEquiv_image_add_inv_card
          (F := F)
          (sampledIndependentChartTransition
            (K := K) (F := F) (m := m) S target source)
          (E target)
    have havg :
        Probability.avg (fun _source : Chart =>
          eventProb (fun a : {a : Fin 3 → F // a 0 ≠ 0} => E target a.1)) ≤
        Probability.avg (fun source : Chart =>
          eventProb (fun a : {a : Fin 3 → F // a 0 ≠ 0} =>
            E target
              (sampledIndependentChartTransition
                (K := K) (F := F) (m := m) S target source a.1)) +
            1 / (Fintype.card F : ℝ)) :=
      Probability.avg_le_avg' hsource
    have hconst :
        Probability.avg (fun _source : Chart =>
          eventProb (fun a : {a : Fin 3 → F // a 0 ≠ 0} => E target a.1)) =
        eventProb (fun a : {a : Fin 3 → F // a 0 ≠ 0} => E target a.1) := by
      unfold Probability.avg
      have hcard : (Fintype.card Chart : ℝ) ≠ 0 := by
        exact_mod_cast (Fintype.card_ne_zero : Fintype.card Chart ≠ 0)
      simp [Finset.sum_const, nsmul_eq_mul, hcard]
    have hadd :
        Probability.avg (fun source : Chart =>
          eventProb (fun a : {a : Fin 3 → F // a 0 ≠ 0} =>
            E target
              (sampledIndependentChartTransition
                (K := K) (F := F) (m := m) S target source a.1)) +
            1 / (Fintype.card F : ℝ)) =
        Probability.avg (fun source : Chart =>
          eventProb (fun a : {a : Fin 3 → F // a 0 ≠ 0} =>
            E target
              (sampledIndependentChartTransition
                (K := K) (F := F) (m := m) S target source a.1))) +
          1 / (Fintype.card F : ℝ) := by
      exact avg_add_const _ _
    rwa [hconst, hadd] at havg
  calc
    Probability.avg (fun chart : Chart =>
      eventProb (fun a : {a : Fin 3 → F // a 0 ≠ 0} => E chart a.1))
        ≤ Probability.avg (fun target : Chart =>
          Probability.avg (fun source : Chart =>
            eventProb (fun a : {a : Fin 3 → F // a 0 ≠ 0} =>
              E target
                (sampledIndependentChartTransition
                  (K := K) (F := F) (m := m) S target source a.1))) +
            1 / (Fintype.card F : ℝ)) :=
          Probability.avg_le_avg' htarget
    _ =
        Probability.avg (fun target : Chart =>
          Probability.avg (fun source : Chart =>
            eventProb (fun a : {a : Fin 3 → F // a 0 ≠ 0} =>
              E target
                (sampledIndependentChartTransition
                  (K := K) (F := F) (m := m) S target source a.1)))) +
          1 / (Fintype.card F : ℝ) := by
          exact avg_add_const _ _

omit [Fintype Fˣ] in
/--
The independent-support key of the nonzero sample built from a
chart and a nonzero coordinate tuple is the sampled subspace used to build it.
-/
theorem sampledIndependentSpacePointSubspaceOf_nonzeroSampleInSubspaceOfChartParam
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (chart : SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S)
    (a : Fin 3 → F) (ha : a 0 ≠ 0)
    (hind :
      spacePointIndependent (K := K) (F := F)
        (nonzeroSampleInSubspaceOfChartParam
          (K := K) (F := F) (m := m) S chart a ha).sample.2.z
        (nonzeroSampleInSubspaceOfChartParam
          (K := K) (F := F) (m := m) S chart a ha).sample.2.y₁
        (nonzeroSampleInSubspaceOfChartParam
          (K := K) (F := F) (m := m) S chart a ha).sample.2.y₂) :
    sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
        (K := K) (F := F) (m := m)
        (nonzeroSampleInSubspaceOfChartParam
          (K := K) (F := F) (m := m) S chart a ha).sample hind = S := by
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg Subtype.val chart.2

omit [Fintype Fˣ] in
/--
The sampled chart of the nonzero sample built from a chart and a
nonzero coordinate tuple is the chart it was built from, after rewriting the sampled
subspace key by
`sampledIndependentSpacePointSubspaceOf_nonzeroSampleInSubspaceOfChartParam`.
-/
theorem sampledIndependentChartOf_nonzeroSampleInSubspaceOfChartParam
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (chart : SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S)
    (a : Fin 3 → F) (ha : a 0 ≠ 0)
    (hind :
      spacePointIndependent (K := K) (F := F)
        (nonzeroSampleInSubspaceOfChartParam
          (K := K) (F := F) (m := m) S chart a ha).sample.2.z
        (nonzeroSampleInSubspaceOfChartParam
          (K := K) (F := F) (m := m) S chart a ha).sample.2.y₁
        (nonzeroSampleInSubspaceOfChartParam
          (K := K) (F := F) (m := m) S chart a ha).sample.2.y₂) :
    HEq
      (sampledIndependentChartOfNonzeroOracleSample
        (K := K) (F := F) (m := m)
        (nonzeroSampleInSubspaceOfChartParam
          (K := K) (F := F) (m := m) S chart a ha).sample hind)
      chart := by
  have hS :=
    sampledIndependentSpacePointSubspaceOf_nonzeroSampleInSubspaceOfChartParam
      (K := K) (F := F) (m := m) S chart a ha hind
  have hSval :
      (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
          (K := K) (F := F) (m := m)
          (nonzeroSampleInSubspaceOfChartParam
            (K := K) (F := F) (m := m) S chart a ha).sample hind).1 = S.1 :=
    congrArg Subtype.val hS
  refine (Subtype.heq_iff_coe_eq ?_).2 ?_
  · intro view
    constructor <;> intro hview
    · exact hview.trans hSval
    · exact hview.trans hSval.symm
  · apply Subtype.ext
    rfl

omit [Fintype Fˣ] in
/--
The independent-sample chart/parameter equivalence preserves the
representation-dependent Figure-8 outside-list predicate.
-/
theorem sampledFigure8OutsideListEvent_iff_chartParam
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (R : IndependentNonzeroSampleInSampledSubspace S) :
    sampledFigure8OutsideListEvent
        (K := K) (F := F) (m := m) (d0 := d0) B A candidates R.1.sample ↔
      sampledFigure8ChartParamOutsideListEvent
        (K := K) (F := F) (m := m) (d0 := d0) B A candidates S
        ((independentNonzeroSampleFiberEquivChartParam S) R).1
        ((independentNonzeroSampleFiberEquivChartParam S) R).2 := by
  rcases R with ⟨R, hind⟩
  rcases R with ⟨R, hkey⟩
  rcases R with ⟨t, rest⟩
  rcases rest with ⟨z, y₁, y₂, t₁, t₂⟩
  unfold sampledFigure8OutsideListEvent sampledFigure8ChartParamOutsideListEvent
    manifoldNonzeroLDTAccepts manifoldNonzeroOracleValue manifoldNonzeroOutsideList
    outsideLowDegreeList
  rfl

/--
On an independently supported sampled subspace, the conditioned
representation-dependent Figure-8 event is exactly the chart-coordinate
average over an independent chart and a nonzero first coordinate.
-/
theorem eventProb_sampledFigure8OutsideListEvent_fiber_eq_chartParam_avg
    [DecidableEq F]
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m)) :
    eventProb (fun R : {R : ManifoldLDTNonzeroSample K F m //
        sampledSpacePointSubspaceOfNonzeroSample (K := K) (F := F) (m := m) R =
          S.toSampled (K := K) (F := F) (m := m)} =>
      sampledFigure8OutsideListEvent
        (K := K) (F := F) (m := m) (d0 := d0) B A candidates R.1) =
      Probability.avg (fun chart : SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S =>
        eventProb (fun a : {a : Fin 3 → F // a 0 ≠ 0} =>
          sampledFigure8ChartParamOutsideListEvent
            (K := K) (F := F) (m := m) (d0 := d0) B A candidates S chart a)) := by
  classical
  let eCore := sampledNonzeroFiberEquivCore (K := K) (F := F) (m := m)
    (S.toSampled (K := K) (F := F) (m := m))
  let eInd := nonzeroSampleInIndependentSupportEquiv (K := K) (F := F) (m := m) S
  let eChart := independentNonzeroSampleFiberEquivChartParam (K := K) (F := F) (m := m) S
  let e := eCore.trans (eInd.trans eChart)
  calc
    eventProb (fun R : {R : ManifoldLDTNonzeroSample K F m //
        sampledSpacePointSubspaceOfNonzeroSample (K := K) (F := F) (m := m) R =
          S.toSampled (K := K) (F := F) (m := m)} =>
      sampledFigure8OutsideListEvent
        (K := K) (F := F) (m := m) (d0 := d0) B A candidates R.1)
        = eventProb (fun p : SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S ×
            {a : Fin 3 → F // a 0 ≠ 0} =>
          sampledFigure8ChartParamOutsideListEvent
            (K := K) (F := F) (m := m) (d0 := d0) B A candidates S p.1 p.2) := by
          refine eventProb_equiv e _ _ ?_
          intro R
          let Rcore := eCore R
          let Rind := eInd Rcore
          have h := sampledFigure8OutsideListEvent_iff_chartParam
            (K := K) (F := F) (m := m) (d0 := d0) B A candidates S Rind
          change sampledFigure8OutsideListEvent
              (K := K) (F := F) (m := m) (d0 := d0) B A candidates Rind.1.1 ↔
            sampledFigure8ChartParamOutsideListEvent
              (K := K) (F := F) (m := m) (d0 := d0) B A candidates S
              (eChart Rind).1 (eChart Rind).2
          exact h
    _ = Probability.avg (fun chart : SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S =>
        eventProb (fun a : {a : Fin 3 → F // a 0 ≠ 0} =>
          sampledFigure8ChartParamOutsideListEvent
            (K := K) (F := F) (m := m) (d0 := d0) B A candidates S chart a)) := by
          rw [Probability.eventProb_prod_eq_avg_right]

/-- Average deterministic outside-list score over all finite sampled chart choices. -/
@[irreducible] def sampledChoiceAverageOutsideListAcceptScore
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F)) : ℝ :=
  Probability.avg (sampledChoiceOutsideListAcceptScore
    (K := K) (F := F) (m := m) (d0 := d0) B A candidates)

/-- Some finite sampled chart choice attains at least the average deterministic score. -/
theorem exists_sampledChoiceAverageOutsideListAcceptScore_le
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F)) :
    ∃ choice : SampledSpacePointChartChoice (K := K) (F := F) (m := m),
      sampledChoiceAverageOutsideListAcceptScore
          (K := K) (F := F) (m := m) (d0 := d0) B A candidates ≤
        sampledChoiceOutsideListAcceptScore
          (K := K) (F := F) (m := m) (d0 := d0) B A candidates choice := by
  unfold sampledChoiceAverageOutsideListAcceptScore
  exact exists_le_score_of_le_avg
    (sampledChoiceOutsideListAcceptScore
      (K := K) (F := F) (m := m) (d0 := d0) B A candidates)
    (le_rfl :
      Probability.avg (sampledChoiceOutsideListAcceptScore
        (K := K) (F := F) (m := m) (d0 := d0) B A candidates) ≤
      Probability.avg (sampledChoiceOutsideListAcceptScore
        (K := K) (F := F) (m := m) (d0 := d0) B A candidates))

/--
Marginalize a full sampled chart choice to the selected chart over one fixed
independently sampled subspace.
-/
theorem avg_sampledSpacePointChartChoice_eventProb_apply
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (E : SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S →
      ManifoldLDTNonzeroSample K F m → Prop) :
    Probability.avg (fun choice : SampledSpacePointChartChoice
        (K := K) (F := F) (m := m) =>
      eventProb (E (choice S))) =
    Probability.avg (fun chart : SampledIndependentSpacePointChartFiber
        (K := K) (F := F) (m := m) S =>
      eventProb (E chart)) := by
  classical
  exact avg_dependent_choice_eventProb_apply
    (Sample := ManifoldLDTNonzeroSample K F m)
    (i0 := S)
    (E := E)

omit [Fintype Fˣ] in
/-- Marginalize a full sampled chart choice to one selected chart for real scores. -/
theorem avg_sampledSpacePointChartChoice_apply
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (Z : SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S → ℝ) :
    Probability.avg (fun choice : SampledSpacePointChartChoice
        (K := K) (F := F) (m := m) =>
      Z (choice S)) =
    Probability.avg Z := by
  classical
  exact avg_dependent_choice_apply (i0 := S) (Z := Z)

/--
Fiber-mass form of `avg_sampledSpacePointChartChoice_eventProb_apply`.
This is the conditional-counting shape needed in Appendix B: after fixing the
sampled subspace fiber being counted, only the chart coordinate over the
conditioned independent subspace remains random.
-/
theorem avg_sampledSpacePointChartChoice_fiberEventMass_apply
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (fiber : SampledSpacePointSubspace (K := K) (F := F) (m := m))
    (E : SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S →
      ManifoldLDTNonzeroSample K F m → Prop) :
    Probability.avg (fun choice : SampledSpacePointChartChoice
        (K := K) (F := F) (m := m) =>
      fiberEventMass
        (sampledSpacePointSubspaceOfNonzeroSample
          (K := K) (F := F) (m := m))
        (E (choice S)) fiber) =
    Probability.avg (fun chart : SampledIndependentSpacePointChartFiber
        (K := K) (F := F) (m := m) S =>
      fiberEventMass
        (sampledSpacePointSubspaceOfNonzeroSample
          (K := K) (F := F) (m := m))
        (E chart) fiber) := by
  classical
  exact avg_dependent_choice_fiberEventMass_apply
    (Sample := ManifoldLDTNonzeroSample K F m)
    (key := sampledSpacePointSubspaceOfNonzeroSample
      (K := K) (F := F) (m := m))
    (fiber := fiber)
    (i0 := S)
    (E := E)

/-- The Appendix-B average domination inequality: the representation-dependent nonzero tester's
outside-list accepting probability is at most the average over sampled chart choices of the
deterministic oracle's outside-list score, plus `1 / |F|`. -/
def SampledChartChoiceAverageDominationWithCoordinateLoss
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F)) : Prop :=
  manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
      B A candidates ≤
    sampledChoiceAverageOutsideListAcceptScore
        (K := K) (F := F) (m := m) (d0 := d0) B A candidates +
      1 / (Fintype.card F : ℝ)

/-- The Appendix-B randomization conclusion: some deterministic SpacePoint oracle `A0` has
outside-list accepting probability at least that of the representation-dependent nonzero
tester for `A`, minus `1 / |F|`. -/
def ExistsDeterministicSpacePointOracleOfSampledChartChoiceCounting
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F)) : Prop :=
  ∃ A0 : DeterministicSpacePointOracle K F m d0,
    manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
        B A candidates ≤
      deterministicSpacePointNonzeroOutsideListAcceptProb
        (K := K) (F := F) (m := m) B A0 candidates +
        1 / (Fintype.card F : ℝ)

omit [Fintype Fˣ] in
/--
If the finite sampled choice selects the chart underlying an independent
nonzero sample, then the deterministic oracle agrees with the
representation-dependent oracle at that sample.
-/
theorem manifoldNonzeroLDTAccepts_imp_deterministicSpacePointNonzeroAccepts_of_choice_eq
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (choice : SampledSpacePointChartChoice (K := K) (F := F) (m := m))
    (R : ManifoldLDTNonzeroSample K F m)
    (hind : spacePointIndependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂)
    (hchoice :
      choice (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
          (K := K) (F := F) (m := m) R hind) =
        sampledIndependentChartOfNonzeroOracleSample
          (K := K) (F := F) (m := m) R hind) :
    manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B A R →
      deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B
        (deterministicSpacePointOracleOfSampledChoice
          (K := K) (F := F) (m := m) (d0 := d0) A choice) R := by
  classical
  intro haccept
  unfold deterministicSpacePointNonzeroAccepts deterministicSpacePointAccepts
  right
  unfold deterministicSpacePointOracleOfSampledChoice
    DeterministicSpacePointOracle.ofChartPolynomialChoice
    sampledChoicePayload
  simp only
  rw [dite_eq_left (spacePointSubspaceOfNonzeroSample_mem_sampledIndependentSupport
    (K := K) (F := F) (m := m) R hind)]
  dsimp
  change
    ({ chart :=
          SampledIndependentSpacePointChartFiber.toChart
            (K := K) (F := F) (m := m)
            (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
              (K := K) (F := F) (m := m) R hind)
            (choice (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
              (K := K) (F := F) (m := m) R hind))
       poly :=
          A (choice (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
            (K := K) (F := F) (m := m) R hind)).1.1
       degree_le :=
          A.degree_le
            (choice (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
              (K := K) (F := F) (m := m) R hind)).1.1 } :
        SpacePointChartPolynomial K F m d0
          (spacePointSubspaceOfSample (K := K) (F := F) (m := m)
            (manifoldNonzeroToFull (K := K) (F := F) (m := m) R))).value
      ⟨manifoldQuery (K := K) (F := F)
          (manifoldNonzeroToFull (K := K) (F := F) (m := m) R),
        manifoldQuery_mem_spacePointSpan (K := K) (F := F) (m := m)
          (manifoldNonzeroToFull (K := K) (F := F) (m := m) R)⟩ =
    B (manifoldQuery (K := K) (F := F)
      (manifoldNonzeroToFull (K := K) (F := F) (m := m) R))
  rw [hchoice]
  unfold SpacePointChartPolynomial.value IndependentSpacePointChart.valueFromPolynomial
  unfold manifoldNonzeroLDTAccepts manifoldNonzeroOracleValue at haccept
  change
    (MvPolynomial.eval
        ((SampledIndependentSpacePointChartFiber.toChart
          (K := K) (F := F) (m := m)
          (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
            (K := K) (F := F) (m := m) R hind)
          (sampledIndependentChartOfNonzeroOracleSample
            (K := K) (F := F) (m := m) R hind)).coords
          ⟨manifoldQuery (K := K) (F := F)
              (manifoldNonzeroToFull (K := K) (F := F) (m := m) R),
            manifoldQuery_mem_spacePointSpan (K := K) (F := F) (m := m)
              (manifoldNonzeroToFull (K := K) (F := F) (m := m) R)⟩)
        (A (manifoldNonzeroView (K := K) (F := F) (m := m) R))) =
        B (manifoldNonzeroQuery (K := K) (F := F) (m := m) R)
  rw [← haccept]
  let chart :=
    SampledIndependentSpacePointChartFiber.toChart
      (K := K) (F := F) (m := m)
      (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
        (K := K) (F := F) (m := m) R hind)
      (sampledIndependentChartOfNonzeroOracleSample
        (K := K) (F := F) (m := m) R hind)
  have hx :
      (⟨manifoldQuery (K := K) (F := F)
          (manifoldNonzeroToFull (K := K) (F := F) (m := m) R),
        manifoldQuery_mem_spacePointSpan (K := K) (F := F) (m := m)
          (manifoldNonzeroToFull (K := K) (F := F) (m := m) R)⟩ :
        (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
          (K := K) (F := F) (m := m) R hind).1.1) =
        chart.combinationPoint
          (manifoldNonzeroParam (K := K) (F := F) (m := m) R) := by
    ext i
    rfl
  rw [hx]
  rw [IndependentSpacePointChart.coords_combinationPoint]

omit [Fintype Fˣ] in
/--
If a sampled deterministic choice selects a chart over the independent
subspace of a nonzero sample, then the deterministic event is satisfied as
soon as the selected chart's value at the transported query matches `B`.
This is the Appendix-B chosen-chart matching lemma.
-/
theorem deterministic_event_matches_chosen_chart
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (choice : SampledSpacePointChartChoice (K := K) (F := F) (m := m))
    (R : ManifoldLDTNonzeroSample K F m)
    (hind : spacePointIndependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂)
    (chart : SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m)
      (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
        (K := K) (F := F) (m := m) R hind))
    (hchoice :
      choice (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
          (K := K) (F := F) (m := m) R hind) = chart)
    (hvalue :
      MvPolynomial.eval
          ((SampledIndependentSpacePointChartFiber.toChart
            (K := K) (F := F) (m := m)
            (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
              (K := K) (F := F) (m := m) R hind)
            chart).coords
            ⟨manifoldQuery (K := K) (F := F)
                (manifoldNonzeroToFull (K := K) (F := F) (m := m) R),
              manifoldQuery_mem_spacePointSpan (K := K) (F := F) (m := m)
                (manifoldNonzeroToFull (K := K) (F := F) (m := m) R)⟩)
          (A chart.1.1) =
        B (manifoldNonzeroQuery (K := K) (F := F) (m := m) R)) :
    deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B
      (deterministicSpacePointOracleOfSampledChoice
        (K := K) (F := F) (m := m) (d0 := d0) A choice) R := by
  classical
  unfold deterministicSpacePointNonzeroAccepts deterministicSpacePointAccepts
  right
  unfold deterministicSpacePointOracleOfSampledChoice
    DeterministicSpacePointOracle.ofChartPolynomialChoice
    sampledChoicePayload
  simp only
  rw [dite_eq_left (spacePointSubspaceOfNonzeroSample_mem_sampledIndependentSupport
    (K := K) (F := F) (m := m) R hind)]
  dsimp
  change
    ({ chart :=
          SampledIndependentSpacePointChartFiber.toChart
            (K := K) (F := F) (m := m)
            (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
              (K := K) (F := F) (m := m) R hind)
            (choice (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
              (K := K) (F := F) (m := m) R hind))
       poly :=
          A (choice (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
            (K := K) (F := F) (m := m) R hind)).1.1
       degree_le :=
          A.degree_le
            (choice (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
              (K := K) (F := F) (m := m) R hind)).1.1 } :
        SpacePointChartPolynomial K F m d0
          (spacePointSubspaceOfSample (K := K) (F := F) (m := m)
            (manifoldNonzeroToFull (K := K) (F := F) (m := m) R))).value
      ⟨manifoldQuery (K := K) (F := F)
          (manifoldNonzeroToFull (K := K) (F := F) (m := m) R),
        manifoldQuery_mem_spacePointSpan (K := K) (F := F) (m := m)
          (manifoldNonzeroToFull (K := K) (F := F) (m := m) R)⟩ =
    B (manifoldQuery (K := K) (F := F)
      (manifoldNonzeroToFull (K := K) (F := F) (m := m) R))
  rw [hchoice]
  unfold SpacePointChartPolynomial.value IndependentSpacePointChart.valueFromPolynomial
  exact hvalue

omit [Fintype Fˣ] in
/--
A selected chart over a sampled independent subspace gives deterministic
outside-list acceptance at a sample once the selected chart evaluates to `B`
at that sample's query point.
-/
theorem sampledDeterministicOutsideListEvent_of_chart_value_eq
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (choice : SampledSpacePointChartChoice (K := K) (F := F) (m := m))
    (R : ManifoldLDTNonzeroSample K F m)
    (hind : spacePointIndependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂)
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (target : SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S)
    (hS :
      sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
        (K := K) (F := F) (m := m) R hind = S)
    (hchoice : choice S = target)
    (hmemR :
      manifoldQuery (K := K) (F := F)
          (manifoldNonzeroToFull (K := K) (F := F) (m := m) R) ∈
        S.1.1)
    (hvalue :
      MvPolynomial.eval
          ((SampledIndependentSpacePointChartFiber.toChart
            (K := K) (F := F) (m := m) S target).coords
            ⟨manifoldQuery (K := K) (F := F)
                (manifoldNonzeroToFull (K := K) (F := F) (m := m) R),
              hmemR⟩)
          (A target.1.1) =
        B (manifoldNonzeroQuery (K := K) (F := F) (m := m) R))
    (hout :
      manifoldNonzeroOutsideList (K := K) (F := F) (m := m)
        B candidates R) :
    sampledDeterministicOutsideListEvent
      (K := K) (F := F) (m := m) (d0 := d0) B A candidates choice R := by
  constructor
  · revert target hchoice hmemR hvalue
    rw [← hS]
    intro target hchoice hmemR hvalue
    exact deterministic_event_matches_chosen_chart
      (K := K) (F := F) (m := m) (d0 := d0) B A choice R hind target hchoice hvalue
  · exact hout

omit [Fintype Fˣ] in
/--
If the finite chart choice selects a target chart over `S`, then a
transported target-chart outside-list event implies the deterministic
outside-list event on the nonzero sample built from a source chart
and a nonzero coordinate tuple.
-/
theorem sampledDeterministicOutsideListEvent_of_chartTransitionEvent
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (choice : SampledSpacePointChartChoice (K := K) (F := F) (m := m))
    (target source :
      SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S)
    (a : Fin 3 → F) (ha : a 0 ≠ 0)
    (hchoice : choice S = target)
    (hE :
      sampledFigure8ChartFullParamOutsideListEvent
        (K := K) (F := F) (m := m) (d0 := d0) B A candidates S target
        (sampledIndependentChartTransition
          (K := K) (F := F) (m := m) S target source a)) :
    sampledDeterministicOutsideListEvent
      (K := K) (F := F) (m := m) (d0 := d0) B A candidates choice
      (nonzeroSampleInSubspaceOfChartParam
        (K := K) (F := F) (m := m) S source a ha).sample := by
  classical
  let R :=
    (nonzeroSampleInSubspaceOfChartParam
      (K := K) (F := F) (m := m) S source a ha).sample
  have hind :
      spacePointIndependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂ := by
    change spacePointIndependent
      (K := K) (F := F) (m := m) source.1.1.1 source.1.1.2.1 source.1.1.2.2
    exact source.1.2
  have hSkey :
      sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
          (K := K) (F := F) (m := m) R hind = S :=
    sampledIndependentSpacePointSubspaceOf_nonzeroSampleInSubspaceOfChartParam
      (K := K) (F := F) (m := m) S source a ha hind
  have hmemR :
      manifoldQuery (K := K) (F := F)
          (manifoldNonzeroToFull (K := K) (F := F) (m := m) R) ∈
        S.1.1 := by
    have hmem :=
      manifoldQuery_mem_spacePointSpan (K := K) (F := F) (m := m)
        (manifoldNonzeroToFull (K := K) (F := F) (m := m) R)
    have hsub :
        (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
          (K := K) (F := F) (m := m) R hind).1.1 = S.1.1 := by
      simpa using congrArg
        (fun T : SampledIndependentSpacePointSubspace
          (K := K) (F := F) (m := m) => T.1.1) hSkey
    change manifoldQuery (K := K) (F := F)
        (manifoldNonzeroToFull (K := K) (F := F) (m := m) R) ∈
      (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
        (K := K) (F := F) (m := m) R hind).1.1 at hmem
    rwa [hsub] at hmem
  have hquery :
      (⟨manifoldQuery (K := K) (F := F)
          (manifoldNonzeroToFull (K := K) (F := F) (m := m) R),
        hmemR⟩ :
        S.1.1) =
        (SampledIndependentSpacePointChartFiber.toChart
          (K := K) (F := F) (m := m) S source).combinationPoint a := by
    ext i
    simp [R, nonzeroSampleInSubspaceOfChartParam,
      NonzeroSampleInSampledSubspace.sample, manifoldNonzeroToFull,
      manifoldQuery, ManifoldLDTRest.z, ManifoldLDTRest.y₁, ManifoldLDTRest.y₂,
      ManifoldLDTRest.t₁, ManifoldLDTRest.t₂,
      SampledIndependentSpacePointChartFiber.toChart,
      IndependentSpacePointChart.combinationPoint, spacePointLinearCombination]
  have hcoords :
      (SampledIndependentSpacePointChartFiber.toChart
          (K := K) (F := F) (m := m) S target).coords
        (⟨manifoldQuery (K := K) (F := F)
            (manifoldNonzeroToFull (K := K) (F := F) (m := m) R),
          hmemR⟩ :
          S.1.1) =
        sampledIndependentChartTransition
          (K := K) (F := F) (m := m) S target source a := by
    rw [hquery]
    exact sampledIndependentChartTransition_eq_coords
      (K := K) (F := F) (m := m) S target source a
  have hvalue :
      MvPolynomial.eval
          ((SampledIndependentSpacePointChartFiber.toChart
            (K := K) (F := F) (m := m) S target).coords
            ⟨manifoldQuery (K := K) (F := F)
                (manifoldNonzeroToFull (K := K) (F := F) (m := m) R),
              hmemR⟩)
          (A target.1.1) =
        B (manifoldNonzeroQuery (K := K) (F := F) (m := m) R) := by
    have hpoint :
        ((SampledIndependentSpacePointChartFiber.toChart
          (K := K) (F := F) (m := m) S target).combinationPoint
          (sampledIndependentChartTransition
            (K := K) (F := F) (m := m) S target source a)).1 =
          manifoldNonzeroQuery (K := K) (F := F) (m := m) R := by
      rw [sampledIndependentChartTransition_apply_combinationPoint
        (K := K) (F := F) (m := m) S target source a]
      rw [← hquery]
      rfl
    unfold sampledFigure8ChartFullParamOutsideListEvent at hE
    rw [hcoords]
    exact hE.1.trans (congrArg B hpoint)
  have hout :
      manifoldNonzeroOutsideList (K := K) (F := F) (m := m)
        B candidates R := by
    have hpoint :
        ((SampledIndependentSpacePointChartFiber.toChart
          (K := K) (F := F) (m := m) S target).combinationPoint
          (sampledIndependentChartTransition
            (K := K) (F := F) (m := m) S target source a)).1 =
          manifoldNonzeroQuery (K := K) (F := F) (m := m) R := by
      rw [sampledIndependentChartTransition_apply_combinationPoint
        (K := K) (F := F) (m := m) S target source a]
      rw [← hquery]
      rfl
    unfold sampledFigure8ChartFullParamOutsideListEvent at hE
    unfold manifoldNonzeroOutsideList outsideLowDegreeList
    intro P hP
    rw [← hpoint]
    exact hE.2 P hP
  exact sampledDeterministicOutsideListEvent_of_chart_value_eq
    (K := K) (F := F) (m := m) (d0 := d0) B A candidates choice R hind
    S target hSkey hchoice hmemR hvalue hout

/-- Fiber masses are monotone under implication on a fixed sampled subspace fiber. -/
theorem sampledChoice_fiberEventMass_mono_on_fiber
    (key : ManifoldLDTNonzeroSample K F m →
      SampledSpacePointSubspace (K := K) (F := F) (m := m))
    (E E' : ManifoldLDTNonzeroSample K F m → Prop)
    (S : SampledSpacePointSubspace (K := K) (F := F) (m := m))
    (h : ∀ R : ManifoldLDTNonzeroSample K F m, key R = S → E R → E' R) :
    fiberEventMass key E S ≤ fiberEventMass key E' S := by
  classical
  unfold fiberEventMass
  apply Finset.sum_le_sum
  intro R _hR
  by_cases hkey : key R = S
  · by_cases hE : E R
    · have hE' : E' R := h R hkey hE
      simp [hkey, hE, hE']
    · by_cases hE' : E' R <;> simp [hkey, hE, hE']
  · simp [hkey]

omit [Fintype Fˣ] in
/-- A sampled-subspace fiber bound holding for every choice holds after averaging choices. -/
theorem sampledChoice_le_avg_of_forall_le
    (score : SampledSpacePointChartChoice (K := K) (F := F) (m := m) → ℝ)
    {x : ℝ} (hscore : ∀ choice, x ≤ score choice) :
    x ≤ Probability.avg score := by
  classical
  unfold Probability.avg
  have hsum :
      ∑ _choice : SampledSpacePointChartChoice (K := K) (F := F) (m := m), x ≤
        ∑ choice : SampledSpacePointChartChoice (K := K) (F := F) (m := m),
          score choice := by
    exact Finset.sum_le_sum fun choice _hchoice => hscore choice
  have hcard_pos :
      0 <
        (Fintype.card (SampledSpacePointChartChoice
          (K := K) (F := F) (m := m)) : ℝ) := by
    exact_mod_cast
      (Fintype.card_pos_iff.mpr inferInstance :
        0 <
          Fintype.card (SampledSpacePointChartChoice
            (K := K) (F := F) (m := m)))
  calc
    x =
        (∑ _choice : SampledSpacePointChartChoice
            (K := K) (F := F) (m := m), x) /
          (Fintype.card (SampledSpacePointChartChoice
            (K := K) (F := F) (m := m)) : ℝ) := by
          have hcard :
              (Fintype.card (SampledSpacePointChartChoice
                (K := K) (F := F) (m := m)) : ℝ) ≠ 0 := ne_of_gt hcard_pos
          rw [Finset.sum_const, nsmul_eq_mul]
          field_simp [hcard]
          simp
    _ ≤
        (∑ choice : SampledSpacePointChartChoice
            (K := K) (F := F) (m := m), score choice) /
          (Fintype.card (SampledSpacePointChartChoice
            (K := K) (F := F) (m := m)) : ℝ) := by
          exact div_le_div_of_nonneg_right hsum hcard_pos.le

omit [Fintype Fˣ] in
/--
If a nonzero sample lies over a sampled subspace outside the independent
sampled support, then its SpacePoint representation is dependent.
-/
theorem sampledChoice_spacePointDependent_of_not_mem_independentSupport
    (S : SampledSpacePointSubspace (K := K) (F := F) (m := m))
    (R : ManifoldLDTNonzeroSample K F m)
    (hkey :
      sampledSpacePointSubspaceOfNonzeroSample
        (K := K) (F := F) (m := m) R = S)
    (hS :
      S.1 ∉ sampledIndependentSpacePointSubspaceSupport
        (K := K) (F := F) (m := m)) :
    spacePointDependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂ := by
  intro hind
  have hmem_key :
      (sampledSpacePointSubspaceOfNonzeroSample
        (K := K) (F := F) (m := m) R).1 ∈
        sampledIndependentSpacePointSubspaceSupport
          (K := K) (F := F) (m := m) := by
    rw [mem_sampledIndependentSpacePointSubspaceSupport_iff]
    exact ⟨manifoldNonzeroView (K := K) (F := F) (m := m) R, by
      refine ⟨?_, ?_⟩
      · simpa [manifoldNonzeroView_eq] using hind
      · rfl⟩
  have hmem_S :
      S.1 ∈ sampledIndependentSpacePointSubspaceSupport
        (K := K) (F := F) (m := m) := by
    simpa [hkey] using hmem_key
  exact hS hmem_S

omit [Fintype Fˣ] in
/--
Every deterministic SpacePoint oracle accepts samples in a non-independent
sampled-support fiber, because the paper SpacePoint tester accepts dependent
triples automatically.
-/
theorem sampledChoice_deterministicAccepts_of_not_mem_independentSupport
    (B : ManifoldAmbient F m → F)
    (A0 : DeterministicSpacePointOracle K F m d0)
    (S : SampledSpacePointSubspace (K := K) (F := F) (m := m))
    (R : ManifoldLDTNonzeroSample K F m)
    (hkey :
      sampledSpacePointSubspaceOfNonzeroSample
        (K := K) (F := F) (m := m) R = S)
    (hS :
      S.1 ∉ sampledIndependentSpacePointSubspaceSupport
        (K := K) (F := F) (m := m)) :
    deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A0 R := by
  unfold deterministicSpacePointNonzeroAccepts deterministicSpacePointAccepts
  left
  exact sampledChoice_spacePointDependent_of_not_mem_independentSupport
    (K := K) (F := F) (m := m) S R hkey hS

/--
The Appendix-B fiber comparison is automatic outside the independent sampled
support: deterministic SpacePoint acceptance is pointwise true on the entire
fiber.
-/
theorem sampledChoice_fiber_domination_of_not_mem_independentSupport
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (S : SampledSpacePointSubspace (K := K) (F := F) (m := m))
    (hS :
      S.1 ∉ sampledIndependentSpacePointSubspaceSupport
        (K := K) (F := F) (m := m)) :
    fiberEventMass
        (sampledSpacePointSubspaceOfNonzeroSample
          (K := K) (F := F) (m := m))
        (sampledFigure8OutsideListEvent
          (K := K) (F := F) (m := m) (d0 := d0) B A candidates)
        S ≤
      Probability.avg (fun choice : SampledSpacePointChartChoice
          (K := K) (F := F) (m := m) =>
        fiberEventMass
          (sampledSpacePointSubspaceOfNonzeroSample
            (K := K) (F := F) (m := m))
          (sampledDeterministicOutsideListEvent
            (K := K) (F := F) (m := m) (d0 := d0) B A candidates choice)
          S) := by
  apply sampledChoice_le_avg_of_forall_le
  intro choice
  apply sampledChoice_fiberEventMass_mono_on_fiber
  intro R hkey hfig
  exact ⟨
    sampledChoice_deterministicAccepts_of_not_mem_independentSupport
      (K := K) (F := F) (m := m) (d0 := d0) B
      (deterministicSpacePointOracleOfSampledChoice
        (K := K) (F := F) (m := m) (d0 := d0) A choice)
      S R hkey hS,
    hfig.2⟩

/--
Fixed independent-fiber Appendix-B chart/query domination.

After conditioning on one independently supported sampled subspace, the
representation-dependent Figure-8 mass is the chart/coordinate average over
the original representation.  Independently selecting the deterministic
target chart gives the transported chart/coordinate event; the direct
hyperplane-complement comparison in `F^3` costs exactly the paper's
`1 / |F|` slice.  Transported events pointwise imply deterministic
SpacePoint outside-list acceptance for the sampled chart choice.
-/
theorem appendixB_independent_fiber_chart_query_domination
    [DecidableEq F]
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m)) :
    fiberEventMass
        (sampledSpacePointSubspaceOfNonzeroSample
          (K := K) (F := F) (m := m))
        (sampledFigure8OutsideListEvent
          (K := K) (F := F) (m := m) (d0 := d0) B A candidates)
        (S.toSampled (K := K) (F := F) (m := m)) ≤
      Probability.avg (fun choice : SampledSpacePointChartChoice
          (K := K) (F := F) (m := m) =>
        fiberEventMass
          (sampledSpacePointSubspaceOfNonzeroSample
            (K := K) (F := F) (m := m))
          (sampledDeterministicOutsideListEvent
            (K := K) (F := F) (m := m) (d0 := d0) B A candidates choice)
          (S.toSampled (K := K) (F := F) (m := m))) +
        fiberEventMass
          (sampledSpacePointSubspaceOfNonzeroSample
            (K := K) (F := F) (m := m))
          (fun _R : ManifoldLDTNonzeroSample K F m => True)
          (S.toSampled (K := K) (F := F) (m := m)) /
          (Fintype.card F : ℝ) := by
  classical
  let key : ManifoldLDTNonzeroSample K F m →
      SampledSpacePointSubspace (K := K) (F := F) (m := m) :=
    sampledSpacePointSubspaceOfNonzeroSample (K := K) (F := F) (m := m)
  let figure : ManifoldLDTNonzeroSample K F m → Prop :=
    sampledFigure8OutsideListEvent
      (K := K) (F := F) (m := m) (d0 := d0) B A candidates
  let det :
      SampledSpacePointChartChoice (K := K) (F := F) (m := m) →
        ManifoldLDTNonzeroSample K F m → Prop := fun choice =>
    sampledDeterministicOutsideListEvent
      (K := K) (F := F) (m := m) (d0 := d0) B A candidates choice
  let Chart := SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S
  let NonzeroCoord := {a : Fin 3 → F // a 0 ≠ 0}
  let figureAvg : ℝ :=
    Probability.avg (fun chart : Chart =>
      eventProb (fun a : NonzeroCoord =>
        sampledFigure8ChartParamOutsideListEvent
          (K := K) (F := F) (m := m) (d0 := d0) B A candidates S chart a))
  let transportedAvg : Chart → ℝ := fun target =>
    Probability.avg (fun source : Chart =>
      eventProb (fun a : NonzeroCoord =>
        sampledFigure8ChartFullParamOutsideListEvent
          (K := K) (F := F) (m := m) (d0 := d0) B A candidates S target
          (sampledIndependentChartTransition
            (K := K) (F := F) (m := m) S target source a.1)))
  let transportedAllAvg : ℝ := Probability.avg transportedAvg
  let fiberCard : ℝ :=
    (Fintype.card {R : ManifoldLDTNonzeroSample K F m //
      key R = S.toSampled (K := K) (F := F) (m := m)} : ℝ)
  have hfigure_mass :
      fiberEventMass key figure (S.toSampled (K := K) (F := F) (m := m)) =
        fiberCard * figureAvg := by
    rw [fiberEventMass_eq_card_mul_eventProb key figure
      (S.toSampled (K := K) (F := F) (m := m))]
    rw [eventProb_sampledFigure8OutsideListEvent_fiber_eq_chartParam_avg
      (K := K) (F := F) (m := m) (d0 := d0) B A candidates S]
  have htrue_mass :
      fiberEventMass key (fun _R : ManifoldLDTNonzeroSample K F m => True)
          (S.toSampled (K := K) (F := F) (m := m)) =
        fiberCard := by
    rw [fiberEventMass_true_eq_card key
      (S.toSampled (K := K) (F := F) (m := m))]
  have hchart :
      figureAvg ≤ transportedAllAvg + 1 / (Fintype.card F : ℝ) := by
    simpa [figureAvg, transportedAvg, transportedAllAvg, Chart, NonzeroCoord] using
      sampledFigure8_chartParam_average_le_transported_average_add_inv_card
        (K := K) (F := F) (m := m) (d0 := d0) B A candidates S
  have htransport_le_det :
      fiberCard * transportedAllAvg ≤
        Probability.avg (fun choice : SampledSpacePointChartChoice
            (K := K) (F := F) (m := m) =>
          fiberEventMass key (det choice)
            (S.toSampled (K := K) (F := F) (m := m))) := by
    have hchoice :
        ∀ choice : SampledSpacePointChartChoice (K := K) (F := F) (m := m),
          fiberCard * transportedAvg (choice S) ≤
            fiberEventMass key (det choice)
              (S.toSampled (K := K) (F := F) (m := m)) := by
      intro choice
      let target : Chart := choice S
      let eCore := sampledNonzeroFiberEquivCore (K := K) (F := F) (m := m)
        (S.toSampled (K := K) (F := F) (m := m))
      let eInd := nonzeroSampleInIndependentSupportEquiv
        (K := K) (F := F) (m := m) S
      let eChart := independentNonzeroSampleFiberEquivChartParam
        (K := K) (F := F) (m := m) S
      let e := eCore.trans (eInd.trans eChart)
      have hprod_prob :
          eventProb (fun p : Chart × NonzeroCoord =>
            sampledFigure8ChartFullParamOutsideListEvent
              (K := K) (F := F) (m := m) (d0 := d0) B A candidates S target
              (sampledIndependentChartTransition
                (K := K) (F := F) (m := m) S target p.1 p.2.1)) =
            transportedAvg target := by
        rw [Probability.eventProb_prod_eq_avg_right]
      have hdet_eq :
          eventProb (fun p : Chart × NonzeroCoord =>
            det choice (e.symm p).1) =
          eventProb (fun R : {R : ManifoldLDTNonzeroSample K F m //
              key R = S.toSampled (K := K) (F := F) (m := m)} =>
            det choice R.1) := by
        exact eventProb_equiv e.symm _ _ (by intro p; rfl)
      have hprob :
          transportedAvg target ≤
            eventProb (fun R : {R : ManifoldLDTNonzeroSample K F m //
                key R = S.toSampled (K := K) (F := F) (m := m)} =>
              det choice R.1) := by
        rw [← hprod_prob]
        calc
          eventProb (fun p : Chart × NonzeroCoord =>
            sampledFigure8ChartFullParamOutsideListEvent
              (K := K) (F := F) (m := m) (d0 := d0) B A candidates S target
              (sampledIndependentChartTransition
                (K := K) (F := F) (m := m) S target p.1 p.2.1))
              ≤ eventProb (fun p : Chart × NonzeroCoord =>
                  det choice (e.symm p).1) := by
                apply eventProb_mono
                intro p hp
                have hdet :=
                  sampledDeterministicOutsideListEvent_of_chartTransitionEvent
                    (K := K) (F := F) (m := m) (d0 := d0)
                    B A candidates S choice target p.1 p.2.1 p.2.2 rfl hp
                exact hdet
          _ = eventProb (fun R : {R : ManifoldLDTNonzeroSample K F m //
                key R = S.toSampled (K := K) (F := F) (m := m)} =>
              det choice R.1) := hdet_eq
      have hdet_mass :
          fiberEventMass key (det choice)
              (S.toSampled (K := K) (F := F) (m := m)) =
            fiberCard *
              eventProb (fun R : {R : ManifoldLDTNonzeroSample K F m //
                  key R = S.toSampled (K := K) (F := F) (m := m)} =>
                det choice R.1) := by
        rw [fiberEventMass_eq_card_mul_eventProb key (det choice)
          (S.toSampled (K := K) (F := F) (m := m))]
      calc
        fiberCard * transportedAvg (choice S)
            = fiberCard * transportedAvg target := rfl
        _ ≤ fiberCard *
            eventProb (fun R : {R : ManifoldLDTNonzeroSample K F m //
                key R = S.toSampled (K := K) (F := F) (m := m)} =>
              det choice R.1) := by
              exact mul_le_mul_of_nonneg_left hprob (Nat.cast_nonneg _)
        _ = fiberEventMass key (det choice)
              (S.toSampled (K := K) (F := F) (m := m)) := hdet_mass.symm
    have havg :
        Probability.avg (fun choice : SampledSpacePointChartChoice
            (K := K) (F := F) (m := m) =>
          fiberCard * transportedAvg (choice S)) ≤
          Probability.avg (fun choice : SampledSpacePointChartChoice
              (K := K) (F := F) (m := m) =>
            fiberEventMass key (det choice)
              (S.toSampled (K := K) (F := F) (m := m))) :=
      Probability.avg_le_avg' hchoice
    have hmarg :
        Probability.avg (fun choice : SampledSpacePointChartChoice
            (K := K) (F := F) (m := m) =>
          fiberCard * transportedAvg (choice S)) =
          Probability.avg (fun target : Chart => fiberCard * transportedAvg target) := by
      exact avg_sampledSpacePointChartChoice_apply (K := K) (F := F) (m := m) S
        (Z := fun target : Chart => fiberCard * transportedAvg target)
    have hconst :
        Probability.avg (fun target : Chart => fiberCard * transportedAvg target) =
          fiberCard * transportedAllAvg := by
      simpa [transportedAllAvg] using
        (Codes.Agreement.avg_const_mul (Ω := Chart) fiberCard transportedAvg)
    rw [hmarg, hconst] at havg
    exact havg
  calc
    fiberEventMass key figure (S.toSampled (K := K) (F := F) (m := m))
        = fiberCard * figureAvg := hfigure_mass
    _ ≤ fiberCard * (transportedAllAvg + 1 / (Fintype.card F : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hchart (Nat.cast_nonneg _)
    _ = fiberCard * transportedAllAvg + fiberCard / (Fintype.card F : ℝ) := by
          ring
    _ ≤
        Probability.avg (fun choice : SampledSpacePointChartChoice
            (K := K) (F := F) (m := m) =>
          fiberEventMass key (det choice)
            (S.toSampled (K := K) (F := F) (m := m))) +
          fiberEventMass key (fun _R : ManifoldLDTNonzeroSample K F m => True)
            (S.toSampled (K := K) (F := F) (m := m)) /
            (Fintype.card F : ℝ) := by
          rw [htrue_mass]
          exact add_le_add htransport_le_det le_rfl

/--
The local Appendix-B defect on one sampled subspace fiber.

On independent-support fibers this is exactly the difference between the
representation-dependent Figure-8 outside-list mass and the deterministic
mass averaged over independently chosen charts.  Outside the independent
support it is set to zero because deterministic SpacePoint acceptance already
dominates pointwise there.
-/
def appendixBIndependentSupportFiberDefect
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (S : SampledSpacePointSubspace (K := K) (F := F) (m := m)) : ℝ := by
  classical
  exact
    if S.1 ∈ sampledIndependentSpacePointSubspaceSupport
        (K := K) (F := F) (m := m) then
      fiberEventMass
          (sampledSpacePointSubspaceOfNonzeroSample
            (K := K) (F := F) (m := m))
          (sampledFigure8OutsideListEvent
            (K := K) (F := F) (m := m) (d0 := d0) B A candidates) S -
        Probability.avg (fun choice : SampledSpacePointChartChoice
            (K := K) (F := F) (m := m) =>
          fiberEventMass
            (sampledSpacePointSubspaceOfNonzeroSample
              (K := K) (F := F) (m := m))
            (sampledDeterministicOutsideListEvent
              (K := K) (F := F) (m := m) (d0 := d0) B A candidates choice) S)
    else
      0

/--
Fixed-fiber Appendix-B chart/query symmetry estimate in unnormalized mass form.

On one independently supported sampled subspace fiber, after identifying original
representations with `(source chart, a₀ ≠ 0)` and the randomized deterministic oracle with an
independently selected target chart, the direct hyperplane-complement comparison in `F^3`
shows that the defect is at most `1 / |F|` times that fiber's mass.
-/
theorem appendixBIndependentSupportFiberDefect_le_fiberMass_div_card_of_mem
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (S : SampledSpacePointSubspace (K := K) (F := F) (m := m))
    (hS :
      S.1 ∈ sampledIndependentSpacePointSubspaceSupport
        (K := K) (F := F) (m := m)) :
    appendixBIndependentSupportFiberDefect
        (K := K) (F := F) (m := m) (d0 := d0) B A candidates S ≤
      fiberEventMass
          (sampledSpacePointSubspaceOfNonzeroSample
            (K := K) (F := F) (m := m))
          (fun _R : ManifoldLDTNonzeroSample K F m => True) S /
        (Fintype.card F : ℝ) := by
  classical
  let Sind : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m) :=
    ⟨S.1, hS⟩
  have hSind : Sind.toSampled (K := K) (F := F) (m := m) = S := by
    apply Subtype.ext
    rfl
  have hdom :=
    appendixB_independent_fiber_chart_query_domination
      (K := K) (F := F) (m := m) (d0 := d0) B A candidates Sind
  have hdomS :
      fiberEventMass
          (sampledSpacePointSubspaceOfNonzeroSample
            (K := K) (F := F) (m := m))
          (sampledFigure8OutsideListEvent
            (K := K) (F := F) (m := m) (d0 := d0) B A candidates) S ≤
        Probability.avg (fun choice : SampledSpacePointChartChoice
            (K := K) (F := F) (m := m) =>
          fiberEventMass
            (sampledSpacePointSubspaceOfNonzeroSample
              (K := K) (F := F) (m := m))
            (sampledDeterministicOutsideListEvent
              (K := K) (F := F) (m := m) (d0 := d0) B A candidates choice)
            S) +
          fiberEventMass
            (sampledSpacePointSubspaceOfNonzeroSample
              (K := K) (F := F) (m := m))
            (fun _R : ManifoldLDTNonzeroSample K F m => True) S /
            (Fintype.card F : ℝ) := by
    simpa [hSind] using hdom
  unfold appendixBIndependentSupportFiberDefect
  rw [ite_eq_left hS]
  linarith

/--
Fixed-fiber Appendix-B bound for every sampled subspace: the defect is at most the fiber mass
divided by `|F|`.  Outside the independent sampled support the defect is zero by definition,
so only the independent-support case uses the chart/query symmetry.
-/
theorem appendixBIndependentSupportFiberDefect_le_fiberMass_div_card
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (S : SampledSpacePointSubspace (K := K) (F := F) (m := m)) :
    appendixBIndependentSupportFiberDefect
        (K := K) (F := F) (m := m) (d0 := d0) B A candidates S ≤
      fiberEventMass
          (sampledSpacePointSubspaceOfNonzeroSample
            (K := K) (F := F) (m := m))
          (fun _R : ManifoldLDTNonzeroSample K F m => True) S /
        (Fintype.card F : ℝ) := by
  classical
  by_cases hS :
      S.1 ∈ sampledIndependentSpacePointSubspaceSupport
        (K := K) (F := F) (m := m)
  · exact appendixBIndependentSupportFiberDefect_le_fiberMass_div_card_of_mem
      (K := K) (F := F) (m := m) (d0 := d0) B A candidates S hS
  · unfold appendixBIndependentSupportFiberDefect
    rw [ite_eq_right hS]
    apply div_nonneg
    · unfold fiberEventMass
      exact Finset.sum_nonneg fun R _hR => by
        split <;> norm_num
    · exact Nat.cast_nonneg _

/--
The global Appendix-B estimate obtained from the fixed-fiber chart/query bound.

The fixed-fiber bound above gives a local error of at most `fiberCard / |F|`.
Summing over sampled subspace fibers and using the finite fiber partition of
the nonzero sampler bounds the normalized total defect by the paper's `1 / |F|`
forbidden-coordinate loss.
-/
theorem appendixB_independentSupport_total_fiber_defect_le_inv_card
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F)) :
    (∑ S : SampledSpacePointSubspace (K := K) (F := F) (m := m),
        appendixBIndependentSupportFiberDefect
          (K := K) (F := F) (m := m) (d0 := d0) B A candidates S) /
        (Fintype.card (ManifoldLDTNonzeroSample K F m) : ℝ) ≤
      1 / (Fintype.card F : ℝ) := by
  classical
  let key : ManifoldLDTNonzeroSample K F m →
      SampledSpacePointSubspace (K := K) (F := F) (m := m) :=
    sampledSpacePointSubspaceOfNonzeroSample (K := K) (F := F) (m := m)
  let total : ℝ :=
    ∑ S : SampledSpacePointSubspace (K := K) (F := F) (m := m),
      fiberEventMass key (fun _R : ManifoldLDTNonzeroSample K F m => True) S
  have hsum :
      (∑ S : SampledSpacePointSubspace (K := K) (F := F) (m := m),
          appendixBIndependentSupportFiberDefect
            (K := K) (F := F) (m := m) (d0 := d0) B A candidates S) ≤
        total / (Fintype.card F : ℝ) := by
    calc
      (∑ S : SampledSpacePointSubspace (K := K) (F := F) (m := m),
          appendixBIndependentSupportFiberDefect
            (K := K) (F := F) (m := m) (d0 := d0) B A candidates S)
          ≤ ∑ S : SampledSpacePointSubspace (K := K) (F := F) (m := m),
              fiberEventMass key
                  (fun _R : ManifoldLDTNonzeroSample K F m => True) S /
                (Fintype.card F : ℝ) := by
              exact Finset.sum_le_sum fun S _hS =>
                appendixBIndependentSupportFiberDefect_le_fiberMass_div_card
                  (K := K) (F := F) (m := m) (d0 := d0) B A candidates S
      _ = total / (Fintype.card F : ℝ) := by
            simp [total, Finset.sum_div]
  have htotal_div :
      total / (Fintype.card (ManifoldLDTNonzeroSample K F m) : ℝ) = 1 := by
    have hpartition :
        eventProb (fun _R : ManifoldLDTNonzeroSample K F m => True) =
          total / (Fintype.card (ManifoldLDTNonzeroSample K F m) : ℝ) := by
      simpa [key, total] using
        eventProb_eq_sum_fiberEventMass_div
          (Sample := ManifoldLDTNonzeroSample K F m)
          (Fiber := SampledSpacePointSubspace (K := K) (F := F) (m := m))
          key (fun _R : ManifoldLDTNonzeroSample K F m => True)
    have htrue :
        eventProb (fun _R : ManifoldLDTNonzeroSample K F m => True) = 1 := by
      unfold eventProb Probability.avg
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [← hpartition, htrue]
  calc
    (∑ S : SampledSpacePointSubspace (K := K) (F := F) (m := m),
        appendixBIndependentSupportFiberDefect
          (K := K) (F := F) (m := m) (d0 := d0) B A candidates S) /
        (Fintype.card (ManifoldLDTNonzeroSample K F m) : ℝ)
        ≤ (total / (Fintype.card F : ℝ)) /
            (Fintype.card (ManifoldLDTNonzeroSample K F m) : ℝ) := by
          exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
    _ = (total / (Fintype.card (ManifoldLDTNonzeroSample K F m) : ℝ)) /
          (Fintype.card F : ℝ) := by ring
    _ = 1 / (Fintype.card F : ℝ) := by rw [htotal_div]

/--
Independent-support Appendix-B counting errors.

There are local errors `err S` such that on each sampled subspace with independent
representations the representation-dependent outside-list fiber mass is at most the
chart-choice average of the deterministic fiber mass plus `err S`, the errors are nonnegative
off the independent support, and their sum normalized by the number of nonzero samples is at
most `1 / |F|`.  The errors are `appendixBIndependentSupportFiberDefect`.
-/
theorem appendixB_independentSupport_fiber_counting_errors
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F)) :
    ∃ err : SampledSpacePointSubspace (K := K) (F := F) (m := m) → ℝ,
      (∀ S : SampledSpacePointSubspace (K := K) (F := F) (m := m),
        S.1 ∈ sampledIndependentSpacePointSubspaceSupport
          (K := K) (F := F) (m := m) →
          fiberEventMass
              (sampledSpacePointSubspaceOfNonzeroSample
                (K := K) (F := F) (m := m))
              (sampledFigure8OutsideListEvent
                (K := K) (F := F) (m := m) (d0 := d0) B A candidates) S ≤
            Probability.avg (fun choice : SampledSpacePointChartChoice
                (K := K) (F := F) (m := m) =>
              fiberEventMass
                (sampledSpacePointSubspaceOfNonzeroSample
                  (K := K) (F := F) (m := m))
                (sampledDeterministicOutsideListEvent
                  (K := K) (F := F) (m := m) (d0 := d0) B A candidates choice) S) +
              err S) ∧
        (∀ S : SampledSpacePointSubspace (K := K) (F := F) (m := m),
          S.1 ∉ sampledIndependentSpacePointSubspaceSupport
            (K := K) (F := F) (m := m) → 0 ≤ err S) ∧
        (∑ S : SampledSpacePointSubspace (K := K) (F := F) (m := m), err S) /
            (Fintype.card (ManifoldLDTNonzeroSample K F m) : ℝ) ≤
          1 / (Fintype.card F : ℝ) := by
  classical
  refine ⟨
    appendixBIndependentSupportFiberDefect
      (K := K) (F := F) (m := m) (d0 := d0) B A candidates,
    ?_, ?_, ?_⟩
  · intro S hS
    unfold appendixBIndependentSupportFiberDefect
    rw [ite_eq_left hS]
    linarith
  · intro S hS
    unfold appendixBIndependentSupportFiberDefect
    rw [ite_eq_right hS]
  · exact appendixB_independentSupport_total_fiber_defect_le_inv_card
      (K := K) (F := F) (m := m) (d0 := d0) B A candidates

/--
Appendix-B conditional chart/query counting theorem, fiber-error form.

The original representation-dependent outside-list mass in each sampled
SpacePoint subspace fiber is bounded by the deterministic mass averaged over
one independently chosen chart for that subspace, plus a local slice error;
the normalized sum of these local errors is at most the paper's
`1 / |F|` forbidden-coordinate loss.

The proof is the conditional counting/Fubini argument of Appendix B of Moshkovitz–Raz, "Two
Query PCP with Sub-Constant Error": on independent fibers, transport the query through the
independently selected chart and use uniformity of the chart/query coordinates; on
non-independent fibers, the SpacePoint tester accepts automatically.  The only global loss is
the `t0 = 0` coordinate slice.
-/
theorem appendixB_sampledChoice_fiber_counting_with_coordinate_loss
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F)) :
    ∃ err : SampledSpacePointSubspace (K := K) (F := F) (m := m) → ℝ,
      (∀ S : SampledSpacePointSubspace (K := K) (F := F) (m := m),
        fiberEventMass
            (sampledSpacePointSubspaceOfNonzeroSample
              (K := K) (F := F) (m := m))
            (sampledFigure8OutsideListEvent
              (K := K) (F := F) (m := m) (d0 := d0) B A candidates) S ≤
          Probability.avg (fun choice : SampledSpacePointChartChoice
              (K := K) (F := F) (m := m) =>
            fiberEventMass
              (sampledSpacePointSubspaceOfNonzeroSample
                (K := K) (F := F) (m := m))
              (sampledDeterministicOutsideListEvent
                (K := K) (F := F) (m := m) (d0 := d0) B A candidates choice) S) +
            err S) ∧
        (∑ S : SampledSpacePointSubspace (K := K) (F := F) (m := m), err S) /
            (Fintype.card (ManifoldLDTNonzeroSample K F m) : ℝ) ≤
          1 / (Fintype.card F : ℝ) := by
  rcases appendixB_independentSupport_fiber_counting_errors
      (K := K) (F := F) (m := m) (d0 := d0) B A candidates with
    ⟨err, hind, hnonind_nonneg, herr⟩
  refine ⟨err, ?_, herr⟩
  intro S
  by_cases hS :
      S.1 ∈ sampledIndependentSpacePointSubspaceSupport
        (K := K) (F := F) (m := m)
  · exact hind S hS
  · have hbase :=
      sampledChoice_fiber_domination_of_not_mem_independentSupport
        (K := K) (F := F) (m := m) (d0 := d0) B A candidates S hS
    have herrS : 0 ≤ err S := hnonind_nonneg S hS
    linarith

/--
Appendix-B conditional chart/query counting theorem.

This is the finite randomization theorem of Appendix B of Moshkovitz–Raz, "Two Query PCP
with Sub-Constant Error".  For each sampled SpacePoint subspace, one chooses a chart from
the conditional distribution of independent representations.  Averaging the
resulting deterministic SpacePoint oracle over all finite chart choices
dominates the original representation-dependent nonzero tester, with only the
paper's coordinate-slice loss `1 / |F|`.

The proof is the finite Fubini step applied to the fiber-error form
`appendixB_independentSupport_fiber_counting_errors`.
-/
theorem appendixB_sampledChoice_average_counting_with_coordinate_loss
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F)) :
    eventProb (sampledFigure8OutsideListEvent
        (K := K) (F := F) (m := m) (d0 := d0) B A candidates) ≤
      Probability.avg (fun choice : SampledSpacePointChartChoice
          (K := K) (F := F) (m := m) =>
        eventProb (sampledDeterministicOutsideListEvent
          (K := K) (F := F) (m := m) (d0 := d0) B A candidates choice)) +
        1 / (Fintype.card F : ℝ) := by
  rcases appendixB_sampledChoice_fiber_counting_with_coordinate_loss
      (K := K) (F := F) (m := m) (d0 := d0) B A candidates with
    ⟨err, hfiber, herr⟩
  exact
    eventProb_le_avg_eventProb_add_of_fiberwise_mass
      (sampledSpacePointSubspaceOfNonzeroSample
        (K := K) (F := F) (m := m))
      (sampledFigure8OutsideListEvent
        (K := K) (F := F) (m := m) (d0 := d0) B A candidates)
      (fun choice : SampledSpacePointChartChoice
          (K := K) (F := F) (m := m) =>
        sampledDeterministicOutsideListEvent
          (K := K) (F := F) (m := m) (d0 := d0) B A candidates choice)
      err hfiber herr

/--
Appendix-B finite chart/query counting for sampled SpacePoint randomization.

After conditioning on the sampled SpacePoint subspace, Appendix B chooses one independent
representation chart from the conditional representation distribution and uses its local
polynomial as the deterministic subspace-oracle value function.  The finite
counting theorem says that the averaged deterministic outside-list accepting
mass dominates the representation-dependent nonzero sampler, up to the
paper's `t0 = 0` coordinate-slice loss `1 / |F|`.

An exact fiberwise statement (without the loss) would be too strong: the same-chart
implication only counts samples whose original representation is exactly the chosen chart,
losing the chart-fiber factor.  The conditional chart/query symmetry is what shows that,
after summing over all representations in a fixed sampled subspace fiber, independently
choosing the chart recovers the original representation-dependent mass except for the
`t0 = 0` slice.
-/
theorem sampled_chartChoice_average_domination_with_coordinate_loss
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F)) :
    SampledChartChoiceAverageDominationWithCoordinateLoss
      (K := K) (F := F) (m := m) (d0 := d0) B A candidates := by
  unfold SampledChartChoiceAverageDominationWithCoordinateLoss
  unfold sampledChoiceAverageOutsideListAcceptScore sampledChoiceOutsideListAcceptScore
  unfold manifoldNonzeroOutsideListAcceptProb deterministicSpacePointNonzeroOutsideListAcceptProb
  change eventProb (sampledFigure8OutsideListEvent
      (K := K) (F := F) (m := m) (d0 := d0) B A candidates) ≤
    Probability.avg (fun choice : SampledSpacePointChartChoice (K := K) (F := F) (m := m) =>
      eventProb (sampledDeterministicOutsideListEvent
        (K := K) (F := F) (m := m) (d0 := d0) B A candidates choice)) +
      1 / (Fintype.card F : ℝ)
  simpa using
    appendixB_sampledChoice_average_counting_with_coordinate_loss
      (K := K) (F := F) (m := m) (d0 := d0) B A candidates

/--
Finite Appendix-B choice extraction over sampled SpacePoint chart choices.

By the finite conditional chart/query counting theorem above, the averaged deterministic
mass dominates the representation-dependent mass up to the `1 / |F|` coordinate loss; a
single deterministic chart choice attains at least the average deterministic mass.
-/
theorem exists_deterministicSpacePointOracle_of_sampled_chartChoice_counting
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F)) :
    ExistsDeterministicSpacePointOracleOfSampledChartChoiceCounting
      (K := K) (F := F) (m := m) (d0 := d0) B A candidates := by
  classical
  have hcount :
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
          B A candidates ≤
        sampledChoiceAverageOutsideListAcceptScore
            (K := K) (F := F) (m := m) (d0 := d0) B A candidates +
          1 / (Fintype.card F : ℝ) :=
    by
      simpa [SampledChartChoiceAverageDominationWithCoordinateLoss] using
        sampled_chartChoice_average_domination_with_coordinate_loss
          (K := K) (F := F) (m := m) (d0 := d0) B A candidates
  rcases exists_sampledChoiceAverageOutsideListAcceptScore_le
      (K := K) (F := F) (m := m) (d0 := d0) B A candidates with
    ⟨choice, hchoice⟩
  unfold ExistsDeterministicSpacePointOracleOfSampledChartChoiceCounting
  refine ⟨deterministicSpacePointOracleOfSampledChoice
    (K := K) (F := F) (m := m) (d0 := d0) A choice, ?_⟩
  change
    manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
        B A candidates ≤
      sampledChoiceOutsideListAcceptScore
          (K := K) (F := F) (m := m) (d0 := d0) B A candidates choice +
        1 / (Fintype.card F : ℝ)
  exact hcount.trans (add_le_add hchoice le_rfl)

end

end
end PCP.MRLowDegree
