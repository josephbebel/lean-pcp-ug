import PCP.MRTwoQuery.Statements.Lemma93Producer

/-!
# Lemma 9.3: the composition realization and the final RM-RR construction

The §9.3 composition realization and composition data built from the §9.6-selected §9.1/§9.2
constructions, their balanced (`K ⊊ F`) variants with the size, block, `δ_min` and
target-dimension bounds, and Lemma 9.3 of Moshkovitz–Raz, "Two Query PCP with Sub-Constant
Error" (`lemma93_finalRMRR_construction`). This file is one of the modules re-exported by
`PCP.MRTwoQuery.Statements.Core`.
-/

namespace PCP.MRTwoQuery
section

noncomputable section
namespace Lemma93ProducerExactMR21Materialization

/-- Converts a `Lemma93ProducerExactMR21Materialization` (exact MR21 data for the outer and inner
constructions) into the `Lemma93ProducerRealizationData` used by the Lemma 9.3 assembly: the MR21
data become list-decoding data (`lemma93OuterLdData_of_exactMR21`,
`lemma93InnerLdData_of_exactMR21`) and the remaining fields are copied. -/
def toProducerRealizationData
    {q : ℕ → ℕ → ℕ → ℕ}
    {family : BipartiteExpanderFamily}
    {input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile q}
    (data : Lemma93ProducerExactMR21Materialization family input) :
    Lemma93ProducerRealizationData family input where
  side := data.side
  outerLdData :=
    lemma93OuterLdData_of_exactMR21 family input data.side data.outerMR21Data
  innerLdData :=
    lemma93InnerLdData_of_exactMR21 family input data.side data.innerMR21Data
  compositionData := data.compositionData
  algorithm_sourceDomain_eq := data.algorithm_sourceDomain_eq
  sourceProfile_eq := data.sourceProfile_eq
  target_fieldCard_eq := data.target_fieldCard_eq
  target_dimension_eq_encodingDegree := data.target_dimension_eq_encodingDegree
  target_dimension_ge_four := data.target_dimension_ge_four
  target_dimension_bound := data.target_dimension_bound
  tupleArity_eq := data.tupleArity_eq
  tupleCount_eq := data.tupleCount_eq
  outer_depth_eq := data.outer_depth_eq
  outer_degLeft_eq := data.outer_degLeft_eq
  outer_degRight_eq := data.outer_degRight_eq
  inner_degLeft_eq := data.inner_degLeft_eq
  inner_degRight_eq := data.inner_degRight_eq
  size_bound := data.size_bound
  block_bound := data.block_bound
  deltaMin_bound := data.deltaMin_bound
  listMax_polynomial := data.listMax_polynomial

end Lemma93ProducerExactMR21Materialization

/-- Turns a `Lemma93ProducerRealizationData` datum into the final Lemma 9.3 composition
realization by the §16 assembly `lemma93_compositionRealization_of`. -/
noncomputable def lemma93CompositionRealization_ofProducerData
    {q : ℕ → ℕ → ℕ → ℕ}
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile q)
    (data : Lemma93ProducerRealizationData family input) :
    Lemma93CompositionRealization family.toRightDegreeReductionProfile q input.input :=
  lemma93_compositionRealization_of (section96CompositionInput_of data.compositionData)
    data.algorithm_sourceDomain_eq data.sourceProfile_eq data.target_fieldCard_eq
    data.target_dimension_eq_encodingDegree
    (by
      change
        (lemma93RunInnerProducer family input data.side data.innerLdData).algorithm.target.decodingDegree ≤
          input.input.source.decodingDegree
      exact lemma93RunInnerProducer_target_decodingDegree_le_input family input data.side
        data.outerLdData data.innerLdData data.compositionData.inner_source_eq)
    data.target_dimension_ge_four
    (by
      -- The §9.3-output target dimension equals the power-reduction value, so the lower bound holds
      -- by equality (`section96Lemma93RealizationInputs_target_dimension_powerReduction`).
      show 4 * Nat.clog 2
          ((input.input.tupleArity + family.toRightDegreeReductionProfile.T input.input.Delta + 1) *
              (4 * Nat.clog 2
                ((input.input.tupleArity + 1) * input.input.source.encodingDegree + 1)) + 1) ≤
        (lemma93RunInnerProducer family input data.side data.innerLdData).algorithm.target.dimension
      rw [section96Lemma93RealizationInputs_target_dimension_powerReduction
        (lemma93RunOuterProducer family input data.side data.outerLdData)
        (lemma93RunInnerProducer family input data.side data.innerLdData)
        data.compositionData data.sourceProfile_eq data.tupleArity_eq data.outer_degRight_eq])
    (by
      -- The power-reduction value (equality form of the lower bound above).
      show
        (lemma93RunInnerProducer family input data.side data.innerLdData).algorithm.target.dimension =
          4 * Nat.clog 2
            ((input.input.tupleArity + family.toRightDegreeReductionProfile.T input.input.Delta + 1) *
                (4 * Nat.clog 2
                  ((input.input.tupleArity + 1) * input.input.source.encodingDegree + 1)) + 1)
      exact section96Lemma93RealizationInputs_target_dimension_powerReduction
        (lemma93RunOuterProducer family input data.side data.outerLdData)
        (lemma93RunInnerProducer family input data.side data.innerLdData)
        data.compositionData data.sourceProfile_eq data.tupleArity_eq data.outer_degRight_eq)
    data.target_dimension_bound
    data.tupleArity_eq data.tupleCount_eq data.outer_depth_eq
    data.outer_degLeft_eq data.outer_degRight_eq
    data.inner_degLeft_eq data.inner_degRight_eq
    data.size_bound data.block_bound data.deltaMin_bound data.listMax_polynomial

/--
**§9.3 composition realization.**

For a realized §9.3 input, this gives the §16 composition over the §9.1 outer RM-RR and §9.2
inner RM-RPR graphs: the Def-7.5 tree data of the outer reader (`RMRRTreeReaderData`) and the §16
geometric realization (`Lemma161CompositionGeometry`, with its `reading_consistency` /
`satisfaction_consistency` / `outerPartialCompletion` laws), and it absorbs the §9.1/§9.2
numeric bounds into the §9.3 witnesses.

The geometry is built by `lemma93SelectedProducerRealizationData_of_realized`, which runs the
§9.1/§9.2 constructions at the §9.6 parameters selected for the realized input and extracts the
geometry from their outputs (`section96GeometryExtractionData_of`). The §9.1/§9.2 outputs
(`Lemma91OuterRMRRConstructionOutput` / `Lemma92InnerRMRPRConstructionOutput`) by themselves
carry only the algorithm and the numeric bounds, not the Def-7.5 tree/codeword geometry needed by
`Lemma161CompositionInput` (`outerTree`, `geometry`); the extraction reads it off the concrete
constructions. The degenerate witnesses `trivialLemma161CompositionGeometry` live over a
one-point domain and do not realize the §9.1 graph, so they are not used here.

The Lemma 9.3 statement quantifies over `Lemma93FinalRMRRConstructionInputRealized`, so the
source domain is the Reed-Muller function domain over a finite field `F` with subfield `K`. The
hypothesis `Lemma93Section96Externals` provides the §9.6 selection, the MR21 data, and the
numeric conditions. The assembly itself is `lemma93_compositionRealization_of`: given the
`composition` (a `Lemma161CompositionInput` over the §9.1/§9.2 graphs) and the 17 matching
facts, it produces the `Lemma93CompositionRealization`. No soundness or recovery statement is
assumed: the absorbed `δ_min` / `l_max` / size / block witnesses are derived from the §9.1/§9.2
numeric bounds, so `lemma93_of_bridge` produces a §9.3 output from this datum. -/
noncomputable def lemma93_compositionRealization
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma93Section96Externals family input) :
    Lemma93CompositionRealization family.toRightDegreeReductionProfile lemma93PolyQ input.input :=
  lemma93CompositionRealization_ofSelectedProducerData family input
    (lemma93SelectedProducerRealizationData_of_realized family input externals)

/--
**§9.3 composition data.**

Obtained from the §9.3 composition realization datum (`lemma93_compositionRealization`) by
`lemma93_compositionBridge_of_realization`, which gets the §16 composition output from Lemma 16.1
(`lemma161_rmRightReader_composition`) and copies the recorded matching identities. -/
noncomputable def lemma93_compositionBridge
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma93Section96Externals family input) :
    Lemma93CompositionBridge family.toRightDegreeReductionProfile lemma93PolyQ input.input :=
  lemma93_compositionBridge_of_realization (lemma93_compositionRealization family input externals)

/-- **The §9.2 inner Def-7.5(1) graph-label evaluation law, through the §9.3 composition data.**
The composition `(lemma93_compositionBridge family input externals).composition` is
`section96CompositionInput_of (section96CompositionData_fromProducer family externals.selected …)`
(via `lemma93_compositionRealization` → `…_of_realized` → `section96Lemma93RealizationInputs_of`),
whose `inner = section96GeometryInner family externals.selected externals.ldDataInner =
(lemma92_innerRMRPR_construction_for family externals.selected.toInnerRealization.fst …).algorithm`
and whose `innerTree = lemma92InnerTreeReader inner (section96InnerData_of …) = lemma92InnerTreeReader
… (lemma92InnerBundle_for …)`, both by `rfl` (unfolding the §9.6 abbreviations). So the §9.2 law
`lemma92InnerTreeReader_for_graphLabelEvalLaw` applies directly. -/
theorem lemma93_compositionBridge_inner_graphLabelEvalLaw
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma93Section96Externals family input) :
    RMRPRTreeReaderGraphLabelEvalLaw
      (lemma93_compositionBridge family input externals).composition.inner
      (lemma93_compositionBridge family input externals).composition.innerTree :=
  lemma92InnerTreeReader_for_graphLabelEvalLaw family externals.selected.toInnerRealization.fst
    externals.selected.toInnerRealization.snd externals.ldDataInner

/-- **The §9.2 inner Def-7.5(3) leaf-projection surjectivity, through the §9.3 composition
data.** As for `lemma93_compositionBridge_inner_graphLabelEvalLaw`, it follows from the §9.2 law
`lemma92InnerTreeReader_for_leafProjSurj` (by defeq on `composition.inner`/`.innerTree`). -/
theorem lemma93_compositionBridge_inner_leafProjSurj
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma93Section96Externals family input) :
    RMRPRTreeReaderLeafProjSurjective
      (lemma93_compositionBridge family input externals).composition.inner
      (lemma93_compositionBridge family input externals).composition.innerTree :=
  lemma92InnerTreeReader_for_leafProjSurj family externals.selected.toInnerRealization.fst
    externals.selected.toInnerRealization.snd externals.ldDataInner

/-- **The §9.2 inner `targetEvalPoints ≠ pointSpec`, through the §9.3 composition data.** As for
`lemma93_compositionBridge_inner_graphLabelEvalLaw`: `composition.inner`/`composition.innerTree`
are `section96GeometryInner …` / `lemma92InnerTreeReader … (section96InnerData_of …)` (the §9.2
inner algorithm and its `lemma92InnerBundle_for` tree reader), both by `rfl`, so the §9.2
distinctness `lemma92InnerProducer_targetEvalPoints_ne_pointSpec` applies. The positivity side
conditions `hm`/`hb` follow from the inner input's `encodingDegree_pos`. -/
theorem lemma93_compositionBridge_inner_targetEvalPoints_ne_pointSpec
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma93Section96Externals family input)
    (tuple : Fin (lemma93_compositionBridge family input externals).composition.inner.tupleCount →
      Fin (lemma93_compositionBridge family input externals).composition.inner.tupleArity →
      (lemma93_compositionBridge family input externals).composition.inner.sourceDomain.Point)
    (a : ((lemma93_compositionBridge family input externals).composition.inner.instanceOf
        tuple).evalGraph.base.graph.A)
    (leaf : ((lemma93_compositionBridge family input externals).composition.innerTree.treeShape
        tuple a).Leaf)
    (hpt : Fin (lemma93_compositionBridge family input externals).composition.inner.params.depth)
    (b : ((lemma93_compositionBridge family input externals).composition.inner.instanceOf
        tuple).evalGraph.base.graph.B)
    (j : Fin (lemma93_compositionBridge family input externals).composition.inner.tupleArity) :
    (lemma93_compositionBridge family input externals).composition.inner.targetEvalPoints
        tuple b j ≠
      (lemma93_compositionBridge family input externals).composition.innerTree.pointSpec
        tuple a leaf hpt := by
  have hb : 0 < Nat.clog 2
      ((externals.selected.toInnerRealization.fst.tupleArity + 1) *
        externals.selected.toInnerRealization.fst.source.encodingDegree + 1) := by
    apply Nat.clog_pos (by norm_num)
    have hep := externals.selected.toInnerRealization.fst.source.encodingDegree_pos
    have h1 : 1 ≤ (externals.selected.toInnerRealization.fst.tupleArity + 1) *
        externals.selected.toInnerRealization.fst.source.encodingDegree :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  exact lemma92InnerProducer_targetEvalPoints_ne_pointSpec family
    externals.selected.toInnerRealization.fst externals.selected.toInnerRealization.snd
    externals.ldDataInner tuple a leaf hpt b j (by norm_num) hb

/-- **Balanced twin of `Lemma93Section96Externals` (§9.3, the regime `K ⊊ F`).** It carries the
balanced outer MR21 datum `balancedData`, used by the balanced §9.1 construction
(`section96RunOuterProducer_balanced`); the inner `ldData`, the selected parameters and the budget
fields have the same shape as in the exact version (the budgets refer to the balanced outer
construction). -/
structure Lemma93Section96Externals_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ) where
  /-- The §9.6 Corollary 17 selected parameters over the realized §9.3 source. Its `δ_min < 1`
  fields are the field-size conditions of the Corollary 17 parameter choice. -/
  selected : Section96SelectedParameters 12 family.toRightDegreeReductionProfile
  /-- The selected source profile is exactly the realized §9.3 source profile. -/
  selected_source_eq : selected.source = input.input.source
  /-- The selected tuple arity is the realized §9.3 arity `k`. -/
  selected_tupleArity_eq : selected.tupleArity = input.input.tupleArity
  /-- The selected tuple count is the realized §9.3 count `N`. -/
  selected_tupleCount_eq : selected.tupleCount = input.input.tupleCount
  /-- The selected right-degree-reduction parameter is the realized §9.3 `Δ`. -/
  selected_Delta_eq : selected.Delta = input.input.Delta
  /-- **Subfield coherence of the §9.6 selection.** The Corollary 17 selector picks the subfield
  `𝕂 = 𝔽_{p^{g₁}}` (with `|𝕂| ≤ 2^{O(loglog n)}`) to match the subfield size of the realized
  §9.3 input, in the same way as `selected_source_eq`/`selected_Delta_eq`. -/
  selected_subfieldCard_eq :
    selected.fieldPrime ^ selected.subfieldDegree = input.input.subfieldCard
  /-- **Balanced (`K ⊊ F`) MR21 outer datum.** The balanced max-degree §10 MR21 regime and
  balanced-curve list-decoding data (`Lemma82BalancedMaxDegreeMR21Data`, with `K ⊆ F` and
  `subfieldCard := card K`), used by the balanced §9.1 outer construction
  (`section96RunOuterProducer_balanced`). It takes the place of the exact `ldDataOuter`; the
  external input it carries is the low-degree test (Theorem 18 and its patched stable form). -/
  balancedData : Lemma82BalancedMaxDegreeMR21Data
    (lemma91ToLemma82Input selected.toOuterRealization.fst)
    (lemma91ToLemma82Realization selected.toOuterRealization.snd)
  /-- MR21 inner low-degree-test list-decoding data (Theorem 18). -/
  ldDataInner : Lemma81RMLPRListDecodingData
    (lemma92ToLemma81Input selected.toInnerRealization.fst)
    (lemma92ToLemma81Realization selected.toInnerRealization.snd)
  /-- **Source-domain coherence of the §9.6 selection.** The §9.1 outer construction, run at the
  selected parameters, starts from the source domain of the realized §9.3 input: its
  `algorithm.sourceDomain` is `input.input.sourceDomain`. The §16 composition reduces `D ↦ D₂`
  without splitting the domain, so the composed source domain is `outer.sourceDomain`
  (`Lemma161CompositionOutput.sourceDomain_eq`), and this field gives the §9.3 identity
  `algorithm_sourceDomain_eq`. It states that the §9.6 selector picks the input's domain; it is
  not an assumption about the composed output. -/
  selected_sourceDomain_eq :
    (section96RunOuterProducer_balanced family selected balancedData).algorithm.sourceDomain =
      input.input.sourceDomain
  /-- **§9.6 Corollary 17 field-size condition: outer absorption.** The composed threshold term
  `(2·b₁²·δ_min,out)^{1/(2b₂+3)}` of Lemma 16.1 (with `b₁ = 2`) is `< 1` iff `8·δ_min,out < 1`,
  i.e. the §9.1 outer error is `< 1/8`. This is the same field-size condition as the `δ_min < 1`
  thresholds of `selected`: the §9.1 construction works over an arbitrary field and produces some
  `δ_min,out`; the bound `< 1/8` comes from the Corollary 17 parameter choice (`|𝔽|`, `|𝕂|`, `Δ`
  large enough that the composed `δ_min ≤ ε`), not from the §9.3 construction. -/
  composed_outerDeltaMin_budget :
    8 * (section96RunOuterProducer_balanced family selected balancedData).algorithm.quality.deltaMin < 1
  /-- **§9.6 Corollary 17 field-size condition: inner-code distance.** The §16 composed threshold
  term `(2·b₁·√(d'/|𝔽|))^{1/(b₂+1)}` (with `b₁ = 2`) is `< 1` iff `4·√(d'/|𝔽|) < 1`, i.e.
  `16·d' < |𝔽|`. This is a condition on the selected parameters (`d'` the decoding degree of the
  outer target, `|𝔽|` the field size): the Corollary 17 choice of `|𝔽|` large enough that
  `(d'·…/|𝔽|)^{Ω(1)} ≤ ε`. -/
  composed_distance_budget :
    2 * (2 : ℝ) *
      Real.sqrt
        (((section96RunOuterProducer_balanced family selected balancedData).algorithm.target.decodingDegree : ℝ) /
          ((section96RunOuterProducer_balanced family selected balancedData).algorithm.target.fieldCard : ℝ)) < 1

/-- The `target_dimension_bound` field of
`lemma93SelectedProducerRealizationData_of_realized_balanced`: the target dimension of the §9.2
inner construction is double-logarithmic in the §9.3 input parameters. -/
theorem lemma93SelectedProducer_target_dimension_bound_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma93Section96Externals_balanced family input) :
    ∃ C : ℝ, 0 < C ∧
      ((section96RunInnerProducer family externals.selected
          externals.ldDataInner).algorithm.target.dimension : ℝ) ≤
        C *
          (PCP.logNatSize (input.input.tupleArity + input.input.Delta + 2) +
            PCP.logNatSize
              (Nat.clog 2 (input.input.source.encodingDegree + 2) + 2)) := by
    -- `T(Δ) ≤ Ct·Δ` from the profile's Θ-linear bound (`Δ ≥ 1`).
    obtain ⟨ct, Ct, hct, hCt, hlin⟩ := family.toRightDegreeReductionProfile.T_theta_linear
    have hDelta1 : 1 ≤ externals.selected.Delta := externals.selected.Delta_pos
    have hT : (family.toRightDegreeReductionProfile.T externals.selected.Delta : ℝ) ≤
        Ct * (externals.selected.Delta : ℝ) := (hlin externals.selected.Delta hDelta1).2
    -- The inner construction's target-dimension bound: dim ≤ 12·logNatSize((k_in+1)·d_in).
    have hdimle :
        ((section96RunInnerProducer family externals.selected
            externals.ldDataInner).algorithm.target.dimension : ℝ) ≤
          (12 : ℝ) *
            PCP.logNatSize
              ((externals.selected.tupleArity +
                  family.toRightDegreeReductionProfile.T externals.selected.Delta + 1) *
                (4 * Nat.clog 2
                  ((externals.selected.tupleArity + 1) *
                    externals.selected.source.encodingDegree + 1))) := by
      have h := (section96RunInnerProducer family externals.selected
        externals.ldDataInner).target_dimension_le
      simpa using h
    -- The product-arg bound: (k_in+1)·d_in ≤ 4(Ct+1)·P²·Q.
    have hCf1 : (1 : ℝ) ≤ 4 * (Ct + 1) := by nlinarith [hCt]
    have hP2 : 2 ≤ externals.selected.tupleArity + externals.selected.Delta + 2 := by omega
    have hQ2 :
        2 ≤ Nat.clog 2 (externals.selected.source.encodingDegree + 2) + 2 := by omega
    have harg := section96_target_dimension_arg_le externals.selected.tupleArity
      externals.selected.source.encodingDegree externals.selected.Delta
      (family.toRightDegreeReductionProfile.T externals.selected.Delta) Ct hCt hT hDelta1
    -- Fold the log of the product-arg into the §9.3 double-log form.
    have habsorb := logNatSize_prod_absorb
      ((externals.selected.tupleArity +
          family.toRightDegreeReductionProfile.T externals.selected.Delta + 1) *
        (4 * Nat.clog 2
          ((externals.selected.tupleArity + 1) *
            externals.selected.source.encodingDegree + 1)))
      (externals.selected.tupleArity + externals.selected.Delta + 2)
      (Nat.clog 2 (externals.selected.source.encodingDegree + 2) + 2)
      (4 * (Ct + 1)) hCf1 hP2 hQ2 (by exact_mod_cast harg)
    -- Rewrite the goal's `input.input.*` parameters to `sel.*`.
    rw [← externals.selected_tupleArity_eq, ← externals.selected_source_eq,
      ← externals.selected_Delta_eq]
    have hCpos : (0 : ℝ) < 12 * (Real.log (4 * (Ct + 1)) / Real.log 2 + 2) := by
      have hlogCf : (0 : ℝ) ≤ Real.log (4 * (Ct + 1)) := Real.log_nonneg hCf1
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have : (0 : ℝ) ≤ Real.log (4 * (Ct + 1)) / Real.log 2 :=
        div_nonneg hlogCf (le_of_lt hlog2)
      linarith
    refine ⟨12 * (Real.log (4 * (Ct + 1)) / Real.log 2 + 2), hCpos, ?_⟩
    -- inner.target.dim ≤ 12·logNatSize A ≤ 12·(C)·(logNatSize P + logNatSize Q).
    have hLnn : (0 : ℝ) ≤
        PCP.logNatSize
          ((externals.selected.tupleArity +
              family.toRightDegreeReductionProfile.T externals.selected.Delta + 1) *
            (4 * Nat.clog 2
              ((externals.selected.tupleArity + 1) *
                externals.selected.source.encodingDegree + 1))) :=
      le_of_lt (logNatSize_pos _)
    calc
      ((section96RunInnerProducer family externals.selected
          externals.ldDataInner).algorithm.target.dimension : ℝ)
          ≤ (12 : ℝ) *
            PCP.logNatSize
              ((externals.selected.tupleArity +
                  family.toRightDegreeReductionProfile.T externals.selected.Delta + 1) *
                (4 * Nat.clog 2
                  ((externals.selected.tupleArity + 1) *
                    externals.selected.source.encodingDegree + 1))) := hdimle
      _ ≤ (12 : ℝ) *
            ((Real.log (4 * (Ct + 1)) / Real.log 2 + 2) *
              (PCP.logNatSize
                  (externals.selected.tupleArity + externals.selected.Delta + 2) +
                PCP.logNatSize
                  (Nat.clog 2 (externals.selected.source.encodingDegree + 2) + 2))) := by
            exact mul_le_mul_of_nonneg_left habsorb (by norm_num)
      _ = 12 * (Real.log (4 * (Ct + 1)) / Real.log 2 + 2) *
            (PCP.logNatSize
                (externals.selected.tupleArity + externals.selected.Delta + 2) +
              PCP.logNatSize
                (Nat.clog 2 (externals.selected.source.encodingDegree + 2) + 2)) := by ring

/-- The `size_bound` field of `lemma93SelectedProducerRealizationData_of_realized_balanced`: the
composed size of the balanced §9.1 and the §9.2 constructions fits the §9.3 Corollary 17 size
bound. -/
theorem lemma93SelectedProducer_size_bound_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma93Section96Externals_balanced family input) :
    ∃ C η : ℝ, 0 < C ∧ 0 ≤ η ∧
      (((section96RunOuterProducer_balanced family externals.selected
            externals.balancedData).algorithm.params.size *
          (section96RunInnerProducer family externals.selected
            externals.ldDataInner).algorithm.params.size : ℕ) : ℝ) ≤
        C *
          (((input.input.tupleCount +
              input.input.source.fieldCard ^ input.input.source.dimension : ℕ) : ℝ)) *
          Real.rpow (input.input.source.fieldCard : ℝ) η *
          Real.rpow (input.input.subfieldCard : ℝ) (2 * (input.input.source.dimension : ℝ)) *
          (input.input.Delta : ℝ) ^ (4 : ℕ) := by
    -- Extract the §9.1 outer and §9.2 inner size witnesses (stated over `sel.*`).
    obtain ⟨C₁, c₁, hC₁, hc₁, hOut⟩ :=
      (section96RunOuterProducer_balanced family externals.selected externals.balancedData).size_bound
    obtain ⟨C₂, c₂, hC₂, hc₂, hIn⟩ :=
      (section96RunInnerProducer family externals.selected externals.ldDataInner).size_bound
    -- Rewrite the goal's `input.input.*` parameters back to the selected `sel.*` parameters.
    rw [← externals.selected_tupleCount_eq, ← externals.selected_source_eq,
      ← externals.selected_Delta_eq]
    -- Outer size bound: the base of the `2m` exponent in the balanced §9.1 bound is the
    -- subfield size `|𝕂| = p^{g₁}` (the paper has `|𝕂| ≤ 2^{O(loglog n)}`). Keep it as
    -- `|𝕂| = input.input.subfieldCard` (via `selected_subfieldCard_eq`) so the composed-size
    -- lemma keeps the factor `|𝕂|^{2m}` instead of widening it to `|𝔽|^{2m}`.
    have hOut' :
        ((section96RunOuterProducer_balanced family externals.selected
            externals.balancedData).algorithm.params.size : ℝ) ≤
          C₁ * ((externals.selected.tupleCount +
              externals.selected.source.fieldCard ^ externals.selected.source.dimension : ℕ) : ℝ) *
            Real.rpow (externals.selected.source.fieldCard : ℝ) c₁ *
            Real.rpow (input.input.subfieldCard : ℝ)
              (2 * (externals.selected.source.dimension : ℝ)) *
            (externals.selected.Delta : ℝ) ^ (2 : ℕ) := by
      exact section96_outerSizeBound_retarget_subfield
        externals.selected_subfieldCard_eq (by simpa using hOut)
    -- Inner size bound: one tuple (`tupleCount = 1`), source field `|F|`, dimension `4b`.
    have hIn' :
        ((section96RunInnerProducer family externals.selected
            externals.ldDataInner).algorithm.params.size : ℝ) ≤
          C₂ * (1 : ℝ) *
            Real.rpow (externals.selected.source.fieldCard : ℝ)
              (c₂ *
                ((4 * Nat.clog 2
                  ((externals.selected.tupleArity + 1) *
                    externals.selected.source.encodingDegree + 1) : ℕ) : ℝ)) *
            (externals.selected.Delta : ℝ) ^ (2 : ℕ) := by
      simpa using hIn
    exact section96_composed_size_bound_subfield _ _ _ _ _ _ _ C₁ c₁ hC₁ hc₁ hOut' C₂
      (c₂ *
        ((4 * Nat.clog 2
          ((externals.selected.tupleArity + 1) *
            externals.selected.source.encodingDegree + 1) : ℕ) : ℝ))
      hC₂
      (by positivity) hIn'
      (by have := externals.selected.source.one_lt_fieldCard; omega)
      (by have := input.input.one_lt_subfieldCard; omega)

/-- The `block_bound` field of `lemma93SelectedProducerRealizationData_of_realized_balanced`: the
product of the outer `degLeft` and the inner block fits the §9.3 Corollary 17 block bound.

The outer `degLeft` is `T(Δ)²` and the inner block is
`≤ C₂·(1+k_in+enc_in+Δ)^{c₂}·logNatSize |F|` (`k_in = k+T(Δ)`, `enc_in = 4b`). The proof folds
`T(Δ)²` into the power and bounds the inner base `1+k+T(Δ)+4b+Δ` by the §9.3 base
`1+k+clog₂(d+2)+Δ` via `T(Δ) ≤ poly(Δ)` and the `clog` relations. -/
theorem lemma93SelectedProducer_block_bound_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma93Section96Externals_balanced family input) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      (((section96RunOuterProducer_balanced family externals.selected
            externals.balancedData).algorithm.params.degLeft *
          (section96RunInnerProducer family externals.selected
            externals.ldDataInner).algorithm.params.block : ℕ) : ℝ) ≤
        C *
          Real.rpow
            ((1 + input.input.tupleArity +
              Nat.clog 2 (input.input.source.encodingDegree + 2) +
              input.input.Delta : ℕ) : ℝ) c *
          PCP.logNatSize input.input.source.fieldCard := by
    -- `T(Δ) ≤ Ct·Δ` from the profile's Θ-linear bound (`Δ ≥ 1`).
    obtain ⟨ct, Ct, hct, hCt, hlin⟩ := family.toRightDegreeReductionProfile.T_theta_linear
    have hDelta1 : 1 ≤ externals.selected.Delta := externals.selected.Delta_pos
    have hT : (family.toRightDegreeReductionProfile.T externals.selected.Delta : ℝ) ≤
        Ct * (externals.selected.Delta : ℝ) := (hlin externals.selected.Delta hDelta1).2
    -- The §9.2 inner block witness (base `1 + (k+T) + 4·clog₂((k+1)d+1) + Δ`).
    obtain ⟨C₂, c₂, hC₂, hc₂, hblock⟩ :=
      (section96RunInnerProducer family externals.selected externals.ldDataInner).block_bound
    have hblock' :
        ((section96RunInnerProducer family externals.selected
            externals.ldDataInner).algorithm.params.block : ℝ) ≤
          C₂ *
            Real.rpow
              ((1 + (externals.selected.tupleArity +
                  family.toRightDegreeReductionProfile.T externals.selected.Delta) +
                4 * Nat.clog 2
                  ((externals.selected.tupleArity + 1) *
                    externals.selected.source.encodingDegree + 1) +
                externals.selected.Delta : ℕ) : ℝ) c₂ *
            PCP.logNatSize externals.selected.source.fieldCard := by
      simpa using hblock
    -- The §9.1 outer left degree `T(Δ)²`.
    have hdegLeft :
        (section96RunOuterProducer_balanced family externals.selected
            externals.balancedData).algorithm.params.degLeft =
          family.toRightDegreeReductionProfile.T externals.selected.Delta ^ (2 : ℕ) :=
      (section96RunOuterProducer_balanced family externals.selected externals.balancedData).degLeft_eq
    -- Rewrite the goal's `input.input.*` parameters to the selected `sel.*`.
    rw [← externals.selected_tupleArity_eq, ← externals.selected_source_eq,
      ← externals.selected_Delta_eq]
    have hmain := section96_composed_block_bound
      (section96RunOuterProducer_balanced family externals.selected externals.balancedData).algorithm.params.degLeft
      (section96RunInnerProducer family externals.selected externals.ldDataInner).algorithm.params.block
      externals.selected.tupleArity externals.selected.source.encodingDegree
      externals.selected.Delta externals.selected.source.fieldCard
      (family.toRightDegreeReductionProfile.T externals.selected.Delta)
      hdegLeft Ct hCt hT hDelta1 C₂ c₂ hC₂ hc₂ hblock'
    exact hmain

/-- The `deltaMin_bound` field of `lemma93SelectedProducerRealizationData_of_realized_balanced`:
the composed §16 `δ_min` absorption into the `FinalRMRRDeltaBoundWitness`, stated over any
composition datum with the fixed values `b₁ = 2`, `b₂ = 15`. The composed
`δ_min = lemma161DeltaMin 2 15 δ_out δ_in d' |F|` is a `max3`; each term is bounded by the
`deltaMin_bound` (`OuterRMRRDeltaBoundWitness`) terms of the two constructions plus the
`√(d'/|F|)` distance term, reshaped into the 5-term `FinalRMRRDeltaBoundWitness` `max`. -/
noncomputable def lemma93SelectedProducer_deltaMin_bound_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma93Section96Externals_balanced family input)
    (data : Section96CompositionData
      (section96RunOuterProducer_balanced family externals.selected
        externals.balancedData).algorithm
      (section96RunInnerProducer family externals.selected externals.ldDataInner).algorithm)
    (hb₁ : data.b₁ = (2 : ℝ)) (hb₂ : data.b₂ = (15 : ℝ)) :
    FinalRMRRDeltaBoundWitness
      (lemma161DeltaMin data.b₁ data.b₂
        (section96RunOuterProducer_balanced family externals.selected
          externals.balancedData).algorithm.quality.deltaMin
        (section96RunInnerProducer family externals.selected
          externals.ldDataInner).algorithm.quality.deltaMin
        (section96RunOuterProducer_balanced family externals.selected
          externals.balancedData).algorithm.target.decodingDegree
        (section96RunOuterProducer_balanced family externals.selected
          externals.balancedData).algorithm.target.fieldCard)
      input.input.source.decodingDegree input.input.tupleArity input.input.source.fieldCard
      input.input.subfieldCard input.input.source.dimension input.input.Delta := by
    -- Abbreviations for the outer and inner constructions.
    set outerP := section96RunOuterProducer_balanced family externals.selected externals.balancedData with hOP
    set innerP := section96RunInnerProducer family externals.selected externals.ldDataInner with hIP
    -- The §9.3 input's `subfieldCard` (= `|K|`) re-expressed via the selected source equality.
    have hsubK : input.input.subfieldCard ≤ externals.selected.source.fieldCard := by
      rw [externals.selected_source_eq]; exact input.input.subfieldCard_le_fieldCard
    -- Structural positivity (over `sel.*`).
    have hkpos : 0 < externals.selected.tupleArity := externals.selected.one_le_tupleArity
    have hFgt1 : 1 < externals.selected.source.fieldCard :=
      externals.selected.source.one_lt_fieldCard
    have hd'pos : 0 < externals.selected.source.decodingDegree :=
      Nat.lt_of_lt_of_le externals.selected.source.encodingDegree_pos
        externals.selected.source.encodingDegree_le_decodingDegree
    have hmge1 : 1 ≤ externals.selected.source.dimension :=
      le_of_lt (Nat.lt_of_lt_of_le (by norm_num) (le_of_lt externals.selected.dimension_gt_four))
    have hdc_le :
        outerP.algorithm.target.decodingDegree ≤ externals.selected.source.decodingDegree := by
      rw [outerP.target_decodingDegree_eq, Section96SelectedParameters.toOuterRealization_source]
      exact Nat.div_le_self _ _
    -- The composed-δ_min absorption witness (over the `sel.*` construction profiles).  Bound to a
    -- `have` so its exponent fields (taken from the §9.2 inner construction, which reduce by `rfl`
    -- to `1/16` etc.) are used directly as the final witness's exponent fields, and not
    -- behind the goal-`rw` `Eq.mpr` cast (which is confined to the `bound` field below).
    have w := section96_composed_deltaMin_witness
      outerP.algorithm.quality.deltaMin innerP.algorithm.quality.deltaMin
      externals.selected.source.decodingDegree outerP.algorithm.target.decodingDegree
      externals.selected.tupleArity externals.selected.source.fieldCard input.input.subfieldCard
      externals.selected.source.dimension externals.selected.Delta
      externals.selected.source.decodingDegree externals.selected.tupleArity
      (externals.selected.fieldPrime ^ externals.selected.subfieldDegree)
      externals.selected.source.dimension
      (section96OuterTargetProfile externals.selected.source externals.selected.tupleArity
        externals.selected.encodingDegree_gap externals.selected.powerReduction_gap).decodingDegree
      (externals.selected.tupleArity +
        family.toRightDegreeReductionProfile.T externals.selected.Delta)
      (4 * Nat.clog 2
        ((externals.selected.tupleArity + 1) * externals.selected.source.encodingDegree + 1))
      (by
        -- outer δ_min witness, in `sel.*`-form via the projection lemmas.
        have h := outerP.deltaMin_bound
        simp only [Section96SelectedParameters.toOuterRealization_source,
          Section96SelectedParameters.toOuterRealization_subfieldCard,
          Section96SelectedParameters.toOuterRealization_tupleArity,
          Section96SelectedParameters.toOuterRealization_Delta] at h
        exact h)
      -- inner δ_min witness (over the dim-4b inner profile), `sel.*`-form.
      (by
        subst innerP
        exact section96_innerDeltaBound_selected family externals.selected externals.ldDataInner)
      outerP.algorithm.quality.deltaMin_pos.le innerP.algorithm.quality.deltaMin_pos.le
      hdc_le hd'pos hkpos hFgt1
      (le_of_lt input.input.one_lt_subfieldCard) hsubK
      hmge1 externals.selected.Delta_pos
    -- Set the final witness's exponent fields directly from `w` (so they reduce); the `bound`
    -- field re-targets the goal's `input.input.*`/`b₁`/`b₂` δ_min params to the `sel.*` form via
    -- the goal `rw` (the only place the `Eq.mpr` cast occurs, which does not affect the exponents).
    refine
      { constant := w.constant
        fieldExponent := w.fieldExponent
        deltaExponent := w.deltaExponent
        subfieldExponent := w.subfieldExponent
        degreeExponent := w.degreeExponent
        finalDeltaExponent := w.finalDeltaExponent
        dimensionExponentK := w.dimensionExponentK
        dimensionExponentF := w.dimensionExponentF
        constant_pos := w.constant_pos
        fieldExponent_pos := w.fieldExponent_pos
        deltaExponent_pos := w.deltaExponent_pos
        subfieldExponent_pos := w.subfieldExponent_pos
        degreeExponent_pos := w.degreeExponent_pos
        finalDeltaExponent_pos := w.finalDeltaExponent_pos
        dimensionExponentK_nonneg := w.dimensionExponentK_nonneg
        dimensionExponentF_nonneg := w.dimensionExponentF_nonneg
        bound := ?_ }
    rw [hb₁, hb₂,
      outerP.target_fieldCard_eq,
      ← externals.selected_source_eq, ← externals.selected_tupleArity_eq,
      ← externals.selected_Delta_eq]
    exact w.bound

/-- **Balanced twin of `lemma93SelectedProducerRealizationData_of_realized`.** Same proof as the
exact version, with the outer part through the balanced §9.1 construction and the balanced §9.6
extraction/geometry/composition; the inner part is the exact one. The output type
`Lemma93SelectedProducerRealizationData` does not depend on which outer construction is used, so
it goes directly into `lemma93CompositionRealization_ofSelectedProducerData`. -/
noncomputable def lemma93SelectedProducerRealizationData_of_realized_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma93Section96Externals_balanced family input) :
    Lemma93SelectedProducerRealizationData family input := by
  -- The two inputs come from `externals`: the §9.6 Corollary 17 selection `externals.selected`
  -- over the realized §9.3 source (whose `δ_min < 1` fields are the field-size conditions), and
  -- the MR21 Theorem 18 list-decoding data `externals.balancedData` / `ldDataInner`. With them we
  -- run the §9.1/§9.2 constructions at `selected`, build the §16 composition from
  -- `section96GeometryExtractionData_of_balanced`, and assemble the §9.3 realization inputs.
  classical
  refine
    { selected := externals.selected
      realizationInputs :=
        section96Lemma93RealizationInputs_of family externals.selected input.input
          (section96RunOuterProducer_balanced family externals.selected externals.balancedData)
          (section96RunInnerProducer family externals.selected externals.ldDataInner)
          (section96CompositionData_fromProducer_balanced family externals.selected externals.balancedData
            externals.ldDataInner
            (section96GeometryData_of_balanced family externals.selected externals.balancedData
              externals.ldDataInner
              (section96GeometryExtractionData_of_balanced family externals.selected externals.balancedData
                externals.ldDataInner))
            ?inner_source_eq ?inner_tupleArity_eq ?inner_tupleCount_eq ?composed_deltaMin_lt_one)
          ?algorithm_sourceDomain_eq ?sourceProfile_eq ?target_fieldCard_eq
          ?target_dimension_eq_encodingDegree ?target_dimension_bound ?tupleArity_eq
          ?tupleCount_eq ?outer_degLeft_eq ?outer_degRight_eq ?inner_degLeft_eq ?inner_degRight_eq
          ?size_bound ?block_bound ?deltaMin_bound ?listMax_polynomial }
  -- The cases below supply all realization witnesses from the selected constructions.
  -- The inner uses the one-tuple shape (arity `k + T(Δ)`); the numeric bounds
  -- use the construction estimates and selected field-largeness budgets.
  -- Source-domain coherence follows from `.some.sourceDomain_eq` together with
  -- `externals.selected_sourceDomain_eq`; no equality about opaque choice is assumed.
  case inner_source_eq =>
    -- The §9.1 output records `target_dimension_eq_powerReduction`, so
    -- `inner.source = outer.target` is provable.
    exact section96RunInnerProducer_source_eq_outer_target_balanced family externals.selected
      externals.balancedData externals.ldDataInner
  -- The §16 inner construction has one tuple.
  -- `toInnerRealization` runs the §9.2 inner construction at arity `k + T(Δ)` (depth_out = 1)
  -- and count `1`, so these reduce through the `tupleArity_eq`/`tupleCount_eq` fields and the
  -- `toInnerRealization_*`/`toOuterRealization_*` projection lemmas.
  case inner_tupleArity_eq =>
    rw [(section96RunInnerProducer family externals.selected externals.ldDataInner).tupleArity_eq,
      (section96RunOuterProducer_balanced family externals.selected externals.balancedData).tupleArity_eq,
      (section96RunOuterProducer_balanced family externals.selected externals.balancedData).degRight_eq,
      (section96RunOuterProducer_balanced family externals.selected externals.balancedData).depth_eq,
      Section96SelectedParameters.toInnerRealization_tupleArity,
      Section96SelectedParameters.toOuterRealization_tupleArity,
      Section96SelectedParameters.toOuterRealization_Delta, Nat.mul_one]
  case inner_tupleCount_eq =>
    rw [(section96RunInnerProducer family externals.selected externals.ldDataInner).tupleCount_eq,
      Section96SelectedParameters.toInnerRealization_tupleCount]
  -- The Lemma 16.1 `δ_min` absorption below uses `8·δMinOut < 1` and `16·d' < |F|`.
  -- The composed `δ_min < 1` of §16 / Lemma 16.1, from three threshold facts via
  --   `lemma161DeltaMin_lt_one_of`: the inner threshold `δ_min,in < 1` (structural
  --   `LDRCQuality.deltaMin_lt_one`); the outer absorption `8·δ_min,out < 1` and the inner-code
  --   distance `4·√(d'/|F|) < 1` (the §9.6 Corollary 17 field-size conditions
  --   `externals.composed_outerDeltaMin_budget` / `composed_distance_budget`).
  case composed_deltaMin_lt_one =>
    apply lemma161DeltaMin_lt_one_of
    · norm_num
    · exact (section96RunInnerProducer family externals.selected externals.ldDataInner).algorithm.quality.deltaMin_lt_one
    · exact le_of_lt
        (section96RunOuterProducer_balanced family externals.selected externals.balancedData).algorithm.quality.deltaMin_pos
    · -- `2·2²·δ_min,out = 8·δ_min,out < 1`
      have h := externals.composed_outerDeltaMin_budget
      have he : (2 : ℝ) * (2 : ℝ) ^ (2 : ℕ) = 8 := by norm_num
      rw [he]
      linarith
    · -- `0 ≤ 2·2·√(d'/|F|)`
      positivity
    · -- `2·2·√(d'/|F|) < 1`
      exact externals.composed_distance_budget
  -- The determined composition output exposes source-domain equality, which is
  -- combined below with selected-field coherence.
  -- The §16-composed source domain is the source domain of the realized §9.3 input.
  --   `Lemma161CompositionOutput.sourceDomain_eq` (a field holding by `rfl`)
  --   gives `(…).some.algorithm.sourceDomain = composition.outer.sourceDomain`;
  --   the `outer` of the §16 input is the §9.1 algorithm
  --   (`section96CompositionInput_of_outer`), and `externals.selected_sourceDomain_eq` equates
  --   the outer construction's source domain with the realized §9.3 `input.input.sourceDomain`.
  case algorithm_sourceDomain_eq =>
    refine (lemma161_rmRightReader_composition _).some.sourceDomain_eq.trans ?_
    rw [section96CompositionInput_of_outer]
    exact externals.selected_sourceDomain_eq
  case sourceProfile_eq =>
    exact (section96RunOuterProducer_balanced family externals.selected externals.balancedData).source_eq.trans
      externals.selected_source_eq
  case target_fieldCard_eq =>
    rw [(section96RunInnerProducer family externals.selected externals.ldDataInner).target_fieldCard_eq]
    -- inner construction field card = inner source field card = (dim-4b profile).fieldCard
    --   = externals.selected.source.fieldCard = input.input.source.fieldCard
    show externals.selected.source.fieldCard = input.input.source.fieldCard
    rw [externals.selected_source_eq]
  case target_dimension_eq_encodingDegree =>
    exact (section96RunInnerProducer family externals.selected
      externals.ldDataInner).target_dimension_eq_encodingDegree
  -- Composed target-dimension absorption from the inner construction's bound. Its
  --   `target_dimension_le` gives `inner.target.dim ≤ 12·logNatSize((k_in+1)·enc_in)` with
  --   `k_in = k + T(Δ)`, `enc_in = 4b = 4·clog₂((k+1)d+1)`; the §9.3 goal needs
  --   `≤ C·(logNatSize(k+Δ+2) + logNatSize(clog₂(d+2)+2))`. The lemma uses the split of the log of
  --   a product into a sum of logs and the bounds `T(Δ) ≤ poly(Δ)` and
  --   `clog((k+1)d) ≤ poly(k, clog d)`.
  case target_dimension_bound =>
    exact lemma93SelectedProducer_target_dimension_bound_balanced family input externals
  case tupleArity_eq =>
    exact (section96RunOuterProducer_balanced family externals.selected externals.balancedData).tupleArity_eq.trans
      externals.selected_tupleArity_eq
  case tupleCount_eq =>
    exact (section96RunOuterProducer_balanced family externals.selected externals.balancedData).tupleCount_eq.trans
      externals.selected_tupleCount_eq
  case outer_degLeft_eq =>
    rw [(section96RunOuterProducer_balanced family externals.selected externals.balancedData).degLeft_eq]
    show family.toRightDegreeReductionProfile.T externals.selected.Delta ^ (2 : ℕ) =
      family.toRightDegreeReductionProfile.T input.input.Delta ^ (2 : ℕ)
    rw [externals.selected_Delta_eq]
  case outer_degRight_eq =>
    rw [(section96RunOuterProducer_balanced family externals.selected externals.balancedData).degRight_eq]
    show family.toRightDegreeReductionProfile.T externals.selected.Delta =
      family.toRightDegreeReductionProfile.T input.input.Delta
    rw [externals.selected_Delta_eq]
  case inner_degLeft_eq =>
    rw [(section96RunInnerProducer family externals.selected externals.ldDataInner).degLeft_eq]
    show family.toRightDegreeReductionProfile.T externals.selected.Delta ^ (2 : ℕ) =
      family.toRightDegreeReductionProfile.T input.input.Delta ^ (2 : ℕ)
    rw [externals.selected_Delta_eq]
  case inner_degRight_eq =>
    rw [(section96RunInnerProducer family externals.selected externals.ldDataInner).degRight_eq]
    show family.toRightDegreeReductionProfile.T externals.selected.Delta =
      family.toRightDegreeReductionProfile.T input.input.Delta
    rw [externals.selected_Delta_eq]
  -- Corollary 17 numeric absorptions of the `*_bound`s of the constructions into the
  --   §16-composed §9.3 witnesses. The size bound depends on the one-tuple shape above:
  --   `size_bound`'s §16 product `outer.size·inner.size` only fits the §9.3 single `(N+|F|^m)`
  --   factor once the inner is the one-tuple construction (`inner.tupleCount = 1`).
  -- Composed size absorption (Corollary 17). The
  --   analytic core is `section96_composed_size_bound`: multiply the §9.1 outer
  --   size bound (subfield = full field |F|) by the §9.2 one-tuple inner size bound
  --   (tupleCount_in = 1), folding all |F| powers into one and absorbing |K|^{2m} ≥ 1.  The
  --   lemma also matches parameters by rewriting the selected
  --   params (`sel.toOuter/InnerRealization.fst.*`) to `input.input.*` via the equalities of
  --   `externals`, and by fixing the field/dimension of the inner source profile (dimension `4b`).
  case size_bound =>
    exact lemma93SelectedProducer_size_bound_balanced family input externals
  case block_bound =>
    exact lemma93SelectedProducer_block_bound_balanced family input externals
  case deltaMin_bound =>
    exact lemma93SelectedProducer_deltaMin_bound_balanced family input externals _ rfl rfl
  -- The composed list bound is polynomial. `data.b₁ = 2`, `data.b₂ = 15`
  --   (from `section96CompositionData_fromProducer`), and the §9.1 outer construction has
  --   `l_max,out(δ) = 2/δ^15` (`listMax_eq`), so `lemma161ListMax_polynomial_of` gives the witness.
  case listMax_polynomial =>
    exact lemma161ListMax_polynomial_of
      (section96RunOuterProducer_balanced family externals.selected externals.balancedData).algorithm.quality.listMax.bound
      (section96RunOuterProducer_balanced family externals.selected externals.balancedData).listMax_eq


/-- **Balanced twin of `lemma93_compositionRealization`.** The assembly
`lemma93CompositionRealization_ofSelectedProducerData` applied to
`lemma93SelectedProducerRealizationData_of_realized_balanced`. -/
noncomputable def lemma93_compositionRealization_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma93Section96Externals_balanced family input) :
    Lemma93CompositionRealization family.toRightDegreeReductionProfile lemma93PolyQ input.input :=
  lemma93CompositionRealization_ofSelectedProducerData family input
    (lemma93SelectedProducerRealizationData_of_realized_balanced family input externals)

/-- **Balanced twin of `lemma93_compositionBridge`.** The §16 composition data obtained from
`lemma93_compositionRealization_balanced`. Its type `Lemma93CompositionBridge` is the same as in
the exact version, so §9.5 uses it in the same way. -/
noncomputable def lemma93_compositionBridge_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma93Section96Externals_balanced family input) :
    Lemma93CompositionBridge family.toRightDegreeReductionProfile lemma93PolyQ input.input :=
  lemma93_compositionBridge_of_realization (lemma93_compositionRealization_balanced family input externals)

/-- The balanced §9.3 composition data uses the §16 output for the fixed geometry, so its
soundness constant is exactly the §16 formula `2 * inner + 2 + 2 * outer`. -/
theorem lemma93_output_balanced_algorithm_soundnessConstant_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma93Section96Externals_balanced family input) :
    (lemma93_output_ofBridge
      (lemma93_compositionBridge_balanced family input externals)).algorithm.soundnessConstant =
      (2 * (section96RunInnerProducer family externals.selected
          externals.ldDataInner).algorithm.soundnessConstant + 2) +
        2 * (section96RunOuterProducer_balanced family externals.selected
          externals.balancedData).algorithm.soundnessConstant := by
  rfl

/-- **Size bound with composed field exponent `η ≤ 6 + 6·(4b)` for the balanced §9.3 output.**

The balanced §9.3 output `(lemma93_output_ofBridge (lemma93_compositionBridge_balanced …)).algorithm`
(the algorithm underlying `lemma95_outerOutput_balanced` in Theorem 14) has composed field exponent
`η = c₁ + c₂·(4b)`, where `4b = 4·⌈log₂((k+1)d+1)⌉` is the §9.3-output target dimension `w` (the
§9.2 inner source dimension), `c₁ ≤ 6` is the §9.1/§10 base exponent, and `c₂ ≤ 6` is the
§9.2/§8.1 base exponent. The proof combines the capped base size bounds with the §16 composed-size
lemma and `out.size_le`; the composed quantities of the balanced data reduce definitionally to
the §9.6 constructions (`section96RunOuterProducer_balanced`/`section96RunInnerProducer`), as in
`lemma93_output_balanced_algorithm_soundnessConstant_eq`. -/
theorem lemma93_output_balanced_size_bound_capped
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma93Section96Externals_balanced family input) :
    ∃ C η : ℝ, 0 < C ∧ 0 ≤ η ∧
      η ≤ 6 + 6 *
        ((4 * Nat.clog 2
          ((externals.selected.tupleArity + 1) *
            externals.selected.source.encodingDegree + 1) : ℕ) : ℝ) ∧
      (((lemma93_output_ofBridge
          (lemma93_compositionBridge_balanced family input externals)).algorithm.params.size : ℕ) : ℝ) ≤
        C *
          (((input.input.tupleCount +
            input.input.source.fieldCard ^ input.input.source.dimension : ℕ) : ℝ)) *
          Real.rpow (input.input.source.fieldCard : ℝ) η *
          Real.rpow (input.input.subfieldCard : ℝ) (2 * (input.input.source.dimension : ℝ)) *
          (input.input.Delta : ℝ) ^ (4 : ℕ) ∧
      C ≤ (rightDegreeReductionSizeConst family.toRightDegreeReductionProfile *
              rightDegreeReductionSizeConst family.toRightDegreeReductionProfile * 3) *
            (rightDegreeReductionSizeConst family.toRightDegreeReductionProfile *
              rightDegreeReductionSizeConst family.toRightDegreeReductionProfile * 4) *
            (input.input.source.fieldCard : ℝ) ^ 4 := by
  classical
  -- Capped base bounds for the §9.6 constructions (`c₁ ≤ 6`, `c₂ ≤ 6`), each with
  -- its family-uniform size-constant bound (`C₁ ≤ Buniform²·3`, `C₂ ≤ Buniform²·4·|F|⁴`).
  obtain ⟨C₁, c₁, hC₁, hc₁, hc₁cap, hC₁bd, hOut⟩ :=
    lemma91_outerRMRR_construction_for_balanced_size_bound_capped family
      externals.selected.toOuterRealization.fst externals.selected.toOuterRealization.snd
      externals.balancedData
  obtain ⟨C₂, c₂, hC₂, hc₂, hc₂cap, hC₂bd, hIn⟩ :=
    lemma92_innerRMRPR_construction_for_size_bound_capped family
      externals.selected.toInnerRealization.fst externals.selected.toInnerRealization.snd
      externals.ldDataInner
  -- Abbreviation for the inner source dimension `4b` and the composed exponent.
  set b4 : ℝ :=
    ((4 * Nat.clog 2
      ((externals.selected.tupleArity + 1) *
        externals.selected.source.encodingDegree + 1) : ℕ) : ℝ) with hb4
  -- The §9.3-output algorithm size is `≤ outer.size · inner.size` (the §16 composed `size_le`),
  -- and both reduce definitionally to the §9.6 constructions.
  have hsize_le :
      ((lemma93_output_ofBridge
          (lemma93_compositionBridge_balanced family input externals)).algorithm.params.size : ℕ) ≤
        (section96RunOuterProducer_balanced family externals.selected
            externals.balancedData).algorithm.params.size *
          (section96RunInnerProducer family externals.selected
            externals.ldDataInner).algorithm.params.size :=
    (lemma93_compositionBridge_balanced family input externals).composed.size_le
  -- Outer size bound (rewrite the subfield base of `2m` to `|𝕂| = input.subfieldCard`).
  have hOut' :
      ((section96RunOuterProducer_balanced family externals.selected
          externals.balancedData).algorithm.params.size : ℝ) ≤
        C₁ * ((externals.selected.tupleCount +
            externals.selected.source.fieldCard ^ externals.selected.source.dimension : ℕ) : ℝ) *
          Real.rpow (externals.selected.source.fieldCard : ℝ) c₁ *
          Real.rpow (input.input.subfieldCard : ℝ)
            (2 * (externals.selected.source.dimension : ℝ)) *
          (externals.selected.Delta : ℝ) ^ (2 : ℕ) := by
    exact section96_outerSizeBound_retarget_subfield
      externals.selected_subfieldCard_eq (by
        simpa only [section96RunOuterProducer_balanced,
          Section96SelectedParameters.toOuterRealization_source,
          Section96SelectedParameters.toOuterRealization_subfieldCard,
          Section96SelectedParameters.toOuterRealization_tupleCount,
          Section96SelectedParameters.toOuterRealization_Delta] using hOut)
  -- Inner size bound (one tuple, source field `|F|`, dimension `4b`).
  have hIn' :
      ((section96RunInnerProducer family externals.selected
          externals.ldDataInner).algorithm.params.size : ℝ) ≤
        C₂ * (1 : ℝ) *
          Real.rpow (externals.selected.source.fieldCard : ℝ) (c₂ * b4) *
          (externals.selected.Delta : ℝ) ^ (2 : ℕ) := by
    exact section96_innerSizeBound_retarget_realDimension hb4 (by
      simpa only [section96RunInnerProducer,
        Section96SelectedParameters.toInnerRealization_source,
        Section96SelectedParameters.toInnerRealization_tupleCount,
        Section96SelectedParameters.toInnerRealization_Delta,
        section96OuterTargetProfile_fieldCard,
        section96OuterTargetProfile_dimension, Nat.cast_one] using hIn)
  -- Compose: `η = c₁ + c₂·(4b)`, with the §16 product/subfield lemma.
  obtain ⟨C, hC, hCbd, hcomposed⟩ :=
    section96_composed_size_bound_subfield_exp
      (section96RunOuterProducer_balanced family externals.selected
        externals.balancedData).algorithm.params.size
      (section96RunInnerProducer family externals.selected
        externals.ldDataInner).algorithm.params.size
      externals.selected.tupleCount externals.selected.source.fieldCard
      externals.selected.source.dimension input.input.subfieldCard externals.selected.Delta
      C₁ c₁ hC₁ hOut' C₂ (c₂ * b4) hC₂ hIn'
      (by have := externals.selected.source.one_lt_fieldCard; omega)
      (by have := input.input.one_lt_subfieldCard; omega)
  refine ⟨C, c₁ + c₂ * b4, hC, by rw [hb4] at *; positivity, ?_, ?_, ?_⟩
  · -- `c₁ + c₂·(4b) ≤ 6 + 6·(4b)`.
    have hb4nn : 0 ≤ b4 := by rw [hb4]; positivity
    have hmul : c₂ * b4 ≤ 6 * b4 := mul_le_mul_of_nonneg_right hc₂cap hb4nn
    linarith
  · -- Transport `hcomposed` (over `selected.*`) onto the goal (over `input.input.*`) via the
    -- `selected_*_eq` equalities of `externals`, then apply the §16 composed `size_le`.
    rw [externals.selected_tupleCount_eq, externals.selected_source_eq,
      externals.selected_Delta_eq] at hcomposed
    refine le_trans ?_ hcomposed
    exact_mod_cast Nat.cast_le.2 hsize_le
  · -- Family-uniform outer size constant: `C = C₁·C₂ ≤ B₁·B₂` with `B₁ = Buniform²·3`
    -- (outer) and `B₂ = Buniform²·4·|F|⁴` (inner), folding to `Bouter·|F|⁴` with
    -- `Bouter = (Buniform²·3)·(Buniform²·4)` family-uniform (`Buniform = rdrSizeConst profile`).
    -- The source field size of the inner construction is that of the §9.3-output target profile,
    -- i.e. the selected source field size (`section96OuterTargetProfile_fieldCard`, `rfl`).
    have hrdc_nn : (0 : ℝ) ≤
        rightDegreeReductionSizeConst family.toRightDegreeReductionProfile :=
      (rightDegreeReductionSizeConst_pos _).le
    have hfc : (externals.selected.toInnerRealization.fst).source.fieldCard
        = input.input.source.fieldCard := by
      simp only [Section96SelectedParameters.toInnerRealization_source,
        section96OuterTargetProfile_fieldCard, externals.selected_source_eq]
    rw [hfc] at hC₂bd
    have hB₁nn : (0 : ℝ) ≤
        rightDegreeReductionSizeConst family.toRightDegreeReductionProfile *
          rightDegreeReductionSizeConst family.toRightDegreeReductionProfile * 3 :=
      mul_nonneg (mul_nonneg hrdc_nn hrdc_nn) (by norm_num)
    have hprod : C₁ * C₂ ≤
        (rightDegreeReductionSizeConst family.toRightDegreeReductionProfile *
            rightDegreeReductionSizeConst family.toRightDegreeReductionProfile * 3) *
          (rightDegreeReductionSizeConst family.toRightDegreeReductionProfile *
            rightDegreeReductionSizeConst family.toRightDegreeReductionProfile *
            (4 * (input.input.source.fieldCard : ℝ) ^ 4)) :=
      mul_le_mul hC₁bd hC₂bd hC₂.le hB₁nn
    calc C ≤ C₁ * C₂ := hCbd
      _ ≤ (rightDegreeReductionSizeConst family.toRightDegreeReductionProfile *
            rightDegreeReductionSizeConst family.toRightDegreeReductionProfile * 3) *
          (rightDegreeReductionSizeConst family.toRightDegreeReductionProfile *
            rightDegreeReductionSizeConst family.toRightDegreeReductionProfile *
            (4 * (input.input.source.fieldCard : ℝ) ^ 4)) := hprod
      _ = (rightDegreeReductionSizeConst family.toRightDegreeReductionProfile *
              rightDegreeReductionSizeConst family.toRightDegreeReductionProfile * 3) *
            (rightDegreeReductionSizeConst family.toRightDegreeReductionProfile *
              rightDegreeReductionSizeConst family.toRightDegreeReductionProfile * 4) *
            (input.input.source.fieldCard : ℝ) ^ 4 := by ring

/-- **The §9.2 inner Def-7.5(1) graph-label evaluation law, through the balanced §9.3 composition
data.** The composition `(lemma93_compositionBridge_balanced family input externals).composition`
is
`section96CompositionInput_of (section96CompositionData_fromProducer family externals.selected …)`
(via `lemma93_compositionRealization` → `…_of_realized` → `section96Lemma93RealizationInputs_of`),
whose `inner = section96GeometryInner family externals.selected externals.ldDataInner =
(lemma92_innerRMRPR_construction_for family externals.selected.toInnerRealization.fst …).algorithm`
and whose `innerTree = lemma92InnerTreeReader inner (section96InnerData_of …) = lemma92InnerTreeReader
… (lemma92InnerBundle_for …)`, both by `rfl` (unfolding the §9.6 abbreviations). So the §9.2 law
`lemma92InnerTreeReader_for_graphLabelEvalLaw` applies directly. -/
theorem lemma93_compositionBridge_inner_graphLabelEvalLaw_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma93Section96Externals_balanced family input) :
    RMRPRTreeReaderGraphLabelEvalLaw
      (lemma93_compositionBridge_balanced family input externals).composition.inner
      (lemma93_compositionBridge_balanced family input externals).composition.innerTree :=
  lemma92InnerTreeReader_for_graphLabelEvalLaw family externals.selected.toInnerRealization.fst
    externals.selected.toInnerRealization.snd externals.ldDataInner

/-- **The §9.2 inner Def-7.5(3) leaf-projection surjectivity, through the balanced §9.3
composition data.** As for `lemma93_compositionBridge_inner_graphLabelEvalLaw_balanced`, it
follows from the §9.2 law `lemma92InnerTreeReader_for_leafProjSurj` (by defeq on
`composition.inner`/`.innerTree`). -/
theorem lemma93_compositionBridge_inner_leafProjSurj_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma93Section96Externals_balanced family input) :
    RMRPRTreeReaderLeafProjSurjective
      (lemma93_compositionBridge_balanced family input externals).composition.inner
      (lemma93_compositionBridge_balanced family input externals).composition.innerTree :=
  lemma92InnerTreeReader_for_leafProjSurj family externals.selected.toInnerRealization.fst
    externals.selected.toInnerRealization.snd externals.ldDataInner

/-- **The §9.2 inner `targetEvalPoints ≠ pointSpec`, through the balanced §9.3 composition data.**
As for `lemma93_compositionBridge_inner_graphLabelEvalLaw_balanced`: `composition.inner`/
`composition.innerTree` are `section96GeometryInner …` / `lemma92InnerTreeReader …
(section96InnerData_of …)` (the §9.2 inner algorithm and its `lemma92InnerBundle_for` tree
reader), both by `rfl`, so the §9.2 distinctness
`lemma92InnerProducer_targetEvalPoints_ne_pointSpec` applies. The positivity side conditions
`hm`/`hb` follow from the inner input's `encodingDegree_pos`. -/
theorem lemma93_compositionBridge_inner_targetEvalPoints_ne_pointSpec_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma93Section96Externals_balanced family input)
    (tuple : Fin (lemma93_compositionBridge_balanced family input externals).composition.inner.tupleCount →
      Fin (lemma93_compositionBridge_balanced family input externals).composition.inner.tupleArity →
      (lemma93_compositionBridge_balanced family input externals).composition.inner.sourceDomain.Point)
    (a : ((lemma93_compositionBridge_balanced family input externals).composition.inner.instanceOf
        tuple).evalGraph.base.graph.A)
    (leaf : ((lemma93_compositionBridge_balanced family input externals).composition.innerTree.treeShape
        tuple a).Leaf)
    (hpt : Fin (lemma93_compositionBridge_balanced family input externals).composition.inner.params.depth)
    (b : ((lemma93_compositionBridge_balanced family input externals).composition.inner.instanceOf
        tuple).evalGraph.base.graph.B)
    (j : Fin (lemma93_compositionBridge_balanced family input externals).composition.inner.tupleArity) :
    (lemma93_compositionBridge_balanced family input externals).composition.inner.targetEvalPoints
        tuple b j ≠
      (lemma93_compositionBridge_balanced family input externals).composition.innerTree.pointSpec
        tuple a leaf hpt := by
  have hb : 0 < Nat.clog 2
      ((externals.selected.toInnerRealization.fst.tupleArity + 1) *
        externals.selected.toInnerRealization.fst.source.encodingDegree + 1) := by
    apply Nat.clog_pos (by norm_num)
    have hep := externals.selected.toInnerRealization.fst.source.encodingDegree_pos
    have h1 : 1 ≤ (externals.selected.toInnerRealization.fst.tupleArity + 1) *
        externals.selected.toInnerRealization.fst.source.encodingDegree :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  exact lemma92InnerProducer_targetEvalPoints_ne_pointSpec family
    externals.selected.toInnerRealization.fst externals.selected.toInnerRealization.snd
    externals.ldDataInner tuple a leaf hpt b j (by norm_num) hb


/--
Lemma 9.3 of Moshkovitz–Raz: the final RM-RR construction algorithm.

The input record contains the paper's hypotheses `1 ≤ k ≤ |F|/2 - T(Δ)`,
`d' ≥ d·q(k, log d, Δ)`, and the formal witness for `log(kd) ≤ m^{o(1)}`. The output record gives
the displayed final RM-RR algorithm: target dimension/degree `O(log(k+Δ)+log log d)`, depth `2`,
degrees `T(Δ)^4` and `T(Δ)^2`, the stated size/block bounds, polynomial `l_max`, and the
five-term final `δ_min` witness.

The polynomial is `q = lemma93PolyQ`, with `NatTernaryPolynomialBound` from
`lemma93PolyQ_polynomialBound`. The output is obtained from the §16 composition by
`lemma93_of_bridge`, which applies Lemma 16.1 and translates degrees, depth, size, block,
`δ_min` and `l_max`. The composition data is `lemma93_compositionBridge`, built over the
§9.1/§9.2 graphs from the hypothesis `Lemma93Section96Externals` (the §9.6 parameter selection
and the MR21 list-decoding data).
-/
theorem lemma93_finalRMRR_construction :
    ∃ family : BipartiteExpanderFamily,
      NatTernaryPolynomialBound lemma93PolyQ ∧
        ∀ input :
          Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
            lemma93PolyQ,
          -- The hypothesis `Lemma93Section96Externals` supplies the §9.6 Corollary 17 parameter
          -- selection (whose `δ_min < 1` fields are the field-size conditions) and the MR21
          -- Theorem 18 list-decoding data.
          Lemma93Section96Externals family input →
            Nonempty
              (Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile
                lemma93PolyQ input.input) := by
  obtain ⟨family⟩ := lemma53_bipartiteExpanders
  refine ⟨family, lemma93PolyQ_polynomialBound, fun input externals => ?_⟩
  exact lemma93_of_bridge (lemma93_compositionBridge family input externals)


end

end
end PCP.MRTwoQuery
