import PCP.MRTwoQuery.Statements.ProducerExternals

/-!
# Balanced §9.3 outer accessors, concrete §9.5 construction, composition bridge

Part of the formalization of Moshkovitz–Raz, *Two-query PCP with subconstant error*. This file
contains accessors for the `δ_min` witness exponents of the balanced §9.3 outer output, the
concrete §9.5 R2 construction (`lemma95_r2ProducerData_balanced`) and its `δ_min`-witness exponent
accessors, the capped raw size bounds, `lemma95_compositionBridge`,
`lemma95_finalRMHadLR_construction`, and the Theorem 14 overhead/soundness constants.
-/

namespace PCP.MRTwoQuery
section

noncomputable section
/-! ### Accessors for the balanced §9.3 outer output's `δ_min` witness exponents.

The balanced outer output is `lemma93_output_ofBridge (lemma93_compositionBridge_balanced …)`,
whose `deltaMin_bound` copies the bridge's witness fields directly; the bridge in turn carries
the §9.1 outer witness `lemma91_deltaMin_witness` (field `1/16`, subfield `1/64`, decoding/final
`1/32`, dimension `5/32`, degree `(1-α)/4`) verbatim, so each field reduces by `rfl`. -/

@[simp] theorem lemma95_outerOutput_balanced_deltaMin_bound_fieldExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95Section96Externals_balanced family input) :
    (lemma95_outerOutput_balanced family input externals).deltaMin_bound.fieldExponent
      = (1:ℝ)/16 := rfl

@[simp] theorem lemma95_outerOutput_balanced_deltaMin_bound_deltaExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95Section96Externals_balanced family input) :
    (lemma95_outerOutput_balanced family input externals).deltaMin_bound.deltaExponent
      = (1:ℝ) := rfl

@[simp] theorem lemma95_outerOutput_balanced_deltaMin_bound_subfieldExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95Section96Externals_balanced family input) :
    (lemma95_outerOutput_balanced family input externals).deltaMin_bound.subfieldExponent
      = (1:ℝ)/64 := rfl

/-- The balanced outer `finalDeltaExponent` is `wIn.degreeExponent = (1-α)/4` (the §9.1 outer
witness' `(1/Δ)^{Ω(1)}` decay), via the composition combiner
(`finalDeltaExponent := wIn.degreeExponent`). -/
@[simp] theorem lemma95_outerOutput_balanced_deltaMin_bound_finalDeltaExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95Section96Externals_balanced family input) :
    (lemma95_outerOutput_balanced family input externals).deltaMin_bound.finalDeltaExponent
      = (1 - family.toRightDegreeReductionProfile.alpha) / 4 := rfl

@[simp] theorem lemma95_outerOutput_balanced_deltaMin_bound_dimensionExponentF_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95Section96Externals_balanced family input) :
    (lemma95_outerOutput_balanced family input externals).deltaMin_bound.dimensionExponentF
      = (5:ℝ)/32 := rfl

@[simp] theorem lemma95_outerOutput_balanced_deltaMin_bound_dimensionExponentK_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95Section96Externals_balanced family input) :
    (lemma95_outerOutput_balanced family input externals).deltaMin_bound.dimensionExponentK
      = (5:ℝ)/32 := rfl

/-- The balanced outer `degreeExponent` is `wIn.decodingExponent = 1/32` (the §9.1 outer
witness' `(d'/|F|)^{Ω(1)}` decay), via the composition combiner
(`degreeExponent := wIn.decodingExponent`). -/
@[simp] theorem lemma95_outerOutput_balanced_deltaMin_bound_degreeExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95Section96Externals_balanced family input) :
    (lemma95_outerOutput_balanced family input externals).deltaMin_bound.degreeExponent
      = (1:ℝ)/32 := rfl


/--
**§9.5 inner §9.4 input (paper: "Invoke Lemma 9.4 on the domain 𝒟₁◇ and the natural
numbers k′ and |𝔽|^{w+1}").**

The §9.4 `Lemma94InputProfiled` over the §9.3-output inner source `𝒟₁◇` (`lemma95_innerSource`),
with arity `k′ = degleft_out·k + depth_out + 1` and count `|𝔽|^{w+1}` (the paper-displayed
values), and `Δ` inherited from the §9.5 input.  The `sourceDomain` is the two-degree RM ⋄ Had
code domain over the shared `input.realization` field tower (`codeInnerDomWithDegree2`), so the
§9.4 realization (`lemma95_innerRealization_balanced`) and the field-3 identification
(`lemma95_r2_innerSourceDomain_eq_inputCode_balanced`) coincide over `input.realization.vecOf`.

Side conditions: positivity/arithmetic discharged directly; `subfieldCard_prime` from the §9.5
input's `subfieldL_prime`; `fieldCard_eq_subfield_pow` from `input.realization`
(`lemma95_innerSource_fieldCard_eq_subfield_pow`); and the four §9.6 largeness conditions,
taken from the Corollary-17 parameter choices in `Lemma95Section96Externals_balanced`. -/
noncomputable def lemma95_innerInput_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        (lemma95_outerInput family input).input)
    (externals : Lemma95Section96Externals_balanced family input)
    (houterOutput :
      outerOutput =
        lemma93_output_ofBridge
          (lemma93_compositionBridge_balanced family (lemma95_outerInput family input) externals.outer)) :
    Lemma94InputProfiled family.toRightDegreeReductionProfile :=
  let := input.realization.fieldF
  let := input.realization.fieldL
  let := input.realization.fintypeF
  let := input.realization.fintypeL
  let := input.realization.decEqF
  let := input.realization.decEqL
  { sourceDomain :=
      ConcreteInnerRMHad.codeInnerDomWithDegree2
        (F := input.realization.F) (L := input.realization.L)
        (τ := (lemma95_innerSource family input outerOutput).extensionDegree)
        (lemma95_innerSource family input outerOutput).rm.encodingDegree
        (lemma95_innerSource family input outerOutput).rm.decodingDegree
        (lemma95_innerSource family input outerOutput).rm.dimension
        (lemma95_innerSource family input outerOutput).rm.encodingDegree_le_decodingDegree
        input.realization.vecOf
    source := lemma95_innerSource family input outerOutput
    tupleArity :=
      outerOutput.algorithm.params.degLeft * outerOutput.algorithm.tupleArity +
        outerOutput.algorithm.params.depth + 1
    tupleCount :=
      outerOutput.algorithm.target.fieldCard ^ (outerOutput.algorithm.target.dimension + 1)
    Delta := input.input.Delta
    one_le_tupleArity := by omega
    tupleArity_add_two_le_hadamardDimension := by
      have h := externals.inner_tupleArity_add_two_le_hadamardDimension
      rw [← houterOutput] at h
      exact h
    four_le_hadamardDimension := by
      have h := externals.inner_four_le_hadamardDimension
      rw [← houterOutput] at h
      exact h
    tupleCount_pos := by
      have hpos : 0 < outerOutput.algorithm.target.fieldCard := by
        have := outerOutput.algorithm.target.one_lt_fieldCard; omega
      exact pow_pos hpos _
    Delta_pos := input.input.Delta_pos
    subfieldCard_prime := input.input.subfieldL_prime
    fieldCard_eq_subfield_pow :=
      lemma95_innerSource_fieldCard_eq_subfield_pow family input outerOutput
    hadLRDeltaMin_lt_one := by
      have h := externals.inner_hadLRDeltaMin_lt_one
      rw [← houterOutput] at h
      exact h
    reduced_deltaMin_lt_one := by
      have h := externals.inner_reduced_deltaMin_lt_one
      rw [← houterOutput] at h
      exact h }

/--
**§9.5 inner §9.4 RM ⋄ Had realization, over the shared `input.realization` tower.**

The §9.4 inner realization is built directly from `input.realization`: `F`/`L`/instances,
`vecOf`, `basis`, and `coefficientCoord := coefficientCoordEncEquiv` (the generic §15
coefficient-block coordinate system) are taken verbatim from the shared tower, so the inner
source domain is `codeInnerDomWithDegree2` over `input.realization.vecOf`, the form the
field-3 identification needs.  No `Fin.cast` is needed because
`(lemma95_innerSource …).extensionDegree = input.input.source.extensionDegree` definitionally. -/
noncomputable def lemma95_innerRealization_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        (lemma95_outerInput family input).input)
    (externals : Lemma95Section96Externals_balanced family input)
    (houterOutput :
      outerOutput =
        lemma93_output_ofBridge
          (lemma93_compositionBridge_balanced family (lemma95_outerInput family input) externals.outer)) :
    Lemma94InputProfiledFaithfulRMHadRealization
      (lemma95_innerInput_balanced family input outerOutput externals houterOutput) :=
  let := input.realization.fieldF
  let := input.realization.fieldL
  let := input.realization.fintypeF
  let := input.realization.fintypeL
  let := input.realization.decEqF
  let := input.realization.decEqL
  let := input.realization.algebraLF
  { F := input.realization.F
    L := input.realization.L
    fieldF := input.realization.fieldF
    fieldL := input.realization.fieldL
    fintypeF := input.realization.fintypeF
    fintypeL := input.realization.fintypeL
    decEqF := input.realization.decEqF
    decEqL := input.realization.decEqL
    algebraLF := input.realization.algebraLF
    fieldCard_eq := by
      rw [input.realization.fieldCard_eq]
      exact outerOutput.target_fieldCard_eq.symm
    subfieldCard_eq := input.realization.subfieldL_card_eq
    vecOf := input.realization.vecOf
    basis := input.realization.basis
    vecOf_eq_basis := input.realization.vecOf_eq_basis
    coefficientCoord :=
      ConcreteInnerRMHad.coefficientCoordEncEquiv (lemma95_innerSource family input outerOutput)
    vecOf_injective := input.realization.vecOf_injective
    sourceDomain_eq := rfl }

/--
**§9.5 inner §9.4 data bundle (`Lemma95InnerInputData`), over the shared tower.**

Bundles `lemma95_innerInput_balanced` + `lemma95_innerRealization_balanced` with the alignment
equalities the R2 construction requires.  `source_eq`/`Delta_eq`/`tupleArity_eq`/`tupleCount_eq`
hold by construction (`rfl`). -/
noncomputable def lemma95_innerData_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        (lemma95_outerInput family input).input)
    (externals : Lemma95Section96Externals_balanced family input)
    (houterOutput :
      outerOutput =
        lemma93_output_ofBridge
          (lemma93_compositionBridge_balanced family (lemma95_outerInput family input) externals.outer)) :
    Lemma95InnerInputData family input outerOutput where
  innerInput := lemma95_innerInput_balanced family input outerOutput externals houterOutput
  innerRealization := lemma95_innerRealization_balanced family input outerOutput externals houterOutput
  source_eq := rfl
  Delta_eq := rfl
  tupleArity_eq := rfl
  tupleCount_eq := rfl

/-- **§9.2-inner point distinctness (`hInnerNe`) for the §9.3 bridge composition.**

The §16 inner distinctness `targetEvalPoints ≠ pointSpec` used by
`section16ComposedPointSpec_omegaToLeaf_coord0_ne`.  The composition's `inner`/`innerTree` are
the §13-reduced switch algorithm and §13-inherited bundle of the §9.2 construction (traceable by
`rfl`), so `innerTree.pointSpec = (switchBundleLPR out85_3.algorithm …).pointSpec` and
`inner.targetEvalPoints tuple b j = (switchingSidesLPRAlgorithm out85_3.algorithm …)
.targetEvalPoints tuple b.1 j` definitionally.  `switchBundleLPR_pointSpec_ne_targetEvalPoints`
then reduces the inner `≠` to the `out85_3` distinctness `leftProjPoints ≠ leftEvalPoints` at the
swap incoming edge (`lemma92Step3Out85_3_leftProjEval_ne_atEdge`). -/
theorem lemma95_compositionCore_innerNe_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95Section96Externals_balanced family input)
    (tuple : Fin (lemma161CompositionOutput_det
        (lemma93_compositionBridge_balanced family (lemma95_outerInput family input)
          externals.outer).composition).algorithm.tupleCount →
      Fin (lemma161CompositionOutput_det
        (lemma93_compositionBridge_balanced family (lemma95_outerInput family input)
          externals.outer).composition).algorithm.tupleArity →
      (lemma161CompositionOutput_det
        (lemma93_compositionBridge_balanced family (lemma95_outerInput family input)
          externals.outer).composition).algorithm.sourceDomain.Point)
    (a : ((lemma161CompositionOutput_det
        (lemma93_compositionBridge_balanced family (lemma95_outerInput family input)
          externals.outer).composition).algorithm.instanceOf tuple).evalGraph.graph.A)
    (i_out : Fin (Section16CompositionInput.ofLemma161
        (lemma93_compositionBridge_balanced family (lemma95_outerInput family input)
          externals.outer).composition).numeric.outer.params.degLeft)
    (xi_in : (Section16Geometry.ofInput (Section16CompositionInput.ofLemma161
        (lemma93_compositionBridge_balanced family (lemma95_outerInput family input)
          externals.outer).composition)).innerOmega) :
    let inputS16 := Section16CompositionInput.ofLemma161
      (lemma93_compositionBridge_balanced family (lemma95_outerInput family input) externals.outer).composition
    let geomS16 := Section16Geometry.ofInput inputS16
    inputS16.numeric.inner.targetEvalPoints
        (section16QueriedPoints inputS16 geomS16 tuple
          ((inputS16.numeric.outer.instanceOf (geomS16.outerTuple tuple)).evalGraph.graph.right
            ((geomS16.outEdges (geomS16.outerTuple tuple) a.1) i_out).1))
        ((geomS16.innerBEquiv (section16QueriedPoints inputS16 geomS16 tuple
            ((inputS16.numeric.outer.instanceOf (geomS16.outerTuple tuple)).evalGraph.graph.right
              ((geomS16.outEdges (geomS16.outerTuple tuple) a.1) i_out).1))).symm
          (Classical.choice geomS16.innerBNonempty))
        (section16EdgeSlot inputS16 (geomS16.edgePathSlot (geomS16.outerTuple tuple)
          ((geomS16.outEdges (geomS16.outerTuple tuple) a.1) i_out).1
          ⟨0, by
            have : inputS16.numeric.outer.params.depth = 1 :=
              (lemma93_compositionBridge_balanced family (lemma95_outerInput family input)
                externals.outer).outer_depth_eq
            rw [this]; exact Nat.one_pos⟩)) ≠
      inputS16.innerTree.pointSpec
        (section16QueriedPoints inputS16 geomS16 tuple
          ((inputS16.numeric.outer.instanceOf (geomS16.outerTuple tuple)).evalGraph.graph.right
            ((geomS16.outEdges (geomS16.outerTuple tuple) a.1) i_out).1))
        ((geomS16.innerAEquiv (section16QueriedPoints inputS16 geomS16 tuple
            ((inputS16.numeric.outer.instanceOf (geomS16.outerTuple tuple)).evalGraph.graph.right
              ((geomS16.outEdges (geomS16.outerTuple tuple) a.1) i_out).1))).symm a.2)
        (section16ComposedInnerLeafAt inputS16 geomS16 tuple
          ((inputS16.numeric.outer.instanceOf (geomS16.outerTuple tuple)).evalGraph.graph.right
            ((geomS16.outEdges (geomS16.outerTuple tuple) a.1) i_out).1) a.2 xi_in)
        ⟨0, by rw [inputS16.numeric.inner.depth_eq_one]; exact Nat.one_pos⟩ := by
  -- The composition's `inner`/`innerTree` are, up to `rfl`, the §13-reduced switch algorithm and
  -- the §13-inherited bundle of the §9.2 construction, and `inputS16.numeric = composition`. The
  -- §16 query data instantiate the generic `targetEvalPoints ≠ pointSpec` law
  -- `lemma93_compositionBridge_inner_targetEvalPoints_ne_pointSpec_balanced`, whose distinctness
  -- comes from `lemma92Step3Out85_3_leftProjEval_ne_atEdge` (the §10/§12 coordinate-0 geometry).
  exact lemma93_compositionBridge_inner_targetEvalPoints_ne_pointSpec_balanced family
    (lemma95_outerInput family input) externals.outer _ _ _ _ _ _

set_option maxHeartbeats 1000000 in
/-- **The §9.3 composed Def-7.5(5) reconstruct law for the §9.5 construction, from the
§10/§12/§16 distinctness chain.**

Proves the composed reconstruct law on the §9.3 bridge composition via
`lemma161CompositionOutput_det_reconstructLaw_of_rmCode`, supplying:
* `hInnerGL`/`hInnerSurj`: the inner laws exposed by the bridge;
* `hdepth = 2`: `Lemma161CompositionOutput.depth_eq` + outer depth = 1;
* `heq`: the composed target = RM code (`algorithm_targetDomain_eq` +
  `lemma92_innerRMRPR_targetDomain_eq_rmCode`);
* `hdistinct`: the §10→§12→§16 ancestor-point coordinate-`0` distinctness
  (`section16ComposedPointSpec_omegaToLeaf_coord0_ne` applied to
  `lemma95_compositionCore_innerNe_balanced`). -/
theorem lemma95_compositionCore_reconstruct_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95Section96Externals_balanced family input) :
    RMRRTreeReaderReconstructLaw
      (lemma161CompositionOutput_det
        (lemma93_compositionBridge_balanced family (lemma95_outerInput family input)
          externals.outer).composition).algorithm
      (lemma161CompositionOutput_det
        (lemma93_compositionBridge_balanced family (lemma95_outerInput family input)
          externals.outer).composition).outputTree := by
  classical
  set bridge := lemma93_compositionBridge_balanced family (lemma95_outerInput family input)
    externals.outer with hbridge
  set composition := bridge.composition with hcomposition
  -- depth = outer.depth + 1 = 1 + 1 = 2.
  have hdepth : (lemma161CompositionOutput_det composition).algorithm.params.depth = 2 := by
    rw [(lemma161CompositionOutput_det composition).depth_eq, bridge.outer_depth_eq]
  -- The composed target is the §9.2 inner RM code domain.
  let := externals.outer.selected.toInnerRealization.snd.fieldF
  let := externals.outer.selected.toInnerRealization.snd.fintypeF
  let := externals.outer.selected.toInnerRealization.snd.decEqF
  have heq : (lemma161CompositionOutput_det composition).algorithm.targetDomain =
      reedMullerFunctionDomain externals.outer.selected.toInnerRealization.snd.F
        (4 * Nat.clog 2 ((externals.outer.selected.toInnerRealization.fst.tupleArity + 1) *
          externals.outer.selected.toInnerRealization.fst.source.encodingDegree + 1))
        (4 * Nat.clog 2 ((externals.outer.selected.toInnerRealization.fst.tupleArity + 1) *
          externals.outer.selected.toInnerRealization.fst.source.encodingDegree + 1))
        (externals.outer.selected.toInnerRealization.fst.source.decodingDegree /
          ((externals.outer.selected.toInnerRealization.fst.tupleArity + 1) *
            externals.outer.selected.toInnerRealization.fst.source.encodingDegree))
        (by simpa using lemma92_bitBudget_le family externals.outer.selected.toInnerRealization.fst) := by
    rw [(lemma161CompositionOutput_det composition).targetDomain_eq]
    exact section96GeometryInner_targetDomain_eq_rmCode family externals.outer.selected
      externals.outer.ldDataInner
  refine lemma161CompositionOutput_det_reconstructLaw_of_rmCode composition
    (lemma93_compositionBridge_inner_graphLabelEvalLaw_balanced family (lemma95_outerInput family input)
      externals.outer)
    (lemma93_compositionBridge_inner_leafProjSurj_balanced family (lemma95_outerInput family input)
      externals.outer)
    (hdd' := by simpa using lemma92_bitBudget_le family externals.outer.selected.toInnerRealization.fst)
    (h1d' := ?h1d') hdepth heq ?hdistinct
  case h1d' =>
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.succ_pos _)
      externals.outer.selected.toInnerRealization.fst.source.encodingDegree_pos)]
    simpa using externals.outer.selected.toInnerRealization.fst.encodingDegree_gap
  case hdistinct =>
    intro tuple a ξ
    obtain ⟨i_out, xi_in⟩ := ξ
    have hdepth2 :
        (section16ComposedAlgorithm (Section16CompositionInput.ofLemma161 composition)
          (Section16Geometry.ofInput (Section16CompositionInput.ofLemma161 composition))).params.depth
          = 2 := hdepth
    -- `section16ComposedPointSpec_omegaToLeaf_coord0_ne` gives the composed prefix(⟨0⟩)/final(⟨1⟩)
    -- ancestor-point distinctness, given the §9.2-inner point `≠` `hInnerNe` (supplied below).
    have hHOP2 :=
      section16ComposedPointSpec_omegaToLeaf_coord0_ne
        (Section16CompositionInput.ofLemma161 composition)
        (Section16Geometry.ofInput (Section16CompositionInput.ofLemma161 composition))
        tuple a i_out xi_in
        ⟨0, by rw [hdepth2]; exact Nat.zero_lt_two⟩
        ⟨1, by rw [hdepth2]; exact Nat.one_lt_two⟩
        bridge.outer_depth_eq rfl rfl
        (lemma95_compositionCore_innerNe_balanced family input externals tuple a i_out xi_in)
    -- Lift the full-point `≠` through the injective `pointEquivOfEq heq` and extract a coordinate.
    refine (Function.ne_iff).mp ((FunctionDomain.pointEquivOfEq heq).injective.ne ?_)
    exact hHOP2

/--
**The §18 composition core data for the §9.5 construction, from the §9.3 bridge.**

Builds the `Lemma95R2CompositionCoreData` over the §9.3 outer output `outerOutput` and the §9.4
inner output `innerData.innerOutput`:

* `outerTree` + its four Def-7.5 laws are the §9.3 *composed* RM-RR reader carried on
  the §16 bridge object `bridge.composed = lemma161CompositionOutput_det composition`.  The
  `houterOutput` parameter (`rfl` at the call site) identifies `outerOutput` with
  `lemma93_output_ofBridge bridge`, whose `.algorithm = bridge.composed.algorithm` (`rfl`), so a
  reader over `bridge.composed.algorithm` transports to `outerOutput.algorithm`.  The
  `lemma161CompositionOutput_det_omegaToLeafSurj` law needs no hypotheses; the other three laws
  (`graphLabelEval`/`reconstruct`/`leafProjSurj`) come from the §9.2 inner laws exposed by the
  bridge and from the §10/§12/§16 distinctness and path-interpolation chain.

* `outer_depth_lt_decoding` and the four `Lemma161DeltaMin`-style smallness inequalities are the
  §9.6 Corollary-17 field-largeness conditions (`Lemma95CompositionCoreExternals`), passed through
  directly.
-/
noncomputable def lemma95_compositionCore_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        (lemma95_outerInput family input).input)
    (externals : Lemma95Section96Externals_balanced family input)
    (houterOutput :
      outerOutput =
        lemma93_output_ofBridge
          (lemma93_compositionBridge_balanced family (lemma95_outerInput family input) externals.outer))
    (innerData : Lemma95InnerInputData family input outerOutput)
    (coreExternals :
      Lemma95CompositionCoreExternals outerOutput innerData.innerOutput) :
    Lemma95R2CompositionCoreData outerOutput innerData.innerOutput := by
  subst houterOutput
  exact
    { outerTree :=
        (lemma93_compositionBridge_balanced family (lemma95_outerInput family input)
            externals.outer).composed.outputTree
      outerTree_graphLabelEval :=
        -- The §9.3 composed Def-7.5(1) graph-label eval law, from the §9.2 inner law exposed
        -- through the bridge (`lemma93_compositionBridge_inner_graphLabelEvalLaw_balanced`).
        lemma161CompositionOutput_det_graphLabelEvalLaw
          (lemma93_compositionBridge_balanced family (lemma95_outerInput family input)
            externals.outer).composition
          (lemma93_compositionBridge_inner_graphLabelEvalLaw_balanced family
            (lemma95_outerInput family input) externals.outer)
      outerTree_reconstruct :=
        -- The §9.3 composed Def-7.5(5) reconstruct law, via
        -- the §10→§12→§16 distinctness chain (`lemma95_compositionCore_reconstruct_balanced`).
        lemma95_compositionCore_reconstruct_balanced family input externals
      outerTree_leafProjSurj :=
        -- The §9.3 composed Def-7.5(3) leaf-projection surjectivity, from the §9.2 inner law
        -- exposed through the bridge (`lemma93_compositionBridge_inner_leafProjSurj_balanced`).
        lemma161CompositionOutput_det_leafProjSurjective
          (lemma93_compositionBridge_balanced family (lemma95_outerInput family input)
            externals.outer).composition
          (lemma93_compositionBridge_inner_leafProjSurj_balanced family
            (lemma95_outerInput family input) externals.outer)
      outerTree_omegaToLeafSurj :=
        lemma161CompositionOutput_det_omegaToLeafSurj
          (lemma93_compositionBridge_balanced family (lemma95_outerInput family input)
            externals.outer).composition
      outer_depth_lt_decoding := coreExternals.outer_depth_lt_decoding
      inner_deltaMin_small := coreExternals.inner_deltaMin_small
      inner_code_small := coreExternals.inner_code_small }

/-- **§9.3-bridge proof of `houterTargetDomain_eq`.**

For the concrete §9.5 outer output `lemma95_outerOutput_balanced family input externals`
(`= lemma93_output_ofBridge (lemma93_compositionBridge_balanced family
(lemma95_outerInput family input) externals.outer)`), the §18-composition outer target domain is
the two-degree Reed-Muller code domain over `input.realization.F`, with dimension
`outer.target.dimension`, encoding degree `inner.source.rm.encodingDegree` and decoding degree
`inner.source.rm.decodingDegree`.

The chain `outer.targetDomain = outerOutput.algorithm.targetDomain = bridge.composed.targetDomain
= bridge.composition.inner.targetDomain = section96GeometryInner.targetDomain = RM(F_sel, 4b, 4b,
d'/((k+1)d))` (§9.2 `lemma92_innerRMRPR_targetDomain_eq_rmCode`) determines the LHS.

The remaining identity `RM(F_sel, …) = RM(input.realization.F, target.encodingDegree, …)` follows
from:
* **degree identities of the §9.2 target**: `target.encodingDegree = 4b` /
  `target.decodingDegree = d'/((k+1)d)` (`section96RunInnerProducer_target_{encodingDegree,
  decodingDegree}`; `outerOutput.algorithm.target` is the `section96RunInnerProducer` target by
  `rfl`), so the two RM profiles coincide except for the field tower;
* **§9.6 field-tower coherence**: `externals.selected_F_eq` + the three instance `HEq`s
  equate `F_sel = externals.outer.selected.toInnerRealization.snd.F` with `input.realization.F`
  (the §9.6 Corollary-17 joint instantiation; analogue of `selected_source_eq`), fed through
  `reedMullerFunctionDomain_congr_field`.
This is the outer-side analogue of the shared tower used for the inner `hInnerSourceDomain`
(`lemma95_r2_innerSourceDomain_eq_inputCode_balanced`). The field-tower coherence is a §9.6
parameter choice, carried on `Lemma95Section96Externals_balanced`. -/
theorem lemma95_r2_outerTargetDomain_eq_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95Section96Externals_balanced family input)
    (innerData :
      Lemma95InnerInputData family input (lemma95_outerOutput_balanced family input externals))
    (compositionCore :
      Lemma95R2CompositionCoreData (lemma95_outerOutput_balanced family input externals)
        innerData.innerOutput) :
    (lemma95_composition family input (lemma95_outerOutput_balanced family input externals) innerData
        compositionCore).outer.targetDomain =
      @reedMullerFunctionDomain input.realization.F input.realization.fieldF
        input.realization.fintypeF input.realization.decEqF
        (lemma95_composition family input (lemma95_outerOutput_balanced family input externals) innerData
          compositionCore).outer.target.dimension
        (lemma95_composition family input (lemma95_outerOutput_balanced family input externals) innerData
          compositionCore).inner.source.rm.encodingDegree
        (lemma95_composition family input (lemma95_outerOutput_balanced family input externals) innerData
          compositionCore).inner.source.rm.decodingDegree
        (lemma95_composition family input (lemma95_outerOutput_balanced family input externals) innerData
          compositionCore).inner.source.rm.encodingDegree_le_decodingDegree := by
  rw [(lemma95_composition family input (lemma95_outerOutput_balanced family input externals) innerData
        compositionCore).inner_source_rm_eq, lemma95_composition_outer_eq,
    (lemma95_outerOutput_balanced family input externals).target_dimension_eq_encodingDegree]
  show (lemma93_output_ofBridge (lemma93_compositionBridge_balanced family (lemma95_outerInput family input)
        externals.outer)).algorithm.targetDomain = _
  rw [lemma93_output_ofBridge_algorithm_eq,
    (lemma93_compositionBridge_balanced family (lemma95_outerInput family input)
      externals.outer).algorithm_targetDomain_eq]
  rw [show (lemma93_compositionBridge_balanced family (lemma95_outerInput family input)
        externals.outer).composition.inner =
      section96GeometryInner family externals.outer.selected externals.outer.ldDataInner from rfl]
  rw [section96GeometryInner_targetDomain_eq_rmCode]
  -- Goal now: `RM(F_sel, 4b, 4b, d'/((k+1)d)) = RM(input.realization.F, target.encodingDegree,
  -- target.encodingDegree, target.decodingDegree)`.  The RHS degrees are the §9.2 target
  -- values (`outerOutput.algorithm.target = inner producer .target` by `rfl`), and only the
  -- field tower differs (the §9.6 field-tower coherence).  Handle both at once
  -- via `reedMullerFunctionDomain_congr_field` (the degree slots are passed as equalities; an
  -- in-place `rw` on the degrees is blocked by the dependent `hdd'` proof argument).
  have hEnc :
      4 * Nat.clog 2 ((externals.outer.selected.toInnerRealization.fst.tupleArity + 1) *
          externals.outer.selected.toInnerRealization.fst.source.encodingDegree + 1) =
        (lemma95_outerOutput_balanced family input externals).algorithm.target.encodingDegree :=
    (section96RunInnerProducer_target_encodingDegree family externals.outer.selected
      externals.outer.ldDataInner).symm
  have hDec :
      externals.outer.selected.toInnerRealization.fst.source.decodingDegree /
          ((externals.outer.selected.toInnerRealization.fst.tupleArity + 1) *
            externals.outer.selected.toInnerRealization.fst.source.encodingDegree) =
        (lemma95_outerOutput_balanced family input externals).algorithm.target.decodingDegree :=
    (section96RunInnerProducer_target_decodingDegree family externals.outer.selected
      externals.outer.ldDataInner).symm
  exact reedMullerFunctionDomain_congr_field
    externals.outer.selected.toInnerRealization.snd.fieldF
    externals.outer.selected.toInnerRealization.snd.fintypeF
    externals.outer.selected.toInnerRealization.snd.decEqF
    input.realization.fieldF input.realization.fintypeF input.realization.decEqF
    externals.selected_F_eq externals.selected_fieldF_heq externals.selected_fintypeF_heq
    externals.selected_decEqF_heq hEnc hEnc hDec _ _
/-- `logNatSize M ≥ 1/4` for every `M` (it is `log (max M 2) ≥ log 2 > 1/4`, using the mathlib
numeric bound `Real.log_two_gt_d9`).  Used to turn the §9.6 `innerDecoding_condition` Real bound
`d' ≥ 12·M·logNatSize M` into the integer floor `3·M ≤ d'`. -/
theorem quarter_le_logNatSize (M : ℕ) : (1 : ℝ) / 4 ≤ PCP.logNatSize M := by
  unfold PCP.logNatSize
  have hMle : (2 : ℝ) ≤ ((Nat.max M 2 : ℕ) : ℝ) := by
    have : (2 : ℕ) ≤ Nat.max M 2 := le_max_right _ _
    exact_mod_cast this
  calc (1 : ℝ) / 4 ≤ Real.log 2 := by
        have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
    _ ≤ Real.log ((Nat.max M 2 : ℕ) : ℝ) := Real.log_le_log (by norm_num) hMle

/-- From the §9.6 selector's `innerDecoding_condition` (`d' ≥ 12·M·logNatSize M` with `M` the
inner `(j+1)·d` product) the integer floor `3·M ≤ d'` holds, because `12·logNatSize M ≥ 12·(1/4)
= 3`.  This is the §9.6 Corollary-17 "`d'` chosen large" floor in the form needed for
`2 < d'/M`. -/
theorem section96_three_mul_le_of_innerDecoding
    (M d' : ℕ) (h : (d' : ℝ) ≥ (12 : ℝ) * (M : ℝ) * PCP.logNatSize M) :
    3 * M ≤ d' := by
  have hquarter := quarter_le_logNatSize M
  have hMnn : (0 : ℝ) ≤ (M : ℝ) := by positivity
  have hkey : (3 * M : ℝ) ≤ (d' : ℝ) := by
    have h12 : (12 : ℝ) * (M : ℝ) * (1 / 4) ≤ (12 : ℝ) * (M : ℝ) * PCP.logNatSize M := by
      apply mul_le_mul_of_nonneg_left hquarter (by positivity)
    have : (3 * M : ℝ) = (12 : ℝ) * (M : ℝ) * (1 / 4) := by ring
    rw [this]; linarith
  have : ((3 * M : ℕ) : ℝ) ≤ ((d' : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

/-- `2 < d'/M` (Nat floor division) whenever `3·M ≤ d'` and `0 < M`. -/
theorem two_lt_div_of_three_mul_le (M d' : ℕ) (hM : 0 < M) (h : 3 * M ≤ d') :
    2 < d' / M := by
  have : 3 ≤ d' / M := (Nat.le_div_iff_mul_le hM).mpr (by omega)
  omega


/-- **§9.6 Corollary-17 condition `outer_depth_lt_decoding`.**
The §16-composed §9.3 output's target decoding degree `d' = d'_in/((j+1)·d_in)` exceeds the
constant composed depth `2`.  The §9.2 inner target decoding degree is
`d'_in/((j+1)·d_in)` (`section96RunInnerProducer_target_decodingDegree`), and the selector's
`innerDecoding_condition` gives `d'_in ≥ 12·M·logNatSize M ≥ 3·M` with `M = (j+1)·d_in`
(`section96_three_mul_le_of_innerDecoding`), hence `2 < d'_in/M = d'`. -/
theorem lemma95_outerOutput_balanced_two_lt_target_decodingDegree
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95Section96Externals_balanced family input) :
    2 < (lemma95_outerOutput_balanced family input externals).algorithm.target.decodingDegree := by
  set sel := externals.outer.selected with hsel
  have hDec :
      (lemma95_outerOutput_balanced family input externals).algorithm.target.decodingDegree =
        sel.toInnerRealization.fst.source.decodingDegree /
          ((sel.toInnerRealization.fst.tupleArity + 1) *
            sel.toInnerRealization.fst.source.encodingDegree) :=
    section96RunInnerProducer_target_decodingDegree family sel externals.outer.ldDataInner
  rw [hDec]
  set M : ℕ := (sel.toInnerRealization.fst.tupleArity + 1) *
      sel.toInnerRealization.fst.source.encodingDegree with hM
  have hMpos : 0 < M := by
    rw [hM]
    have hd : 0 < sel.toInnerRealization.fst.source.encodingDegree :=
      sel.toInnerRealization.fst.source.encodingDegree_pos
    positivity
  have hcond := sel.innerDecoding_condition
  have hfloor : 3 * M ≤ sel.toInnerRealization.fst.source.decodingDegree := by
    apply section96_three_mul_le_of_innerDecoding M
    have hcast : (12 : ℝ) = ((12 : ℕ) : ℝ) := by norm_num
    rw [hcast]
    exact hcond
  exact two_lt_div_of_three_mul_le M _ hMpos hfloor

/-- **The §9.4 inner reader's source domain (field 3) is the two-degree RM ⋄ Had code domain over
the shared `input.realization` field tower.**

For the §9.4 inner data built over the shared tower (`lemma95_innerData_balanced`), the §18
composition's inner graph source domain (`composition.inner.sourceDomain`) is
`codeInnerDomWithDegree2` over `input.realization.F`/`.L`/`.vecOf` (transported by `Fin.cast`
along `inner_extensionDegree_eq`), exactly the type of the `hInnerSourceDomain` parameter of
`lemma95_r2Realization`.

Path: `composition.inner = innerData.innerOutput.algorithm` (`lemma95_composition_inner_eq`);
`innerOutput.sourceDomain_eq : algorithm.sourceDomain = innerInput.sourceDomain`; and
`lemma95_innerInput_balanced.sourceDomain` is `codeInnerDomWithDegree2` over the shared tower by
construction.  The `τ`-index `Fin.cast` reconciliation is the §15 reindexing fact
`codeInnerDomWithDegree2_cast_tau` (`(lemma95_innerSource …).extensionDegree =
input.input.source.extensionDegree` definitionally; the cast matches the
`composition.inner.source.extensionDegree`-indexed RHS). -/
theorem lemma95_r2_innerSourceDomain_eq_inputCode_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        (lemma95_outerInput family input).input)
    (externals : Lemma95Section96Externals_balanced family input)
    (houterOutput :
      outerOutput =
        lemma93_output_ofBridge
          (lemma93_compositionBridge_balanced family (lemma95_outerInput family input) externals.outer))
    (compositionCore :
      Lemma95R2CompositionCoreData outerOutput
        (lemma95_innerData_balanced family input outerOutput externals houterOutput).innerOutput) :
    (lemma95_composition family input outerOutput
        (lemma95_innerData_balanced family input outerOutput externals houterOutput) compositionCore).inner.sourceDomain =
      @ConcreteInnerRMHad.codeInnerDomWithDegree2 input.realization.F input.realization.L
        input.realization.fieldF input.realization.fintypeF input.realization.decEqF
        input.realization.fieldL input.realization.fintypeL input.realization.decEqL
        (lemma95_composition family input outerOutput
          (lemma95_innerData_balanced family input outerOutput externals houterOutput) compositionCore).inner.source.extensionDegree
        (lemma95_composition family input outerOutput
          (lemma95_innerData_balanced family input outerOutput externals houterOutput) compositionCore).inner.source.rm.encodingDegree
        (lemma95_composition family input outerOutput
          (lemma95_innerData_balanced family input outerOutput externals houterOutput) compositionCore).inner.source.rm.decodingDegree
        (lemma95_composition family input outerOutput
          (lemma95_innerData_balanced family input outerOutput externals houterOutput) compositionCore).outer.target.dimension
        (lemma95_composition family input outerOutput
          (lemma95_innerData_balanced family input outerOutput externals houterOutput) compositionCore).inner.source.rm.encodingDegree_le_decodingDegree
        (fun x i =>
          input.realization.vecOf x
            (Fin.cast
              ((lemma95_composition family input outerOutput
                (lemma95_innerData_balanced family input outerOutput externals houterOutput) compositionCore).inner_extensionDegree_eq) i)) := by
  let := input.realization.fieldF
  let := input.realization.fieldL
  let := input.realization.fintypeF
  let := input.realization.fintypeL
  let := input.realization.decEqF
  let := input.realization.decEqL
  -- Rewrite only the LHS source domain to the inner-input source domain, avoiding a global
  -- `composition.inner` rewrite (which would corrupt the RHS `inner_extensionDegree_eq` cast).
  have key :
      (lemma95_composition family input outerOutput
          (lemma95_innerData_balanced family input outerOutput externals houterOutput) compositionCore).inner.sourceDomain =
        (lemma95_innerData_balanced family input outerOutput externals houterOutput).innerInput.sourceDomain := by
    have h1 :
        (lemma95_composition family input outerOutput
            (lemma95_innerData_balanced family input outerOutput externals houterOutput) compositionCore).inner =
          (lemma95_innerData_balanced family input outerOutput externals houterOutput).innerOutput.algorithm :=
      lemma95_composition_inner_eq
        (lemma95_innerData_balanced family input outerOutput externals houterOutput) compositionCore
    rw [h1]
    exact (lemma95_innerData_balanced family input outerOutput externals houterOutput).innerOutput.sourceDomain_eq
  rw [key]
  -- Normalize both the LHS and the RHS to `codeInnerDomWithDegree2` over the `outerOutput`-target
  -- `d`/`d'`/`w` (= `(lemma95_innerSource …).rm.*` by `rfl`).  `key` already turned the LHS into
  -- `innerInput.sourceDomain`, which is by construction this `codeInnerDomWithDegree2` (over
  -- `input.realization.vecOf`, `τ := (lemma95_innerSource …).extensionDegree`).  The RHS uses the
  -- opaque `composition.inner.source.rm.*`/`composition.outer.target.*` (after the §9.4
  -- construction); rewrite them to `outerOutput.algorithm.target.*` via
  -- `inner_source_rm_eq`/`composition_outer_eq` so the
  -- two `codeInnerDomWithDegree2`s share `d`/`d'`/`w` and only the `τ`-cast differs.
  rw [(lemma95_composition family input outerOutput
        (lemma95_innerData_balanced family input outerOutput externals houterOutput) compositionCore).inner_source_rm_eq,
    lemma95_composition_outer_eq]
  -- `innerInput.sourceDomain` is by construction the `codeInnerDomWithDegree2` over the shared
  -- tower; expose this explicit form so the cast-`τ` reindexing
  -- `codeInnerDomWithDegree2_cast_tau` applies.
  have hlhs :
      (lemma95_innerData_balanced family input outerOutput externals houterOutput).innerInput.sourceDomain =
        ConcreteInnerRMHad.codeInnerDomWithDegree2
          (F := input.realization.F) (L := input.realization.L)
          (τ := (lemma95_innerSource family input outerOutput).extensionDegree)
          outerOutput.algorithm.target.encodingDegree
          outerOutput.algorithm.target.decodingDegree
          outerOutput.algorithm.target.dimension
          outerOutput.algorithm.target.encodingDegree_le_decodingDegree
          input.realization.vecOf := rfl
  rw [hlhs]
  -- The `τ`-cast to the `composition.inner.source.extensionDegree`-indexed RHS is the §15
  -- reindexing fact; `(lemma95_innerSource …).extensionDegree = input.input.source.extensionDegree`
  -- definitionally, so the cast bridges the two `τ` forms.
  exact codeInnerDomWithDegree2_cast_tau
    (F := input.realization.F) (L := input.realization.L)
    (g := input.realization.vecOf)
    ((lemma95_composition family input outerOutput
      (lemma95_innerData_balanced family input outerOutput externals houterOutput) compositionCore).inner_extensionDegree_eq)
    _ _ _ _

/-- **§9.5 outer-tree value transport = canonical RM-`F`-identity (gives `houterValueEquiv`).**

For the concrete §9.5 composition core `lemma95_compositionCore_balanced family input outerOutput
externals houterOutput innerData coreExternals` (whose `outerTree = bridge.composed.outputTree`),
the §18 composition's `outerTree.valueEquiv`, applied to the canonical `F`-transport of any `z`
from the RM target domain, equals the canonical `F`-transport of `z` into the RM source domain.

This is the `houterValueEquiv` parameter of `lemma95_r2Realization`, proved for the concrete
composition.  The proof reduces `outerTree.valueEquiv` (by `rfl` through
`compositionCore.outerTree = bridge.composed.outputTree = section16ComposedTreeReader.valueEquiv =
geom.targetValueEquiv = section96GeometryExtractionData_of … targetValueEquiv`) to the 3-fold §16
composite `inner.targetEvalValueEquiv ≫ innerValueEquiv ≫ outerTree₉₁.valueEquiv`, each factor a
pure `F`-transport (`section96GeometryExtractionData_of_targetValueEquiv_apply_heq`), so the whole
map is `HEq`-identity; combined with the two `valueEquivOfEq` transports this gives the claimed
equality (`eq_of_heq` on a chain of pure-`F`-transport `HEq`s). -/
theorem lemma95_r2_outerValueEquiv_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        (lemma95_outerInput family input).input)
    (externals : Lemma95Section96Externals_balanced family input)
    (houterOutput :
      outerOutput =
        lemma93_output_ofBridge
          (lemma93_compositionBridge_balanced family (lemma95_outerInput family input) externals.outer))
    (innerData : Lemma95InnerInputData family input outerOutput)
    (coreExternals :
      Lemma95CompositionCoreExternals outerOutput innerData.innerOutput)
    (houterTargetDomain_eq :
      (lemma95_composition family input outerOutput innerData
        (lemma95_compositionCore_balanced family input outerOutput externals houterOutput innerData
          coreExternals)).outer.targetDomain =
        @reedMullerFunctionDomain input.realization.F input.realization.fieldF
          input.realization.fintypeF input.realization.decEqF
          (lemma95_composition family input outerOutput innerData
            (lemma95_compositionCore_balanced family input outerOutput externals houterOutput innerData
              coreExternals)).outer.target.dimension
          (lemma95_composition family input outerOutput innerData
            (lemma95_compositionCore_balanced family input outerOutput externals houterOutput innerData
              coreExternals)).inner.source.rm.encodingDegree
          (lemma95_composition family input outerOutput innerData
            (lemma95_compositionCore_balanced family input outerOutput externals houterOutput innerData
              coreExternals)).inner.source.rm.decodingDegree
          (lemma95_composition family input outerOutput innerData
            (lemma95_compositionCore_balanced family input outerOutput externals houterOutput innerData
              coreExternals)).inner.source.rm.encodingDegree_le_decodingDegree) :
    ∀ z : input.realization.F,
      (lemma95_composition family input outerOutput innerData
        (lemma95_compositionCore_balanced family input outerOutput externals houterOutput innerData
          coreExternals)).outerTree.valueEquiv
          ((FunctionDomain.valueEquivOfEq houterTargetDomain_eq).symm z) =
        (FunctionDomain.valueEquivOfEq
          (lemma95_r2_outerSourceDomain_eq family input outerOutput innerData
            (lemma95_compositionCore_balanced family input outerOutput externals houterOutput innerData
              coreExternals))).symm z := by
  -- Substitute the §9.3 bridge output for `outerOutput`, so the §18-composition outer becomes
  -- definitionally `bridge.composed.algorithm` and the `outerTree.valueEquiv` domain reduces to the
  -- §16 inner target value carrier — making the §16/§10 value-geometry HEq-identity apply directly.
  subst houterOutput
  intro z
  apply eq_of_heq
  -- `LHS ≍ z` (the §16/§10 value-geometry HEq-identity) and `z ≍ RHS` (`valueEquivOfEq` transport).
  refine HEq.trans
    (section96GeometryExtractionData_of_targetValueEquiv_apply_heq_balanced family
      externals.outer.selected externals.outer.balancedData externals.outer.ldDataInner
      ((FunctionDomain.valueEquivOfEq houterTargetDomain_eq).symm z)) ?_
  -- Now `(valueEquivOfEq houterTargetDomain_eq).symm z ≍ (valueEquivOfEq …).symm z`: both are
  -- pure `F`-transports of `z`.
  refine (valueEquivOfEq_symm_apply_heq houterTargetDomain_eq z).trans (HEq.symm ?_)
  exact valueEquivOfEq_symm_apply_heq
    (lemma95_r2_outerSourceDomain_eq family input _ innerData
      (lemma95_compositionCore_balanced family input _ externals rfl innerData coreExternals)) z


/--
**External inputs of the §9.5 R2 construction (the §9.6 Corollary-17 / Theorem-18 parameter
choices; analogue of the §9.3 `Lemma93Section96Externals`).**

Bundles the three external inputs of the §9.5 R2 construction, all of the §9.6 field-largeness /
Theorem-18 kind:
* `section96`: the §9.3 outer externals plus the §9.4/§11 Hadamard-direction largeness
  (`Lemma95Section96Externals_balanced`, which also carries the §9.6 outer field-tower coherence
  `selected_F_eq`);
* `coreExternals`: the §9.6 Corollary-17 composed `δ_min`/depth/inner-code smallness budget
  (`Lemma95CompositionCoreExternals`), over the derived §9.3/§9.4 outputs;
* `hDeltaMin`: the `|𝕃|`-large Hadamard tree-path threshold
  (`2·(1/|𝕃|)^{1/2^depth} ≤ section18InnerThreshold'`), of the same `|𝕃|`-large kind.

Each is a §9.6/Theorem-18 parameter choice, as `Lemma93Section96Externals` is for §9.3.  The
realization parameters `houterTargetDomain_eq`/`hInnerSourceDomain`/`houterValueEquiv` are not
carried here; they are proved (`lemma95_r2_outerTargetDomain_eq_balanced`/
`lemma95_r2_innerSourceDomain_eq_inputCode_balanced`/`lemma95_r2_outerValueEquiv_balanced`). -/
structure Lemma95R2Externals_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ) where
  section96 : Lemma95Section96Externals_balanced family input
  coreExternals :
    Lemma95CompositionCoreExternals (lemma95_outerOutput_balanced family input section96)
      (lemma95_innerData_balanced family input (lemma95_outerOutput_balanced family input section96) section96
        rfl).innerOutput
  hDeltaMin :
    2 * Real.rpow (1 / ((@Fintype.card input.realization.L input.realization.fintypeL : ℕ) : ℝ))
        (1 / ((2 ^ (lemma95_composition family input (lemma95_outerOutput_balanced family input section96)
          (lemma95_innerData_balanced family input (lemma95_outerOutput_balanced family input section96) section96 rfl)
          (lemma95_compositionCore_balanced family input (lemma95_outerOutput_balanced family input section96)
            section96 rfl
            (lemma95_innerData_balanced family input (lemma95_outerOutput_balanced family input section96) section96 rfl)
            coreExternals)).outer.params.depth : ℕ) : ℝ))
      ≤ section18InnerThreshold'
          (lemma95_composition family input (lemma95_outerOutput_balanced family input section96)
            (lemma95_innerData_balanced family input (lemma95_outerOutput_balanced family input section96) section96 rfl)
            (lemma95_compositionCore_balanced family input (lemma95_outerOutput_balanced family input section96)
              section96 rfl
              (lemma95_innerData_balanced family input (lemma95_outerOutput_balanced family input section96) section96 rfl)
              coreExternals))
          (section18ComposedQuality
            (lemma95_composition family input (lemma95_outerOutput_balanced family input section96)
              (lemma95_innerData_balanced family input (lemma95_outerOutput_balanced family input section96) section96 rfl)
              (lemma95_compositionCore_balanced family input (lemma95_outerOutput_balanced family input section96)
                section96 rfl
                (lemma95_innerData_balanced family input (lemma95_outerOutput_balanced family input section96) section96 rfl)
                coreExternals))).deltaMin

/--
**R2 construction for Lemma 9.5.**

The construction theorem for the RM ⋄ Had side of Lemma 9.5. For a realized §9.5 input (plus
the §9.6/Theorem-18 externals bundle `Lemma95R2Externals_balanced`) it produces the §9.3
outer RM-RR output (`lemma95_outerOutput_balanced`), the §9.4 inner right-regular
RM ⋄ Had-LR data (`lemma95_innerData_balanced`), the exact §18 composition core
(`lemma95_compositionCore_balanced`), the RM-Hadamard code-domain realization
(`lemma95_r2Realization`), the `Section18Geometry` codeword maps, and the per-tuple
`Section18Section9` read map / outer-target σ-reconstruction (both via the concrete builder
`Lemma95R2ProducerData.ofConcreteRMHadCodewords`).

The only hypothesis beyond `family`/`input` is the
`externals : Lemma95R2Externals_balanced family input` bundle: the §9.6 Corollary-17
field-largeness / field-tower coherence, composed-`δ_min` and `|𝕃|`-large Hadamard-threshold
choices (analogue of the §9.3 `Lemma93Section96Externals`). The four `lemma95_r2Realization`
realization parameters are proved internally: `houterTargetDomain_eq` by
`lemma95_r2_outerTargetDomain_eq_balanced`, `hInnerSourceDomain` by
`lemma95_r2_innerSourceDomain_eq_inputCode_balanced`, `houterValueEquiv` by
`lemma95_r2_outerValueEquiv_balanced`, and the `|𝕃|`-large `hDeltaMin` by `externals.hDeltaMin`. -/
theorem lemma95_r2ProducerData_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    Nonempty (Lemma95R2ProducerData family input) := by
  -- Build the §9.3 outer output (`lemma95_outerOutput_balanced`), the
  -- §9.4 inner data (`lemma95_innerData_balanced`), the exact §18 composition core
  -- (`lemma95_compositionCore_balanced`), and the RM-Hadamard code-domain realization
  -- (`lemma95_r2Realization`, whose four parameters are supplied here: the three geometry
  -- parameters by the §9.3/§9.4 lemmas, the `|𝕃|`-large `δ_min` by the external), then pass the
  -- realization to the concrete §18 geometry builder `ofConcreteRMHadCodewords` (which constructs
  -- `Section18Geometry` + per-tuple `Section18Section9` from the RM-Hadamard codewords).
  let section96 := externals.section96
  let outerInput := lemma95_outerInput family input
  let outerOutput := lemma95_outerOutput_balanced family input section96
  let innerData := lemma95_innerData_balanced family input outerOutput section96 rfl
  let compositionCore :=
    lemma95_compositionCore_balanced family input outerOutput section96 rfl innerData externals.coreExternals
  -- The three proved realization parameters.
  have houterTargetDomain_eq :=
    lemma95_r2_outerTargetDomain_eq_balanced family input section96 innerData compositionCore
  have hInnerSourceDomain :=
    lemma95_r2_innerSourceDomain_eq_inputCode_balanced family input outerOutput section96 rfl compositionCore
  have houterValueEquiv :=
    lemma95_r2_outerValueEquiv_balanced family input outerOutput section96 rfl innerData
      externals.coreExternals houterTargetDomain_eq
  -- The RM-Hadamard code-domain realization over the exact §18 composition.
  let realization :=
    lemma95_r2Realization family input outerOutput innerData compositionCore
      houterTargetDomain_eq hInnerSourceDomain externals.hDeltaMin houterValueEquiv
  -- Assemble the datum via the concrete §18 geometry builder. `lemma95_composition`
  -- is `compositionCore.toComposition (outer_source_eq := rfl) (inner_source_rm_eq :=
  -- innerData.inner_source_rm_eq) …` by definition, so the realization sits over exactly the
  -- composition `ofConcreteRMHadCodewords` builds from the same alignment equalities.
  exact ⟨Lemma95R2ProducerData.ofConcreteRMHadCodewords family input outerInput outerOutput
    innerData.innerInput innerData.innerRealization innerData.innerOutput
    rfl rfl rfl rfl rfl rfl
    innerData.inner_source_rm_eq innerData.inner_subfield_eq innerData.inner_extensionDegree_eq
    innerData.tupleArity_eq innerData.tupleCount_eq compositionCore realization⟩

/-- **Concrete (non-`Nonempty`) balanced §9.5 R2 construction.**

The same assembly as `lemma95_r2ProducerData_balanced`, but returning the datum
*transparently* (a `def`, not behind a `Nonempty.some` `Classical.choice`).  This lets the
`δ_min`-exponent accessors apply to `.innerOutput`/`.outerOutput`: because
`ofConcreteRMHadCodewords` (→ `ofGeometryCore` → `ofCore`) sets the `innerOutput`/`outerOutput`
structure fields directly to the supplied `innerData.innerOutput` (= the §9.4
`lemma94_profiled_faithful_for` output) and `outerOutput` (= the §9.3
`lemma95_outerOutput_balanced`), the projections reduce by `rfl` to the concrete §9.4/§9.3
outputs. -/
noncomputable def lemma95_r2ProducerData_balanced_def
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    Lemma95R2ProducerData family input :=
  let section96 := externals.section96
  let outerInput := lemma95_outerInput family input
  let outerOutput := lemma95_outerOutput_balanced family input section96
  let innerData := lemma95_innerData_balanced family input outerOutput section96 rfl
  let compositionCore :=
    lemma95_compositionCore_balanced family input outerOutput section96 rfl innerData externals.coreExternals
  let realization :=
    lemma95_r2Realization family input outerOutput innerData compositionCore
      (lemma95_r2_outerTargetDomain_eq_balanced family input section96 innerData compositionCore)
      (lemma95_r2_innerSourceDomain_eq_inputCode_balanced family input outerOutput section96 rfl compositionCore)
      externals.hDeltaMin
      (lemma95_r2_outerValueEquiv_balanced family input outerOutput section96 rfl innerData
        externals.coreExternals
        (lemma95_r2_outerTargetDomain_eq_balanced family input section96 innerData compositionCore))
  Lemma95R2ProducerData.ofConcreteRMHadCodewords family input outerInput outerOutput
    innerData.innerInput innerData.innerRealization innerData.innerOutput
    rfl rfl rfl rfl rfl rfl
    innerData.inner_source_rm_eq innerData.inner_subfield_eq innerData.inner_extensionDegree_eq
    innerData.tupleArity_eq innerData.tupleCount_eq compositionCore realization

/-- The concrete balanced R2 construction's `innerOutput` is the §9.4
`lemma95_innerData_balanced.innerOutput` (set directly by `ofCore`), by `rfl`. -/
theorem lemma95_r2ProducerData_balanced_def_innerOutput
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (lemma95_r2ProducerData_balanced_def family input externals).innerOutput =
      (lemma95_innerData_balanced family input
        (lemma95_outerOutput_balanced family input externals.section96)
        externals.section96 rfl).innerOutput :=
  rfl

/-- The concrete balanced R2 construction's `outerOutput` is the §9.3
`lemma95_outerOutput_balanced` (set directly by `ofCore`), by `rfl`. -/
theorem lemma95_r2ProducerData_balanced_def_outerOutput
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (lemma95_r2ProducerData_balanced_def family input externals).outerOutput =
      lemma95_outerOutput_balanced family input externals.section96 :=
  rfl

/-- The concrete balanced R2 geometry takes its uniform inner soundness constant from the
§9.4 inner output. -/
theorem lemma95_r2ProducerData_balanced_def_geometry_innerSoundnessConstant_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (lemma95_r2ProducerData_balanced_def family input externals).geometry.innerSoundnessConstant =
      (lemma95_r2ProducerData_balanced_def family input externals).innerOutput.algorithm.soundnessConstant :=
  rfl

/-- The concrete balanced R2 geometry's inner soundness constant is bounded by the §9.4
RM-Hadamard constant `12`. -/
theorem lemma95_r2ProducerData_balanced_def_geometry_innerSoundnessConstant_le_twelve
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (lemma95_r2ProducerData_balanced_def family input externals).geometry.innerSoundnessConstant
      ≤ 12 := by
  rw [lemma95_r2ProducerData_balanced_def_geometry_innerSoundnessConstant_eq,
    lemma95_r2ProducerData_balanced_def_innerOutput]
  exact lemma94_profiled_faithful_for_soundnessConstant_le_twelve family
    (lemma95_innerData_balanced family input
      (lemma95_outerOutput_balanced family input externals.section96)
      externals.section96 rfl).innerInput
    (lemma95_innerData_balanced family input
      (lemma95_outerOutput_balanced family input externals.section96)
      externals.section96 rfl).innerRealization

/-! ### Concrete §9.5 R2 `δ_min`-witness exponent accessors.

For the transparent balanced construction `pd = lemma95_r2ProducerData_balanced_def …`, the
symbolic `deltaMinBound_exponent_caps` operands `pd.innerOutput.deltaMin_bound` /
`pd.outerOutput.deltaMin_bound` trace to the concrete §9.4 / §9.3 outputs, so the accessors above
apply and the output exponents become literal rationals (`1/12`, `1-α` inner;
`1/16, 1, 1/64, (1-α)/4, 1/32, 5/32` outer). -/

theorem pd_innerOutput_deltaMin_subfieldExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (lemma95_r2ProducerData_balanced_def family input externals).innerOutput.deltaMin_bound.subfieldExponent
      = (1:ℝ)/12 := by
  rw [lemma95_r2ProducerData_balanced_def_innerOutput]
  exact Lemma95InnerInputData.inner_deltaMin_bound_subfieldExponent_eq _

theorem pd_innerOutput_deltaMin_degreeExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (lemma95_r2ProducerData_balanced_def family input externals).innerOutput.deltaMin_bound.degreeExponent
      = 1 - family.toRightDegreeReductionProfile.alpha := by
  rw [lemma95_r2ProducerData_balanced_def_innerOutput]
  exact Lemma95InnerInputData.inner_deltaMin_bound_degreeExponent_eq _

theorem pd_innerOutput_deltaMin_constant_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (lemma95_r2ProducerData_balanced_def family input externals).innerOutput.deltaMin_bound.constant =
      max (Real.sqrt 2)
        (Real.rpow (1 / family.toRightDegreeReductionProfile.T_theta_linear.choose)
          (1 - family.toRightDegreeReductionProfile.alpha)) := by
  rw [lemma95_r2ProducerData_balanced_def_innerOutput]
  exact Lemma95InnerInputData.inner_deltaMin_bound_constant_eq _

theorem pd_outerOutput_deltaMin_fieldExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (lemma95_r2ProducerData_balanced_def family input externals).outerOutput.deltaMin_bound.fieldExponent
      = (1:ℝ)/16 := by
  rw [lemma95_r2ProducerData_balanced_def_outerOutput]
  exact lemma95_outerOutput_balanced_deltaMin_bound_fieldExponent_eq _ _ _

theorem pd_outerOutput_deltaMin_deltaExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (lemma95_r2ProducerData_balanced_def family input externals).outerOutput.deltaMin_bound.deltaExponent
      = (1:ℝ) := by
  rw [lemma95_r2ProducerData_balanced_def_outerOutput]
  exact lemma95_outerOutput_balanced_deltaMin_bound_deltaExponent_eq _ _ _

theorem pd_outerOutput_deltaMin_subfieldExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (lemma95_r2ProducerData_balanced_def family input externals).outerOutput.deltaMin_bound.subfieldExponent
      = (1:ℝ)/64 := by
  rw [lemma95_r2ProducerData_balanced_def_outerOutput]
  exact lemma95_outerOutput_balanced_deltaMin_bound_subfieldExponent_eq _ _ _

theorem pd_outerOutput_deltaMin_finalDeltaExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (lemma95_r2ProducerData_balanced_def family input externals).outerOutput.deltaMin_bound.finalDeltaExponent
      = (1 - family.toRightDegreeReductionProfile.alpha) / 4 := by
  rw [lemma95_r2ProducerData_balanced_def_outerOutput]
  exact lemma95_outerOutput_balanced_deltaMin_bound_finalDeltaExponent_eq _ _ _

theorem pd_outerOutput_deltaMin_degreeExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (lemma95_r2ProducerData_balanced_def family input externals).outerOutput.deltaMin_bound.degreeExponent
      = (1:ℝ)/32 := by
  rw [lemma95_r2ProducerData_balanced_def_outerOutput]
  exact lemma95_outerOutput_balanced_deltaMin_bound_degreeExponent_eq _ _ _

theorem pd_outerOutput_deltaMin_dimensionExponentF_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (lemma95_r2ProducerData_balanced_def family input externals).outerOutput.deltaMin_bound.dimensionExponentF
      = (5:ℝ)/32 := by
  rw [lemma95_r2ProducerData_balanced_def_outerOutput]
  exact lemma95_outerOutput_balanced_deltaMin_bound_dimensionExponentF_eq _ _ _

theorem pd_outerOutput_deltaMin_dimensionExponentK_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (lemma95_r2ProducerData_balanced_def family input externals).outerOutput.deltaMin_bound.dimensionExponentK
      = (5:ℝ)/32 := by
  rw [lemma95_r2ProducerData_balanced_def_outerOutput]
  exact lemma95_outerOutput_balanced_deltaMin_bound_dimensionExponentK_eq _ _ _

/-- The concrete balanced R2 construction's §18 outer list exponent is `510`
(`outer_list_polynomial = outerOutput.listMax_polynomial`, the §9.3 `outer_listMax_exponent_eq`). -/
theorem pd_composition_outer_list_exponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (lemma95_r2ProducerData_balanced_def family input externals).composition.toLemma181Input.outer_list_polynomial.exponent
      = 510 :=
  outer_listMax_exponent_eq family input externals.section96

/-- The concrete balanced R2 construction's §18 outer list constant is `4 * 8^15`
(`outer_list_polynomial = outerOutput.listMax_polynomial`, the §9.3 `outer_listMax_constant_eq`). -/
theorem pd_composition_outer_list_constant_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (lemma95_r2ProducerData_balanced_def family input externals).composition.toLemma181Input.outer_list_polynomial.constant
      = 4 * 8 ^ (15 : ℕ) :=
  outer_listMax_constant_eq family input externals.section96

/-- The concrete balanced R2 construction's §18 inner list exponent is `7`
(`inner_list_polynomial = innerOutput.listMax_polynomial`, the §9.4 `inner_listMax_exponent_eq`). -/
theorem pd_composition_inner_list_exponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (lemma95_r2ProducerData_balanced_def family input externals).composition.toLemma181Input.inner_list_polynomial.exponent
      = 7 :=
  Lemma95InnerInputData.inner_listMax_exponent_eq _

/-- The concrete balanced R2 construction's §18 inner list constant is `2`. -/
theorem pd_composition_inner_list_constant_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (lemma95_r2ProducerData_balanced_def family input externals).composition.toLemma181Input.inner_list_polynomial.constant
      = 2 :=
  Lemma95InnerInputData.inner_listMax_constant_eq _

/-- The concrete balanced R2 construction's §18 outer depth is `2`
(`outer = outerOutput.algorithm`, the §9.3 `depth_eq`). -/
theorem pd_composition_outer_depth_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (lemma95_r2ProducerData_balanced_def family input externals).composition.toLemma181Input.outer.params.depth
      = 2 :=
  (lemma95_outerOutput_balanced family input externals.section96).depth_eq

/-- **The concrete Lemma-18.1 exponent `c = 1/787` for the balanced Theorem 14 construction.** -/
theorem pd_c_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    lemma181ExplicitExponent
        (lemma95_r2ProducerData_balanced_def family input externals).composition.toLemma181Input
      = 1 / 787 := by
  unfold lemma181ExplicitExponent lemma181ExplicitExponentDenominator
  rw [pd_composition_outer_list_exponent_eq family input externals,
    pd_composition_inner_list_exponent_eq family input externals,
    pd_composition_outer_depth_eq family input externals]
  norm_num

/-- Exact §18 outer-threshold scale for the concrete theorem14 inner list bound:
`c_in * (c_in + 2)^e_in + 2 = 2 * 4^7 + 2`. -/
def theorem14OuterSmallScaleConstant : ℕ := 32770

/-- Exact §18 outer-target scale for theorem14:
`(2 * 4^7 + 2) * (2 * 4 * 4^4 + 2) + 1`. -/
def theorem14OuterTargetScaleConstant : ℕ := 67178501

/-- The concrete balanced theorem14 §18 outer-small scale is `32770`. -/
theorem pd_outerSmallScale_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    let pd := lemma95_r2ProducerData_balanced_def family input externals
    pd.composition.toLemma181Input.inner_list_polynomial.constant *
        Real.rpow (pd.composition.toLemma181Input.inner_list_polynomial.constant + 2)
          pd.composition.toLemma181Input.inner_list_polynomial.exponent + 2 =
      (theorem14OuterSmallScaleConstant : ℝ) := by
  intro pd
  have hconst :
      pd.composition.toLemma181Input.inner_list_polynomial.constant = 2 :=
    pd_composition_inner_list_constant_eq family input externals
  have hexp :
      pd.composition.toLemma181Input.inner_list_polynomial.exponent = 7 :=
    pd_composition_inner_list_exponent_eq family input externals
  rw [hconst, hexp]
  rw [show Real.rpow (2 + 2 : ℝ) (7 : ℝ) = ((4 : ℝ) ^ (7 : ℕ)) by
    norm_num [Real.rpow_natCast]]
  norm_num [theorem14OuterSmallScaleConstant]

/-- The concrete balanced theorem14 §18 outer-target scale is `67178501`. -/
theorem pd_outerTargetScale_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    let pd := lemma95_r2ProducerData_balanced_def family input externals
    lemma181TargetThresholdScale pd.composition.toLemma181Input =
      (theorem14OuterTargetScaleConstant : ℝ) := by
  intro pd
  have hconst :
      pd.composition.toLemma181Input.inner_list_polynomial.constant = 2 :=
    pd_composition_inner_list_constant_eq family input externals
  have hexp :
      pd.composition.toLemma181Input.inner_list_polynomial.exponent = 7 :=
    pd_composition_inner_list_exponent_eq family input externals
  have hdepth : pd.composition.toLemma181Input.outer.params.depth = 2 :=
    pd_composition_outer_depth_eq family input externals
  unfold lemma181TargetThresholdScale
  rw [hconst, hexp, hdepth]
  rw [show Real.rpow (2 + 2 : ℝ) (7 : ℝ) = ((4 : ℝ) ^ (7 : ℕ)) by
    norm_num [Real.rpow_natCast]]
  rw [show Real.rpow (2 + 2 : ℝ) (((2 ^ 2 : ℕ) : ℝ)) = ((4 : ℝ) ^ (4 : ℕ)) by
    norm_num [Real.rpow_natCast]]
  norm_num [theorem14OuterTargetScaleConstant]

set_option maxHeartbeats 1000000 in
/-- **The six concrete exponent caps on the `δ_min` witness of the Theorem 14 construction.**

For the transparent balanced construction `pd = lemma95_r2ProducerData_balanced_def …` (the one
used for Theorem 14), the symbolic `deltaMinBound_exponent_caps` operands become concrete via the
accessors (`pd_innerOutput/pd_outerOutput_*`) and `pd_c_eq` (`c = 1/787`), giving the four decay
exponents bounded below and the two dimension exponents bounded above by literal rationals:
`subfieldL ≥ 1/(12·787)`, `field ≥ 1/(32·787)`, `subfieldK ≥ 1/(64·787)`, `Δ ≥ (1-α)/(4·787)`,
`dimF, dimK ≤ 5/(32·787)`.  The `Δ` cap depends on `α`, through the §9.4 inner `1-α` and the
§9.3 outer `(1-α)/4`. -/
theorem deltaMinBound_exponent_caps_concrete
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input)
    (hsubfieldL : 1 ≤ input.input.source.subfieldCard)
    (hsubfieldK : 1 ≤ input.input.subfieldKCard)
    (hDelta : 1 ≤ input.input.Delta)
    (hdimension : 1 ≤ input.input.source.rm.dimension)
    (hfield : 0 < (input.input.source.rm.fieldCard : ℝ))
    (hratio' :
      ((input.input.source.rm.decodingDegree * input.input.tupleArity *
        input.input.Delta : ℕ) : ℝ) / (input.input.source.rm.fieldCard : ℝ) ≤ 1)
    (hα0 : 0 < family.toRightDegreeReductionProfile.alpha)
    (hα1 : family.toRightDegreeReductionProfile.alpha < 1) :
    let pd := lemma95_r2ProducerData_balanced_def family input externals
    let w := pd.deltaMinBoundWAll hsubfieldL hsubfieldK hDelta hdimension hfield hratio'
    ((1:ℝ) / (12 * 787) ≤ w.subfieldLExponent) ∧
    ((1:ℝ) / (32 * 787) ≤ w.fieldExponent) ∧
    ((1:ℝ) / (64 * 787) ≤ w.subfieldKExponent) ∧
    ((1 - family.toRightDegreeReductionProfile.alpha) / (4 * 787) ≤ w.deltaExponent) ∧
    (w.dimensionExponentF ≤ (5:ℝ) / (32 * 787)) ∧
    (w.dimensionExponentK ≤ (5:ℝ) / (32 * 787)) := by
  intro pd w
  obtain ⟨hsL, hf, hsK, hΔ, hdF, hdK⟩ :=
    pd.deltaMinBound_exponent_caps hsubfieldL hsubfieldK hDelta hdimension hfield hratio'
  -- Make `c` and the output exponents concrete.
  have hc : lemma181ExplicitExponent pd.composition.toLemma181Input = 1 / 787 :=
    pd_c_eq family input externals
  have hwInsub : pd.innerOutput.deltaMin_bound.subfieldExponent = 1 / 12 :=
    pd_innerOutput_deltaMin_subfieldExponent_eq family input externals
  have hwIndeg : pd.innerOutput.deltaMin_bound.degreeExponent
      = 1 - family.toRightDegreeReductionProfile.alpha :=
    pd_innerOutput_deltaMin_degreeExponent_eq family input externals
  have hwOutf : pd.outerOutput.deltaMin_bound.fieldExponent = 1 / 16 :=
    pd_outerOutput_deltaMin_fieldExponent_eq family input externals
  have hwOutd : pd.outerOutput.deltaMin_bound.deltaExponent = 1 :=
    pd_outerOutput_deltaMin_deltaExponent_eq family input externals
  have hwOutsub : pd.outerOutput.deltaMin_bound.subfieldExponent = 1 / 64 :=
    pd_outerOutput_deltaMin_subfieldExponent_eq family input externals
  have hwOutfd : pd.outerOutput.deltaMin_bound.finalDeltaExponent
      = (1 - family.toRightDegreeReductionProfile.alpha) / 4 :=
    pd_outerOutput_deltaMin_finalDeltaExponent_eq family input externals
  have hwOutdeg : pd.outerOutput.deltaMin_bound.degreeExponent = 1 / 32 :=
    pd_outerOutput_deltaMin_degreeExponent_eq family input externals
  have hwOutdimF : pd.outerOutput.deltaMin_bound.dimensionExponentF = 5 / 32 :=
    pd_outerOutput_deltaMin_dimensionExponentF_eq family input externals
  have hwOutdimK : pd.outerOutput.deltaMin_bound.dimensionExponentK = 5 / 32 :=
    pd_outerOutput_deltaMin_dimensionExponentK_eq family input externals
  have h1α : 0 < 1 - family.toRightDegreeReductionProfile.alpha := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- subfieldL ≥ min (wIn.subfield·c) (min c 1) = min(1/(12·787))(1/787) = 1/(12·787)
    refine le_trans ?_ hsL
    rw [hwInsub, hc]
    rw [le_min_iff]; constructor <;> norm_num
  · -- field ≥ min (min wOut.field (min wOut.delta wOut.degree) · c) (min c 1)
    refine le_trans ?_ hf
    rw [hwOutf, hwOutd, hwOutdeg, hc]
    rw [le_min_iff]; refine ⟨?_, by norm_num⟩
    rw [show min (1/16 : ℝ) (min 1 (1/32)) = 1/32 by norm_num [min_def]]
    norm_num
  · refine le_trans ?_ hsK
    rw [hwOutsub, hc]
    rw [le_min_iff]; constructor <;> norm_num
  · -- Δ ≥ min (wIn.degree·c) (min (wOut.finalDelta·c) 1) = (1-α)/(4·787)
    refine le_trans ?_ hΔ
    rw [hwIndeg, hwOutfd, hc]
    exact theorem14_deltaExponent_min_floor_arith h1α (by linarith [hα0])
  · refine le_trans hdF ?_
    rw [hwOutdimF, hc]
    rw [max_le_iff]; constructor <;> norm_num
  · refine le_trans hdK ?_
    rw [hwOutdimK, hc]
    rw [max_le_iff]; constructor <;> norm_num

/-- **Named constant cap `C₀` for the §9.5 `δ_min` witness.**

The eight-fold combiner `deltaMinBoundWAll` sets `constant := w₁.constant + w₂.constant` at each
of the seven `max` joins (`finalRMHadDeltaBound_max_of_finalFieldRatio_le_one`), so the witness
constant is exactly the nested sum of the eight §18.1 constituent constants.  `C₀` names that sum:
each summand is a real determined by the component outputs, and `C₀` is an upper bound on the
witness constant (here, equal to it).

`C₀` is not per-family and not independent of the parameter selection.  The §9.4-inner summands
are family-only (the `rmHadInnerDeltaWitness` constant `Cval = max √2 ((1/c_T)^{1-α})`,
`c_T = profile.T_theta_linear.choose`, `α = profile.alpha`), but the §9.3-outer summands depend on
the selection: the outer `FinalRMRRDeltaBoundWitness.constant` (`PCP.MRTwoQuery.LDRC`) is
`(BIn/T5+1)+(VO'/T5+1)+(VD'/T5+1)` with `1/T5 = Δ^{fdE}` and `m^{dimE}` / field-ratio factors, so
`C₀` grows polynomially in the dimension `m` and in `Δ`.  Sizing the §9.6 budgets against the
raw `C₀` (as in a naive `p ≥ (C₀/ε)^{…}`) is circular; the budgets must be sized against a
per-family constant after cancelling the shared `m^{O(1)}·Δ^{O(1)}` powers that also appear in the
budget terms.  This per-family sizing is not stated in this library. -/
noncomputable def deltaMinBoundConstantBound
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) : ℝ :=
  data.innerCodeSmallFinalWitness_fromLemma93TargetBound.constant +
        (data.innerSmallFinalWitness.constant +
          (data.innerDeltaMinRpowFinalWitness.constant +
            (data.outerDeltaMinRpowFinalWitness.constant +
              (data.outerSourceDegreeFinalWitness.constant +
                data.outerDiamondSubfieldFinalWitness.constant))))

/-- **The §9.5 `δ_min` witness constant is bounded by the named constant
`C₀ = deltaMinBoundConstantBound` (here exactly equal, via the eight-fold combiner's additive
constant rule).** -/
theorem deltaMinBound_constant_cap
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input)
    (hsubfieldL : 1 ≤ input.input.source.subfieldCard)
    (hsubfieldK : 1 ≤ input.input.subfieldKCard)
    (hDelta : 1 ≤ input.input.Delta)
    (hdimension : 1 ≤ input.input.source.rm.dimension)
    (hfield : 0 < (input.input.source.rm.fieldCard : ℝ))
    (hratio' :
      ((input.input.source.rm.decodingDegree * input.input.tupleArity *
        input.input.Delta : ℕ) : ℝ) / (input.input.source.rm.fieldCard : ℝ) ≤ 1) :
    (data.deltaMinBoundWAll hsubfieldL hsubfieldK hDelta hdimension hfield hratio').constant ≤
      deltaMinBoundConstantBound data :=
  le_of_eq rfl

-- =============================================================================
-- §9.5 balanced externals over the large-prime selector.
-- Assembles `Lemma95R2Externals_balanced family (lemma95R2Input_of_selected family sel)` over the
-- §9.6 large-prime selector `sel`, carrying the two Theorem-18 low-degree-test inputs
-- (`balancedData`/`ldDataInner`). The structural fields (the §9.3 `outer` bundle, the
-- field-tower coherence `selected_F_eq`/HEq) hold by construction. Of the §9.6 Corollary-17
-- field/dimension-largeness budgets (inner Hadamard-direction counts, inner Had-LR `δ_min`,
-- composed `δ_min` core smallness, and the `|𝕃|`-large `hDeltaMin` threshold), the two
-- Hadamard-direction counts follow from an explicit selector extension-degree floor, and the
-- composed core and `hDeltaMin` facts are proved below from the selector smallness fields and
-- the large-prime floor.
-- =============================================================================

/-- The right-degree-reduction parameter `T(Δ) > 1` is recoverable from the reduced-threshold
`< 1` budget: `1/T(Δ)^{1-α} < 1` forces `T(Δ)^{1-α} > 1`, hence (with `1-α > 0` and `T(Δ) ≥ 1`)
`T(Δ) > 1`.  This lets the §9.5 inner reduced-`δ_min` budget reuse the selector's outer reduced
threshold instead of assuming `T(Δ) > 1` separately. -/
theorem section96_one_lt_T_of_invT_lt_one
    {profile : RightDegreeReductionProfile} {Delta : ℕ}
    (h : (1 : ℝ) / Real.rpow (profile.T Delta : ℝ) (1 - profile.alpha) < 1) :
    1 < profile.T Delta := by
  by_contra hle
  push Not at hle
  have hT1 : profile.T Delta = 1 := le_antisymm hle (profile.T_pos Delta)
  rw [hT1] at h
  simp only [Nat.cast_one] at h
  norm_num at h

/-- **§9.5 §9.6-externals over the large-prime selector.**

Assembles `Lemma95Section96Externals_balanced family (lemma95R2Input_of_selected family sel)`.
The `outer` field is the §9.3 bundle `lemma93Section96Externals_balanced_of`; the field-tower
coherence `selected_F_eq`/HEq fields are `rfl`/`HEq.rfl` by co-construction (the §9.5 input's
field is the selector's `GaloisField p τ`, with the same `Fintype.ofFinite`/`Classical.decEq`
instances).  The two Hadamard-direction largeness budgets are proved from the selector
extension-degree floor `hdegree`; the inner Had-LR `δ_min < 1` budgets follow from the
`64 < p` precondition `hp`. -/
noncomputable def lemma95Section96Externals_balanced_of
    (family : BipartiteExpanderFamily) {α ε : ℝ} {n k N : ℕ}
    (sel : Section96SelectedParametersFor family.toRightDegreeReductionProfile α n k N ε)
    (hdec : sel.selected.source.encodingDegree *
        lemma93PolyQ k (Nat.clog 2 (sel.selected.source.encodingDegree + 2))
          sel.selected.Delta ≤ sel.selected.source.decodingDegree)
    (hsub : SubpowerLogProductWitness
        sel.selected.source.dimension k sel.selected.source.encodingDegree)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.selected.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.selected.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd))
    (hp : 65 ≤ sel.selected.fieldPrime)
    (hdistance :
      16 * sel.selected.source.decodingDegree + 1 ≤ sel.selected.source.fieldCard)
    (hHadArity :
      family.toRightDegreeReductionProfile.T sel.selected.Delta ^ (4 : ℕ) * k + 5 ≤
        rmHadAssociatedHadamardDimension
          (lemma95_innerSource family
            (lemma95R2Input_of_selected family sel hdec hsub)
            (lemma93_output_ofBridge
              (lemma93_compositionBridge_balanced family
                (lemma95_outerInput family (lemma95R2Input_of_selected family sel hdec hsub))
                (lemma93Section96Externals_balanced_of family sel hdec hsub hdistance balancedData
                  ldDataInner))))) :
    Lemma95Section96Externals_balanced family
      (lemma95R2Input_of_selected family sel hdec hsub) where
  outer := lemma93Section96Externals_balanced_of family sel hdec hsub hdistance balancedData
    ldDataInner
  inner_tupleArity_add_two_le_hadamardDimension := by
    let inputSel := lemma95R2Input_of_selected family sel hdec hsub
    let outerExternals :=
      lemma93Section96Externals_balanced_of family sel hdec hsub hdistance balancedData
        ldDataInner
    let outerOutput :=
      lemma93_output_ofBridge
        (lemma93_compositionBridge_balanced family (lemma95_outerInput family inputSel)
          outerExternals)
    change
      outerOutput.algorithm.params.degLeft * outerOutput.algorithm.tupleArity +
          outerOutput.algorithm.params.depth + 1 + 2 ≤
        rmHadAssociatedHadamardDimension (lemma95_innerSource family inputSel outerOutput)
    have hleft :
        outerOutput.algorithm.params.degLeft * outerOutput.algorithm.tupleArity +
            outerOutput.algorithm.params.depth + 1 + 2 =
          family.toRightDegreeReductionProfile.T sel.selected.Delta ^ (4 : ℕ) * k + 5 := by
      rw [outerOutput.degLeft_eq, outerOutput.tupleArity_eq, outerOutput.depth_eq]
      dsimp [lemma95_outerInput, inputSel, lemma95R2Input_of_selected]
    -- The paper's Hadamard dimension is the monomial count `M·τ` (the encoding of the RM
    -- coefficient vector); it is large because the encoding degree `d = (h-1)m` is large,
    -- not because of a field-degree floor.  This is the §9.6 largeness condition (`m > 4`),
    -- taken as the hypothesis `hHadArity`.
    rw [hleft]
    exact hHadArity
  inner_four_le_hadamardDimension := by
    let inputSel := lemma95R2Input_of_selected family sel hdec hsub
    let outerExternals :=
      lemma93Section96Externals_balanced_of family sel hdec hsub hdistance balancedData
        ldDataInner
    let outerOutput :=
      lemma93_output_ofBridge
        (lemma93_compositionBridge_balanced family (lemma95_outerInput family inputSel)
          outerExternals)
    change 4 ≤
      rmHadAssociatedHadamardDimension (lemma95_innerSource family inputSel outerOutput)
    -- `4 ≤ 2^4 ≤ 2^w ≤ M·τ`.  The §9.3-output
    -- dimension lower bound `w ≥ 4` (`target_dimension_ge_four`) and the
    -- exponential central-binomial monomial-count bound `M·τ ≥ 2^w` (
    -- `two_pow_dimension_le_rmHadAssociatedHadamardDimension`, valid since `w = encDeg` so
    -- `w ≤ encDeg`) together prove `M·τ ≥ 16 ≥ 4`.
    have hdimEnc :
        (lemma95_innerSource family inputSel outerOutput).rm.dimension ≤
          (lemma95_innerSource family inputSel outerOutput).rm.encodingDegree := by
      show outerOutput.algorithm.target.dimension ≤ outerOutput.algorithm.target.encodingDegree
      exact le_of_eq outerOutput.target_dimension_eq_encodingDegree
    have hwge4 : 4 ≤ (lemma95_innerSource family inputSel outerOutput).rm.dimension :=
      outerOutput.target_dimension_ge_four
    calc 4 ≤ 2 ^ (lemma95_innerSource family inputSel outerOutput).rm.dimension := by
            calc (4 : ℕ) = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (lemma95_innerSource family inputSel outerOutput).rm.dimension :=
                  Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ rmHadAssociatedHadamardDimension (lemma95_innerSource family inputSel outerOutput) :=
          two_pow_dimension_le_rmHadAssociatedHadamardDimension _ hdimEnc
  inner_hadLRDeltaMin_lt_one := by
    -- Inner Had-LR `δ_min = 2·(1/p)^{1/6} < 1` from `64 < p` (the `hp` precondition), via
    -- `hadLRDeltaMin_lt_one_of_64_lt`.  The Hadamard profile's `fieldCard` is the §9.5 input's
    -- `source.subfieldCard = p` (the largePrime selector's choice).
    apply hadLRDeltaMin_lt_one_of_64_lt
    show 64 < sel.selected.fieldPrime
    omega
  inner_reduced_deltaMin_lt_one := by
    -- Right-degree-reduced inner `δ_min < 1` from the same Had-LR `δ_min < 1` (`64 < p`) plus
    -- `T(Δ) > 1`, the latter recovered from the selector's outer reduced threshold
    -- `outerReducedDeltaMin_lt_one` (via `section96_one_lt_T_of_invT_lt_one`).  The §9.5 input's
    -- `Delta = sel.selected.Delta`, so the selector's threshold is over the same `T(Δ)`.
    have hT : 1 < family.toRightDegreeReductionProfile.T sel.selected.Delta :=
      section96_one_lt_T_of_invT_lt_one
        (rightDegreeReduction_invT_lt_one sel.selected.outerReducedDeltaMin_lt_one)
    refine section96_rightDegreeReductionDeltaMin_lt_one
      family.toRightDegreeReductionProfile hT (le_of_lt (hadLRDeltaMin_pos _)) ?_
    apply hadLRDeltaMin_lt_one_of_64_lt
    show 64 < sel.selected.fieldPrime
    omega
  selected_F_eq := rfl
  selected_fieldF_heq := HEq.rfl
  selected_fintypeF_heq := HEq.rfl
  selected_decEqF_heq := HEq.rfl

/-- **§9.4 inner output `source.rm.fieldCard` = §9.3 output target field-card.**  Generic over the
§9.4 inner data; chases `innerOutput.source_eq → innerInput.source.rm = outerOutput.target`. -/
theorem lemma95_innerData_source_fieldCard_eq
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    {outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        (lemma95_outerInput family input).input}
    (d : Lemma95InnerInputData family input outerOutput) :
    d.innerOutput.algorithm.source.rm.fieldCard = outerOutput.algorithm.target.fieldCard := by
  have h1 : d.innerOutput.algorithm.source = d.innerInput.source := d.innerOutput.source_eq
  have h2 : d.innerInput.source.rm = outerOutput.algorithm.target :=
    Lemma95InnerInputData.inner_source_rm_eq d
  rw [h1, h2]

/-- **§9.4 inner output `source.rm.decodingDegree` = §9.3 output target decoding degree.** -/
theorem lemma95_innerData_source_decodingDegree_eq
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    {outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        (lemma95_outerInput family input).input}
    (d : Lemma95InnerInputData family input outerOutput) :
    d.innerOutput.algorithm.source.rm.decodingDegree = outerOutput.algorithm.target.decodingDegree := by
  have h1 : d.innerOutput.algorithm.source = d.innerInput.source := d.innerOutput.source_eq
  have h2 : d.innerInput.source.rm = outerOutput.algorithm.target :=
    Lemma95InnerInputData.inner_source_rm_eq d
  rw [h1, h2]

/-- **§9.4 inner output `source.subfieldCard` = §9.5 input subfield (`= p`).** -/
theorem lemma95_innerData_source_subfieldCard_eq
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    {outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        (lemma95_outerInput family input).input}
    (d : Lemma95InnerInputData family input outerOutput) :
    d.innerOutput.algorithm.source.subfieldCard = input.input.source.subfieldCard := by
  have h1 : d.innerOutput.algorithm.source = d.innerInput.source := d.innerOutput.source_eq
  rw [h1, Lemma95InnerInputData.inner_subfield_eq]

set_option maxHeartbeats 1000000 in
/-- **§9.4 inner code-distance smallness (`inner_code_small`) over the §9.6 selector.**
`(d_in/|F_in| + 1/|L_in|)·131072 < 1` from the §9.4 source reductions (`source.rm = §9.3 target`
`= sel.source` in field-card, `≤` in decoding; `subfieldCard = p`) and the selector's
`innerCode_small` budget, lifted via `d_in ≤ d'`. -/
theorem lemma95_inner_code_small_of_sel
    (family : BipartiteExpanderFamily) {α ε : ℝ} {n k N : ℕ}
    (sel : Section96SelectedParametersFor family.toRightDegreeReductionProfile α n k N ε)
    (hdec : sel.selected.source.encodingDegree *
        lemma93PolyQ k (Nat.clog 2 (sel.selected.source.encodingDegree + 2))
          sel.selected.Delta ≤ sel.selected.source.decodingDegree)
    (hsub : SubpowerLogProductWitness
        sel.selected.source.dimension k sel.selected.source.encodingDegree)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.selected.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.selected.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd))
    (hp : 65 ≤ sel.selected.fieldPrime)
    (hdistance :
      16 * sel.selected.source.decodingDegree + 1 ≤ sel.selected.source.fieldCard)
    (hHadArity :
      family.toRightDegreeReductionProfile.T sel.selected.Delta ^ (4 : ℕ) * k + 5 ≤
        rmHadAssociatedHadamardDimension
          (lemma95_innerSource family
            (lemma95R2Input_of_selected family sel hdec hsub)
            (lemma93_output_ofBridge
              (lemma93_compositionBridge_balanced family
                (lemma95_outerInput family (lemma95R2Input_of_selected family sel hdec hsub))
                (lemma93Section96Externals_balanced_of family sel hdec hsub hdistance balancedData
                  ldDataInner))))) :
    letI input := lemma95R2Input_of_selected family sel hdec hsub
    letI s96 := lemma95Section96Externals_balanced_of family sel hdec hsub balancedData ldDataInner
      hp hdistance hHadArity
    letI d := lemma95_innerData_balanced family input
      (lemma95_outerOutput_balanced family input s96) s96 rfl
    (((d.innerOutput.algorithm.source.rm.decodingDegree : ℝ) /
          (d.innerOutput.algorithm.source.rm.fieldCard : ℝ)
        + 1 / (d.innerOutput.algorithm.source.subfieldCard : ℝ)) *
      ((d.innerOutput.listMax_polynomial.constant + 2) *
        (d.innerOutput.listMax_polynomial.constant *
          Real.rpow (d.innerOutput.listMax_polynomial.constant + 2)
            d.innerOutput.listMax_polynomial.exponent))) < 1 := by
  set input := lemma95R2Input_of_selected family sel hdec hsub with hinput
  set s96 := lemma95Section96Externals_balanced_of family sel hdec hsub balancedData ldDataInner
    hp hdistance hHadArity with hs96
  set d := lemma95_innerData_balanced family input
    (lemma95_outerOutput_balanced family input s96) s96 rfl with hd
  -- listMax constant/exponent → factor 131072.
  rw [Lemma95InnerInputData.inner_listMax_constant_eq d,
    Lemma95InnerInputData.inner_listMax_exponent_eq d]
  rw [show ((2 : ℝ) + 2) * (2 * Real.rpow (2 + 2) 7) = (131072 : ℝ) by
    rw [show Real.rpow (2 + 2 : ℝ) (7 : ℝ) = ((4 : ℝ) ^ (7 : ℕ)) by
      norm_num [Real.rpow_natCast]]
    norm_num]
  -- Source reductions to the §9.3 output target / §9.5 subfield.
  have hfc : d.innerOutput.algorithm.source.rm.fieldCard =
      (lemma95_outerOutput_balanced family input s96).algorithm.target.fieldCard :=
    lemma95_innerData_source_fieldCard_eq d
  have hdd : d.innerOutput.algorithm.source.rm.decodingDegree =
      (lemma95_outerOutput_balanced family input s96).algorithm.target.decodingDegree :=
    lemma95_innerData_source_decodingDegree_eq d
  have hsc : d.innerOutput.algorithm.source.subfieldCard = input.input.source.subfieldCard :=
    lemma95_innerData_source_subfieldCard_eq d
  -- §9.3 output target field-card = sel.source.fieldCard; decoding ≤ sel.source.decodingDegree.
  have hFt : (lemma95_outerOutput_balanced family input s96).algorithm.target.fieldCard =
      sel.selected.source.fieldCard := by
    rw [(lemma95_outerOutput_balanced family input s96).target_fieldCard_eq]; rfl
  have hDt : (lemma95_outerOutput_balanced family input s96).algorithm.target.decodingDegree ≤
      sel.selected.source.decodingDegree :=
    le_trans (lemma95_outerOutput_balanced family input s96).target_decodingDegree_le (le_of_eq rfl)
  have hLt : input.input.source.subfieldCard = sel.selected.fieldPrime := rfl
  rw [hfc, hdd, hsc, hFt, hLt]
  -- Selector budget `(d'/|𝔽| + 1/p)·131072 < 1`, lifted via `d_in ≤ d'`.
  have hsel := sel.selected.innerCode_small
  have hFpos : (0 : ℝ) < (sel.selected.source.fieldCard : ℝ) := by
    have : 0 < sel.selected.source.fieldCard :=
      Nat.zero_lt_of_lt sel.selected.source.one_lt_fieldCard
    exact_mod_cast this
  have hdleR :
      ((lemma95_outerOutput_balanced family input s96).algorithm.target.decodingDegree : ℝ) ≤
        (sel.selected.source.decodingDegree : ℝ) := by exact_mod_cast hDt
  have hppos : (0 : ℝ) < (sel.selected.fieldPrime : ℝ) := by
    have : 0 < sel.selected.fieldPrime := sel.selected.fieldPrime_prime.pos
    exact_mod_cast this
  have hratio :
      ((lemma95_outerOutput_balanced family input s96).algorithm.target.decodingDegree : ℝ)
          / (sel.selected.source.fieldCard : ℝ) ≤
        (sel.selected.source.decodingDegree : ℝ) / (sel.selected.source.fieldCard : ℝ) := by
    gcongr
  exact inner_code_small_transfer hsel hratio (by norm_num : (0 : ℝ) ≤ 131072)

set_option maxHeartbeats 1000000 in
/-- **§9.4 inner `δ_min` smallness (`inner_deltaMin_small`) over the §9.6 selector.**
`δ94·(C+2) = δ94·4 < 1` from the §9.4 `deltaMin_bound` (`δ94 ≤ Cval·max((1/p)^{1/12},(1/Δ)^{1-α})`)
and the selector's `innerDeltaMin_small` budget (`Cval·max(...) < 1/4`). -/
theorem lemma95_inner_deltaMin_small_of_sel
    (family : BipartiteExpanderFamily) {α ε : ℝ} {n k N : ℕ}
    (sel : Section96SelectedParametersFor family.toRightDegreeReductionProfile α n k N ε)
    (hdec : sel.selected.source.encodingDegree *
        lemma93PolyQ k (Nat.clog 2 (sel.selected.source.encodingDegree + 2))
          sel.selected.Delta ≤ sel.selected.source.decodingDegree)
    (hsub : SubpowerLogProductWitness
        sel.selected.source.dimension k sel.selected.source.encodingDegree)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.selected.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.selected.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd))
    (hp : 65 ≤ sel.selected.fieldPrime)
    (hdistance :
      16 * sel.selected.source.decodingDegree + 1 ≤ sel.selected.source.fieldCard)
    (hHadArity :
      family.toRightDegreeReductionProfile.T sel.selected.Delta ^ (4 : ℕ) * k + 5 ≤
        rmHadAssociatedHadamardDimension
          (lemma95_innerSource family
            (lemma95R2Input_of_selected family sel hdec hsub)
            (lemma93_output_ofBridge
              (lemma93_compositionBridge_balanced family
                (lemma95_outerInput family (lemma95R2Input_of_selected family sel hdec hsub))
                (lemma93Section96Externals_balanced_of family sel hdec hsub hdistance balancedData
                  ldDataInner))))) :
    letI input := lemma95R2Input_of_selected family sel hdec hsub
    letI s96 := lemma95Section96Externals_balanced_of family sel hdec hsub balancedData ldDataInner
      hp hdistance hHadArity
    letI d := lemma95_innerData_balanced family input
      (lemma95_outerOutput_balanced family input s96) s96 rfl
    d.innerOutput.algorithm.quality.deltaMin * (d.innerOutput.listMax_polynomial.constant + 2) < 1 := by
  set input := lemma95R2Input_of_selected family sel hdec hsub with hinput
  set s96 := lemma95Section96Externals_balanced_of family sel hdec hsub balancedData ldDataInner
    hp hdistance hHadArity with hs96
  set d := lemma95_innerData_balanced family input
    (lemma95_outerOutput_balanced family input s96) s96 rfl with hd
  rw [Lemma95InnerInputData.inner_listMax_constant_eq d]
  -- δ94 ≤ Cval·max((1/p)^{1/12},(1/Δ)^{1-α}).
  have hbound := d.innerOutput.deltaMin_bound.bound
  rw [Lemma95InnerInputData.inner_deltaMin_bound_constant_eq,
    Lemma95InnerInputData.inner_deltaMin_bound_subfieldExponent_eq,
    Lemma95InnerInputData.inner_deltaMin_bound_degreeExponent_eq] at hbound
  have hsubcard : d.innerInput.source.subfieldCard = sel.selected.fieldPrime := rfl
  have hdeltaeq : d.innerInput.Delta = sel.selected.Delta := rfl
  rw [hsubcard, hdeltaeq] at hbound
  have hsel := sel.selected.innerDeltaMin_small
  have hCval_nonneg : (0:ℝ) ≤ max (Real.sqrt 2)
      (Real.rpow (1 / family.toRightDegreeReductionProfile.T_theta_linear.choose)
        (1 - family.toRightDegreeReductionProfile.alpha)) :=
    le_trans (Real.sqrt_nonneg 2) (le_max_left _ _)
  have hmax_nonneg : (0:ℝ) ≤ max
      (Real.rpow (1 / (sel.selected.fieldPrime : ℝ)) (1 / 12))
      (Real.rpow (1 / (sel.selected.Delta : ℝ))
        (1 - family.toRightDegreeReductionProfile.alpha)) :=
    le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _)
  exact delta_min_small_transfer hbound hsel

/-- **§9.6 large-prime floor for `hDeltaMin`.**  The selector's
`innerCode_small` budget `(d'/|𝔽| + 1/p)·131072 < 1` forces `131072 < p`, hence `16384 ≤ p`. -/
theorem section96_fieldPrime_ge_16384
    (family : BipartiteExpanderFamily) {α ε : ℝ} {n k N : ℕ}
    (sel : Section96SelectedParametersFor family.toRightDegreeReductionProfile α n k N ε) :
    (16384 : ℝ) ≤ (sel.selected.fieldPrime : ℝ) := by
  have hsel := sel.selected.innerCode_small
  have hppos : (0 : ℝ) < (sel.selected.fieldPrime : ℝ) := by
    have : 0 < sel.selected.fieldPrime := sel.selected.fieldPrime_prime.pos
    exact_mod_cast this
  have hFpos : (0 : ℝ) < (sel.selected.source.fieldCard : ℝ) := by
    have : 0 < sel.selected.source.fieldCard :=
      Nat.zero_lt_of_lt sel.selected.source.one_lt_fieldCard
    exact_mod_cast this
  -- `(d'/|𝔽|)·131072 ≥ 0`, so `(1/p)·131072 < 1`, i.e. `131072 < p`.
  have hdterm : (0 : ℝ) ≤ (sel.selected.source.decodingDegree : ℝ)
      / (sel.selected.source.fieldCard : ℝ) := by positivity
  have hlt : (1 / (sel.selected.fieldPrime : ℝ)) * 131072 < 1 := by
    exact reciprocal_term_small_of_sum_small hsel hdterm (by norm_num : (0 : ℝ) ≤ 131072)
  -- `131072 / p < 1` ⟹ `131072 < p`.
  rw [one_div, inv_mul_eq_div, div_lt_one hppos] at hlt
  linarith

set_option maxHeartbeats 1000000 in
/-- **§9.5 `hDeltaMin` threshold over the §9.6 selector.**

The `|𝕃|`-large Hadamard tree-path threshold for the balanced Theorem 14 composition, obtained via
the input-level §18 chain `section18_hDeltaMin_of` (depth `2`, inner list `(2, 7)`, `c = 1/787`)
from the §9.6 large-prime floor `p ≥ 16384` (`section96_fieldPrime_ge_16384`).  Independent of the
composition-core smallness data, so stated for an arbitrary `compositionCore`. -/
theorem lemma95_hDeltaMin_balanced_of
    (family : BipartiteExpanderFamily) {α ε : ℝ} {n k N : ℕ}
    (sel : Section96SelectedParametersFor family.toRightDegreeReductionProfile α n k N ε)
    (hdec : sel.selected.source.encodingDegree *
        lemma93PolyQ k (Nat.clog 2 (sel.selected.source.encodingDegree + 2))
          sel.selected.Delta ≤ sel.selected.source.decodingDegree)
    (hsub : SubpowerLogProductWitness
        sel.selected.source.dimension k sel.selected.source.encodingDegree)
    (section96 : Lemma95Section96Externals_balanced family
      (lemma95R2Input_of_selected family sel hdec hsub))
    (innerData : Lemma95InnerInputData family (lemma95R2Input_of_selected family sel hdec hsub)
      (lemma95_outerOutput_balanced family (lemma95R2Input_of_selected family sel hdec hsub) section96))
    (compositionCore : Lemma95R2CompositionCoreData
      (lemma95_outerOutput_balanced family (lemma95R2Input_of_selected family sel hdec hsub) section96)
      innerData.innerOutput) :
    2 * Real.rpow
        (1 / ((@Fintype.card (lemma95R2Input_of_selected family sel hdec hsub).realization.L
          (lemma95R2Input_of_selected family sel hdec hsub).realization.fintypeL : ℕ) : ℝ))
        (1 / ((2 ^ (lemma95_composition family (lemma95R2Input_of_selected family sel hdec hsub)
          (lemma95_outerOutput_balanced family (lemma95R2Input_of_selected family sel hdec hsub) section96)
          innerData compositionCore).outer.params.depth : ℕ) : ℝ))
      ≤ section18InnerThreshold'
          (lemma95_composition family (lemma95R2Input_of_selected family sel hdec hsub)
            (lemma95_outerOutput_balanced family (lemma95R2Input_of_selected family sel hdec hsub) section96)
            innerData compositionCore)
          (section18ComposedQuality
            (lemma95_composition family (lemma95R2Input_of_selected family sel hdec hsub)
              (lemma95_outerOutput_balanced family (lemma95R2Input_of_selected family sel hdec hsub) section96)
              innerData compositionCore)).deltaMin := by
  -- `composition.outer = outerOutput.algorithm`.
  have houter_eq :
      (lemma95_composition family (lemma95R2Input_of_selected family sel hdec hsub)
        (lemma95_outerOutput_balanced family (lemma95R2Input_of_selected family sel hdec hsub) section96)
        innerData compositionCore).outer
      = (lemma95_outerOutput_balanced family (lemma95R2Input_of_selected family sel hdec hsub)
          section96).algorithm :=
    lemma95_composition_outer_eq innerData compositionCore
  -- depth = 2.
  have hdepth :
      (lemma95_composition family (lemma95R2Input_of_selected family sel hdec hsub)
        (lemma95_outerOutput_balanced family (lemma95R2Input_of_selected family sel hdec hsub) section96)
        innerData compositionCore).outer.params.depth = 2 := by
    rw [houter_eq]
    exact (lemma95_outerOutput_balanced family (lemma95R2Input_of_selected family sel hdec hsub)
      section96).depth_eq
  -- inner list witness `(2, 7)`.
  have hconst :
      (lemma95_composition family (lemma95R2Input_of_selected family sel hdec hsub)
        (lemma95_outerOutput_balanced family (lemma95R2Input_of_selected family sel hdec hsub) section96)
        innerData compositionCore).inner_list_polynomial.constant = 2 :=
    Lemma95InnerInputData.inner_listMax_constant_eq innerData
  have hexp :
      (lemma95_composition family (lemma95R2Input_of_selected family sel hdec hsub)
        (lemma95_outerOutput_balanced family (lemma95R2Input_of_selected family sel hdec hsub) section96)
        innerData compositionCore).inner_list_polynomial.exponent = 7 :=
    Lemma95InnerInputData.inner_listMax_exponent_eq innerData
  -- explicit exponent = 1/787.
  have hc :
      lemma181ExplicitExponent
        (lemma95_composition family (lemma95R2Input_of_selected family sel hdec hsub)
          (lemma95_outerOutput_balanced family (lemma95R2Input_of_selected family sel hdec hsub) section96)
          innerData compositionCore).toLemma181Input = 1 / 787 := by
    unfold lemma181ExplicitExponent lemma181ExplicitExponentDenominator
    have houtexp :
        (lemma95_composition family (lemma95R2Input_of_selected family sel hdec hsub)
          (lemma95_outerOutput_balanced family (lemma95R2Input_of_selected family sel hdec hsub) section96)
          innerData compositionCore).toLemma181Input.outer_list_polynomial.exponent = 510 :=
      outer_listMax_exponent_eq family (lemma95R2Input_of_selected family sel hdec hsub) section96
    have hinexp' :
        (lemma95_composition family (lemma95R2Input_of_selected family sel hdec hsub)
          (lemma95_outerOutput_balanced family (lemma95R2Input_of_selected family sel hdec hsub) section96)
          innerData compositionCore).toLemma181Input.inner_list_polynomial.exponent = 7 := hexp
    have hdepth' :
        (lemma95_composition family (lemma95R2Input_of_selected family sel hdec hsub)
          (lemma95_outerOutput_balanced family (lemma95R2Input_of_selected family sel hdec hsub) section96)
          innerData compositionCore).toLemma181Input.outer.params.depth = 2 := hdepth
    rw [houtexp, hinexp', hdepth']
    norm_num
  -- `|𝕃|` = `outerDiamond.subfieldCard`, and the §9.6 large-prime floor.
  have hcard :
      (@Fintype.card (lemma95R2Input_of_selected family sel hdec hsub).realization.L
          (lemma95R2Input_of_selected family sel hdec hsub).realization.fintypeL : ℕ) =
      (lemma95_composition family (lemma95R2Input_of_selected family sel hdec hsub)
        (lemma95_outerOutput_balanced family (lemma95R2Input_of_selected family sel hdec hsub) section96)
        innerData compositionCore).outerDiamond.subfieldCard :=
    (lemma95R2Input_of_selected family sel hdec hsub).realization.subfieldL_card_eq
  have hfloor : (16384 : ℝ) ≤
      ((lemma95_composition family (lemma95R2Input_of_selected family sel hdec hsub)
        (lemma95_outerOutput_balanced family (lemma95R2Input_of_selected family sel hdec hsub) section96)
        innerData compositionCore).outerDiamond.subfieldCard : ℝ) :=
    section96_fieldPrime_ge_16384 family sel
  have hmain := section18_hDeltaMin_of
    (lemma95_composition family (lemma95R2Input_of_selected family sel hdec hsub)
      (lemma95_outerOutput_balanced family (lemma95R2Input_of_selected family sel hdec hsub) section96)
      innerData compositionCore)
    hdepth hconst hexp hc hfloor
  rw [← hcard] at hmain
  exact hmain

/-- **§9.5 R2 externals over the large-prime selector.**

Assembles `Lemma95R2Externals_balanced family (lemma95R2Input_of_selected family sel)` from
`lemma95Section96Externals_balanced_of`, the composition-core smallness budgets
(`coreExternals`), and the `|𝕃|`-large Hadamard tree-path threshold (`hDeltaMin`).  The
`coreExternals` `δ_min`-smallness products and the `hDeltaMin` threshold are §9.6 Corollary-17
field-largeness budgets (the same kind as the §9.3 `composed_*_budget` fields), proved below from
the selector's smallness fields and large-prime floor. -/
noncomputable def lemma95R2Externals_balanced_of
    (family : BipartiteExpanderFamily) {α ε : ℝ} {n k N : ℕ}
    (sel : Section96SelectedParametersFor family.toRightDegreeReductionProfile α n k N ε)
    (hdec : sel.selected.source.encodingDegree *
        lemma93PolyQ k (Nat.clog 2 (sel.selected.source.encodingDegree + 2))
          sel.selected.Delta ≤ sel.selected.source.decodingDegree)
    (hsub : SubpowerLogProductWitness
        sel.selected.source.dimension k sel.selected.source.encodingDegree)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.selected.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.selected.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd))
    (hp : 65 ≤ sel.selected.fieldPrime)
    (hdistance :
      16 * sel.selected.source.decodingDegree + 1 ≤ sel.selected.source.fieldCard)
    (hHadArity :
      family.toRightDegreeReductionProfile.T sel.selected.Delta ^ (4 : ℕ) * k + 5 ≤
        rmHadAssociatedHadamardDimension
          (lemma95_innerSource family
            (lemma95R2Input_of_selected family sel hdec hsub)
            (lemma93_output_ofBridge
              (lemma93_compositionBridge_balanced family
                (lemma95_outerInput family (lemma95R2Input_of_selected family sel hdec hsub))
                (lemma93Section96Externals_balanced_of family sel hdec hsub hdistance balancedData
                  ldDataInner))))) :
    Lemma95R2Externals_balanced family
      (lemma95R2Input_of_selected family sel hdec hsub) where
  section96 :=
    lemma95Section96Externals_balanced_of family sel hdec hsub balancedData ldDataInner hp
      hdistance hHadArity
  coreExternals :=
    { -- **`outer_depth_lt_decoding`.**  `depth = 2`
      -- (`.depth_eq`) and `2 < d'_in/((j+1)d_in) = target.decodingDegree`
      -- (`lemma95_outerOutput_balanced_two_lt_target_decodingDegree`, from the selector's
      -- `innerDecoding_condition` via the `3·M ≤ d'_in` integer floor).
      outer_depth_lt_decoding := by
        rw [(lemma95_outerOutput_balanced family
          (lemma95R2Input_of_selected family sel hdec hsub)
          (lemma95Section96Externals_balanced_of family sel hdec hsub balancedData ldDataInner hp
            hdistance hHadArity)).depth_eq]
        exact lemma95_outerOutput_balanced_two_lt_target_decodingDegree family
          (lemma95R2Input_of_selected family sel hdec hsub)
          (lemma95Section96Externals_balanced_of family sel hdec hsub balancedData ldDataInner hp
            hdistance hHadArity)
      -- **`inner_deltaMin_small` + `inner_code_small`.**  The §9.4 RM⋄Had
      -- `innerOutput` smallness budgets: `4·δ_in,94 < 1` and `131072·(d_in/|F_in| + 1/|L_in|) < 1`,
      -- about the §9.4 `innerOutput` (`deltaMin_bound : RMHadInnerDeltaBoundWitness … |L_in| Δ`,
      -- source-rm = §9.3 outer target).  From the §9.6 selector's `innerDeltaMin_small`
      -- and `innerCode_small` fields (the latter from the `262144·d'` card floor of the paper;
      -- see `section96_innerCode_small_of_small_floor`).
      --
      -- No separate §16 outer-product `δ_min`-scale field is needed: by Lemma 8.9 of the paper
      -- the composed `δ_min` is `max{δ_in^c, δ_out^c, (d'/|F|)^c, (1/|L|)^c}`, with the
      -- list-scale constant `S ∈ {32770, 67178501}` in `l_max` (the soundness constant), not in
      -- `δ_out`. The only outer requirement is the `8δ_out < 1` §16 budget
      -- `composed_outerDeltaMin_budget`.
      inner_deltaMin_small :=
        lemma95_inner_deltaMin_small_of_sel family sel hdec hsub balancedData ldDataInner hp
          hdistance hHadArity
      inner_code_small :=
        lemma95_inner_code_small_of_sel family sel hdec hsub balancedData ldDataInner hp
          hdistance hHadArity }
  hDeltaMin :=
    -- **`hDeltaMin`.**  The `|𝕃|`-large Hadamard tree-path threshold
    -- `2·(1/p)^{1/2^depth} ≤ section18InnerThreshold'(…).deltaMin` via the input-level §18 chain
    -- `lemma95_hDeltaMin_balanced_of` (subfield case `(1/p)^{1/787} ≤ δ_min`; projLen bound
    -- `l' ≤ 2δ^{-15}+1`; rpow monotone chase to `δ^16/4 ≥ (1/p)^{16/787}/4`;
    -- exponent `16/787 < 1/4`)
    -- fed by the §9.6 large-prime floor `p ≥ 16384` (`section96_fieldPrime_ge_16384`, from the
    -- selector's `innerCode_small` budget `131072 < p`).
    lemma95_hDeltaMin_balanced_of family sel hdec hsub _ _ _

/-- The §9.5 `decoding_condition` for the grid selector, from the grid wrapper's
`decoding_condition_poly` field (the outermost `max` term of `section96GridDecodingDegree`) by
unfolding `lemma93PolyQ`. -/
theorem section96Grid_decoding_condition
    (family : BipartiteExpanderFamily) {α ε : ℝ} {n k N : ℕ}
    (selGrid : Section96SelectedGridParametersFor
      family.toRightDegreeReductionProfile α n k N ε) :
    selGrid.toSel.selected.source.encodingDegree *
        lemma93PolyQ k (Nat.clog 2 (selGrid.toSel.selected.source.encodingDegree + 2))
          selGrid.toSel.selected.Delta ≤
      selGrid.toSel.selected.source.decodingDegree := by
  have h := selGrid.decoding_condition_poly
  simpa only [lemma93PolyQ] using h

/-- The §9.5 `log_kd_subpower` witness for the grid selector, assembled from the grid wrapper's
`subpower_*` fields (`gridSubpowerWitness_bound`). -/
noncomputable def section96Grid_subpower
    (family : BipartiteExpanderFamily) {α ε : ℝ} {n k N : ℕ}
    (selGrid : Section96SelectedGridParametersFor
      family.toRightDegreeReductionProfile α n k N ε) :
    SubpowerLogProductWitness
      selGrid.toSel.selected.source.dimension k
      selGrid.toSel.selected.source.encodingDegree where
  exponent := selGrid.subpower_exponent
  exponent_pos := selGrid.subpower_exponent_pos
  exponent_lt_one := selGrid.subpower_exponent_lt_one
  bound := by
    have h := selGrid.subpower_bound
    rwa [selGrid.dimension_eq]

/-- **§9.4 Hadamard-arity bound, through the §9.3 output.**
Given the numeric budget `T(Δ)^4·k + 5 ≤ ((k+T(Δ)+1)·4b+1)^4`
(`4b = section96GridInnerDim k d`, the §9.3-output inner-dimension power-reduction base), this
proves the §9.5 `hHadArity` condition `T(Δ)^4·k + 5 ≤ M·τ` (`M·τ =
rmHadAssociatedHadamardDimension`).  Chain:
* the §9.3 output exposes `w ≥ 4·⌈log₂((k+T(Δ)+1)·4b+1)⌉` (`target_dimension_ge_powerReduction`,
  the exact §9.2 power-reduction value as a lower bound);
* `2^w ≥ ((k+T(Δ)+1)·4b+1)^4` by `Nat.le_pow_clog` (`X ≤ 2^{⌈log₂ X⌉}`, raised to the 4th power);
* `M·τ ≥ 2^w` by `two_pow_dimension_le_rmHadAssociatedHadamardDimension` (central-binomial
  `binom(2w,w) ≥ 2^w`, valid since `w = encDeg`);
* the budget closes `T(Δ)^4·k+5 ≤ ((k+T(Δ)+1)·4b+1)^4 ≤ 2^w ≤ M·τ`. -/
theorem theorem14_hadArity_of_budget
    (family : BipartiteExpanderFamily) {α ε : ℝ} {n k N : ℕ}
    (sel : Section96SelectedParametersFor family.toRightDegreeReductionProfile α n k N ε)
    (hdec : sel.selected.source.encodingDegree *
        lemma93PolyQ k (Nat.clog 2 (sel.selected.source.encodingDegree + 2))
          sel.selected.Delta ≤ sel.selected.source.decodingDegree)
    (hsub : SubpowerLogProductWitness
        sel.selected.source.dimension k sel.selected.source.encodingDegree)
    (hdistance :
      16 * sel.selected.source.decodingDegree + 1 ≤ sel.selected.source.fieldCard)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.selected.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.selected.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd))
    (hbudget :
      family.toRightDegreeReductionProfile.T sel.selected.Delta ^ (4 : ℕ) * k + 5 ≤
        ((k + family.toRightDegreeReductionProfile.T sel.selected.Delta + 1) *
            section96GridInnerDim k sel.selected.source.encodingDegree + 1) ^ (4 : ℕ)) :
    family.toRightDegreeReductionProfile.T sel.selected.Delta ^ (4 : ℕ) * k + 5 ≤
      rmHadAssociatedHadamardDimension
        (lemma95_innerSource family
          (lemma95R2Input_of_selected family sel hdec hsub)
          (lemma93_output_ofBridge
            (lemma93_compositionBridge_balanced family
              (lemma95_outerInput family (lemma95R2Input_of_selected family sel hdec hsub))
              (lemma93Section96Externals_balanced_of family sel hdec hsub hdistance balancedData
                ldDataInner)))) := by
  set input95 := lemma95R2Input_of_selected family sel hdec hsub with hinput95
  set outerOutput :=
    lemma93_output_ofBridge
      (lemma93_compositionBridge_balanced family (lemma95_outerInput family input95)
        (lemma93Section96Externals_balanced_of family sel hdec hsub hdistance balancedData
          ldDataInner)) with houter
  -- `M·τ ≥ 2^w` (central-binomial), valid since `w = encDeg`.
  have hMtau :
      2 ^ (lemma95_innerSource family input95 outerOutput).rm.dimension ≤
        rmHadAssociatedHadamardDimension (lemma95_innerSource family input95 outerOutput) := by
    apply two_pow_dimension_le_rmHadAssociatedHadamardDimension
    show outerOutput.algorithm.target.dimension ≤ outerOutput.algorithm.target.encodingDegree
    exact le_of_eq outerOutput.target_dimension_eq_encodingDegree
  -- `w ≥ 4·⌈log₂((k+T(Δ)+1)·4b+1)⌉` (the exact power-reduction lower bound, in `input` data).
  have hwge : 4 * Nat.clog 2
        ((k + family.toRightDegreeReductionProfile.T sel.selected.Delta + 1) *
            (4 * Nat.clog 2 ((k + 1) * sel.selected.source.encodingDegree + 1)) + 1) ≤
      (lemma95_innerSource family input95 outerOutput).rm.dimension := by
    show 4 * Nat.clog 2
        ((k + family.toRightDegreeReductionProfile.T sel.selected.Delta + 1) *
            (4 * Nat.clog 2 ((k + 1) * sel.selected.source.encodingDegree + 1)) + 1) ≤
      outerOutput.algorithm.target.dimension
    -- the §9.3-output `input` is `lemma95_outerInput family input95`, whose `tupleArity = k`,
    -- `Delta = sel.selected.Delta`, `source.encodingDegree = sel.selected.source.encodingDegree`.
    have h := outerOutput.target_dimension_ge_powerReduction
    simpa only [lemma95_outerInput, input95, hinput95, lemma95R2Input_of_selected] using h
  -- `2^w ≥ ((k+T(Δ)+1)·4b+1)^4` by `Nat.le_pow_clog` raised to the 4th.
  set A : ℕ := (k + family.toRightDegreeReductionProfile.T sel.selected.Delta + 1) *
      section96GridInnerDim k sel.selected.source.encodingDegree + 1 with hA
  have hAclog : A ≤ 2 ^ Nat.clog 2 A := Nat.le_pow_clog (by norm_num) A
  have hpow4 : A ^ 4 ≤ 2 ^ (4 * Nat.clog 2 A) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hAclog 4
  -- Tie the two `4b` notations: `4·⌈log₂((k+1)·encDeg+1)⌉ = section96GridInnerDim k encDeg`.
  have hAeq : A = (k + family.toRightDegreeReductionProfile.T sel.selected.Delta + 1) *
      (4 * Nat.clog 2 ((k + 1) * sel.selected.source.encodingDegree + 1)) + 1 := by
    rw [hA, section96GridInnerDim]
  have hwclog : 2 ^ (4 * Nat.clog 2 A) ≤
      2 ^ (lemma95_innerSource family input95 outerOutput).rm.dimension := by
    apply Nat.pow_le_pow_right (by norm_num)
    rw [hAeq] at *
    exact hwge
  -- assemble: `T^4·k+5 ≤ A^4 ≤ 2^(4·clog A) ≤ 2^w ≤ M·τ`.
  calc family.toRightDegreeReductionProfile.T sel.selected.Delta ^ (4 : ℕ) * k + 5
      ≤ A ^ 4 := hbudget
    _ ≤ 2 ^ (4 * Nat.clog 2 A) := hpow4
    _ ≤ 2 ^ (lemma95_innerSource family input95 outerOutput).rm.dimension := hwclog
    _ ≤ rmHadAssociatedHadamardDimension (lemma95_innerSource family input95 outerOutput) := hMtau

/-- **Per-instance binary domain over the §9.5 R2 source, from the §9.6 grid.**

Given the grid selector output `selGrid` (whose §9.6 source follows the paper: dimension `m`,
encoding degree `d = m·(h-1)`, with `h^m ≥ n` and `h ≤ |F|`), this builds the per-instance
`BinaryAssociatedDomain` over the §9.5 input's `codeInnerDomWithDegree2`-shaped source domain
as in the paper: via the §9.6 grid (`codeInnerDomWithDegree2_gridBinaryAssociatedDomain`),
feeding `n` distinct grid points in `H^m` (`exists_gridPoints`, from `n ≤ h^m`) into Reed–Muller
interpolation.

The grid alphabet `H ⊆ F` (`|H| = h`) exists because `h ≤ |F|`; the two coordinate constants
`c₀ ≠ c₁` (with `vecOf c₀ b ≠ vecOf c₁ b`) come from `vecOf` injectivity over the (≥2-element)
field; the match `m·(H.card-1) = source.encodingDegree`, `m = source.dimension`,
`H.card = h` is carried by the grid selector (`encodingDegree_eq`/`dimension_eq`). -/
noncomputable def section96Selected_binaryAssociatedDomain
    (family : BipartiteExpanderFamily) {α ε : ℝ} {n k N : ℕ}
    (selGrid : Section96SelectedGridParametersFor
      family.toRightDegreeReductionProfile α n k N ε) :
    BinaryAssociatedDomain
      (lemma95R2Input_of_selected family selGrid.toSel
        (section96Grid_decoding_condition family selGrid)
        (section96Grid_subpower family selGrid)).input.sourceDomain n := by
  classical
  set R := lemma95R2Input_of_selected family selGrid.toSel
    (section96Grid_decoding_condition family selGrid)
    (section96Grid_subpower family selGrid) with hR
  -- Names from the realization: the field `F`, prime subfield `L = ZMod p`, the linear
  -- identification `vecOf : F → (Fin τ → L)`, and the source-domain shape.
  let F := R.realization.F
  let L := R.realization.L
  let : Field F := R.realization.fieldF
  let : Fintype F := R.realization.fintypeF
  let : DecidableEq F := R.realization.decEqF
  let : Field L := R.realization.fieldL
  let : Fintype L := R.realization.fintypeL
  let : DecidableEq L := R.realization.decEqL
  let τ := R.input.source.extensionDegree
  let vecOf : F → (Fin τ → L) := R.realization.vecOf
  have hvec_inj : Function.Injective vecOf := R.realization.vecOf_injective
  let dim := selGrid.toSel.selected.source.dimension
  let encDeg := selGrid.toSel.selected.source.encodingDegree
  let decDeg := selGrid.toSel.selected.source.decodingDegree
  have hle : encDeg ≤ decDeg :=
    selGrid.toSel.selected.source.encodingDegree_le_decodingDegree
  -- The §9.5 source domain is `codeInnerDomWithDegree2 encDeg decDeg dim hle vecOf` (rfl in the
  -- realization).  Rewrite the goal onto that concrete shape.
  rw [show R.input.sourceDomain
        = ConcreteInnerRMHad.codeInnerDomWithDegree2
            (F := F) (L := L) (τ := τ) encDeg decDeg dim hle vecOf
      from R.realization.sourceDomain_eq]
  -- Grid alphabet `H ⊆ F` with `|H| = h` (data extracted via `Exists.choose`, since this is a
  -- `def`, not a `Prop`).
  have hh_le_card : selGrid.gridAlpha ≤ Fintype.card F := by
    rw [R.realization.fieldCard_eq]
    exact selGrid.gridAlpha_le_fieldCard
  have hHex : ∃ t : Finset F, t ⊆ Finset.univ ∧ t.card = selGrid.gridAlpha :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset F))
      (n := selGrid.gridAlpha)
      (by rw [Finset.card_univ]; exact hh_le_card)
  let H : Finset F := hHex.choose
  have hHcard : H.card = selGrid.gridAlpha := hHex.choose_spec.2
  -- The `n` distinct grid points in `H^m`.
  have hdim_eq : dim = selGrid.gridDim := selGrid.dimension_eq
  have hcap : n ≤ H.card ^ dim := by
    rw [hHcard, hdim_eq]
    exact selGrid.gridCapacity
  have hptsex := ConcreteInnerRMHad.exists_gridPoints (F := F) H dim n hcap
  let points : Fin n → (Fin dim → F) := hptsex.choose
  have hpoints_mem : ∀ j i, points j i ∈ H := hptsex.choose_spec.1
  have hpoints_inj : Function.Injective points := hptsex.choose_spec.2
  -- Two field constants `c₀ ≠ c₁` with `vecOf c₀ b ≠ vecOf c₁ b` for some coordinate `b`.
  have h2card : 2 ≤ Fintype.card F := le_trans selGrid.two_le_gridAlpha hh_le_card
  have hpairex : ∃ a b : F, a ≠ b :=
    Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card F)
  let c₀ : F := hpairex.choose
  let c₁ : F := hpairex.choose_spec.choose
  have hc01 : c₀ ≠ c₁ := hpairex.choose_spec.choose_spec
  have hvec_ne : vecOf c₀ ≠ vecOf c₁ := fun h => hc01 (hvec_inj h)
  let b : Fin τ := (Function.ne_iff.mp hvec_ne).choose
  have hb : vecOf c₀ b ≠ vecOf c₁ b := (Function.ne_iff.mp hvec_ne).choose_spec
  -- The grid binary domain over `codeInnerDomWithDegree2 (dim·(H.card-1)) decDeg dim _ vecOf`.
  -- Transport `H.card = h` and `dim·(h-1) = encDeg` so the encoding degree matches.
  have henc_eq : encDeg = selGrid.gridDim * (selGrid.gridAlpha - 1) :=
    selGrid.encodingDegree_eq
  have henc_match : dim * (H.card - 1) = encDeg := by
    rw [hHcard, hdim_eq, henc_eq]
  have hdd' : dim * (H.card - 1) ≤ decDeg := by rw [henc_match]; exact hle
  -- The grid binary domain over `codeInnerDomWithDegree2 (dim·(H.card-1)) decDeg dim _ vecOf`;
  -- transport its index `dim·(H.card-1) → encDeg` along `henc_match` (the domain is
  -- proof-irrelevant in the `≤` field, so this is a clean index rewrite).
  have hgrid :
      BinaryAssociatedDomain
        (ConcreteInnerRMHad.codeInnerDomWithDegree2
          (F := F) (L := L) (τ := τ) (dim * (H.card - 1)) decDeg dim hdd' vecOf) n :=
    ConcreteInnerRMHad.codeInnerDomWithDegree2_gridBinaryAssociatedDomain
      (F := F) (L := L) (τ := τ) decDeg H dim hdd' vecOf points hpoints_mem hpoints_inj b c₀ c₁ hb
  -- Generalize `encDeg` to a free variable, then rewrite the index.
  clear_value encDeg
  subst henc_match
  exact hgrid

/-- **§9.5 output from R2 construction data.**

Turns a `Lemma95R2ProducerData` (the §18-composition geometry datum built by
`lemma95_r2ProducerData_balanced`) into the §9.5 final RM ⋄ Had edge-reading
construction output `Lemma95FinalRMHadLRConstructionOutput`, by running the §9.5
assembly `lemma95_compositionBridge_concrete`/`lemma95_of_bridge` on `data.toR2Data` and
the derived R1 matching datum (exactly the back half of `lemma95_compositionBridge`). -/
noncomputable def lemma95_output_of_producerData
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (data : Lemma95R2ProducerData family input) :
    Lemma95FinalRMHadLRConstructionOutput family.toRightDegreeReductionProfile
      lemma93PolyQ input.input := by
  let r2 : Lemma95R2Data := data.toR2Data
  let r1 : Lemma95R1Data family input.input r2 :=
    (Lemma95R1ProducerData.toR1Data
      (family := family) (input := input) (r2 := data)
      { algorithm_sourceDomain_eq := by
          change r2.composed.algorithm.sourceDomain = input.input.sourceDomain
          exact data.geometry_composedDomain_eq })
  exact lemma95_of_bridge (lemma95_compositionBridge_concrete family input.input r2 r1)

/-- The `δ_min` of the transparent §9.5 output's algorithm is the §18 composed `δ_min` at the
Lemma-18.1 exponent, by `rfl`. -/
theorem lemma95_output_algorithm_deltaMin_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (data : Lemma95R2ProducerData family input) :
    (lemma95_output_of_producerData family input data).algorithm.quality.deltaMin =
      lemma181CompositionDeltaMin data.composition.toLemma181Input
        (lemma181ExplicitExponent data.composition.toLemma181Input) := by
  rfl

/-- The transparent §9.5 output uses the exact Section-18 construction-level soundness
constant: the inner contribution `2 * inner + 3` plus the outer construction constant. -/
theorem lemma95_output_algorithm_soundnessConstant_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (data : Lemma95R2ProducerData family input) :
    (lemma95_output_of_producerData family input data).algorithm.soundnessConstant =
      ((2 * data.geometry.innerSoundnessConstant + 2) + 1) +
        data.composition.outer.soundnessConstant
          * lemma181TargetThresholdScale data.composition.toLemma181Input := by
  rfl

/-- The transparent §9.5 output uses the R2 composed algorithm's right degree. -/
theorem lemma95_output_algorithm_degRight_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (data : Lemma95R2ProducerData family input) :
    (lemma95_output_of_producerData family input data).algorithm.params.degRight =
      data.toR2Data.composed.algorithm.params.degRight := by
  rfl

/-- The transparent §9.5 output has right degree at most the exact product `T(Delta)^3`. -/
theorem lemma95_output_degRight_le_T_cube
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (data : Lemma95R2ProducerData family input) :
    (((lemma95_output_of_producerData family input data).algorithm.params.degRight : ℕ) : ℝ) ≤
      ((family.toRightDegreeReductionProfile.T input.input.Delta ^ (3 : ℕ) : ℕ) : ℝ) := by
  rw [lemma95_output_algorithm_degRight_eq family input data]
  exact data.composed_degRight_le_input_T_cube

/--
The transparent §9.5 output satisfies the raw paper-size product bound.

This is the size analogue of `lemma95_output_algorithm_degRight_eq`: it deliberately uses
`composedSizePaperRawBound`, not the displayed `out.size_bound`, because Theorem 14 must keep
the `Δ`, inner tuple-count, and monomial-count factors visible for the §9.6 asymptotic
absorption instead of hiding them inside an instance-dependent existential constant.
-/
theorem lemma95_output_algorithm_size_paperRawBound
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (data : Lemma95R2ProducerData family input) :
    ∃ C cOuter cInner : ℝ, 0 < C ∧ 0 ≤ cOuter ∧ 0 ≤ cInner ∧
      (((lemma95_output_of_producerData family input data).algorithm.params.size : ℕ) : ℝ) ≤
        C *
          (((input.input.tupleCount +
            input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ) cOuter *
          Real.rpow (input.input.subfieldKCard : ℝ)
            (2 * (input.input.source.rm.dimension : ℝ)) *
          (input.input.Delta : ℝ) ^ (4 : ℕ) *
          (input.input.source.rm.fieldCard : ℝ) ^
            (data.toR2Data.composition.outer.target.dimension + 1) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ)
            (cInner *
              (Nat.choose
                (data.toR2Data.composition.outer.target.dimension +
                  data.toR2Data.composition.outer.target.encodingDegree)
                data.toR2Data.composition.outer.target.dimension : ℝ)) *
          (input.input.Delta : ℝ) := by
  change ∃ C cOuter cInner : ℝ, 0 < C ∧ 0 ≤ cOuter ∧ 0 ≤ cInner ∧
      ((data.toR2Data.composed.algorithm.params.size : ℕ) : ℝ) ≤
        C *
          (((input.input.tupleCount +
            input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ) cOuter *
          Real.rpow (input.input.subfieldKCard : ℝ)
            (2 * (input.input.source.rm.dimension : ℝ)) *
          (input.input.Delta : ℝ) ^ (4 : ℕ) *
          (input.input.source.rm.fieldCard : ℝ) ^
            (data.toR2Data.composition.outer.target.dimension + 1) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ)
            (cInner *
              (Nat.choose
                (data.toR2Data.composition.outer.target.dimension +
                  data.toR2Data.composition.outer.target.encodingDegree)
                data.toR2Data.composition.outer.target.dimension : ℝ)) *
          (input.input.Delta : ℝ)
  exact data.composedSizePaperRawBound

/-- **Capped §9.5 raw size product (parametrized).**

The capped analogue of `sizeProductRawBound`: it produces the §9.5 raw size product bound
together with the exponent caps `cOuter ≤ ηCapOut`, `cInner ≤ ηCapIn`, provided the outer capped
bound is supplied as a hypothesis (`houterCapped`); the inner exponent cap is read off the
§9.4 output's canonical `size_exponent ≤ 2` field.  Unlike `sizeProductRawBound`, which
extracts arbitrary (uncapped) witnesses from `data.outerOutput.size_bound`, this keeps the
construction's own capped exponents (`6 + 6·w` outer, `2` inner) all the way through, so the
six per-factor `b1`/`b5` budgets can read them.

The outer cap hypothesis is stated over `data.composition.outer.params.size` (= `outerOutput`'s
size by `composition_outer_eq`), in the same shape `sizeProductRawBound` uses internally; at the
concrete balanced call site it is supplied by `lemma93_output_balanced_size_bound_capped`. -/
theorem sizeProductRawBound_capped
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input)
    {ηCapOut Bouter : ℝ}
    (houterCapped :
      ∃ Couter couter : ℝ, 0 < Couter ∧ 0 ≤ couter ∧ couter ≤ ηCapOut ∧
        Couter ≤ Bouter * (input.input.source.rm.fieldCard : ℝ) ^ (4 : ℕ) ∧
        ((data.composition.outer.params.size : ℕ) : ℝ) ≤
          Couter *
            (((input.input.tupleCount +
              input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
            Real.rpow (input.input.source.rm.fieldCard : ℝ) couter *
            Real.rpow (input.input.subfieldKCard : ℝ)
              (2 * (input.input.source.rm.dimension : ℝ)) *
            (input.input.Delta : ℝ) ^ (4 : ℕ)) :
    ∃ C cOuter cInner : ℝ, 0 < C ∧ 0 ≤ cOuter ∧ 0 ≤ cInner ∧
      cOuter ≤ ηCapOut ∧ cInner ≤ data.innerOutput.size_exponent ∧
      C ≤ Bouter * data.innerOutput.size_uniformC *
        (input.input.source.rm.fieldCard : ℝ) ^ (data.innerInput.tupleArity + 6) ∧
      ((data.composition.outer.params.size * data.composition.inner.params.size : ℕ) : ℝ) ≤
        C *
          (((input.input.tupleCount +
            input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ) cOuter *
          Real.rpow (input.input.subfieldKCard : ℝ)
            (2 * (input.input.source.rm.dimension : ℝ)) *
          (input.input.Delta : ℝ) ^ (4 : ℕ) *
          (data.composition.inner.tupleCount : ℝ) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ)
            (cInner * (rmHadMonomialCount data.composition.inner.source : ℝ)) *
          (data.innerInput.Delta : ℝ) := by
  obtain ⟨Couter, couter, hCouter, hcouter, hcouterCap, hCouterBd, houter⟩ := houterCapped
  -- Inner: the canonical `size_C`/`size_exponent`/`size_bound_canonical` data (capped exponent).
  set cinner : ℝ := data.innerOutput.size_exponent with hcinnerdef
  have hcinner : 0 ≤ cinner := data.innerOutput.size_exponent_nonneg
  have hinner :
      ((data.innerOutput.algorithm.params.size : ℕ) : ℝ) ≤
        data.innerOutput.size_C * (data.innerInput.tupleCount : ℝ) *
          Real.rpow (data.innerInput.source.rm.fieldCard : ℝ)
            (cinner * (rmHadMonomialCount data.innerInput.source : ℝ)) *
          (data.innerInput.Delta : ℝ) :=
    data.innerOutput.size_bound_canonical
  have hinnerComp :
      ((data.composition.inner.params.size : ℕ) : ℝ) ≤
        data.innerOutput.size_C * (data.composition.inner.tupleCount : ℝ) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ)
            (cinner * (rmHadMonomialCount data.composition.inner.source : ℝ)) *
          (data.innerInput.Delta : ℝ) := by
    rw [data.composition_inner_eq]
    simpa [data.innerOutput.tupleCount_eq, data.innerOutput.source_eq,
      data.inner_source_rm_eq, data.outerOutput_target_fieldCard_eq_input] using hinner
  have houterBound_nonneg :
      0 ≤
        Couter *
          (((input.input.tupleCount +
            input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ) couter *
          Real.rpow (input.input.subfieldKCard : ℝ)
            (2 * (input.input.source.rm.dimension : ℝ)) *
          (input.input.Delta : ℝ) ^ (4 : ℕ) :=
    (by positivity :
      0 ≤ ((data.composition.outer.params.size : ℕ) : ℝ)).trans houter
  have hsizeC_pos : 0 < data.innerOutput.size_C := data.innerOutput.size_C_pos
  -- §9.4 inner field card equals the §9.5 input RM field card (via `inner_source_rm_eq`
  -- + `outerOutput_target_fieldCard_eq_input`).
  have hfc : (data.innerInput.source.rm.fieldCard : ℝ) =
      (input.input.source.rm.fieldCard : ℝ) := by
    rw [data.inner_source_rm_eq]
    exact_mod_cast data.outerOutput_target_fieldCard_eq_input
  -- The §9.4 inner `size_C` field-power bound, with its base transported to the §9.5 field card.
  have hsizeCfp : data.innerOutput.size_C ≤
      data.innerOutput.size_uniformC *
        (input.input.source.rm.fieldCard : ℝ) ^ (data.innerInput.tupleArity + 2) := by
    have h := data.innerOutput.size_C_le_fieldpow
    rwa [hfc] at h
  have hBF4nonneg : 0 ≤ Bouter * (input.input.source.rm.fieldCard : ℝ) ^ (4 : ℕ) :=
    le_of_lt (lt_of_lt_of_le hCouter hCouterBd)
  have hpow : (input.input.source.rm.fieldCard : ℝ) ^ (4 : ℕ) *
      (input.input.source.rm.fieldCard : ℝ) ^ (data.innerInput.tupleArity + 2) =
      (input.input.source.rm.fieldCard : ℝ) ^ (data.innerInput.tupleArity + 6) := by
    rw [← pow_add]; congr 1; omega
  -- Absorption: `C = Couter·size_C ≤ (Bouter·|F|⁴)·(size_uniformC·|F|^{A+2})`
  -- `= Bouter·size_uniformC·|F|^{A+6}`.
  have hCabsorb : Couter * data.innerOutput.size_C ≤
      Bouter * data.innerOutput.size_uniformC *
        (input.input.source.rm.fieldCard : ℝ) ^ (data.innerInput.tupleArity + 6) := by
    calc Couter * data.innerOutput.size_C
        ≤ (Bouter * (input.input.source.rm.fieldCard : ℝ) ^ (4 : ℕ)) *
            (data.innerOutput.size_uniformC *
              (input.input.source.rm.fieldCard : ℝ) ^ (data.innerInput.tupleArity + 2)) :=
          mul_le_mul hCouterBd hsizeCfp (le_of_lt hsizeC_pos) hBF4nonneg
      _ = Bouter * data.innerOutput.size_uniformC *
            ((input.input.source.rm.fieldCard : ℝ) ^ (4 : ℕ) *
              (input.input.source.rm.fieldCard : ℝ) ^ (data.innerInput.tupleArity + 2)) := by
            ring
      _ = Bouter * data.innerOutput.size_uniformC *
            (input.input.source.rm.fieldCard : ℝ) ^ (data.innerInput.tupleArity + 6) := by
            rw [hpow]
  refine ⟨Couter * data.innerOutput.size_C, couter, cinner,
    mul_pos hCouter hsizeC_pos, hcouter, hcinner,
    hcouterCap, le_rfl, hCabsorb, ?_⟩
  calc
    ((data.composition.outer.params.size * data.composition.inner.params.size : ℕ) : ℝ)
        = ((data.composition.outer.params.size : ℕ) : ℝ) *
          ((data.composition.inner.params.size : ℕ) : ℝ) := by
          norm_num [Nat.cast_mul]
    _ ≤
        (Couter *
          (((input.input.tupleCount +
            input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ) couter *
          Real.rpow (input.input.subfieldKCard : ℝ)
            (2 * (input.input.source.rm.dimension : ℝ)) *
          (input.input.Delta : ℝ) ^ (4 : ℕ)) *
        (data.innerOutput.size_C * (data.composition.inner.tupleCount : ℝ) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ)
            (cinner * (rmHadMonomialCount data.composition.inner.source : ℝ)) *
          (data.innerInput.Delta : ℝ)) := by
          exact mul_le_mul houter hinnerComp (by positivity) houterBound_nonneg
    _ =
        Couter * data.innerOutput.size_C *
          (((input.input.tupleCount +
            input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ) couter *
          Real.rpow (input.input.subfieldKCard : ℝ)
            (2 * (input.input.source.rm.dimension : ℝ)) *
          (input.input.Delta : ℝ) ^ (4 : ℕ) *
          (data.composition.inner.tupleCount : ℝ) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ)
            (cinner * (rmHadMonomialCount data.composition.inner.source : ℝ)) *
          (data.innerInput.Delta : ℝ) := by
          ring

/-- **Capped §9.5 output raw size bound (parametrized).**

Lifts `sizeProductRawBound_capped` through the §18 composition `size_le` and the
`composition_inner_*` rewrites onto `(lemma95_output_of_producerData …).algorithm.params.size`,
in the exact shape of `lemma95_output_algorithm_size_paperRawBound` but additionally carrying the
exponent caps `cOuter ≤ ηCapOut`, `cInner ≤ 2`.  The outer cap is taken as a hypothesis (supplied
by `lemma93_output_balanced_size_bound_capped` at the concrete balanced site); the inner cap is the
§9.4 output's canonical `size_exponent_le_two`. -/
theorem lemma95_output_size_paperRawBound_capped
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (data : Lemma95R2ProducerData family input)
    {ηCapOut Bouter : ℝ}
    (houterCapped :
      ∃ Couter couter : ℝ, 0 < Couter ∧ 0 ≤ couter ∧ couter ≤ ηCapOut ∧
        Couter ≤ Bouter * (input.input.source.rm.fieldCard : ℝ) ^ (4 : ℕ) ∧
        ((data.composition.outer.params.size : ℕ) : ℝ) ≤
          Couter *
            (((input.input.tupleCount +
              input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
            Real.rpow (input.input.source.rm.fieldCard : ℝ) couter *
            Real.rpow (input.input.subfieldKCard : ℝ)
              (2 * (input.input.source.rm.dimension : ℝ)) *
            (input.input.Delta : ℝ) ^ (4 : ℕ)) :
    ∃ C cOuter cInner : ℝ, 0 < C ∧ 0 ≤ cOuter ∧ 0 ≤ cInner ∧
      cOuter ≤ ηCapOut ∧ cInner ≤ 2 ∧
      C ≤ Bouter * data.innerOutput.size_uniformC *
        (input.input.source.rm.fieldCard : ℝ) ^ (data.innerInput.tupleArity + 6) ∧
      (((lemma95_output_of_producerData family input data).algorithm.params.size : ℕ) : ℝ) ≤
        C *
          (((input.input.tupleCount +
            input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ) cOuter *
          Real.rpow (input.input.subfieldKCard : ℝ)
            (2 * (input.input.source.rm.dimension : ℝ)) *
          (input.input.Delta : ℝ) ^ (4 : ℕ) *
          (input.input.source.rm.fieldCard : ℝ) ^
            (data.toR2Data.composition.outer.target.dimension + 1) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ)
            (cInner *
              (Nat.choose
                (data.toR2Data.composition.outer.target.dimension +
                  data.toR2Data.composition.outer.target.encodingDegree)
                data.toR2Data.composition.outer.target.dimension : ℝ)) *
          (input.input.Delta : ℝ) := by
  obtain ⟨C, cOuter, cInner, hC, hcOuter, hcInner, hcOutCap, hcInCap, hCabsorb, hraw⟩ :=
    sizeProductRawBound_capped data houterCapped
  refine ⟨C, cOuter, cInner, hC, hcOuter, hcInner, hcOutCap,
    le_trans hcInCap data.innerOutput.size_exponent_le_two, hCabsorb, ?_⟩
  -- §18 size_le lift: `output.size ≤ composed.size ≤ outer.size · inner.size`, then rewrite
  -- the inner tuple-count to `|F|^{w+1}` and the inner monomial count to `binom(w+e,w)`.
  have hsize_le :
      (((lemma95_output_of_producerData family input data).algorithm.params.size : ℕ) : ℝ) ≤
        ((data.composition.outer.params.size *
          data.composition.inner.params.size : ℕ) : ℝ) := by
    exact_mod_cast data.toR2Data.composed.size_le
  refine le_trans hsize_le ?_
  simpa [data.composition_inner_tupleCount_eq_inputField_extendedTarget,
    data.composition_inner_monomialCount_eq_outerTarget, data.innerInput_Delta_eq_input,
    Lemma95R2ProducerData.toR2Data, Nat.cast_pow] using hraw

/-- **Outer size cap for the concrete balanced construction.**

For `pd = lemma95_r2ProducerData_balanced_def family input externals`, the §9.3-output outer size
satisfies the capped bound with `couter ≤ 6 + 6·(4·clog₂((k+1)d+1))`, the §9.3 composed
field exponent `η = c₁ + c₂·(4b)`.  This is `lemma93_output_balanced_size_bound_capped` applied to
the outer input `lemma95_outerInput family input` and the §9.6 outer externals
`externals.section96.outer`, transported onto `pd.composition.outer.params.size` (which is that
output's algorithm size by the transparent `_def` accessors). -/
theorem lemma95_r2ProducerData_balanced_def_outer_size_bound_capped
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    ∃ Couter couter : ℝ, 0 < Couter ∧ 0 ≤ couter ∧
      couter ≤ 6 + 6 *
        ((4 * Nat.clog 2
          ((externals.section96.outer.selected.tupleArity + 1) *
            externals.section96.outer.selected.source.encodingDegree + 1) : ℕ) : ℝ) ∧
      Couter ≤
        (rightDegreeReductionSizeConst family.toRightDegreeReductionProfile *
            rightDegreeReductionSizeConst family.toRightDegreeReductionProfile * 3) *
          (rightDegreeReductionSizeConst family.toRightDegreeReductionProfile *
            rightDegreeReductionSizeConst family.toRightDegreeReductionProfile * 4) *
          (input.input.source.rm.fieldCard : ℝ) ^ (4 : ℕ) ∧
      (((lemma95_r2ProducerData_balanced_def family input externals).composition.outer.params.size
          : ℕ) : ℝ) ≤
        Couter *
          (((input.input.tupleCount +
            input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ) couter *
          Real.rpow (input.input.subfieldKCard : ℝ)
            (2 * (input.input.source.rm.dimension : ℝ)) *
          (input.input.Delta : ℝ) ^ (4 : ℕ) := by
  obtain ⟨C, η, hC, hη, hηcap, hbound, hCbd⟩ :=
    lemma93_output_balanced_size_bound_capped family
      (lemma95_outerInput family input) externals.section96.outer
  refine ⟨C, η, hC, hη, hηcap, hCbd, ?_⟩
  -- `pd.composition.outer.params.size = pd.outerOutput.algorithm.params.size`
  --   = (lemma95_outerOutput_balanced …).algorithm.params.size
  --   = (lemma93_output_ofBridge (lemma93_compositionBridge_balanced …)).algorithm.params.size,
  -- all by `rfl` (the transparent `_def` constructor + `lemma95_outerOutput_balanced` def), and the
  -- outer input's `.source/.subfieldCard/.tupleCount/.Delta` fields reduce to the §9.5 input's.
  have hsize_eq :
      (lemma95_r2ProducerData_balanced_def family input externals).composition.outer.params.size =
        (lemma93_output_ofBridge
          (lemma93_compositionBridge_balanced family (lemma95_outerInput family input)
            externals.section96.outer)).algorithm.params.size := rfl
  rw [hsize_eq]
  exact hbound

/-- **Concrete capped §9.5 output raw size bound (balanced construction).**

The §9.5 output size bound `lemma95_output_algorithm_size_paperRawBound` for the concrete balanced
construction `pd = lemma95_r2ProducerData_balanced_def …`, additionally carrying the
construction's own exponent caps `cOuter ≤ 6 + 6·w` (the §9.3 composed field exponent
`c₁ + c₂·(4b)`) and `cInner ≤ 2` (the §9.4 Hadamard-base per-monomial exponent).  It composes
`lemma95_output_size_paperRawBound_capped` with the outer cap
`lemma95_r2ProducerData_balanced_def_outer_size_bound_capped`.  These caps are what the six
per-factor `b1`/`b5` grid log-budgets use. -/
theorem lemma95_r2ProducerData_balanced_def_output_size_paperRawBound_capped
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    ∃ C cOuter cInner : ℝ, 0 < C ∧ 0 ≤ cOuter ∧ 0 ≤ cInner ∧
      cOuter ≤ 6 + 6 *
        ((4 * Nat.clog 2
          ((externals.section96.outer.selected.tupleArity + 1) *
            externals.section96.outer.selected.source.encodingDegree + 1) : ℕ) : ℝ) ∧
      cInner ≤ 2 ∧
      C ≤
        (rightDegreeReductionSizeConst family.toRightDegreeReductionProfile *
            rightDegreeReductionSizeConst family.toRightDegreeReductionProfile * 3) *
          (rightDegreeReductionSizeConst family.toRightDegreeReductionProfile *
            rightDegreeReductionSizeConst family.toRightDegreeReductionProfile * 4) *
          (lemma95_r2ProducerData_balanced_def family input externals).innerOutput.size_uniformC *
          (input.input.source.rm.fieldCard : ℝ) ^
            ((lemma95_r2ProducerData_balanced_def family input externals).innerInput.tupleArity + 6) ∧
      (((lemma95_output_of_producerData family input
          (lemma95_r2ProducerData_balanced_def family input externals)).algorithm.params.size
          : ℕ) : ℝ) ≤
        C *
          (((input.input.tupleCount +
            input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ) cOuter *
          Real.rpow (input.input.subfieldKCard : ℝ)
            (2 * (input.input.source.rm.dimension : ℝ)) *
          (input.input.Delta : ℝ) ^ (4 : ℕ) *
          (input.input.source.rm.fieldCard : ℝ) ^
            ((lemma95_r2ProducerData_balanced_def family input
              externals).toR2Data.composition.outer.target.dimension + 1) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ)
            (cInner *
              (Nat.choose
                ((lemma95_r2ProducerData_balanced_def family input
                  externals).toR2Data.composition.outer.target.dimension +
                  (lemma95_r2ProducerData_balanced_def family input
                    externals).toR2Data.composition.outer.target.encodingDegree)
                (lemma95_r2ProducerData_balanced_def family input
                  externals).toR2Data.composition.outer.target.dimension : ℝ)) *
          (input.input.Delta : ℝ) :=
  lemma95_output_size_paperRawBound_capped family input
    (lemma95_r2ProducerData_balanced_def family input externals)
    (lemma95_r2ProducerData_balanced_def_outer_size_bound_capped family input externals)

/-- **Transport of the `δ_min` exponents to the §9.5 output.**  The §9.5 output extractor is a
transparent `def` (`lemma95_of_bridge`/`lemma95_compositionBridge_concrete`/
`lemma95Realization_concrete`/`Lemma95R1ProducerData.toR1Data` copy the `δ_min` witness exponent
fields directly), so the output's `δ_min` witness exponents reduce by `rfl` to the construction's
`deltaMinBound`, and, in the favorable field-ratio case, to the eight-fold combiner
`deltaMinBoundWAll` (the witness `deltaMinBound_exponent_caps_concrete` is stated over).  Hence
the caps transport onto `out95.deltaMin_bound`.  (The two records are over different `δ_min`
indices, so equality is stated per index-independent exponent field, not on the whole witness.) -/
theorem lemma95_output_deltaMin_exponents_eq_wAll
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (data : Lemma95R2ProducerData family input)
    (hsubfieldL : 1 ≤ input.input.source.subfieldCard)
    (hsubfieldK : 1 ≤ input.input.subfieldKCard)
    (hDelta : 1 ≤ input.input.Delta)
    (hdimension : 1 ≤ input.input.source.rm.dimension)
    (hfield : 0 < (input.input.source.rm.fieldCard : ℝ))
    (hratio' :
      ((input.input.source.rm.decodingDegree * input.input.tupleArity *
        input.input.Delta : ℕ) : ℝ) / (input.input.source.rm.fieldCard : ℝ) ≤ 1) :
    let out := (lemma95_output_of_producerData family input data).deltaMin_bound
    let w := data.deltaMinBoundWAll hsubfieldL hsubfieldK hDelta hdimension hfield hratio'
    out.subfieldLExponent = w.subfieldLExponent ∧
    out.fieldExponent = w.fieldExponent ∧
    out.subfieldKExponent = w.subfieldKExponent ∧
    out.deltaExponent = w.deltaExponent ∧
    out.dimensionExponentF = w.dimensionExponentF ∧
    out.dimensionExponentK = w.dimensionExponentK := by
  -- `out = data.deltaMinBound` by `rfl` (transparent extractor chain); discharge the `by_cases`.
  show data.deltaMinBound.subfieldLExponent = _ ∧ data.deltaMinBound.fieldExponent = _ ∧
    data.deltaMinBound.subfieldKExponent = _ ∧ data.deltaMinBound.deltaExponent = _ ∧
    data.deltaMinBound.dimensionExponentF = _ ∧ data.deltaMinBound.dimensionExponentK = _
  simp only [Lemma95R2ProducerData.deltaMinBound]
  -- Term-mode `dite_eq_left` transport: `rw`/`simp [dite_eq_left]` do not match the `dite` (the
  -- goal's `Decidable` instance only agrees with the synthesized one at default transparency), but
  -- term-mode elaboration checks defeq at default transparency, and proof irrelevance aligns the
  -- positive-branch `deltaMinBoundWAll` proof arguments with the stated ones.
  exact ⟨congrArg _ (dite_eq_left hratio'), congrArg _ (dite_eq_left hratio'), congrArg _ (dite_eq_left hratio'),
    congrArg _ (dite_eq_left hratio'), congrArg _ (dite_eq_left hratio'), congrArg _ (dite_eq_left hratio')⟩

set_option maxHeartbeats 1000000 in
/-- **The six concrete `δ_min` exponent caps on the §9.5 output `out95.deltaMin_bound` for the
transparent balanced Theorem 14 construction.**

Composes `lemma95_output_deltaMin_exponents_eq_wAll` (the exponents of the output extractor equal
those of the eight-fold combiner `deltaMinBoundWAll`) with `deltaMinBound_exponent_caps_concrete`
(the literal `c = 1/787` caps on `deltaMinBoundWAll`), so the budget side conditions can be
discharged against the output witness directly. -/
theorem out95_deltaMin_exponent_caps_concrete
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input)
    (hsubfieldL : 1 ≤ input.input.source.subfieldCard)
    (hsubfieldK : 1 ≤ input.input.subfieldKCard)
    (hDelta : 1 ≤ input.input.Delta)
    (hdimension : 1 ≤ input.input.source.rm.dimension)
    (hfield : 0 < (input.input.source.rm.fieldCard : ℝ))
    (hratio' :
      ((input.input.source.rm.decodingDegree * input.input.tupleArity *
        input.input.Delta : ℕ) : ℝ) / (input.input.source.rm.fieldCard : ℝ) ≤ 1)
    (hα0 : 0 < family.toRightDegreeReductionProfile.alpha)
    (hα1 : family.toRightDegreeReductionProfile.alpha < 1) :
    let pd := lemma95_r2ProducerData_balanced_def family input externals
    let out := (lemma95_output_of_producerData family input pd).deltaMin_bound
    ((1:ℝ) / (12 * 787) ≤ out.subfieldLExponent) ∧
    ((1:ℝ) / (32 * 787) ≤ out.fieldExponent) ∧
    ((1:ℝ) / (64 * 787) ≤ out.subfieldKExponent) ∧
    ((1 - family.toRightDegreeReductionProfile.alpha) / (4 * 787) ≤ out.deltaExponent) ∧
    (out.dimensionExponentF ≤ (5:ℝ) / (32 * 787)) ∧
    (out.dimensionExponentK ≤ (5:ℝ) / (32 * 787)) := by
  intro pd out
  obtain ⟨heL, heF, heK, heΔ, hedF, hedK⟩ :=
    lemma95_output_deltaMin_exponents_eq_wAll family input pd hsubfieldL hsubfieldK hDelta
      hdimension hfield hratio'
  obtain ⟨hcL, hcF, hcK, hcΔ, hcdF, hcdK⟩ :=
    deltaMinBound_exponent_caps_concrete family input externals hsubfieldL hsubfieldK hDelta
      hdimension hfield hratio' hα0 hα1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show out.subfieldLExponent = _ from heL]; exact hcL
  · rw [show out.fieldExponent = _ from heF]; exact hcF
  · rw [show out.subfieldKExponent = _ from heK]; exact hcK
  · rw [show out.deltaExponent = _ from heΔ]; exact hcΔ
  · rw [show out.dimensionExponentF = _ from hedF]; exact hcdF
  · rw [show out.dimensionExponentK = _ from hedK]; exact hcdK

/--
**§9.5 composition bridge.**

For a realized §9.5 input and its externals bundle, this produces the §18 composition over the
§9.3 outer RM-RR / §9.4 inner right-regular RM ⋄ Had-LR graphs: the `Section18CompositionInput`,
a `Section18Geometry` realizing the RM ⋄ Had codeword view (`innerLeftCodeword` /
`innerRightCodeword` / the consistency laws `reading_consistency` / `satisfaction_consistency`,
the inner-code relative-distance bound), and the per-tuple `Section18Section9` (the read map and
outer-target σ-construction), with the §9.3/§9.4 numeric bounds absorbed into the §9.5 witnesses.

The data come from the R2 construction `lemma95_r2ProducerData`, converted by
`Lemma95R2ProducerData.toR2Data`; the R1 source-domain matching follows from the R2 geometry's
composed-domain identity (`geometry_composedDomain_eq`), and `lemma95_compositionBridge_concrete`
assembles the bridge.

The §9.3/§9.4 outputs (`Lemma93FinalRMRRConstructionOutput` / `Lemma94OutputProfiled`) carry only
the abstract algorithms plus numeric bounds; they do not expose the RM ⋄ Had codeword geometry
needed by `Section18Geometry`.  That geometry is built from the RM-Hadamard code-domain
realization `lemma95_r2Realization` over the concrete `F^m × L^τ` source, rather than read off the
algorithms.  (The §18 model `honestGeom`/`honestSection9` lives over a fixed domain, `ZMod 29`,
and is not reused here.) -/
noncomputable def lemma95_compositionBridge
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals family input) :
    Lemma95CompositionBridge family.toRightDegreeReductionProfile lemma93PolyQ input.input :=
  -- The bridge is assembled from the R2 construction `lemma95_r2ProducerData` via
  -- `lemma95_compositionBridge_concrete`:
  --   * R1: source-domain matching follows from the R2 geometry's composed-domain
  --     identity; source/arity/count, size/block/degree products, and δ-min absorption are
  --     determined by the R2 data.
  --   * R2: the codeword data `innerPointEquiv`/`innerLeftCodeword`/`messageTransport` and the
  --     `satisfaction_consistency` σ-construction over the §9.3/§9.4 graphs.
  -- The §18 geometry over the §9.3/§9.4 outputs (Lemma 9.5) is supplied by
  -- `lemma95_r2ProducerData` from the `externals` bundle.
  by
    let rawInput := input.input
    let r2Producer : Lemma95R2ProducerData family input :=
      (lemma95_r2ProducerData family input externals).some
    let r2 : Lemma95R2Data := r2Producer.toR2Data
    let r1 : Lemma95R1Data family rawInput r2 := by
      let r1Producer : Lemma95R1ProducerData family input r2Producer := by
        exact
          { algorithm_sourceDomain_eq := by
              change r2Producer.geometry.composedDomain = input.input.sourceDomain
              exact r2Producer.geometry_composedDomain_eq }
      exact r1Producer.toR1Data
    exact lemma95_compositionBridge_concrete family rawInput r2 r1

/--
Lemma 9.5 of Moshkovitz–Raz: the final RM ⋄ Had edge-reading construction algorithm.

This declaration makes the paper's second final §9 assembly explicit.  It takes
the Lemma 9.3 polynomial `q`, the RM ⋄ Had domain with prime inner subfield `L`,
the auxiliary subfield `K`, and the same degree/subpower assumptions.  The output
is an edge-reading bipartite LDRC construction with the displayed size, block,
left-degree, right-degree, polynomial-list, and final four-term `δ_min` bounds.

The proof is the §18 composition (Lemma 8.9 / Lemma 18.1) of the §9.3 final outer RM-RR with the
§9.4 inner right-regular RM ⋄ Had-LR.  `lemma95_compositionBridge` builds the composition and its
RM ⋄ Had codeword geometry, and `lemma95_of_bridge` translates size/block/degrees/`δ_min`/`l_max`
from the Lemma 18.1 endpoint.  Each realized input comes with a `Lemma95R2Externals` bundle: the
§9.6 Corollary-17 and Theorem-18 parameter conditions.
-/
theorem lemma95_finalRMHadLR_construction :
    ∃ family : BipartiteExpanderFamily,
      NatTernaryPolynomialBound lemma93PolyQ ∧
        ∀ input :
          Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
            lemma93PolyQ,
          -- The §9.6 Corollary-17 / Theorem-18 parameter conditions, as for the §9.3
          -- `lemma93_finalRMRR_construction`: for each realized §9.5 input the
          -- construction uses the §9.6 field-largeness / field-tower coherence, the
          -- composed `δ_min`/inner-code smallness and the `|𝕃|`-large Hadamard threshold,
          -- all of which are conditions on the chosen parameters.
          Lemma95R2Externals family input →
          Nonempty
            (Lemma95FinalRMHadLRConstructionOutput family.toRightDegreeReductionProfile
              lemma93PolyQ input.input) := by
  obtain ⟨family⟩ := lemma53_bipartiteExpanders
  refine ⟨family, lemma93PolyQ_polynomialBound, fun input externals => ?_⟩
  exact ⟨lemma95_of_bridge (lemma95_compositionBridge family input externals)⟩

/--
**§16.3, Proposition 16.3: the projection step.**

This is the per-outer-vertex/label candidate-list construction the §16 composition invokes. The
paper proves it from Lemma 6.8 (the RM-RPR point-evaluation list decoder) applied to the inner
reader `G_in^{b_out} = input.inner.instanceOf tuple` over its `A`-side point vertices, with the
point-evaluation function `pe(a_in) = σ(ξ_out)`. Here we restate `lemma68_pointListDecoding`
(in `PCP.MRTwoQuery.PointListDecoding`) specialized to that inner instance.

It exposes, for the inner instance at a fixed tuple:
- a candidate list `gs : Finset` with `|gs| ≤ (2/δ)·l_max,in(δ)` (the `l_in'` list);
- for every right-assignment `CB`, a per-CB message list of length `≤ l_max,in(δ)` such that,
  for every left-assignment `CA`, the bad event (the edge satisfied, the point evaluation
  matches `pe`, i.e. `evalp(a_in, C_A(a_in)) = pe(a_in)`, and the edge reads no element
  of `{messages} ∩ {gs}`) has probability `≤ (soundnessConstant + 1)·δ`.

The hypothesis `hside : 2·√(d₁'/|F|) ≤ δ / l_max,in(δ)` is exactly the §16 distance side
condition (Lemma 6.8 needs the code-distance `1 − d₁'/|F|`); on the admissible range it is
forced by the third `δ_min` term `(2·b₁·√(d₁'/|F|))^(1/(b₂+1))` together with the polynomial
domination `l_max,in(δ) ≤ b₁/δ^b₂`. -/
theorem section16_projectionStep
    (inner : RMRPRConstructionAlgorithm)
    (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point)
    (pnt : (inner.instanceOf tuple).evalGraph.base.graph.A → inner.sourceDomain.Point)
    (hpnt : ∀ a, (inner.instanceOf tuple).evalGraph.point a = pnt a)
    (pe : (inner.instanceOf tuple).evalGraph.base.graph.A → inner.sourceDomain.Value)
    {ε δ : ℝ}
    (hε_nonneg : 0 ≤ ε)
    (hδ_min : (inner.instanceOf tuple).quality.deltaMin ≤ δ) (hδ_lt_one : δ < 1)
    (hlMax_pos : 0 < (inner.instanceOf tuple).quality.listMax.bound δ)
    (hside : 2 * Real.sqrt ε ≤ δ / (inner.instanceOf tuple).quality.listMax.bound δ)
    (hdist : PointRepetitionDistance pnt ε) :
    ∃ gs : Finset inner.sourceDomain.Decoded,
      ((gs.card : ℝ) ≤ (2 / δ) * (inner.instanceOf tuple).quality.listMax.bound δ) ∧
        ∀ (CB : (inner.instanceOf tuple).evalGraph.base.graph.B → inner.targetDomain.Decoded),
          ∃ messages : List inner.sourceDomain.Decoded,
            (messages.length : ℝ) ≤ (inner.instanceOf tuple).quality.listMax.bound δ ∧
              ∀ CA : (inner.instanceOf tuple).evalGraph.base.graph.A →
                  (inner.instanceOf tuple).SigmaA.Decoded,
                @Probability.eventProb (inner.instanceOf tuple).evalGraph.base.graph.Edge
                    (inner.instanceOf tuple).evalGraph.base.graph.fintypeEdge
                    (fun e =>
                      (inner.instanceOf tuple).evalGraph.base.graph.SatisfiesEdgeUnder CA CB e ∧
                        (inner.instanceOf tuple).evalGraph.PointEvalMatches CA pe
                          ((inner.instanceOf tuple).evalGraph.base.graph.left e) ∧
                        (∀ f, f ∈ messages → f ∈ gs →
                          ¬ (inner.instanceOf tuple).evalGraph.EdgeReadsUnder CA CB e f))
                  ≤ ((inner.instanceOf tuple).soundnessConstant + 1) * δ :=
  lemma68_pointListDecoding (inner.instanceOf tuple) pnt hpnt pe hε_nonneg hδ_min hδ_lt_one
    hlMax_pos hside hdist

/--
The full Section-18 realization produced by the paper's §9 algorithms.

For a `Section18CompositionInput` core, the §9 construction supplies the
geometric `F^m × L^τ` / `F^w × L^τ` view used by §18 and, for every composed
tuple, the two remaining §9 facts used by
`section18_section9_feeds_soundness` (the read identity and the
target-outer σ-construction). The threshold admissibility and absorption facts
are proved in `PCP.MRTwoQuery.Section18`. This bundle is not asserted for
arbitrary core inputs; it is paired with its core in `Section18RealizedCompositionInput`.
-/
structure Section18Realization (input : Section18CompositionInput) where
  geom : Section18Geometry input
  section9 :
    ∀ tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
        geom.composedDomain.Point,
      Section18Section9 input geom tupleD

/--
Realized input for Lemma 18.1.

`Section18CompositionInput` is the numeric/algorithmic core; because the lower-level
construction records permit arbitrary opaque `FunctionDomain`s, the §18 geometry cannot be
derived from that core alone, and this record pairs the core with its §18 realization.
-/
structure Section18RealizedCompositionInput where
  input : Section18CompositionInput
  realization : Section18Realization input

/--
Lemma 18.1 / Lemma 8.9 of Moshkovitz–Raz: the composition of an outer right-regular RM-RR
construction algorithm with an inner right-regular `RM ⋄ Had` left-reader construction
algorithm.

Unlike the modular theorem `lemma181_rmRight_hadamardLeft_composition_of_section9`, this does
not take the geometric view and the §9 data as separate hypotheses; they are part of the realized
§18 input.  The numeric and composed-reader parts are discharged by the modular §18 theorem.
-/
theorem lemma181_rmRight_hadamardLeft_composition (input : Section18RealizedCompositionInput) :
    Nonempty (Section18CompositionOutput input.input
      (lemma181ExplicitExponent input.input.toLemma181Input)) := by
  exact lemma181_rmRight_hadamardLeft_composition_of_section9 input.input input.realization.geom
    input.realization.section9

-- =============================================================================
-- Theorem 14: constants used to assemble the §6–18 construction into `Theorem14AssemblyData`,
-- for the proof of `theorem14_bipartiteLDRC_construction`.
-- =============================================================================

/-- **The subconstant Theorem-14 size overhead.**

The paper only claims an unspecified `n^{o(1)}` size factor and §9.6 leaves
polylogarithmic factors plus `2^((log n)^O(α))` to be absorbed after choosing `α`.
Using `1 / log log n` gives a concrete subconstant overhead large enough for that
absorption. -/
noncomputable def theorem14Overhead (n : ℕ) : ℝ :=
  if 3 ≤ n then 1 / Real.log (Real.log n) else 1

theorem theorem14Overhead_nonneg (n : ℕ) : 0 ≤ theorem14Overhead n := by
  unfold theorem14Overhead
  split
  · next h =>
    have hlog_ge_one : (1 : ℝ) ≤ Real.log n := by
      rw [← Real.log_exp (1 : ℝ)]
      apply Real.log_le_log (Real.exp_pos _)
      exact (le_of_lt Real.exp_one_lt_three).trans (by exact_mod_cast h)
    have hloglog : (0 : ℝ) ≤ Real.log (Real.log n) := Real.log_nonneg hlog_ge_one
    positivity
  · norm_num

/-- `theorem14Overhead n = 1 / log log n` tends to `0`: it is eventually below every `c > 0`. -/
theorem theorem14Overhead_subconstant :
    ∀ c : ℝ, 0 < c → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → theorem14Overhead n ≤ c := by
  intro c hc
  -- Since `log log n → ∞`, eventually `log log n ≥ 1/c`, hence `1/log log n ≤ c`.
  have hloglog_atTop :
      Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  have heventually :
      ∀ᶠ n : ℕ in Filter.atTop, (1 / c : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
    hloglog_atTop.eventually (Filter.eventually_ge_atTop (1 / c))
  rcases Filter.eventually_atTop.1 heventually with ⟨n₁, hn₁⟩
  refine ⟨max 3 n₁, ?_⟩
  intro n hn
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  unfold theorem14Overhead
  rw [ite_eq_left hn3]
  have hloglog : (1 / c : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
    hn₁ n (le_trans (le_max_right _ _) hn)
  have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) :=
    lt_of_lt_of_le (by positivity) hloglog
  rw [div_le_iff₀ hloglog_pos]
  calc (1 : ℝ) = c * (1 / c) := by field_simp
    _ ≤ c * Real.log (Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hloglog (le_of_lt hc)

/-- The explicit construction-level soundness constant for the Theorem 14 §9.3 outer
construction: §16 contributes `2 * inner + 2 + 2 * outer`, with the §9.2 exact inner bounded by
`section10ExactSoundnessConstant + 5` and the balanced §9.1 outer bounded by the
`balanceConstant ≤ 1` regime. -/
def theorem14OuterSoundnessConstant : ℝ :=
  (2 * (section10ExactSoundnessConstant + 5) + 2) +
    2 * (section10BalancedSoundnessConstant 1 + 5)

theorem theorem14OuterSoundnessConstant_pos : 0 < theorem14OuterSoundnessConstant := by
  have hexact : 0 < section10ExactSoundnessConstant := section10ExactSoundnessConstant_pos
  have hbalanced : 0 < section10BalancedSoundnessConstant 1 :=
    section10BalancedSoundnessConstant_pos (by norm_num : (0 : ℝ) ≤ 1)
  dsimp [theorem14OuterSoundnessConstant]
  linarith

/-- The explicit construction-level soundness constant for the final §18 RM-Hadamard
composition of Theorem 14.  Section 18 contributes `2 * inner + 3 + outer · Ktarget`; the inner
§9.4 RM-Hadamard constant is `12`, `theorem14OuterSoundnessConstant` bounds the §9.3 outer, and
the list-product scale `Ktarget = theorem14OuterTargetScaleConstant` (paper Lemma 18.1 / Prop 18.2
telescoping) multiplies the outer term: a fixed family constant carried in the soundness constant
rather than in the field floor. -/
def theorem14SoundnessConstant : ℝ :=
  ((2 * 12 + 2) + 1) +
    theorem14OuterSoundnessConstant * (theorem14OuterTargetScaleConstant : ℝ)

theorem theorem14SoundnessConstant_pos : 0 < theorem14SoundnessConstant := by
  have houter : 0 < theorem14OuterSoundnessConstant := theorem14OuterSoundnessConstant_pos
  have hK : (0 : ℝ) < (theorem14OuterTargetScaleConstant : ℝ) := by
    norm_num [theorem14OuterTargetScaleConstant]
  have : 0 < theorem14OuterSoundnessConstant * (theorem14OuterTargetScaleConstant : ℝ) :=
    mul_pos houter hK
  dsimp [theorem14SoundnessConstant]
  linarith


end

end
end PCP.MRTwoQuery
