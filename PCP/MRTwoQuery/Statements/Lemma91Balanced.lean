import PCP.MRTwoQuery.Statements.Lemma91

/-!
# Lemma 9.1, balanced variant: the outer RM-RR construction

The outer RM-RR construction of §9.1 of Moshkovitz–Raz, "Two Query PCP with Sub-Constant
Error", run through the balanced (max-degree) Construction 2 of §10. This file is one of the
modules re-exported by `PCP.MRTwoQuery.Statements.Core`.
-/

namespace PCP.MRTwoQuery
section

noncomputable section
/-! ## §9.1 outer RM-RR construction through the balanced Construction 2

A second §9.1 outer construction, alongside `lemma91_outerRMRR_construction_for`. Steps 1–3 use
the balanced (max-degree) Construction 2: the balanced clause of
`section10_lemma82BalancedMaxDegreeOutput`, the max-degree dimension-`4b` lift
`substSigmaA_maxDegree_rmLeftReader`, and the max-degree §13 right-degree reduction
`section13_rmLRMaxDegreeRightDegreeReduction`. Steps 4–5 (the §8.6 switch, the §13 RM-RR
right-degree reduction, and the bundle arguments) are those of the exact construction. The
result has the same type `Lemma91OuterRMRRConstructionOutput`, so it can be used in the §9.3
chain in place of the exact one; this works because the balanced §10 geometry is definitionally
the exact one (`section10Target`, `section10SigmaA`, `leftEvalValueEquiv = Equiv.refl F`).

The balanced curve list-decoding data and the MR21 / Theorem 18 regime conditions enter as the
hypothesis `Lemma82BalancedMaxDegreeMR21Data`, the balanced analogue of the exact
construction's `ldData`. -/

/-- **§9.1 (balanced) Step 1 (transparent):** the balanced Construction-2 max-degree §8.2 output
with its tuple-uniform edge carrier, built transparently (returns the `Σ` directly, not a
`Nonempty`) so the max-degree lift of Step 2 can read `sigmaAFixed = section10SigmaA` by `rfl`. -/
noncomputable def lemma91Step1Out82dBalanced
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    Σ out : Lemma82MaxDegreeRMLRConstructionOutput (lemma91ToLemma82Input input),
      MaxDegreeRMLeftReaderConstructionAlgorithm.UniformEdgeStructure out.algorithm := by
  classical
  let _ := realization.fieldK
  let _ := realization.fieldF
  let _ := realization.algebraKF
  let _ := realization.fintypeK
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let rinput := lemma91ToLemma82Input input
  let rrealization := lemma91ToLemma82Realization realization
  have hk_card : rinput.tupleArity < Fintype.card realization.F := by
    rw [rrealization.fieldCard_eq]
    exact rinput.tupleArity_lt_fieldCard
  let choice := (exists_section10BalancedCurveChoice
      (F := realization.F) (m := rinput.source.dimension) (k := rinput.tupleArity)
      (N := rinput.tupleCount)
      (C := balancedData.curveMultiplicity)
      balancedData.scalars balancedData.scalars_injective hk_card
      balancedData.ε_pos balancedData.ε_le_one balancedData.curveCount).some
  let bldData :=
    section10BalancedListDecodingData_of_mr21Regime
      (K := realization.K) (F := realization.F) (k := rinput.tupleArity)
      (d := rinput.source.encodingDegree) (ε := balancedData.ε)
      rinput.source rinput.decodingDegree_condition
      balancedData.scalars balancedData.scalars_injective
      rrealization.fieldCard_eq.symm balancedData.regime
  exact section10_lemma82BalancedMaxDegreeOutput (F := realization.F) rinput
    (K := realization.K)
    rrealization.subfieldCard_eq rrealization.fieldCard_eq rrealization.sourceDomain_eq
    balancedData.scalars balancedData.scalars_injective
    (section10BalancedSoundnessConstant balancedData.regime.balanceConstant)
    (section10BalancedSoundnessConstant_pos balancedData.regime.balanceConstant_nonneg)
    balancedData.tupleCount_pos balancedData.curveMultiplicity_pos
    balancedData.curveCount_upper (ldData := bldData) (choice := choice)

/-- The balanced Step-1 output's A-side fixed alphabet `sigmaAFixed` is the §10 dimension-4
Reed-Muller domain `RM(F, 4, (k+1)d, d')`, by `rfl` (`section10BalancedRMLRAlgorithm` is
transparent). -/
theorem lemma91Step1Out82dBalanced_sigmaAFixed_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    (lemma91Step1Out82dBalanced family input realization balancedData).fst.algorithm.sigmaAFixed =
      reedMullerFunctionDomain realization.F 4
        ((input.tupleArity + 1) * input.source.encodingDegree) input.source.decodingDegree
        input.encodingDegree_gap := by
  classical
  let _ := realization.fieldK
  let _ := realization.fieldF
  let _ := realization.algebraKF
  let _ := realization.fintypeK
  let _ := realization.fintypeF
  let _ := realization.decEqF
  rfl

/-- The balanced Step-1 output's target domain is the one-point §10 field-value domain
`fieldValueFunctionDomain F`, by `rfl` (`section10BalancedRMLRAlgorithm.targetDomain` is
`section10Target`, the same §10 base as in the exact construction). -/
theorem lemma91Step1Out82dBalanced_targetDomain_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    (lemma91Step1Out82dBalanced family input realization balancedData).fst.algorithm.targetDomain =
      fieldValueFunctionDomain realization.F := by
  classical
  let _ := realization.fieldK
  let _ := realization.fieldF
  let _ := realization.algebraKF
  let _ := realization.fintypeK
  let _ := realization.fintypeF
  let _ := realization.decEqF
  rfl

/-- The balanced Step-1 output's target dimension is `4` by `rfl` (transparent). -/
theorem lemma91Step1Out82dBalanced_target_dimension_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    (lemma91Step1Out82dBalanced family input realization balancedData).fst.algorithm.target.dimension = 4 :=
  (lemma91Step1Out82dBalanced family input realization balancedData).fst.target_dimension_eq

/-- The balanced Step-1 output's target encoding degree is `(k+1)d`. -/
theorem lemma91Step1Out82dBalanced_target_encodingDegree_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    (lemma91Step1Out82dBalanced family input realization balancedData).fst.algorithm.target.encodingDegree
      = (input.tupleArity + 1) * input.source.encodingDegree :=
  (lemma91Step1Out82dBalanced family input realization balancedData).fst.target_encodingDegree_eq

/-- The balanced Step-1 output's target decoding degree is `d'`. -/
theorem lemma91Step1Out82dBalanced_target_decodingDegree_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    (lemma91Step1Out82dBalanced family input realization balancedData).fst.algorithm.target.decodingDegree
      = input.source.decodingDegree :=
  (lemma91Step1Out82dBalanced family input realization balancedData).fst.target_decodingDegree_eq

/-- The balanced Step-1 target-power-reduction gap, derived from the §9.1 input's
`powerReduction_gap` (mirrors the inline obligation in the exact `lemma91Step2Lifted`). -/
theorem lemma91Step1Out82dBalanced_target_gap
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    let A := (lemma91Step1Out82dBalanced family input realization balancedData).fst.algorithm
    powerReductionTargetDimension A.target * A.target.encodingDegree ≤ A.target.decodingDegree := by
  intro A
  have hd : A.target.dimension = 4 :=
    lemma91Step1Out82dBalanced_target_dimension_eq family input realization balancedData
  have he : A.target.encodingDegree = (input.tupleArity + 1) * input.source.encodingDegree :=
    lemma91Step1Out82dBalanced_target_encodingDegree_eq family input realization balancedData
  have hdec : A.target.decodingDegree = input.source.decodingDegree :=
    lemma91Step1Out82dBalanced_target_decodingDegree_eq family input realization balancedData
  have hpow := input.powerReduction_gap
  unfold powerReductionTargetDimension at hpow ⊢
  rw [hd, he, hdec]
  exact hpow

/-- **§9.1 (balanced) Step 2 (lift form):** the balanced max-degree §10 RM-LR with its A-side
alphabet materialized to the dimension-`4b` Reed-Muller domain `RM(F, 4b, 4b, ⌊d'/((k+1)d)⌋)`
by the max-degree lift `substSigmaA_maxDegree_rmLeftReader`, with the same `target`-profile
power reduction. The max-degree analogue of `lemma91Step2Lifted`. -/
noncomputable def lemma91Step2LiftedBalanced
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    MaxDegreeRMLeftReaderConstructionAlgorithm := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let out82bal := lemma91Step1Out82dBalanced family input realization balancedData
  exact substSigmaA_maxDegree_rmLeftReader (F := realization.F) out82bal.fst.algorithm
    4 ((input.tupleArity + 1) * input.source.encodingDegree) input.source.decodingDegree
    input.encodingDegree_gap
    (Nat.mul_pos (Nat.succ_pos _) input.source.encodingDegree_pos)
    (lemma91Step1Out82dBalanced_sigmaAFixed_eq family input realization balancedData)
    (by simpa using lemma91_bitBudget_le family input)
    (lemma91Step1Out82dBalanced_target_gap family input realization balancedData)
    (by
      rw [lemma91Step1Out82dBalanced_target_dimension_eq family input realization balancedData]
      norm_num)

/-- The balanced Step-2 lift's tuple-uniform edge carrier, transported from Step-1's. -/
noncomputable def lemma91Step2LiftedBalanced_uniformEdge
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    MaxDegreeRMLeftReaderConstructionAlgorithm.UniformEdgeStructure
      (lemma91Step2LiftedBalanced family input realization balancedData) := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let out82bal := lemma91Step1Out82dBalanced family input realization balancedData
  exact substSigmaA_maxDegree_rmLeftReader_uniformEdge (F := realization.F)
    out82bal.fst.algorithm out82bal.snd
    4 ((input.tupleArity + 1) * input.source.encodingDegree) input.source.decodingDegree
    input.encodingDegree_gap
    (Nat.mul_pos (Nat.succ_pos _) input.source.encodingDegree_pos)
    (lemma91Step1Out82dBalanced_sigmaAFixed_eq family input realization balancedData)
    (by simpa using lemma91_bitBudget_le family input)
    (lemma91Step1Out82dBalanced_target_gap family input realization balancedData)
    (by
      rw [lemma91Step1Out82dBalanced_target_dimension_eq family input realization balancedData]
      norm_num)

/-- The balanced Step-2 lift preserves `quality` (`substSigmaA_maxDegree_rmLeftReader` copies
`quality := A.quality`), so the lift's `quality.deltaMin` equals the §10 balanced base value
`rmLeftReaderDeltaMin`.  Balanced analog of `lemma91Step2Lifted_deltaMin_eq`. -/
theorem lemma91Step2LiftedBalanced_deltaMin_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    (lemma91Step2LiftedBalanced family input realization balancedData).quality.deltaMin
      = rmLeftReaderDeltaMin input.source input.subfieldCard input.tupleArity := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let out82bal := lemma91Step1Out82dBalanced family input realization balancedData
  -- `lemma91Step2LiftedBalanced.quality = out82bal.fst.algorithm.quality` by `rfl` (lift copies
  -- `quality`).  `out82bal.fst.deltaMin_eq` gives the §10 balanced base value.
  show out82bal.fst.algorithm.quality.deltaMin = _
  exact out82bal.fst.deltaMin_eq

/-- Balanced Step-2 (lift form): the reduced minimum-distance input needed by Lemma 8.5,
stated about the dim-4b lifted max-degree algorithm.  Balanced analog of
`lemma91Step2Lifted_reduced_deltaMin_lt_one`. -/
theorem lemma91Step2LiftedBalanced_reduced_deltaMin_lt_one
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile input.Delta
      (lemma91Step2LiftedBalanced family input realization balancedData).quality.deltaMin < 1 := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  rw [lemma91Step2LiftedBalanced_deltaMin_eq family input realization balancedData]
  exact input.reduced_deltaMin_lt_one

/-- **§9.1 (balanced) Step 3:** the max-degree §13 right-degree reduction
(`section13_rmLRMaxDegreeRightDegreeReduction`) applied to the balanced Step-2 (lifted,
dimension `4b`) max-degree RM-LR, with its tuple-uniform edge carrier. The result is a
`Lemma85MaxDegreeRMLRRightDegreeReductionOutput` whose `.algorithm` is a right-regular
`RMLeftReaderConstructionAlgorithm`, the input expected by the exact §8.6 switch and §13
reduction. -/
noncomputable def lemma91Step3Out85_1Balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    Lemma85MaxDegreeRMLRRightDegreeReductionOutput
      { profile := family.toRightDegreeReductionProfile
        Delta := input.Delta
        Delta_pos := input.Delta_pos
        algorithm := lemma91Step2LiftedBalanced family input realization balancedData
        edgeUniform := lemma91Step2LiftedBalanced_uniformEdge family input realization balancedData
        reduced_deltaMin_lt_one :=
          lemma91Step2LiftedBalanced_reduced_deltaMin_lt_one family input realization
            balancedData } := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  exact (section13_rmLRMaxDegreeRightDegreeReduction family
      { profile := family.toRightDegreeReductionProfile
        Delta := input.Delta
        Delta_pos := input.Delta_pos
        algorithm := lemma91Step2LiftedBalanced family input realization balancedData
        edgeUniform := lemma91Step2LiftedBalanced_uniformEdge family input realization balancedData
        reduced_deltaMin_lt_one :=
          lemma91Step2LiftedBalanced_reduced_deltaMin_lt_one family input realization
            balancedData } rfl).some

/-- Balanced Step-4 switching-sides gap condition for the balanced Step-3 RM-LR.  Balanced
analog of `lemma91Step3_switchDeltaMin_lt_one`. -/
theorem lemma91Step3Balanced_switchDeltaMin_lt_one
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    switchingSidesDeltaMin
      (lemma91Step3Out85_1Balanced family input realization
        balancedData).algorithm.quality.deltaMin < 1 := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let lift := lemma91Step2LiftedBalanced family input realization balancedData
  let out85_1 := lemma91Step3Out85_1Balanced family input realization balancedData
  have hred1 := lemma91Step2LiftedBalanced_reduced_deltaMin_lt_one family input realization
    balancedData
  have hdm85_1 : out85_1.algorithm.quality.deltaMin =
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile input.Delta
        lift.quality.deltaMin :=
    out85_1.deltaMin_eq
  rw [switchingSidesDeltaMin, hdm85_1]
  calc Real.sqrt (rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile input.Delta
          lift.quality.deltaMin)
      < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt (rightDegreeReductionDeltaMin_nonneg _ _ _) hred1
    _ = 1 := Real.sqrt_one

/-- Balanced Step-3 fixed left alphabet is the dimension-`4b` Reed-Muller domain
`RM(F, 4b, 4b, ⌊d'/((k+1)d)⌋)` materialized by the max-degree lift
(`substSigmaA_maxDegree_rmLeftReader`). Balanced analogue of `lemma91Step3_sigmaAFixed_eq`. -/
theorem lemma91Step3Balanced_sigmaAFixed_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    (lemma91Step3Out85_1Balanced family input realization balancedData).algorithm.sigmaAFixed =
      reedMullerFunctionDomain realization.F
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (input.source.decodingDegree /
          ((input.tupleArity + 1) * input.source.encodingDegree))
        (by simpa using lemma91_bitBudget_le family input) := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let out85_1 := lemma91Step3Out85_1Balanced family input realization balancedData
  -- The §13 max-degree reduction copies `sigmaAFixed := input.algorithm.sigmaAFixed`, where the
  -- input algorithm is the balanced lift whose `sigmaAFixed` is the materialized dim-4b RM domain.
  rw [out85_1.sigmaAFixed_eq]
  exact substSigmaA_maxDegree_rmLeftReader_sigmaAFixed (F := realization.F)
    (lemma91Step1Out82dBalanced family input realization balancedData).fst.algorithm
    4 ((input.tupleArity + 1) * input.source.encodingDegree) input.source.decodingDegree
    input.encodingDegree_gap
    (Nat.mul_pos (Nat.succ_pos _) input.source.encodingDegree_pos)
    (lemma91Step1Out82dBalanced_sigmaAFixed_eq family input realization balancedData)
    (by simpa using lemma91_bitBudget_le family input)
    (lemma91Step1Out82dBalanced_target_gap family input realization balancedData)
    (by
      rw [lemma91Step1Out82dBalanced_target_dimension_eq family input realization balancedData]
      norm_num)

/-- Balanced Step-3 B-vertex alphabet coherence: the §9.1 balanced right-degree-reduced lift
RM-LR's A-side alphabet `sigmaAFixed = RM(F, 4b, 4b, ⌊d'/((k+1)d)⌋)` has point cardinality
`|F|^{4b}`, matching its `target` profile.  Balanced analog of
`lemma91Step3_targetDomain_card_coherent`. -/
theorem lemma91Step3Balanced_targetDomain_card_coherent
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    Fintype.card
        (lemma91Step3Out85_1Balanced family input realization balancedData).algorithm.sigmaAFixed.Point
      = (lemma91Step3Out85_1Balanced family input realization balancedData).algorithm.target.fieldCard ^
          (lemma91Step3Out85_1Balanced family input realization balancedData).algorithm.target.dimension := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let out82bal := (lemma91Step1Out82dBalanced family input realization balancedData).fst
  let lift := lemma91Step2LiftedBalanced family input realization balancedData
  let out85_1 := lemma91Step3Out85_1Balanced family input realization balancedData
  -- `RM(F, 4b, …)` has `|F|^{4b}` points.
  rw [lemma91Step3Balanced_sigmaAFixed_eq family input realization balancedData,
      reedMullerFunctionDomain_point_card]
  -- The target is `powerReductionTarget out82bal.target`: field size `|F|`, dimension `4b`.
  have htgtFC : out85_1.algorithm.target.fieldCard = Fintype.card realization.F := by
    rw [out85_1.target_eq]
    show (lift.target).fieldCard = _
    show out82bal.algorithm.target.fieldCard = _
    rw [out82bal.target_fieldCard_eq, realization.fieldCard_eq]
  have htgtDim : out85_1.algorithm.target.dimension
      = 4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1) := by
    rw [out85_1.target_eq]
    show powerReductionTargetDimension out82bal.algorithm.target = _
    unfold powerReductionTargetDimension
    rw [out82bal.target_dimension_eq, out82bal.target_encodingDegree_eq]
  rw [htgtFC, htgtDim]

/-- Balanced Step-4 with data: the §8.6 switch-data enumeration for the balanced Step-3 RM-LR.
This is the exact §8.6 switch (`lemma86Output_withData`) applied to the right-regular
`RMLeftReaderConstructionAlgorithm` produced by the max-degree §13 reduction. -/
noncomputable def lemma91Step4SwitchDataBalanced
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    Lemma86SwitchingSidesOutputWithData
      { algorithm := (lemma91Step3Out85_1Balanced family input realization balancedData).algorithm
        switched_deltaMin_lt_one :=
          lemma91Step3Balanced_switchDeltaMin_lt_one family input realization balancedData
        targetDomain_card_coherent :=
          lemma91Step3Balanced_targetDomain_card_coherent family input realization balancedData } :=
  lemma86Output_withData
    { algorithm := (lemma91Step3Out85_1Balanced family input realization balancedData).algorithm
      switched_deltaMin_lt_one :=
        lemma91Step3Balanced_switchDeltaMin_lt_one family input realization balancedData
      targetDomain_card_coherent :=
        lemma91Step3Balanced_targetDomain_card_coherent family input realization balancedData }

/-- Balanced Step-3 target domain is the one-point field-value domain from §10.  Balanced analog
of `lemma91Step3_targetDomain_eq`. -/
theorem lemma91Step3Balanced_targetDomain_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    (lemma91Step3Out85_1Balanced family input realization balancedData).algorithm.targetDomain =
      fieldValueFunctionDomain realization.F := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let out82bal := (lemma91Step1Out82dBalanced family input realization balancedData).fst
  let out85_1 := lemma91Step3Out85_1Balanced family input realization balancedData
  rw [out85_1.targetDomain_eq]
  -- `lift.targetDomain = out82bal.algorithm.targetDomain` by `rfl` (the max-degree lift copies
  -- `targetDomain := A.targetDomain`; cf. `substSigmaA_maxDegree_rmLeftReader_targetDomain`).
  show out82bal.algorithm.targetDomain = _
  -- The §10 balanced base's `targetDomain` is the field-value domain (paper §10 C2 geometry).
  exact lemma91Step1Out82dBalanced_targetDomain_eq family input realization balancedData

/-- Balanced Step-3 source domain is the original §9.1 source Reed-Muller domain.  Balanced
analog of `lemma91Step3_sourceDomain_eq`. -/
theorem lemma91Step3Balanced_sourceDomain_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    (lemma91Step3Out85_1Balanced family input realization balancedData).algorithm.sourceDomain =
      reedMullerFunctionDomain realization.F input.source.dimension input.source.encodingDegree
        input.source.decodingDegree input.source.encodingDegree_le_decodingDegree := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let out82bal := (lemma91Step1Out82dBalanced family input realization balancedData).fst
  let out85_1 := lemma91Step3Out85_1Balanced family input realization balancedData
  rw [out85_1.sourceDomain_eq]
  -- `lift.sourceDomain = out82bal.algorithm.sourceDomain` by `rfl`
  -- (`substSigmaA_maxDegree_rmLeftReader_sourceDomain`).
  show out82bal.algorithm.sourceDomain = _
  rw [out82bal.sourceDomain_eq]
  exact (lemma91ToLemma82Realization realization).sourceDomain_eq

/-- Balanced Step-3 source values are the base field.  Balanced analog of
`lemma91Step3_sourceValue_eq`. -/
theorem lemma91Step3Balanced_sourceValue_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    (lemma91Step3Out85_1Balanced family input realization balancedData).algorithm.sourceDomain.Value =
      realization.F := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  rw [lemma91Step3Balanced_sourceDomain_eq family input realization balancedData]
  rfl

/-- The balanced §8.6 switch data has the same fixed left alphabet as the balanced Step-3
RM-LR.  Balanced analog of `lemma91Step4_switchSigmaFixed_eq`. -/
theorem lemma91Step4Balanced_switchSigmaFixed_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    (lemma91Step4SwitchDataBalanced family input realization balancedData).switchData.sigmaAFixed =
      reedMullerFunctionDomain realization.F
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (input.source.decodingDegree /
          ((input.tupleArity + 1) * input.source.encodingDegree))
        (by simpa using lemma91_bitBudget_le family input) :=
  lemma91Step3Balanced_sigmaAFixed_eq family input realization balancedData

/--
Lemma 9.1 of Moshkovitz–Raz, balanced version: the outer RM-RR construction, as the five-step
§9.1 chain through the balanced (max-degree) Construction 2:

  Lemma 8.2 (balanced max-degree RM-LR generation, `D ↦ D₁`)  →  Lemma 8.4(1)/§12 lift to
    dimension `4b` (power reduction and alphabet materialization, `D₁ ↦ D̃`)  →  Lemma 8.5(1)
    max-degree (right-degree reduction, right-regular RM-LR)  →  Lemma 8.6(1) (switching
    sides, RM-RR)  →  Lemma 8.5(4) (right-degree reduction, RM-RR).

Steps 1–3 are the balanced max-degree steps (`lemma91Step1Out82dBalanced`, which is
`section10_lemma82BalancedMaxDegreeOutput` with the balanced clause `𝕂 ⊊ 𝔽`;
`lemma91Step2LiftedBalanced`, the max-degree §12 lift `substSigmaA_maxDegree_rmLeftReader`;
`lemma91Step3Out85_1Balanced`, the max-degree §13 reduction
`section13_rmLRMaxDegreeRightDegreeReduction`). Steps 4–5 are the exact §8.6 switch
(`lemma86Output_withData`) and §13 RM-RR reduction (`lemma85RMRROutput_withData`), applied to
the right-regular `RMLeftReaderConstructionAlgorithm` produced by Step 3.

The output type `Lemma91OuterRMRRConstructionOutput` is that of the exact
`lemma91_outerRMRR_construction_for`, so this construction can replace it in the §9.3/§9.6
chain. The degree arithmetic is the same as in the exact construction: `degLeft = T²` (from two
§13 reductions), `degRight = T`, size factor `Δ²`. The balanced curve list-decoding data and the
MR21 / Theorem 18 regime conditions (list decoding over the proper tower
`𝕂 = GF(p^{g₁}) ⊊ 𝔽`) enter as the hypothesis `Lemma82BalancedMaxDegreeMR21Data`, the balanced
analogue of the exact construction's `ldData`. -/
noncomputable def lemma91_outerRMRR_construction_for_balanced (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    Lemma91OuterRMRRConstructionOutput 12 family.toRightDegreeReductionProfile input := by
  classical
  let _ := realization.fieldK
  let _ := realization.fieldF
  let _ := realization.algebraKF
  let _ := realization.fintypeK
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let profile := family.toRightDegreeReductionProfile
  -- Step 1: balanced max-degree Lemma 8.2 (the balanced clause 𝕂 ⊊ 𝔽, from the MR21 regime data).
  let out82bal := (lemma91Step1Out82dBalanced family input realization balancedData).fst
  -- Step 2 (§12 max-degree lift): the dim-4b alphabet-materialization lift.
  let lift := lemma91Step2LiftedBalanced family input realization balancedData
  have hredLift : rightDegreeReductionDeltaMin profile input.Delta
      lift.quality.deltaMin < 1 :=
    lemma91Step2LiftedBalanced_reduced_deltaMin_lt_one family input realization balancedData
  -- Step 3: max-degree Lemma 8.5(1) — right-degree reduction, right-regular RM-LR `A₃`.
  let out85_1 := lemma91Step3Out85_1Balanced family input realization balancedData
  have hdm85_1 : out85_1.algorithm.quality.deltaMin
      = rightDegreeReductionDeltaMin profile input.Delta lift.quality.deltaMin :=
    out85_1.deltaMin_eq
  have hsw : switchingSidesDeltaMin out85_1.algorithm.quality.deltaMin < 1 :=
    lemma91Step3Balanced_switchDeltaMin_lt_one family input realization balancedData
  -- Step 4: Lemma 8.6(1) — switching sides (the exact §8.6 switch on the right-regular RM-LR).
  let out86d := lemma86Output_withData
    { algorithm := out85_1.algorithm
      switched_deltaMin_lt_one := hsw
      targetDomain_card_coherent :=
        lemma91Step3Balanced_targetDomain_card_coherent family input realization balancedData }
  let out86 := out86d.base
  -- Step 5: Lemma 8.5(4) — right-degree reduction, RM-RR `A₅` (the exact §13 RM-RR reduction).
  have hdm86 : out86.algorithm.quality.deltaMin
      = switchingSidesDeltaMin out85_1.algorithm.quality.deltaMin := out86.deltaMin_eq
  have hred2 : rightDegreeReductionDeltaMin profile input.Delta
      out86.algorithm.quality.deltaMin < 1 := by
    rw [hdm86, switchingSidesDeltaMin, hdm85_1]
    exact rightDegreeReductionDeltaMin_lt_one_of_lt_one hredLift
  let out85_4d := lemma85RMRROutput_withData family
    { profile := profile, Delta := input.Delta, algorithm := out86.algorithm
      Delta_pos := input.Delta_pos
      reduced_deltaMin_lt_one := hred2 } rfl
  let out85_4 := out85_4d.base
  -- `lift` copies `params`/`quality`, and the §13/§8.6 reductions pass `target`, `source`, the
  -- tuple data, degree, size and block through unchanged.
  have htgt : out85_4.algorithm.target = lift.target := by
    rw [out85_4.target_eq, out86.target_eq, out85_1.target_eq]
  have hsrc : out85_4.algorithm.source = input.source := by
    rw [out85_4.source_eq, out86.source_eq, out85_1.source_eq]
    show out82bal.algorithm.source = input.source
    rw [out82bal.source_eq]
  have hta : out85_4.algorithm.tupleArity = input.tupleArity := by
    rw [out85_4.tupleArity_eq, out86.tupleArity_eq, out85_1.tupleArity_eq]
    show out82bal.algorithm.tupleArity = input.tupleArity
    rw [out82bal.tupleArity_eq]
  have htc : out85_4.algorithm.tupleCount = input.tupleCount := by
    rw [out85_4.tupleCount_eq, out86.tupleCount_eq, out85_1.tupleCount_eq]
    show out82bal.algorithm.tupleCount = input.tupleCount
    rw [out82bal.tupleCount_eq]
  have hF82 : out82bal.algorithm.target.fieldCard = input.source.fieldCard :=
    out82bal.target_fieldCard_eq
  have hdim82 : out82bal.algorithm.target.dimension = 4 := out82bal.target_dimension_eq
  have henc82 : out82bal.algorithm.target.encodingDegree
      = (input.tupleArity + 1) * input.source.encodingDegree := out82bal.target_encodingDegree_eq
  have hdec82 : out82bal.algorithm.target.decodingDegree = input.source.decodingDegree :=
    out82bal.target_decodingDegree_eq
  have htgtF : out85_4.algorithm.target.fieldCard = input.source.fieldCard := by
    rw [htgt]
    show out82bal.algorithm.target.fieldCard = input.source.fieldCard
    rw [hF82]
  have htgtDim : out85_4.algorithm.target.dimension
      = powerReductionTargetDimension out82bal.algorithm.target := by
    rw [htgt]; rfl
  have htgtEnc : out85_4.algorithm.target.encodingDegree
      = powerReductionTargetDimension out82bal.algorithm.target := by
    rw [htgt]; rfl
  have hdegRight : out85_4.algorithm.params.degRight = profile.T input.Delta := out85_4.degRight_eq
  have hdegLeft : out85_4.algorithm.params.degLeft = profile.T input.Delta ^ (2 : ℕ) := by
    rw [out85_4.degLeft_eq, out86.degLeft_eq, out85_1.degRight_eq]; ring
  have hdepth : out85_4.algorithm.params.depth = 1 := by
    rw [out85_4.depth_eq, out86.depth_eq]
  refine ({ algorithm := out85_4.algorithm
            source_eq := hsrc
            target_fieldCard_eq := htgtF
            target_dimension_eq_encodingDegree := by rw [htgtDim, htgtEnc]
            target_dimension_ge_four := ?tgtge4
            target_dimension_le := ?tgtle
            target_dimension_eq_powerReduction := ?tgtdimpr
            target_decodingDegree_eq := ?tgtdec
            tupleArity_eq := hta
            tupleCount_eq := htc
            depth_eq := hdepth
            degLeft_eq := hdegLeft
            degRight_eq := hdegRight
            size_bound := ?size
            block_bound := ?block
            deltaMin_bound := ?deltaMin
            listMax_eq := ?listMax } :
          Lemma91OuterRMRRConstructionOutput 12 family.toRightDegreeReductionProfile input)
  case tgtge4 =>
    rw [htgtDim]
    apply powerReductionTargetDimension_ge_four
    · rw [hdim82]
    · rw [henc82]
      have hep := input.source.encodingDegree_pos
      have h1 : 1 ≤ input.tupleArity + 1 := by omega
      calc 1 = 1 * 1 := by ring
        _ ≤ (input.tupleArity + 1) * input.source.encodingDegree := Nat.mul_le_mul h1 hep
  case tgtle =>
    rw [htgtDim]
    unfold powerReductionTargetDimension
    rw [hdim82, henc82]
    push_cast
    exact_mod_cast input.c0_dimension_bound
  case tgtdimpr =>
    rw [htgtDim]
    unfold powerReductionTargetDimension
    rw [hdim82, henc82]
  case tgtdec =>
    rw [htgt]
    show out82bal.algorithm.target.decodingDegree / out82bal.algorithm.target.encodingDegree = _
    simp only [hdec82, henc82]
  case listMax =>
    have hl2 : ∀ δ : ℝ, lift.quality.listMax.bound δ = twoOverDeltaListMax δ := by
      intro δ
      show out82bal.algorithm.quality.listMax.bound δ = twoOverDeltaListMax δ
      rw [out82bal.listMax_eq δ]
    intro δ
    exact lemma91_listMax_eq _ _ _ _
      (fun δ => out85_4.listMax_eq δ) (fun δ => out86.listMax_eq δ)
      (fun δ => out85_1.listMax_eq δ) hl2 δ
  case size =>
    obtain ⟨C₅, hC₅, h85_4size, _⟩ := out85_4.size_bound
    obtain ⟨C₃, hC₃, h85_1size, _⟩ := out85_1.size_bound
    obtain ⟨C₂, c, hC₂, hc, h82size⟩ := out82bal.size_bound
    have hsizeLift : lift.params.size = out82bal.algorithm.params.size := rfl
    have hsize86 : out86.algorithm.params.size = out85_1.algorithm.params.size := out86.size_eq
    refine lemma91_size_bridge out85_4.algorithm.params.size out86.algorithm.params.size
      out85_1.algorithm.params.size lift.params.size out82bal.algorithm.params.size
      input.tupleCount input.source.fieldCard input.subfieldCard input.source.dimension
      input.Delta C₅ C₃ C₂ c hC₅ hC₃ hC₂ hc ?_ hsize86 ?_ hsizeLift ?_
    · exact h85_4size
    · exact h85_1size
    · have hfpow : ((input.source.fieldCard ^ input.source.dimension : ℕ) : ℝ)
          = Real.rpow (input.source.fieldCard : ℝ) (input.source.dimension : ℝ) := by
        rw [show Real.rpow (input.source.fieldCard : ℝ) (input.source.dimension : ℝ)
              = (input.source.fieldCard : ℝ) ^ (input.source.dimension : ℝ) from rfl,
            Real.rpow_natCast]
        push_cast; ring
      calc ((out82bal.algorithm.params.size : ℕ) : ℝ)
          ≤ C₂ * ((input.tupleCount : ℝ) +
              Real.rpow (input.source.fieldCard : ℝ) (input.source.dimension : ℝ)) *
              Real.rpow (input.source.fieldCard : ℝ) c *
              Real.rpow (input.subfieldCard : ℝ) (2 * (input.source.dimension : ℝ)) := h82size
        _ = C₂ * (((input.tupleCount + input.source.fieldCard ^ input.source.dimension : ℕ) : ℝ)) *
              Real.rpow (input.source.fieldCard : ℝ) c *
              Real.rpow (input.subfieldCard : ℝ) (2 * (input.source.dimension : ℝ)) := by
            have hsum : (((input.tupleCount + input.source.fieldCard ^ input.source.dimension : ℕ) : ℝ))
                = (input.tupleCount : ℝ) +
                  Real.rpow (input.source.fieldCard : ℝ) (input.source.dimension : ℝ) := by
              rw [Nat.cast_add, hfpow]
            rw [hsum]
  case block =>
    obtain ⟨C₂, c, hC₂, hc, hLiftBlock⟩ := block_bound_witness lift.params.block
      ((input.tupleArity + 1) * input.source.encodingDegree) 4 input.source.fieldCard
    obtain ⟨CT, hCT, hTle⟩ := degRight_helper profile input.Delta input.Delta_pos
    have hb85_4 : out85_4.algorithm.params.block = out86.algorithm.params.block := out85_4.block_eq
    have hb86 : out86.algorithm.params.block
        = out85_1.algorithm.params.degRight * out85_1.algorithm.params.block := out86.block_eq
    have hb85_1 : out85_1.algorithm.params.block = lift.params.block := out85_1.block_eq
    have hdR85_1 : out85_1.algorithm.params.degRight = profile.T input.Delta := out85_1.degRight_eq
    have hb5eq : ((out85_4.algorithm.params.block : ℕ) : ℝ)
        = ((profile.T input.Delta : ℕ) : ℝ) * ((lift.params.block : ℕ) : ℝ) := by
      rw [hb85_4, hb86, hb85_1, hdR85_1]; push_cast; ring
    have hfin := lemma91_block_bridge out85_4.algorithm.params.block (profile.T input.Delta)
      lift.params.block input.tupleArity input.source.encodingDegree 4
      input.Delta input.source.fieldCard C₂ CT c hC₂ hCT hc hb5eq hTle hLiftBlock
    exact hfin
  case deltaMin =>
    have hdmLift : lift.quality.deltaMin
        = rmLeftReaderDeltaMin input.source input.subfieldCard input.tupleArity :=
      lemma91Step2LiftedBalanced_deltaMin_eq family input realization balancedData
    have hchain : out85_4.algorithm.quality.deltaMin
        = rightDegreeReductionDeltaMin profile input.Delta
            (Real.sqrt (rightDegreeReductionDeltaMin profile input.Delta
              (rmLeftReaderDeltaMin input.source input.subfieldCard input.tupleArity))) := by
      rw [out85_4.deltaMin_eq, hdm86, switchingSidesDeltaMin, hdm85_1, hdmLift]
    have hkF : input.tupleArity ≤ input.source.fieldCard / 2 := input.tupleArity_le_half_fieldCard
    have hFcard : 2 ≤ input.source.fieldCard := by
      have := input.source.one_lt_fieldCard; omega
    have hdim : 1 ≤ input.source.dimension := by
      have := input.dimension_gt_four; omega
    have hτlt : (1 : ℝ) / Real.rpow ((profile.T input.Delta : ℕ) : ℝ)
        (1 - profile.alpha) < 1 :=
      rightDegreeReduction_invT_lt_one (by rw [hdmLift] at hredLift; exact hredLift)
    exact lemma91_deltaMin_witness input.source input.subfieldCard input.tupleArity input.Delta profile
      input.one_le_tupleArity hkF hFcard hdim input.Delta_pos hτlt
      out85_4.algorithm.quality.deltaMin hchain

/-- **Size bound with field exponent `c₁ ≤ 6` for the balanced §9.1 outer construction.**

The balanced §9.1 outer construction (`lemma91_outerRMRR_construction_for_balanced`) inherits
the field exponent `c₁ = 6` of the §10 balanced base (the `|F|^6` factor from constrained labels
and left vertices); the §9.1 right-degree reductions keep it (`lemma91_size_bridge_capped` takes
`c' := c`). The `size_bound` field of the output only asserts that some exponent exists, so this
theorem states the bound `c ≤ 6` separately. It is used for the Theorem 14 size budget, where the
composed outer field exponent `η = c₁ + c₂·(4b)` needs `c₁ ≤ 6` (`4b` is the target dimension `w`
of the §9.3 output). The proof takes `out82bal.size_bound_cap` (the `c ≤ 6` field of the §8.2
balanced max-degree output) through the capped §9.1 size bound. -/
theorem lemma91_outerRMRR_construction_for_balanced_size_bound_capped
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ c ≤ 6 ∧
      C ≤ rightDegreeReductionSizeConst family.toRightDegreeReductionProfile *
            rightDegreeReductionSizeConst family.toRightDegreeReductionProfile * 3 ∧
      (((lemma91_outerRMRR_construction_for_balanced family input realization
          balancedData).algorithm.params.size : ℕ) : ℝ) ≤
        C *
          (((input.tupleCount + input.source.fieldCard ^ input.source.dimension : ℕ) : ℝ)) *
          Real.rpow (input.source.fieldCard : ℝ) c *
          Real.rpow (input.subfieldCard : ℝ) (2 * (input.source.dimension : ℝ)) *
          (input.Delta : ℝ) ^ (2 : ℕ) := by
  classical
  let _ := realization.fieldK
  let _ := realization.fieldF
  let _ := realization.algebraKF
  let _ := realization.fintypeK
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let profile := family.toRightDegreeReductionProfile
  let out82bal := (lemma91Step1Out82dBalanced family input realization balancedData).fst
  let lift := lemma91Step2LiftedBalanced family input realization balancedData
  let out85_1 := lemma91Step3Out85_1Balanced family input realization balancedData
  have hredLift : rightDegreeReductionDeltaMin profile input.Delta
      lift.quality.deltaMin < 1 :=
    lemma91Step2LiftedBalanced_reduced_deltaMin_lt_one family input realization balancedData
  have hdm85_1 : out85_1.algorithm.quality.deltaMin
      = rightDegreeReductionDeltaMin profile input.Delta lift.quality.deltaMin :=
    out85_1.deltaMin_eq
  have hsw : switchingSidesDeltaMin out85_1.algorithm.quality.deltaMin < 1 :=
    lemma91Step3Balanced_switchDeltaMin_lt_one family input realization balancedData
  let out86d := lemma86Output_withData
    { algorithm := out85_1.algorithm
      switched_deltaMin_lt_one := hsw
      targetDomain_card_coherent :=
        lemma91Step3Balanced_targetDomain_card_coherent family input realization balancedData }
  let out86 := out86d.base
  have hdm86 : out86.algorithm.quality.deltaMin
      = switchingSidesDeltaMin out85_1.algorithm.quality.deltaMin := out86.deltaMin_eq
  have hred2 : rightDegreeReductionDeltaMin profile input.Delta
      out86.algorithm.quality.deltaMin < 1 := by
    rw [hdm86, switchingSidesDeltaMin, hdm85_1]
    exact rightDegreeReductionDeltaMin_lt_one_of_lt_one hredLift
  let out85_4d := lemma85RMRROutput_withData family
    { profile := profile, Delta := input.Delta, algorithm := out86.algorithm
      Delta_pos := input.Delta_pos
      reduced_deltaMin_lt_one := hred2 } rfl
  let out85_4 := out85_4d.base
  -- The construction's algorithm is definitionally `out85_4.algorithm`, so its size matches.
  show ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ c ≤ 6 ∧
      C ≤ rightDegreeReductionSizeConst family.toRightDegreeReductionProfile *
            rightDegreeReductionSizeConst family.toRightDegreeReductionProfile * 3 ∧
      ((out85_4.algorithm.params.size : ℕ) : ℝ) ≤
        C *
          (((input.tupleCount + input.source.fieldCard ^ input.source.dimension : ℕ) : ℝ)) *
          Real.rpow (input.source.fieldCard : ℝ) c *
          Real.rpow (input.subfieldCard : ℝ) (2 * (input.source.dimension : ℝ)) *
          (input.Delta : ℝ) ^ (2 : ℕ)
  obtain ⟨C₅, hC₅, h85_4size, hC₅bd⟩ := out85_4.size_bound
  obtain ⟨C₃, hC₃, h85_1size, hC₃bd⟩ := out85_1.size_bound
  obtain ⟨C₂, c, hC₂, hc, hccap, hC₂bd, h82size⟩ := out82bal.size_bound_cap
  have hsizeLift : lift.params.size = out82bal.algorithm.params.size := rfl
  have hsize86 : out86.algorithm.params.size = out85_1.algorithm.params.size := out86.size_eq
  refine lemma91_size_bridge_capped out85_4.algorithm.params.size out86.algorithm.params.size
    out85_1.algorithm.params.size lift.params.size out82bal.algorithm.params.size
    input.tupleCount input.source.fieldCard input.subfieldCard input.source.dimension
    input.Delta C₅ C₃ C₂ c hC₅ hC₃ hC₂ hc hccap
    (rightDegreeReductionSizeConst profile) (rightDegreeReductionSizeConst profile) 3
    hC₅bd hC₃bd hC₂bd ?_ hsize86 ?_ hsizeLift ?_
  · exact h85_4size
  · exact h85_1size
  · have hfpow : ((input.source.fieldCard ^ input.source.dimension : ℕ) : ℝ)
        = Real.rpow (input.source.fieldCard : ℝ) (input.source.dimension : ℝ) := by
      rw [show Real.rpow (input.source.fieldCard : ℝ) (input.source.dimension : ℝ)
            = (input.source.fieldCard : ℝ) ^ (input.source.dimension : ℝ) from rfl,
          Real.rpow_natCast]
      push_cast; ring
    calc ((out82bal.algorithm.params.size : ℕ) : ℝ)
        ≤ C₂ * ((input.tupleCount : ℝ) +
            Real.rpow (input.source.fieldCard : ℝ) (input.source.dimension : ℝ)) *
            Real.rpow (input.source.fieldCard : ℝ) c *
            Real.rpow (input.subfieldCard : ℝ) (2 * (input.source.dimension : ℝ)) := h82size
      _ = C₂ * (((input.tupleCount + input.source.fieldCard ^ input.source.dimension : ℕ) : ℝ)) *
            Real.rpow (input.source.fieldCard : ℝ) c *
            Real.rpow (input.subfieldCard : ℝ) (2 * (input.source.dimension : ℝ)) := by
          have hsum : (((input.tupleCount + input.source.fieldCard ^ input.source.dimension : ℕ) : ℝ))
              = (input.tupleCount : ℝ) +
                Real.rpow (input.source.fieldCard : ℝ) (input.source.dimension : ℝ) := by
            rw [Nat.cast_add, hfpow]
          rw [hsum]

/-- **The balanced §9.1 outer construction's `δ_min` equals the §9.1 chain value
`rdr_T(√(rdr_T(rmLeftReaderDeltaMin source |𝕂| k)))`.**

This gives the value of `deltaMin`, not only the upper bound
`OuterRMRRDeltaBoundWitness` recorded in `deltaMin_bound`, so that the §16 outer absorption
condition `8·δ_min,out < 1` follows from the absorption-strength field bounds of the §9.6
selector via `rightDegreeReductionDeltaMin_chain_lt_eighth`. -/
theorem lemma91_outerRMRR_construction_for_balanced_deltaMin_chain_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldK
    let _ := realization.fieldF
    let _ := realization.algebraKF
    let _ := realization.fintypeK
    let _ := realization.fintypeF
    let _ := realization.decEqF
    (lemma91_outerRMRR_construction_for_balanced family input realization
      balancedData).algorithm.quality.deltaMin =
        rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile input.Delta
          (Real.sqrt (rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile input.Delta
            (rmLeftReaderDeltaMin input.source input.subfieldCard input.tupleArity))) := by
  classical
  let _ := realization.fieldK
  let _ := realization.fieldF
  let _ := realization.algebraKF
  let _ := realization.fintypeK
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let profile := family.toRightDegreeReductionProfile
  let lift := lemma91Step2LiftedBalanced family input realization balancedData
  have hredLift : rightDegreeReductionDeltaMin profile input.Delta
      lift.quality.deltaMin < 1 :=
    lemma91Step2LiftedBalanced_reduced_deltaMin_lt_one family input realization balancedData
  let out85_1 := lemma91Step3Out85_1Balanced family input realization balancedData
  have hdm85_1 : out85_1.algorithm.quality.deltaMin
      = rightDegreeReductionDeltaMin profile input.Delta lift.quality.deltaMin :=
    out85_1.deltaMin_eq
  have hsw : switchingSidesDeltaMin out85_1.algorithm.quality.deltaMin < 1 :=
    lemma91Step3Balanced_switchDeltaMin_lt_one family input realization balancedData
  let out86d := lemma86Output_withData
    { algorithm := out85_1.algorithm
      switched_deltaMin_lt_one := hsw
      targetDomain_card_coherent :=
        lemma91Step3Balanced_targetDomain_card_coherent family input realization balancedData }
  let out86 := out86d.base
  have hdm86 : out86.algorithm.quality.deltaMin
      = switchingSidesDeltaMin out85_1.algorithm.quality.deltaMin := out86.deltaMin_eq
  have hred2 : rightDegreeReductionDeltaMin profile input.Delta
      out86.algorithm.quality.deltaMin < 1 := by
    rw [hdm86, switchingSidesDeltaMin, hdm85_1]
    exact rightDegreeReductionDeltaMin_lt_one_of_lt_one hredLift
  let out85_4d := lemma85RMRROutput_withData family
    { profile := profile, Delta := input.Delta, algorithm := out86.algorithm
      Delta_pos := input.Delta_pos
      reduced_deltaMin_lt_one := hred2 } rfl
  let out85_4 := out85_4d.base
  have hdmLift : lift.quality.deltaMin
      = rmLeftReaderDeltaMin input.source input.subfieldCard input.tupleArity :=
    lemma91Step2LiftedBalanced_deltaMin_eq family input realization balancedData
  have hchain : out85_4.algorithm.quality.deltaMin
      = rightDegreeReductionDeltaMin profile input.Delta
          (Real.sqrt (rightDegreeReductionDeltaMin profile input.Delta
            (rmLeftReaderDeltaMin input.source input.subfieldCard input.tupleArity))) := by
    rw [out85_4.deltaMin_eq, hdm86, switchingSidesDeltaMin, hdm85_1, hdmLift]
  exact hchain

/-- The transparent balanced §9.1 outer construction has soundness constant at most the balanced
Construction-2 base constant plus the three later §13/§14 increments: `+2`, `+1`, `+2`. -/
theorem lemma91_outerRMRR_construction_for_balanced_soundnessConstant_le
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldK
    let _ := realization.fieldF
    let _ := realization.algebraKF
    let _ := realization.fintypeK
    let _ := realization.fintypeF
    let _ := realization.decEqF
    (lemma91_outerRMRR_construction_for_balanced family input realization
      balancedData).algorithm.soundnessConstant ≤
        section10BalancedSoundnessConstant balancedData.regime.balanceConstant + 5 := by
  classical
  let _ := realization.fieldK
  let _ := realization.fieldF
  let _ := realization.algebraKF
  let _ := realization.fintypeK
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let profile := family.toRightDegreeReductionProfile
  let out82bal := (lemma91Step1Out82dBalanced family input realization balancedData).fst
  let lift := lemma91Step2LiftedBalanced family input realization balancedData
  have hredLift : rightDegreeReductionDeltaMin profile input.Delta
      lift.quality.deltaMin < 1 :=
    lemma91Step2LiftedBalanced_reduced_deltaMin_lt_one family input realization balancedData
  let out85_1 := lemma91Step3Out85_1Balanced family input realization balancedData
  have hdm85_1 : out85_1.algorithm.quality.deltaMin
      = rightDegreeReductionDeltaMin profile input.Delta lift.quality.deltaMin :=
    out85_1.deltaMin_eq
  have hsw : switchingSidesDeltaMin out85_1.algorithm.quality.deltaMin < 1 :=
    lemma91Step3Balanced_switchDeltaMin_lt_one family input realization balancedData
  let out86d := lemma86Output_withData
    { algorithm := out85_1.algorithm
      switched_deltaMin_lt_one := hsw
      targetDomain_card_coherent :=
        lemma91Step3Balanced_targetDomain_card_coherent family input realization balancedData }
  let out86 := out86d.base
  have hdm86 : out86.algorithm.quality.deltaMin
      = switchingSidesDeltaMin out85_1.algorithm.quality.deltaMin := out86.deltaMin_eq
  have hred2 : rightDegreeReductionDeltaMin profile input.Delta
      out86.algorithm.quality.deltaMin < 1 := by
    rw [hdm86, switchingSidesDeltaMin, hdm85_1]
    exact rightDegreeReductionDeltaMin_lt_one_of_lt_one hredLift
  let out85_4d := lemma85RMRROutput_withData family
    { profile := profile, Delta := input.Delta, algorithm := out86.algorithm
      Delta_pos := input.Delta_pos
      reduced_deltaMin_lt_one := hred2 } rfl
  let out85_4 := out85_4d.base
  change out85_4.algorithm.soundnessConstant ≤
    section10BalancedSoundnessConstant balancedData.regime.balanceConstant + 5
  have h86sound :
      out86.algorithm.soundnessConstant = out85_1.algorithm.soundnessConstant + 1 := by
    change out86d.base.algorithm.soundnessConstant = _
    rw [out86d.algorithm_eq]
    rfl
  have hliftSound : lift.soundnessConstant = out82bal.algorithm.soundnessConstant := rfl
  have hbase :
      out82bal.algorithm.soundnessConstant =
        section10BalancedSoundnessConstant balancedData.regime.balanceConstant := rfl
  calc
    out85_4.algorithm.soundnessConstant ≤ out86.algorithm.soundnessConstant + 2 :=
      out85_4.soundnessConstant_bound
    _ = out85_1.algorithm.soundnessConstant + 1 + 2 := by rw [h86sound]
    _ ≤ lift.soundnessConstant + 2 + 1 + 2 := by
        linarith [out85_1.soundnessConstant_bound]
    _ = out82bal.algorithm.soundnessConstant + 5 := by rw [hliftSound]; ring
    _ = section10BalancedSoundnessConstant balancedData.regime.balanceConstant + 5 := by rw [hbase]

theorem lemma91_outerRMRR_construction_for_balanced_deltaMin_constant_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    (lemma91_outerRMRR_construction_for_balanced family input realization
      balancedData).deltaMin_bound.constant =
      max (Real.rpow 64 (1 / 16))
        (Real.rpow (Classical.choose family.toRightDegreeReductionProfile.T_theta_linear)
          (-((1 - family.toRightDegreeReductionProfile.alpha) / 4))) :=
  rfl

theorem lemma91_outerRMRR_construction_for_balanced_deltaMin_fieldExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    (lemma91_outerRMRR_construction_for_balanced family input realization
      balancedData).deltaMin_bound.fieldExponent = (1 : ℝ) / 16 :=
  rfl

theorem lemma91_outerRMRR_construction_for_balanced_deltaMin_subfieldExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    (lemma91_outerRMRR_construction_for_balanced family input realization
      balancedData).deltaMin_bound.subfieldExponent = (1 : ℝ) / 64 :=
  rfl

theorem lemma91_outerRMRR_construction_for_balanced_deltaMin_decodingExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    (lemma91_outerRMRR_construction_for_balanced family input realization
      balancedData).deltaMin_bound.decodingExponent = (1 : ℝ) / 32 :=
  rfl

theorem lemma91_outerRMRR_construction_for_balanced_deltaMin_dimensionExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    (lemma91_outerRMRR_construction_for_balanced family input realization
      balancedData).deltaMin_bound.dimensionExponent = (5 : ℝ) / 32 :=
  rfl

theorem lemma91_outerRMRR_construction_for_balanced_deltaMin_degreeExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    (lemma91_outerRMRR_construction_for_balanced family input realization
      balancedData).deltaMin_bound.degreeExponent =
        (1 - family.toRightDegreeReductionProfile.alpha) / 4 :=
  rfl

/-- The balanced §9.1 outer constant-message datum (the RM completion step): the §8.6 fixed
alphabet `sigmaAFixed` is the dimension-`4b` Reed-Muller domain
(`lemma91Step4Balanced_switchSigmaFixed_eq`), whose decoded set contains the constant polynomial
`C v`. Balanced analogue of `lemma91OuterConstMsg`. -/
noncomputable def lemma91OuterConstMsgBalanced (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    (lemma91Step4SwitchDataBalanced family input realization balancedData).switchData.sigmaAFixed.Value →
      (lemma91Step4SwitchDataBalanced family input realization balancedData).switchData.sigmaAFixed.Decoded := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  exact fun v => (FunctionDomain.decodedEquivOfEq
      (lemma91Step4Balanced_switchSigmaFixed_eq family input realization balancedData).symm)
    (reedMullerDecodedEval _
      (MvPolynomial.C
        ((FunctionDomain.valueEquivOfEq
          (lemma91Step4Balanced_switchSigmaFixed_eq family input realization balancedData) v
            : realization.F)))
      ((MvPolynomial.totalDegree_C _).le.trans (Nat.zero_le _)))

theorem lemma91OuterConstMsgBalanced_apply (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization))
    (v : (lemma91Step4SwitchDataBalanced family input realization balancedData).switchData.sigmaAFixed.Value)
    (p : (lemma91Step4SwitchDataBalanced family input realization balancedData).switchData.sigmaAFixed.Point) :
    (lemma91OuterConstMsgBalanced family input realization balancedData v).1 p = v := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  unfold lemma91OuterConstMsgBalanced
  rw [FunctionDomain.decodedEquivOfEq_apply]
  simp only [reedMullerDecodedEval]
  have hcancel : ∀ {D E : FunctionDomain} (h : D = E) (x : D.Value),
      (FunctionDomain.valueEquivOfEq h.symm) ((FunctionDomain.valueEquivOfEq h) x) = x := by
    intro D E h x; subst h; rfl
  exact (congrArg _ (MvPolynomial.eval_C _)).trans (hcancel _ v)

/-- The balanced concrete value extractor used by the balanced §9.1 switch bundle.  Balanced
analog of `lemma91Step3ValueAt`. -/
noncomputable def lemma91Step3ValueAtBalanced
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization))
    (_tuple : Fin (lemma91Step3Out85_1Balanced family input realization balancedData).algorithm.tupleCount →
      Fin (lemma91Step3Out85_1Balanced family input realization balancedData).algorithm.tupleArity →
        (lemma91Step3Out85_1Balanced family input realization balancedData).algorithm.sourceDomain.Point)
    (r : (lemma91Step3Out85_1Balanced family input realization balancedData).algorithm.targetDomain.Decoded) :
    (lemma91Step4SwitchDataBalanced family input realization balancedData).switchData.sigmaAFixed.Value := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  exact
    (FunctionDomain.valueEquivOfEq
      (lemma91Step4Balanced_switchSigmaFixed_eq family input realization balancedData)).symm
        (fieldValueOfDecoded
          ((FunctionDomain.decodedEquivOfEq
            (lemma91Step3Balanced_targetDomain_eq family input realization balancedData)) r))

/-- **The balanced §9.1 outer geometry bundle over the constructed algorithm.** Balanced
analogue of `lemma91OuterBundle_for`: it repeats the five-step `let`/`have` chain of
`lemma91_outerRMRR_construction_for_balanced` (the steps are deterministic `let`s, so the
rebuilt `out85_4.algorithm` is definitionally the construction's `.algorithm`) and builds
`section91GenuineOuterBundle` on it. The C2 §10 field-value data is supplied here; the §10
balanced base sets `leftEvalValueEquiv = Equiv.refl F`, as the exact base does, so the `HEq`
chain is the exact one with the `substSigmaA_maxDegree_*` lemmas. -/
noncomputable def lemma91OuterBundle_for_balanced (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    RMRROuterUniformData
      (lemma91_outerRMRR_construction_for_balanced family input realization balancedData).algorithm := by
  classical
  let _ := realization.fieldK
  let _ := realization.fieldF
  let _ := realization.algebraKF
  let _ := realization.fintypeK
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let profile := family.toRightDegreeReductionProfile
  -- Step 1: balanced max-degree Lemma 8.2 (§10 geometry).
  let out82bal := (lemma91Step1Out82dBalanced family input realization balancedData).fst
  -- Step 2 (§12 max-degree lift).
  let lift := lemma91Step2LiftedBalanced family input realization balancedData
  have hredLift : rightDegreeReductionDeltaMin profile input.Delta
      lift.quality.deltaMin < 1 :=
    lemma91Step2LiftedBalanced_reduced_deltaMin_lt_one family input realization balancedData
  -- Step 3: Lemma 8.5(1), right-degree reduction.
  let out85_1 := lemma91Step3Out85_1Balanced family input realization balancedData
  have hdm85_1 : out85_1.algorithm.quality.deltaMin
      = rightDegreeReductionDeltaMin profile input.Delta lift.quality.deltaMin :=
    out85_1.deltaMin_eq
  have hsw : switchingSidesDeltaMin out85_1.algorithm.quality.deltaMin < 1 :=
    lemma91Step3Balanced_switchDeltaMin_lt_one family input realization balancedData
  -- Step 4: Lemma 8.6(1), switching sides.
  let out86d := lemma91Step4SwitchDataBalanced family input realization balancedData
  let out86 := out86d.base
  have hdm86 : out86.algorithm.quality.deltaMin
      = switchingSidesDeltaMin out85_1.algorithm.quality.deltaMin := out86.deltaMin_eq
  have hred2 : rightDegreeReductionDeltaMin profile input.Delta
      out86.algorithm.quality.deltaMin < 1 := by
    rw [hdm86, switchingSidesDeltaMin, hdm85_1]
    exact rightDegreeReductionDeltaMin_lt_one_of_lt_one hredLift
  -- §10 field-value geometry of `out85_1.algorithm`, unchanged by the §12 lift and §13 reduction.
  have htgtDom : out85_1.algorithm.targetDomain = fieldValueFunctionDomain realization.F :=
    lemma91Step3Balanced_targetDomain_eq family input realization balancedData
  have hsigmaA : out85_1.algorithm.sigmaAFixed
      = reedMullerFunctionDomain realization.F
          (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
          (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
          (input.source.decodingDegree /
            ((input.tupleArity + 1) * input.source.encodingDegree))
          (by simpa using lemma91_bitBudget_le family input) :=
    lemma91Step3Balanced_sigmaAFixed_eq family input realization balancedData
  have hsigmaA_dat : out86d.switchData.sigmaAFixed
      = reedMullerFunctionDomain realization.F
          (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
          (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
          (input.source.decodingDegree /
            ((input.tupleArity + 1) * input.source.encodingDegree))
          (by simpa using lemma91_bitBudget_le family input) :=
    lemma91Step4Balanced_switchSigmaFixed_eq family input realization balancedData
  have hsrcDom : out85_1.algorithm.sourceDomain =
      reedMullerFunctionDomain realization.F input.source.dimension input.source.encodingDegree
        input.source.decodingDegree input.source.encodingDegree_le_decodingDegree :=
    lemma91Step3Balanced_sourceDomain_eq family input realization balancedData
  have hsrcVal : out85_1.algorithm.sourceDomain.Value = realization.F := by
    rw [hsrcDom]; rfl
  -- C2 field-value data.
  let valueAt :
      ∀ _tuple : Fin out85_1.algorithm.tupleCount → Fin out85_1.algorithm.tupleArity →
        out85_1.algorithm.sourceDomain.Point,
        out85_1.algorithm.targetDomain.Decoded → out86d.switchData.sigmaAFixed.Value :=
    lemma91Step3ValueAtBalanced family input realization balancedData
  have hvalue : ∀ (tuple : Fin out85_1.algorithm.tupleCount → Fin out85_1.algorithm.tupleArity →
        out85_1.algorithm.sourceDomain.Point)
      (r r' : out85_1.algorithm.targetDomain.Decoded),
      valueAt tuple r = valueAt tuple r' → r = r' := by
    intro _t r r' h
    have h1 := (FunctionDomain.valueEquivOfEq hsigmaA_dat).symm.injective h
    have h1' : ((FunctionDomain.decodedEquivOfEq htgtDom) r).1 ()
        = ((FunctionDomain.decodedEquivOfEq htgtDom) r').1 () := h1
    have h2 : ((FunctionDomain.decodedEquivOfEq htgtDom) r)
        = (FunctionDomain.decodedEquivOfEq htgtDom) r' :=
      (fieldValue_decoded_eq_iff_value _ _).mpr h1'
    exact (FunctionDomain.decodedEquivOfEq htgtDom).injective h2
  let valueEquiv : out86d.switchData.sigmaAFixed.Value ≃ out85_1.algorithm.sourceDomain.Value :=
    (FunctionDomain.valueEquivOfEq hsigmaA_dat).trans (Equiv.cast hsrcVal).symm
  have heval : ∀ tuple : Fin out85_1.algorithm.tupleCount → Fin out85_1.algorithm.tupleArity →
        out85_1.algorithm.sourceDomain.Point,
      (switchingSidesAlgorithm out85_1.algorithm out86d.switchData hsw).outerUniform.targetEvalValueEquiv tuple
      = valueEquiv := by
    intro tuple
    -- (1) Whole-function HEq chain out85_1 → lift → out82bal (the §10 balanced base).
    have hfun : HEq (fun t => out85_1.algorithm.leftEvalValueEquiv t)
                    (fun t => out82bal.algorithm.leftEvalValueEquiv t) :=
      out85_1.leftEvalValueEquiv_heq.trans
        (substSigmaA_maxDegree_rmLeftReader_leftEvalValueEquiv_heq (F := realization.F)
          out82bal.algorithm
          4 ((input.tupleArity + 1) * input.source.encodingDegree) input.source.decodingDegree
          input.encodingDegree_gap
          (Nat.mul_pos (Nat.succ_pos _) input.source.encodingDegree_pos)
          (lemma91Step1Out82dBalanced_sigmaAFixed_eq family input realization balancedData)
          (by simpa using lemma91_bitBudget_le family input)
          (lemma91Step1Out82dBalanced_target_gap family input realization balancedData)
          (by
            rw [lemma91Step1Out82dBalanced_target_dimension_eq family input realization
              balancedData]
            norm_num))
    -- (2) Structural equalities making the two `leftEvalValueEquiv` function spaces coincide.
    have hT : (Fin out85_1.algorithm.tupleCount → Fin out85_1.algorithm.tupleArity →
            out85_1.algorithm.sourceDomain.Point)
          = (Fin out82bal.algorithm.tupleCount → Fin out82bal.algorithm.tupleArity →
            out82bal.algorithm.sourceDomain.Point) := by
      rw [out85_1.tupleCount_eq, out85_1.tupleArity_eq, out85_1.sourceDomain_eq]
      rfl
    have hSrc : out85_1.algorithm.sourceDomain.Value = out82bal.algorithm.sourceDomain.Value := by
      rw [out85_1.sourceDomain_eq]
      rfl
    have hsigA85 : ∀ t, (out85_1.algorithm.instanceOf t).SigmaA.Value
        = out85_1.algorithm.sigmaAFixed.Value := fun t => by
      rw [out85_1.algorithm.output_sigmaA_eq t]
    have hsigA82 : ∀ t, (out82bal.algorithm.instanceOf t).SigmaA.Value
        = out82bal.algorithm.sigmaAFixed.Value := fun t => by
      rw [out82bal.algorithm.output_sigmaA_eq t]
    have hsigEq : out85_1.algorithm.sigmaAFixed.Value = out82bal.algorithm.sigmaAFixed.Value := by
      rw [hsigmaA]
      rw [lemma91Step1Out82dBalanced_sigmaAFixed_eq family input realization balancedData]
      rfl
    have hS : HEq (fun t => (out85_1.algorithm.instanceOf t).SigmaA.Value)
                  (fun t => (out82bal.algorithm.instanceOf t).SigmaA.Value) := by
      refine Function.hfunext hT (fun a a' _ => ?_)
      rw [hsigA85 a, hsigA82 a', hsigEq]
    -- (3) Extract the pointwise identity transport via the `HEq` above and the structural
    -- equalities.
    have hbase : ∀ t, HEq (out82bal.algorithm.leftEvalValueEquiv t) (Equiv.refl realization.F) := by
      intro t
      have hb : out82bal.algorithm.leftEvalValueEquiv t
          = Equiv.refl out82bal.algorithm.sourceDomain.Value := rfl
      have hsrcb : out82bal.algorithm.sourceDomain.Value = realization.F := by
        rw [← hSrc]; exact hsrcVal
      rw [hb]
      exact hsrcb ▸ HEq.rfl
    have hheq : HEq (out85_1.algorithm.leftEvalValueEquiv tuple) (Equiv.refl realization.F) :=
      leftEvalValueEquiv_extract hT hS hSrc out85_1.algorithm.leftEvalValueEquiv
        out82bal.algorithm.leftEvalValueEquiv hfun tuple hbase
    have hsv : (out85_1.algorithm.instanceOf tuple).SigmaA.Value = realization.F := by
      rw [out85_1.algorithm.output_sigmaA_eq tuple, hsigmaA]; rfl
    have hvE : ∀ x, HEq (valueEquiv x) x := by
      intro x
      show HEq ((Equiv.cast hsrcVal).symm ((FunctionDomain.valueEquivOfEq hsigmaA_dat) x)) x
      exact (cast_symm_apply_heq hsrcVal _).trans (valueEquivOfEq_apply_heq hsigmaA_dat x)
    show (FunctionDomain.valueEquivOfEq (out85_1.algorithm.output_sigmaA_eq tuple)).symm.trans
        (out85_1.algorithm.leftEvalValueEquiv tuple) = valueEquiv
    apply Equiv.ext
    intro s
    apply eq_of_heq
    simp only [Equiv.trans_apply]
    refine HEq.trans
      (leftEvalValueEquiv_pin_apply hsv hsrcVal (out85_1.algorithm.leftEvalValueEquiv tuple)
        hheq _) ?_
    exact (valueEquivOfEq_symm_apply_heq (out85_1.algorithm.output_sigmaA_eq tuple) s).trans
      (hvE s).symm
  let pointSpecData :
      ∀ (tuple : Fin out85_1.algorithm.tupleCount → Fin out85_1.algorithm.tupleArity →
          out85_1.algorithm.sourceDomain.Point)
        (a : ((switchingSidesAlgorithm out85_1.algorithm out86d.switchData hsw).instanceOf tuple).evalGraph.graph.A),
        (swapTreeShape (out85_1.algorithm.instanceOf tuple).evalGraph (out86d.switchData.enum tuple)).Leaf →
          Fin (switchingSidesAlgorithm out85_1.algorithm out86d.switchData hsw).params.depth →
            out86d.switchData.sigmaAFixed.Point :=
    fun tuple a leaf _i =>
      let i := (swapOmegaToLeafEquiv (out85_1.algorithm.instanceOf tuple).evalGraph
                  (out86d.switchData.enum tuple)).symm leaf
      let b := transportGraphAEquiv
                  (switchBundleSwapReader out85_1.algorithm out86d.switchData hsw tuple)
                  (out86d.switchData.sigmaA_uniform tuple) a
      let e := (out86d.switchData.enum tuple).incomingEdge b i
      (FunctionDomain.pointEquivOfEq (out86d.switchData.sigmaA_uniform tuple))
        (out85_1.algorithm.leftProjPoints tuple
          ((out85_1.algorithm.instanceOf tuple).evalGraph.graph.left e)
          ((out85_1.algorithm.instanceOf tuple).evalGraph.graph.label e))
  exact section91GenuineOuterBundle family input.Delta out85_1.algorithm out86d.switchData hsw hred2
    (lemma91OuterConstMsgBalanced family input realization balancedData)
    (lemma91OuterConstMsgBalanced_apply family input realization balancedData)
    valueAt hvalue valueEquiv heval pointSpecData (fun _ _ _ _ => rfl)

/-- The concrete value equivalence used by the balanced §9.1 switch bundle.  Balanced analog of
`lemma91Step3ValueEquiv`: the same `(valueEquivOfEq hsigmaA_dat).trans (Equiv.cast hsrcVal).symm`
transport, built from the balanced Step-4 switch-alphabet and Step-3 source-value equalities.  It
is definitionally the `valueEquiv` built inline in `lemma91OuterBundle_for_balanced`. -/
noncomputable def lemma91Step3ValueEquivBalanced
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    (lemma91Step4SwitchDataBalanced family input realization balancedData).switchData.sigmaAFixed.Value ≃
      (lemma91Step3Out85_1Balanced family input realization balancedData).algorithm.sourceDomain.Value :=
  (FunctionDomain.valueEquivOfEq
      (lemma91Step4Balanced_switchSigmaFixed_eq family input realization balancedData)).trans
    (Equiv.cast (lemma91Step3Balanced_sourceValue_eq family input realization balancedData)).symm

/-- The balanced §9.1 Step-3 outer value transport `lemma91Step3ValueEquivBalanced` is a pure
`F`-transport: it carries every value to an `HEq`-equal one. Both factors (`valueEquivOfEq` and
`(Equiv.cast …).symm`) are type transports, so the composite is the identity up to `HEq`. Balanced
analogue of `lemma91Step3ValueEquiv_apply_heq`, with the same proof, since balanced Steps 3–4
produce the same `valueEquivOfEq`/`cast` shapes. -/
theorem lemma91Step3ValueEquiv_apply_heq_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization))
    (x : (lemma91Step4SwitchDataBalanced family input realization balancedData).switchData.sigmaAFixed.Value) :
    HEq (lemma91Step3ValueEquivBalanced family input realization balancedData x) x := by
  unfold lemma91Step3ValueEquivBalanced
  exact (cast_symm_apply_heq
      (lemma91Step3Balanced_sourceValue_eq family input realization balancedData) _).trans
    (valueEquivOfEq_apply_heq
      (lemma91Step4Balanced_switchSigmaFixed_eq family input realization balancedData) x)

/-- **Balanced twin of `lemma91_step3_leftProjEncode_heq`.** The balanced §9.1 Step-3 RM-LR's
Def-7.5(5) projection encoder is the §10 one-point field-value encoder `fieldValueDecoded`. Same
proof as the exact version: the balanced max-degree §10 Construction 2 has
`leftProjEncode = fieldValueDecoded`; the max-degree §12 lift copies it
(`substSigmaA_maxDegree_rmLeftReader_leftProjEncode_heq`); the max-degree §13 right-degree
reduction copies it again (`out85_1.leftProjEncode_heq`). -/
theorem lemma91_step3_leftProjEncode_heq_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    let out85_1 := lemma91Step3Out85_1Balanced family input realization balancedData
    ∀ tuple : Fin out85_1.algorithm.tupleCount → Fin out85_1.algorithm.tupleArity →
        out85_1.algorithm.sourceDomain.Point,
      HEq (out85_1.algorithm.leftProjEncode tuple)
        (letI := realization.fintypeF
         letI := realization.decEqF
         fun v : realization.F => fieldValueDecoded v) := by
  classical
  let _ := realization.fieldK
  let _ := realization.fieldF
  let _ := realization.algebraKF
  let _ := realization.fintypeK
  let _ := realization.fintypeF
  let _ := realization.decEqF
  dsimp
  let out82bal := (lemma91Step1Out82dBalanced family input realization balancedData).fst
  let out85_1 := lemma91Step3Out85_1Balanced family input realization balancedData
  -- Chain out85_1 → lift → out82bal; the lift step is the max-degree projection-encoder HEq.
  have hfun : HEq (fun t => out85_1.algorithm.leftProjEncode t)
                  (fun t => out82bal.algorithm.leftProjEncode t) :=
    out85_1.leftProjEncode_heq.trans
      (substSigmaA_maxDegree_rmLeftReader_leftProjEncode_heq (F := realization.F)
        out82bal.algorithm
        4 ((input.tupleArity + 1) * input.source.encodingDegree) input.source.decodingDegree
        input.encodingDegree_gap
        (Nat.mul_pos (Nat.succ_pos _) input.source.encodingDegree_pos)
        (lemma91Step1Out82dBalanced_sigmaAFixed_eq family input realization balancedData)
        (by simpa using lemma91_bitBudget_le family input)
        (lemma91Step1Out82dBalanced_target_gap family input realization balancedData)
        (by
          rw [lemma91Step1Out82dBalanced_target_dimension_eq family input realization
            balancedData]
          norm_num))
  have hsigmaA : out85_1.algorithm.sigmaAFixed =
      reedMullerFunctionDomain realization.F
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (input.source.decodingDegree /
          ((input.tupleArity + 1) * input.source.encodingDegree))
        (by simpa using lemma91_bitBudget_le family input) :=
    lemma91Step3Balanced_sigmaAFixed_eq family input realization balancedData
  have hT : (Fin out85_1.algorithm.tupleCount → Fin out85_1.algorithm.tupleArity →
          out85_1.algorithm.sourceDomain.Point)
        = (Fin out82bal.algorithm.tupleCount → Fin out82bal.algorithm.tupleArity →
          out82bal.algorithm.sourceDomain.Point) := by
    rw [out85_1.tupleCount_eq, out85_1.tupleArity_eq, out85_1.sourceDomain_eq]
    rfl
  have hsigA85 : ∀ t, (out85_1.algorithm.instanceOf t).SigmaA.Value
      = out85_1.algorithm.sigmaAFixed.Value := fun t => by
    rw [out85_1.algorithm.output_sigmaA_eq t]
  have hsigA82 : ∀ t, (out82bal.algorithm.instanceOf t).SigmaA.Value
      = out82bal.algorithm.sigmaAFixed.Value := fun t => by
    rw [out82bal.algorithm.output_sigmaA_eq t]
  have hsigEq : out85_1.algorithm.sigmaAFixed.Value = out82bal.algorithm.sigmaAFixed.Value := by
    rw [hsigmaA]
    rw [lemma91Step1Out82dBalanced_sigmaAFixed_eq family input realization balancedData]
    rfl
  have hS : HEq (fun t => (out85_1.algorithm.instanceOf t).SigmaA.Value)
                (fun t => (out82bal.algorithm.instanceOf t).SigmaA.Value) := by
    refine Function.hfunext hT (fun a a' _ => ?_)
    rw [hsigA85 a, hsigA82 a', hsigEq]
  have hTarget : out85_1.algorithm.targetDomain.Decoded
      = out82bal.algorithm.targetDomain.Decoded := by
    rw [out85_1.targetDomain_eq]
    rfl
  intro tuple
  exact
    leftProjEncode_extract hT hS hTarget
      out85_1.algorithm.leftProjEncode out82bal.algorithm.leftProjEncode hfun tuple
      (fun _ => HEq.rfl)

/-- **Balanced twin of `lemma91_step3_valueAt_leftProjEncode`.**  For the balanced §9.1 Step-3
RM-LR, the field-value extractor sends the graph projection encoder to the transported input
value.  This is the `hvalueAtEncode` hypothesis of `section91GenuineOuterBundle_graphLabelEvalLaw`
for the balanced construction; same proof as the exact version (the §10 encoder is
`fieldValueDecoded`, the §12/§13 max-degree steps preserve it, and
`fieldValueOfDecoded (fieldValueDecoded v) = v`). -/
theorem lemma91_step3_valueAt_leftProjEncode_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    let out85_1 := lemma91Step3Out85_1Balanced family input realization balancedData
    let out86d := lemma91Step4SwitchDataBalanced family input realization balancedData
    ∀ (tuple : Fin out85_1.algorithm.tupleCount → Fin out85_1.algorithm.tupleArity →
          out85_1.algorithm.sourceDomain.Point)
      (v : (out85_1.algorithm.instanceOf tuple).SigmaA.Value),
      lemma91Step3ValueAtBalanced family input realization balancedData tuple
          (out85_1.algorithm.leftProjEncode tuple v) =
        FunctionDomain.valueEquivOfEq (out86d.switchData.sigmaA_uniform tuple) v := by
  classical
  let _ := realization.fieldK
  let _ := realization.fieldF
  let _ := realization.algebraKF
  let _ := realization.fintypeK
  let _ := realization.fintypeF
  let _ := realization.decEqF
  dsimp
  let out85_1 := lemma91Step3Out85_1Balanced family input realization balancedData
  let out86d := lemma91Step4SwitchDataBalanced family input realization balancedData
  have htgtDom : out85_1.algorithm.targetDomain = fieldValueFunctionDomain realization.F :=
    lemma91Step3Balanced_targetDomain_eq family input realization balancedData
  have hsigmaA : out85_1.algorithm.sigmaAFixed
      = reedMullerFunctionDomain realization.F
          (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
          (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
          (input.source.decodingDegree /
            ((input.tupleArity + 1) * input.source.encodingDegree))
          (by simpa using lemma91_bitBudget_le family input) :=
    lemma91Step3Balanced_sigmaAFixed_eq family input realization balancedData
  have hsigmaA_dat : out86d.switchData.sigmaAFixed
      = reedMullerFunctionDomain realization.F
          (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
          (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
          (input.source.decodingDegree /
            ((input.tupleArity + 1) * input.source.encodingDegree))
          (by simpa using lemma91_bitBudget_le family input) :=
    lemma91Step4Balanced_switchSigmaFixed_eq family input realization balancedData
  intro tuple v
  have hsigmaValue : (out85_1.algorithm.instanceOf tuple).SigmaA.Value = realization.F := by
    rw [out85_1.algorithm.output_sigmaA_eq tuple, hsigmaA]
    rfl
  have henc :
      HEq (out85_1.algorithm.leftProjEncode tuple)
        (fun v : realization.F => fieldValueDecoded v) :=
    lemma91_step3_leftProjEncode_heq_balanced family input realization balancedData tuple
  have hfield :
      fieldValueOfDecoded
          (FunctionDomain.decodedEquivOfEq htgtDom
            (out85_1.algorithm.leftProjEncode tuple v)) =
        Equiv.cast hsigmaValue v :=
    leftProjEncode_fieldValueOfDecoded_of_heq hsigmaValue htgtDom
      (out85_1.algorithm.leftProjEncode tuple) henc v
  unfold lemma91Step3ValueAtBalanced
  change (FunctionDomain.valueEquivOfEq hsigmaA_dat).symm
      (fieldValueOfDecoded
        ((FunctionDomain.decodedEquivOfEq htgtDom)
          (out85_1.algorithm.leftProjEncode tuple v))) =
    FunctionDomain.valueEquivOfEq (out86d.switchData.sigmaA_uniform tuple) v
  refine (congrArg (fun x => (FunctionDomain.valueEquivOfEq hsigmaA_dat).symm x) hfield).trans ?_
  apply eq_of_heq
  have hleft :
      HEq ((FunctionDomain.valueEquivOfEq hsigmaA_dat).symm
          (Equiv.cast hsigmaValue v)) v :=
    (valueEquivOfEq_symm_apply_heq hsigmaA_dat (Equiv.cast hsigmaValue v)).trans
      (cast_apply_heq hsigmaValue v)
  have hright :
      HEq (FunctionDomain.valueEquivOfEq (out86d.switchData.sigmaA_uniform tuple) v) v :=
    valueEquivOfEq_apply_heq (out86d.switchData.sigmaA_uniform tuple) v
  exact hleft.trans hright.symm

/-- **Balanced twin of `lemma91_step3_targetEvalValueEquiv_eq`.**  For the balanced §9.1 Step-3
RM-LR, the §8.6 switch carrier `targetEvalValueEquiv` is the fixed §10 field-value transport
`lemma91Step3ValueEquivBalanced`.  This is the standalone `heval` law of the balanced construction's
bundle (the same proof `lemma91OuterBundle_for_balanced` runs inline), here exposed as a named
theorem so the balanced graph-label-law twin can supply it to
`section91GenuineOuterBundle_graphLabelEvalLaw`. -/
theorem lemma91_step3_targetEvalValueEquiv_eq_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    let out85_1 := lemma91Step3Out85_1Balanced family input realization balancedData
    let out86d := lemma91Step4SwitchDataBalanced family input realization balancedData
    ∀ tuple : Fin out85_1.algorithm.tupleCount → Fin out85_1.algorithm.tupleArity →
        out85_1.algorithm.sourceDomain.Point,
      ((switchingSidesAlgorithm out85_1.algorithm out86d.switchData
        (lemma91Step3Balanced_switchDeltaMin_lt_one family input realization
          balancedData)).outerUniform).targetEvalValueEquiv tuple =
        lemma91Step3ValueEquivBalanced family input realization balancedData := by
  classical
  let _ := realization.fieldK
  let _ := realization.fieldF
  let _ := realization.algebraKF
  let _ := realization.fintypeK
  let _ := realization.fintypeF
  let _ := realization.decEqF
  dsimp
  let out82bal := (lemma91Step1Out82dBalanced family input realization balancedData).fst
  let out85_1 := lemma91Step3Out85_1Balanced family input realization balancedData
  let out86d := lemma91Step4SwitchDataBalanced family input realization balancedData
  have hsigmaA : out85_1.algorithm.sigmaAFixed =
      reedMullerFunctionDomain realization.F
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (input.source.decodingDegree /
          ((input.tupleArity + 1) * input.source.encodingDegree))
        (by simpa using lemma91_bitBudget_le family input) :=
    lemma91Step3Balanced_sigmaAFixed_eq family input realization balancedData
  have hsigmaA_dat : out86d.switchData.sigmaAFixed =
      reedMullerFunctionDomain realization.F
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (input.source.decodingDegree /
          ((input.tupleArity + 1) * input.source.encodingDegree))
        (by simpa using lemma91_bitBudget_le family input) :=
    lemma91Step4Balanced_switchSigmaFixed_eq family input realization balancedData
  have hsrcVal : out85_1.algorithm.sourceDomain.Value = realization.F :=
    lemma91Step3Balanced_sourceValue_eq family input realization balancedData
  intro tuple
  have hfun : HEq (fun t => out85_1.algorithm.leftEvalValueEquiv t)
                  (fun t => out82bal.algorithm.leftEvalValueEquiv t) :=
    out85_1.leftEvalValueEquiv_heq.trans
      (substSigmaA_maxDegree_rmLeftReader_leftEvalValueEquiv_heq (F := realization.F)
        out82bal.algorithm
        4 ((input.tupleArity + 1) * input.source.encodingDegree) input.source.decodingDegree
        input.encodingDegree_gap
        (Nat.mul_pos (Nat.succ_pos _) input.source.encodingDegree_pos)
        (lemma91Step1Out82dBalanced_sigmaAFixed_eq family input realization balancedData)
        (by simpa using lemma91_bitBudget_le family input)
        (lemma91Step1Out82dBalanced_target_gap family input realization balancedData)
        (by
          rw [lemma91Step1Out82dBalanced_target_dimension_eq family input realization
            balancedData]
          norm_num))
  have hT : (Fin out85_1.algorithm.tupleCount → Fin out85_1.algorithm.tupleArity →
          out85_1.algorithm.sourceDomain.Point)
        = (Fin out82bal.algorithm.tupleCount → Fin out82bal.algorithm.tupleArity →
          out82bal.algorithm.sourceDomain.Point) := by
    rw [out85_1.tupleCount_eq, out85_1.tupleArity_eq, out85_1.sourceDomain_eq]
    rfl
  have hSrc : out85_1.algorithm.sourceDomain.Value = out82bal.algorithm.sourceDomain.Value := by
    rw [out85_1.sourceDomain_eq]
    rfl
  have hsigA85 : ∀ t, (out85_1.algorithm.instanceOf t).SigmaA.Value =
      out85_1.algorithm.sigmaAFixed.Value := fun t => by
    rw [out85_1.algorithm.output_sigmaA_eq t]
  have hsigA82 : ∀ t, (out82bal.algorithm.instanceOf t).SigmaA.Value =
      out82bal.algorithm.sigmaAFixed.Value := fun t => by
    rw [out82bal.algorithm.output_sigmaA_eq t]
  have hsigEq : out85_1.algorithm.sigmaAFixed.Value = out82bal.algorithm.sigmaAFixed.Value := by
    rw [hsigmaA]
    rw [lemma91Step1Out82dBalanced_sigmaAFixed_eq family input realization balancedData]
    rfl
  have hS : HEq (fun t => (out85_1.algorithm.instanceOf t).SigmaA.Value)
                (fun t => (out82bal.algorithm.instanceOf t).SigmaA.Value) := by
    refine Function.hfunext hT (fun a a' _ => ?_)
    rw [hsigA85 a, hsigA82 a', hsigEq]
  have hbase : ∀ t, HEq (out82bal.algorithm.leftEvalValueEquiv t) (Equiv.refl realization.F) := by
    intro t
    have hb : out82bal.algorithm.leftEvalValueEquiv t =
        Equiv.refl out82bal.algorithm.sourceDomain.Value := rfl
    have hsrcb : out82bal.algorithm.sourceDomain.Value = realization.F := by
      rw [← hSrc]
      exact hsrcVal
    rw [hb]
    exact hsrcb ▸ HEq.rfl
  have hheq : HEq (out85_1.algorithm.leftEvalValueEquiv tuple) (Equiv.refl realization.F) :=
    leftEvalValueEquiv_extract hT hS hSrc out85_1.algorithm.leftEvalValueEquiv
      out82bal.algorithm.leftEvalValueEquiv hfun tuple hbase
  have hsv : (out85_1.algorithm.instanceOf tuple).SigmaA.Value = realization.F := by
    rw [out85_1.algorithm.output_sigmaA_eq tuple, hsigmaA]
    rfl
  have hvE : ∀ x, HEq (lemma91Step3ValueEquivBalanced family input realization balancedData x) x :=
    lemma91Step3ValueEquiv_apply_heq_balanced family input realization balancedData
  show (FunctionDomain.valueEquivOfEq (out85_1.algorithm.output_sigmaA_eq tuple)).symm.trans
      (out85_1.algorithm.leftEvalValueEquiv tuple) =
    lemma91Step3ValueEquivBalanced family input realization balancedData
  apply Equiv.ext
  intro s
  apply eq_of_heq
  simp only [Equiv.trans_apply]
  refine HEq.trans
    (leftEvalValueEquiv_pin_apply hsv hsrcVal (out85_1.algorithm.leftEvalValueEquiv tuple)
      hheq _) ?_
  exact (valueEquivOfEq_symm_apply_heq (out85_1.algorithm.output_sigmaA_eq tuple) s).trans
    (hvE s).symm

/-- **Balanced twin of `lemma91OuterBundle_for_graphLabelEvalLaw`.**  The balanced §9.1 outer
bundle satisfies the Def-7.5 graph-label codeword-evaluation law.  Same proof shape as the exact
version: `unfold` the balanced bundle to its `section91GenuineOuterBundle` application, then
invoke `section91GenuineOuterBundle_graphLabelEvalLaw` with the balanced construction's
switch/value data and the balanced `hvalueAtEncode`
(`lemma91_step3_valueAt_leftProjEncode_balanced`). -/
theorem lemma91OuterBundle_for_graphLabelEvalLaw_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    RMRROuterGraphLabelEvalLaw
      (lemma91_outerRMRR_construction_for_balanced family input realization balancedData).algorithm
      (lemma91OuterBundle_for_balanced family input realization balancedData) := by
  classical
  let _ := realization.fieldK
  let _ := realization.fieldF
  let _ := realization.algebraKF
  let _ := realization.fintypeK
  let _ := realization.fintypeF
  let _ := realization.decEqF
  unfold lemma91OuterBundle_for_balanced
  dsimp
  exact section91GenuineOuterBundle_graphLabelEvalLaw family input.Delta
    (lemma91Step3Out85_1Balanced family input realization balancedData).algorithm
    (lemma91Step4SwitchDataBalanced family input realization balancedData).switchData
    (lemma91Step3Balanced_switchDeltaMin_lt_one family input realization balancedData)
    (by
      let out86d := lemma91Step4SwitchDataBalanced family input realization balancedData
      let out86 := out86d.base
      let lift := lemma91Step2LiftedBalanced family input realization balancedData
      let out85_1 := lemma91Step3Out85_1Balanced family input realization balancedData
      change rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile input.Delta
        out86.algorithm.quality.deltaMin < 1
      have hdm86 : out86.algorithm.quality.deltaMin
          = switchingSidesDeltaMin out85_1.algorithm.quality.deltaMin := out86.deltaMin_eq
      have hdm85_1 : out85_1.algorithm.quality.deltaMin =
          rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile input.Delta
            lift.quality.deltaMin :=
        out85_1.deltaMin_eq
      rw [hdm86, switchingSidesDeltaMin, hdm85_1]
      exact rightDegreeReductionDeltaMin_lt_one_of_lt_one
        (lemma91Step2LiftedBalanced_reduced_deltaMin_lt_one family input realization balancedData))
    (lemma91OuterConstMsgBalanced family input realization balancedData)
    (lemma91OuterConstMsgBalanced_apply family input realization balancedData)
    (lemma91Step3ValueAtBalanced family input realization balancedData)
    (by
      intro tuple r r' h
      unfold lemma91Step3ValueAtBalanced at h
      have h1 := (FunctionDomain.valueEquivOfEq
        (lemma91Step4Balanced_switchSigmaFixed_eq family input realization
          balancedData)).symm.injective h
      have h1' : ((FunctionDomain.decodedEquivOfEq
            (lemma91Step3Balanced_targetDomain_eq family input realization balancedData)) r).1 ()
          = ((FunctionDomain.decodedEquivOfEq
            (lemma91Step3Balanced_targetDomain_eq family input realization balancedData)) r').1 () :=
        h1
      have h2 : ((FunctionDomain.decodedEquivOfEq
            (lemma91Step3Balanced_targetDomain_eq family input realization balancedData)) r)
          = (FunctionDomain.decodedEquivOfEq
            (lemma91Step3Balanced_targetDomain_eq family input realization balancedData)) r' :=
        (fieldValue_decoded_eq_iff_value _ _).mpr h1'
      exact (FunctionDomain.decodedEquivOfEq
        (lemma91Step3Balanced_targetDomain_eq family input realization balancedData)).injective h2)
    (lemma91Step3ValueEquivBalanced family input realization balancedData)
    (lemma91_step3_targetEvalValueEquiv_eq_balanced family input realization balancedData)
    (fun tuple a leaf _i =>
      let out85_1 := lemma91Step3Out85_1Balanced family input realization balancedData
      let out86d := lemma91Step4SwitchDataBalanced family input realization balancedData
      let hsw := lemma91Step3Balanced_switchDeltaMin_lt_one family input realization balancedData
      let i := (swapOmegaToLeafEquiv (out85_1.algorithm.instanceOf tuple).evalGraph
                  (out86d.switchData.enum tuple)).symm leaf
      let b := transportGraphAEquiv
        (switchBundleSwapReader out85_1.algorithm out86d.switchData hsw tuple)
        (out86d.switchData.sigmaA_uniform tuple) a
      let e := (out86d.switchData.enum tuple).incomingEdge b i
      (FunctionDomain.pointEquivOfEq (out86d.switchData.sigmaA_uniform tuple))
        (out85_1.algorithm.leftProjPoints tuple
          ((out85_1.algorithm.instanceOf tuple).evalGraph.graph.left e)
          ((out85_1.algorithm.instanceOf tuple).evalGraph.graph.label e)))
    (fun _ _ _ _ => rfl)
    (lemma91_step3_valueAt_leftProjEncode_balanced family input realization balancedData)

/-- **Balanced twin of `lemma91OuterTreeReader_for_graphLabelEvalLaw`.**  The balanced §9.1 outer
tree reader exposes the Def-7.5(1) graph-label evaluation law.  The tree-reader version of
`lemma91OuterBundle_for_graphLabelEvalLaw_balanced`, lifted via
`RMRROuterGraphLabelEvalLaw.toTreeReader`. -/
theorem lemma91OuterTreeReader_for_graphLabelEvalLaw_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    RMRRTreeReaderGraphLabelEvalLaw
      (lemma91_outerRMRR_construction_for_balanced family input realization balancedData).algorithm
      (lemma91OuterTreeReader
        (lemma91_outerRMRR_construction_for_balanced family input realization balancedData).algorithm
        (lemma91_outerRMRR_construction_for_balanced family input realization balancedData).depth_eq
        (lemma91OuterBundle_for_balanced family input realization balancedData)) := by
  exact RMRROuterGraphLabelEvalLaw.toTreeReader
    (lemma91_outerRMRR_construction_for_balanced family input realization balancedData).algorithm
    (lemma91_outerRMRR_construction_for_balanced family input realization balancedData).depth_eq
    (lemma91OuterBundle_for_balanced family input realization balancedData)
    (lemma91OuterBundle_for_graphLabelEvalLaw_balanced family input realization balancedData)

/--
**Balanced twin of `lemma91_outerRMRR_sourceDomain_eq_rmCode`.**

The source domain of the balanced §9.1 outer RM-RR construction is the Reed-Muller code domain
`RM(F, m, d, d')`, as for the exact construction. The proof repeats the balanced five-step `let`
chain (Steps 4–5 are the exact §8.6 switch and §13 RM-RR reduction, so `sourceDomain` is that of
`out85_1`, given by `lemma91Step3Balanced_sourceDomain_eq`). The balanced §9.6 geometry
extraction uses it, as the exact one uses `section96GeometryOuter_sourceDomain_eq_rmCode`. -/
theorem lemma91_outerRMRR_sourceDomain_eq_rmCode_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    (lemma91_outerRMRR_construction_for_balanced family input realization balancedData).algorithm.sourceDomain =
      reedMullerFunctionDomain realization.F input.source.dimension input.source.encodingDegree
        input.source.decodingDegree input.source.encodingDegree_le_decodingDegree := by
  classical
  let _ := realization.fieldK
  let _ := realization.fieldF
  let _ := realization.algebraKF
  let _ := realization.fintypeK
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let profile := family.toRightDegreeReductionProfile
  -- Repeat the deterministic balanced five-step `let` chain (as in
  -- `lemma91_outerRMRR_construction_for_balanced`), so the rebuilt `out85_4.algorithm` is
  -- definitionally the construction's `.algorithm`.
  let out85_1 := lemma91Step3Out85_1Balanced family input realization balancedData
  have hredLift : rightDegreeReductionDeltaMin profile input.Delta
      (lemma91Step2LiftedBalanced family input realization balancedData).quality.deltaMin < 1 :=
    lemma91Step2LiftedBalanced_reduced_deltaMin_lt_one family input realization balancedData
  have hdm85_1 : out85_1.algorithm.quality.deltaMin
      = rightDegreeReductionDeltaMin profile input.Delta
          (lemma91Step2LiftedBalanced family input realization balancedData).quality.deltaMin :=
    out85_1.deltaMin_eq
  have hsw : switchingSidesDeltaMin out85_1.algorithm.quality.deltaMin < 1 :=
    lemma91Step3Balanced_switchDeltaMin_lt_one family input realization balancedData
  let out86d := lemma91Step4SwitchDataBalanced family input realization balancedData
  let out86 := out86d.base
  have hred2 : rightDegreeReductionDeltaMin profile input.Delta
      out86.algorithm.quality.deltaMin < 1 := by
    rw [out86.deltaMin_eq, switchingSidesDeltaMin, hdm85_1]
    exact rightDegreeReductionDeltaMin_lt_one_of_lt_one hredLift
  let out85_4d := lemma85RMRROutput_withData family
    { profile := profile, Delta := input.Delta, algorithm := out86.algorithm
      Delta_pos := input.Delta_pos
      reduced_deltaMin_lt_one := hred2 } rfl
  let out85_4 := out85_4d.base
  -- The construction's `.algorithm` is definitionally `out85_4.algorithm`.
  show out85_4.algorithm.sourceDomain =
    reedMullerFunctionDomain realization.F input.source.dimension input.source.encodingDegree
      input.source.decodingDegree input.source.encodingDegree_le_decodingDegree
  rw [out85_4d.algorithm_eq]
  show (out86.algorithm.sourceDomain) = _
  rw [out86d.algorithm_eq]
  -- `switchingSidesAlgorithm _.sourceDomain = out85_1.algorithm.sourceDomain` (rfl).
  exact lemma91Step3Balanced_sourceDomain_eq family input realization balancedData

/--
**Balanced twin of `lemma91_outerRMRR_targetDomain_eq_rmCode`.**

The target domain of the balanced §9.1 outer RM-RR construction is the power-reduced
Reed-Muller code domain `RM(F, 4b, 4b, ⌊d'/((k+1)d)⌋)` of dimension `4b`, as for the exact
construction (the fixed left alphabet `Σ_A` of the RM-LR before switching sides becomes the target
after it). The proof is that of the exact version, via `lemma91Step4Balanced_switchSigmaFixed_eq`.
The balanced §9.6 geometry extraction uses it, as the exact one uses
`section96GeometryOuter_targetDomain_eq_rmCode`. -/
theorem lemma91_outerRMRR_targetDomain_eq_rmCode_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    (lemma91_outerRMRR_construction_for_balanced family input realization balancedData).algorithm.targetDomain =
      reedMullerFunctionDomain realization.F
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (input.source.decodingDegree /
          ((input.tupleArity + 1) * input.source.encodingDegree))
        (by simpa using lemma91_bitBudget_le family input) := by
  classical
  let _ := realization.fieldK
  let _ := realization.fieldF
  let _ := realization.algebraKF
  let _ := realization.fintypeK
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let profile := family.toRightDegreeReductionProfile
  let out85_1 := lemma91Step3Out85_1Balanced family input realization balancedData
  have hredLift : rightDegreeReductionDeltaMin profile input.Delta
      (lemma91Step2LiftedBalanced family input realization balancedData).quality.deltaMin < 1 :=
    lemma91Step2LiftedBalanced_reduced_deltaMin_lt_one family input realization balancedData
  have hdm85_1 : out85_1.algorithm.quality.deltaMin
      = rightDegreeReductionDeltaMin profile input.Delta
          (lemma91Step2LiftedBalanced family input realization balancedData).quality.deltaMin :=
    out85_1.deltaMin_eq
  have hsw : switchingSidesDeltaMin out85_1.algorithm.quality.deltaMin < 1 :=
    lemma91Step3Balanced_switchDeltaMin_lt_one family input realization balancedData
  let out86d := lemma91Step4SwitchDataBalanced family input realization balancedData
  let out86 := out86d.base
  have hred2 : rightDegreeReductionDeltaMin profile input.Delta
      out86.algorithm.quality.deltaMin < 1 := by
    rw [out86.deltaMin_eq, switchingSidesDeltaMin, hdm85_1]
    exact rightDegreeReductionDeltaMin_lt_one_of_lt_one hredLift
  let out85_4d := lemma85RMRROutput_withData family
    { profile := profile, Delta := input.Delta, algorithm := out86.algorithm
      Delta_pos := input.Delta_pos
      reduced_deltaMin_lt_one := hred2 } rfl
  let out85_4 := out85_4d.base
  show out85_4.algorithm.targetDomain =
    reedMullerFunctionDomain realization.F
      (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
      (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
      (input.source.decodingDegree /
        ((input.tupleArity + 1) * input.source.encodingDegree))
      (by simpa using lemma91_bitBudget_le family input)
  rw [out85_4d.algorithm_eq]
  show (out86.algorithm.targetDomain) = _
  rw [out86d.algorithm_eq]
  exact lemma91Step4Balanced_switchSigmaFixed_eq family input realization balancedData


/--
Lemma 9.1 of Moshkovitz–Raz: the outer RM-RR construction algorithm.

There is a global constant `c₀ ≥ 1` and an expander profile `T(Δ) = Θ(Δ)` (as in
Lemma 8.5) such that, for every admissible input domain/subfield/parameters, the
five-step sequence (generation of RM-LRs, power reduction, right-degree reduction,
switching sides, right-degree reduction) yields an RM-RR construction algorithm
with the displayed structural and quality bounds.

This is `lemma91_outerRMRR_construction_for` with the global constant `c₀ = 12` and the
profile `family.toRightDegreeReductionProfile` of a Lemma 5.3 expander family obtained from
`lemma53_bipartiteExpanders`. `lemma91Input_realized_inhabited` exhibits an admissible input and
realization for the concrete profile `rightDegreeReductionProfile`. The list-decoding input of
Lemma 8.2 (the §10 geometry and the MR21 list-decoding theorem) is the hypothesis
`Lemma82RMLRListDecodingData`.
-/
theorem lemma91_outerRMRR_construction :
    ∃ (c₀ : ℕ) (profile : RightDegreeReductionProfile), 1 ≤ c₀ ∧
      ∀ (input : Lemma91OuterRMRRConstructionInput c₀ profile)
        (realization : Lemma91OuterRMRRDomainRealization input),
        Lemma82RMLRListDecodingData
            (lemma91ToLemma82Input input)
            (lemma91ToLemma82Realization realization) →
          Nonempty (Lemma91OuterRMRRConstructionOutput c₀ profile input) := by
  obtain ⟨family⟩ := lemma53_bipartiteExpanders
  exact ⟨12, family.toRightDegreeReductionProfile, by norm_num,
    fun input realization ldData =>
      ⟨lemma91_outerRMRR_construction_for family input realization ldData⟩⟩

/-- The Lemma 8.1 RM-LPR input induced by a §9.2 inner-RM-RPR input (Step 1 of the
§9.2 chain, `D ↦ D₁`). -/
@[reducible] def lemma92ToLemma81Input {c₀ : ℕ} {profile : RightDegreeReductionProfile}
    (input : Lemma92InnerRMRPRConstructionInput c₀ profile) :
    Lemma81RMLPRConstructionInput :=
  { sourceDomain := input.sourceDomain, source := input.source
    tupleArity := input.tupleArity, tupleCount := input.tupleCount
    dimension_gt_four := input.dimension_gt_four
    tupleArity_lt_fieldCard := by
      have h := input.tupleArity_le_half_fieldCard
      have hF : 1 < input.source.fieldCard := input.source.one_lt_fieldCard
      omega
    decodingDegree_condition := input.encodingDegree_gap
    deltaMin_lt_one := input.deltaMin_lt_one }

/-- The Lemma 8.1 domain realization induced by a §9.2 inner realization. -/
@[reducible] def lemma92ToLemma81Realization {c₀ : ℕ} {profile : RightDegreeReductionProfile}
    {input : Lemma92InnerRMRPRConstructionInput c₀ profile}
    (realization : Lemma92InnerRMRPRDomainRealization input) :
    Lemma81RMLPRDomainRealization (lemma92ToLemma81Input input) :=
  { F := realization.F
    fieldF := realization.fieldF
    fintypeF := realization.fintypeF
    decEqF := realization.decEqF
    fieldCard_eq := realization.fieldCard_eq
    sourceDomain_eq := realization.sourceDomain_eq }


end

end
end PCP.MRTwoQuery
