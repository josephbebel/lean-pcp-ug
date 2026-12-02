import PCP.MRTwoQuery.Statements.Lemma91Balanced

/-!
# Lemma 9.2: the inner RM-RPR construction

Lemma 9.2 of Moshkovitz–Raz (MR), "Two Query PCP with Sub-Constant Error": the construction of
the inner Reed–Muller right point reader (RM-RPR) from a Reed–Muller left point reader (RM-LPR).
The file defines the five-step pipeline of §9.2 (Lemma 8.1, the §12 power reduction in the form of
a lift to dimension `m̃`, Lemma 8.5(3), Lemma 8.6(2), Lemma 8.5(5)) and proves its size, `δ_min`,
soundness-constant and source/target-domain identities, the coordinate-`0` distinctness of
ancestor points used by §16, and the graph-label and projection laws of the inner reader data
`lemma92InnerBundle_for`. It ends with Lemma 9.2 itself (`lemma92_innerRMRPR_construction`) and
the Lemma 16.1 composition theorem for two Reed–Muller right readers. This file is one of the
modules re-exported by `PCP.MRTwoQuery.Statements.Core`.
-/

namespace PCP.MRTwoQuery
section

noncomputable section
/-! ### §9.2 Step 2: the dimension-`m̃` RM-LPR alphabet-materialization lift

The point/right-reader counterpart of the §9.1 lift. The dimension-4 §8.4(2) power reduction
`lemma84_powerReduction_lpr` updates only the `target` profile, leaving the A-side fixed alphabet
`uniform.sigmaA` at its §10 dimension-4 value. By Def 7.5 and Lemma 8.6(2), the B-vertex alphabet
of the switched RM-RPR must be the reduced domain `𝒟̃ = RM(F, m̃, m̃, ⌊d'/((k+1)d)⌋)` (of dimension
`m̃ = powerReductionTargetDimension = 4·⌈log((k+1)d+1)⌉`). The chain therefore uses the
materialization lift `substSigmaA_rmLeftPointReader`: it performs the same `target`-profile power
reduction and also materializes `uniform.sigmaA` to the dimension-`m̃` RM domain, with the
Def-7.5(4)/(5) and Def-7.6(2) point transports. `quality`/`source`/`target`/`sourceDomain`/
`targetDomain`/`params` agree with the §8.4(2) output, so the `deltaMin` chain is unchanged. -/

/-- The inequality `4·⌈log₂((k+1)d+1)⌉ ≤ ⌊d'/((k+1)d)⌋` for the §9.2 inner input, which makes the
dimension-`m̃` Reed–Muller domain of the §12 power reduction well formed (encoding degree at most
decoding degree). It follows from the input's `powerReduction_gap`; the §9.1 analogue is
`lemma91_bitBudget_le`. -/
theorem lemma92_bitBudget_le
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile) :
    4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1) ≤
      input.source.decodingDegree /
        ((input.tupleArity + 1) * input.source.encodingDegree) := by
  have hpos : 0 < (input.tupleArity + 1) * input.source.encodingDegree :=
    Nat.mul_pos (Nat.succ_pos _) input.source.encodingDegree_pos
  have hpow := input.powerReduction_gap
  unfold powerReductionTargetDimension at hpow
  exact (Nat.le_div_iff_mul_le hpos).2 hpow

/-- §9.2 Step 1: the §8.1 RM-LPR output, taken from `lemma81Output_withData` so that the §10
geometry equations (`targetDomain = fieldValueFunctionDomain F`, `uniform.sigmaA = RM(F, 4,
(k+1)d, d')`) are available. The §9.1 analogue is `lemma91Step1Out82d`. -/
noncomputable def lemma92Step1Out81d
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    Lemma81RMLPROutputWithData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization) :=
  lemma81Output_withData (lemma92ToLemma81Input input)
    (lemma92ToLemma81Realization realization) ldData

/-- §9.2 Step 2 (lift form): the §10 RM-LPR with its A-side alphabet materialized to the
dimension-`m̃` Reed–Muller domain `RM(F, m̃, m̃, ⌊d'/((k+1)d)⌋)` by `substSigmaA_rmLeftPointReader`,
with the same `target`-profile power reduction as `lemma84_powerReduction_lpr`. The §9.1 analogue
is `lemma91Step2Lifted`. -/
noncomputable def lemma92Step2LiftedLPR
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    RMLeftPointReaderConstructionAlgorithm := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let out81d := lemma92Step1Out81d family input realization ldData
  let out81 := out81d.base
  exact substSigmaA_rmLeftPointReader (F := realization.F) out81.algorithm
    4 ((input.tupleArity + 1) * input.source.encodingDegree) input.source.decodingDegree
    input.encodingDegree_gap
    (Nat.mul_pos (Nat.succ_pos _) input.source.encodingDegree_pos)
    out81d.sigmaAFixed_eq
    (by simpa using lemma92_bitBudget_le family input)
    (by
      have hd : out81.algorithm.target.dimension = 4 := out81.target_dimension_eq
      have he : out81.algorithm.target.encodingDegree
          = (input.tupleArity + 1) * input.source.encodingDegree :=
        out81.target_encodingDegree_eq
      have hdec : out81.algorithm.target.decodingDegree = input.source.decodingDegree :=
        out81.target_decodingDegree_eq
      have hpow := input.powerReduction_gap
      unfold powerReductionTargetDimension at hpow ⊢
      rw [hd, he, hdec]
      exact hpow)
    (by rw [out81.target_dimension_eq]; norm_num)

/-- The lift preserves `quality` (`substSigmaA_rmLeftPointReader` copies `quality := A.quality`),
so the lift's `quality.deltaMin` equals the §10 base value `rmLeftPointReaderDeltaMin`. The §9.1
analogue is `lemma91Step2Lifted_deltaMin_eq`. -/
theorem lemma92Step2LiftedLPR_deltaMin_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    (lemma92Step2LiftedLPR family input realization ldData).quality.deltaMin
      = rmLeftPointReaderDeltaMin input.source input.tupleArity := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let out81 := (lemma92Step1Out81d family input realization ldData).base
  show out81.algorithm.quality.deltaMin = _
  exact out81.deltaMin_eq

/-- §9.2 Step 2 (lift form): the reduced minimum-distance condition
`rightDegreeReductionDeltaMin T Δ δ < 1` needed by Lemma 8.5(3), for the dimension-`m̃` lifted
RM-LPR. The §9.1 analogue is `lemma91Step2Lifted_reduced_deltaMin_lt_one`. -/
theorem lemma92Step2LiftedLPR_reduced_deltaMin_lt_one
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile input.Delta
      (lemma92Step2LiftedLPR family input realization ldData).quality.deltaMin < 1 := by
  rw [lemma92Step2LiftedLPR_deltaMin_eq family input realization ldData]
  exact input.reduced_deltaMin_lt_one

/-- The A-side fixed alphabet of the lifted RM-LPR `lemma92Step2LiftedLPR` is the dimension-`m̃`
Reed–Muller domain `RM(F, m̃, m̃, ⌊d'/((k+1)d)⌋)`, with `m̃ = 4·⌈log₂((k+1)d+1)⌉`. The §9.1 analogue
is `lemma91Step3_sigmaAFixed_eq`. -/
theorem lemma92Step2LiftedLPR_sigmaA_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    (lemma92Step2LiftedLPR family input realization ldData).uniform.sigmaA =
      reedMullerFunctionDomain realization.F
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (input.source.decodingDegree /
          ((input.tupleArity + 1) * input.source.encodingDegree))
        (by simpa using lemma92_bitBudget_le family input) := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  -- The lift sets `uniform.sigmaA` to `RM(F, 4b, 4b, ⌊d'/((k+1)d)⌋)` with `b = ⌈log₂((k+1)d+1)⌉`,
  -- by definition of `substSigmaA_rmLeftPointReader` (with `m₁ = 4`, `d₁ = (k+1)d`).
  rfl

/-- §9.2 Step 3: the Lemma 8.5(3) right-degree reduction applied to the lifted dimension-`m̃`
RM-LPR of Step 2. The §9.1 analogue is `lemma91Step3Out85_1`. -/
noncomputable def lemma92Step3Out85_3
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    Lemma85RMLPRRightDegreeReductionOutput
      { profile := family.toRightDegreeReductionProfile
        Delta := input.Delta
        Delta_pos := input.Delta_pos
        algorithm := lemma92Step2LiftedLPR family input realization ldData
        reduced_deltaMin_lt_one :=
          lemma92Step2LiftedLPR_reduced_deltaMin_lt_one family input realization ldData } := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  exact (lemma85_rmLPRRightDegreeReduction family
      { profile := family.toRightDegreeReductionProfile
        Delta := input.Delta
        Delta_pos := input.Delta_pos
        algorithm := lemma92Step2LiftedLPR family input realization ldData
        reduced_deltaMin_lt_one :=
          lemma92Step2LiftedLPR_reduced_deltaMin_lt_one family input realization ldData } rfl).some

/-- The condition `switchingSidesDeltaMin δ < 1` for the Step-3 RM-LPR, needed to switch sides by
Lemma 8.6(2). The §9.1 analogue is `lemma91Step3_switchDeltaMin_lt_one`. -/
theorem lemma92Step3_switchDeltaMin_lt_one
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    switchingSidesDeltaMin
      (lemma92Step3Out85_3 family input realization ldData).algorithm.quality.deltaMin < 1 := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let lift := lemma92Step2LiftedLPR family input realization ldData
  let out85_3 := lemma92Step3Out85_3 family input realization ldData
  have hred1 := lemma92Step2LiftedLPR_reduced_deltaMin_lt_one family input realization ldData
  have hdm85_3 : out85_3.algorithm.quality.deltaMin =
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile input.Delta
        lift.quality.deltaMin :=
    out85_3.deltaMin_eq
  rw [switchingSidesDeltaMin, hdm85_3]
  calc Real.sqrt (rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile input.Delta
          lift.quality.deltaMin)
      < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt (rightDegreeReductionDeltaMin_nonneg _ _ _) hred1
    _ = 1 := Real.sqrt_one

/-- The fixed left alphabet of the Step-3 RM-LPR is the dimension-`m̃` Reed–Muller domain (the
§8.5(3) right-degree reduction keeps `uniform.sigmaA`). The §9.1 analogue is
`lemma91Step3_sigmaAFixed_eq`. -/
theorem lemma92Step3_sigmaA_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    (lemma92Step3Out85_3 family input realization ldData).algorithm.uniform.sigmaA =
      reedMullerFunctionDomain realization.F
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (input.source.decodingDegree /
          ((input.tupleArity + 1) * input.source.encodingDegree))
        (by simpa using lemma92_bitBudget_le family input) := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let out85_3 := lemma92Step3Out85_3 family input realization ldData
  -- §8.5(3) preserves `uniform.sigmaA`.
  rw [out85_3.uniformSigmaA_eq]
  exact lemma92Step2LiftedLPR_sigmaA_eq family input realization ldData

/-- **§9.2 Step-3 B-vertex alphabet coherence.** The A-side alphabet
`uniform.sigmaA = RM(F, m̃, m̃, ⌊d'/((k+1)d)⌋)` of the right-degree-reduced §9.2 lift RM-LPR has
point cardinality `|F|^{m̃}`, matching its `target` profile (the power-reduced `𝒟̃` of dimension
`m̃`, field size `|F|`). The §14.2 switch data uses this to prove `targetDomain_card_coherent`
for the switched RM-RPR. The §9.1 analogue is `lemma91Step3_targetDomain_card_coherent`. -/
theorem lemma92Step3_targetDomain_card_coherent
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    Fintype.card
        (lemma92Step3Out85_3 family input realization ldData).algorithm.uniform.sigmaA.Point
      = (lemma92Step3Out85_3 family input realization ldData).algorithm.target.fieldCard ^
          (lemma92Step3Out85_3 family input realization ldData).algorithm.target.dimension := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let out81 := (lemma92Step1Out81d family input realization ldData).base
  let lift := lemma92Step2LiftedLPR family input realization ldData
  let out85_3 := lemma92Step3Out85_3 family input realization ldData
  rw [lemma92Step3_sigmaA_eq family input realization ldData,
      reedMullerFunctionDomain_point_card]
  -- The target is the power reduction of `out81.target`: field size `|F|` and dimension
  -- `powerReductionTargetDimension out81.target = 4·⌈log₂((k+1)d+1)⌉ = m̃`.
  have htgtFC : out85_3.algorithm.target.fieldCard = Fintype.card realization.F := by
    rw [out85_3.target_eq]
    show lift.target.fieldCard = _
    show out81.algorithm.target.fieldCard = _
    rw [out81.target_fieldCard_eq, realization.fieldCard_eq]
  have htgtDim : out85_3.algorithm.target.dimension
      = 4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1) := by
    rw [out85_3.target_eq]
    show powerReductionTargetDimension out81.algorithm.target = _
    unfold powerReductionTargetDimension
    rw [out81.target_dimension_eq, out81.target_encodingDegree_eq]
  rw [htgtFC, htgtDim]

/--
Lemma 9.2 of Moshkovitz–Raz for a fixed admissible input: the five-step §9.2 pipeline, the
point/right-reader analogue of `lemma91_outerRMRR_construction_for`:

  Lemma 8.1 (RM-LPR generation, `D ↦ D₁`)  →  §12 power reduction (`D₁ ↦ D̃`, as the lift
    `lemma92Step2LiftedLPR`)
    →  Lemma 8.5(3) (right-degree reduction, right-regular RM-LPR)
    →  Lemma 8.6(2) (switching sides, RM-RPR)
    →  Lemma 8.5(5) (right-degree reduction, RM-RPR).

Each §8 output is the next §8 input. Every output bound is derived from the chained §8 outputs:
size via the point variant `lemma92_size_bridge`, block via `lemma91_block_bridge`,
`degLeft`/`degRight` from the switch and reduction equations, the target dimension via
`powerReductionTargetDimension_ge_four` and the input's `c0_dimension_bound`, `l_max` via
`lemma91_listMax_eq`, and `δ_min` via `lemma91_deltaMin_witness` with `subfieldCard = |F|`.
There is no subfield here: `rmLeftPointReaderDeltaMin source k = rmLeftReaderDeltaMin source
|F| k` definitionally, so the §9.1 `δ_min` witness applies at `K := |F|` and the subfield term
merges with the field term. The quantifier over `input` and `realization` is inhabited
(`lemma92Input_realized_inhabited`).
-/
noncomputable def lemma92_innerRMRPR_construction_for (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    Lemma92InnerRMRPRConstructionOutput 12 family.toRightDegreeReductionProfile input := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let profile := family.toRightDegreeReductionProfile
  -- Step 1: Lemma 8.1, generation of the RM-LPR `A₁ : D ↦ D₁`, taken from `lemma81Output_withData`
  -- so that the §10 geometry equations (`targetDomain_eq`, `sigmaAFixed_eq`) are available.
  let l81Input : Lemma81RMLPRConstructionInput := lemma92ToLemma81Input input
  let out81d := lemma81Output_withData l81Input
    (lemma92ToLemma81Realization realization) ldData
  let out81 := out81d.base
  -- Step 2: the dimension-`m̃` alphabet-materialization lift `substSigmaA_rmLeftPointReader`,
  -- which does the same `target`-profile power reduction as the §8.4(2) reduction and
  -- materializes `uniform.sigmaA` to the RM domain.
  -- By definition the lift has `target = powerReductionTarget out81.target` and
  -- `quality = out81.quality`.
  let lift := lemma92Step2LiftedLPR family input realization ldData
  -- Step 3: Lemma 8.5(3) — right-degree reduction, right-regular RM-LPR `A₃` (over the lift).
  have hredLift : rightDegreeReductionDeltaMin profile input.Delta
      lift.quality.deltaMin < 1 :=
    lemma92Step2LiftedLPR_reduced_deltaMin_lt_one family input realization ldData
  let out85_3 := lemma92Step3Out85_3 family input realization ldData
  -- Step 4: Lemma 8.6(2) — switching sides, RM-RPR `A₄`.
  have hdm85_3 : out85_3.algorithm.quality.deltaMin
      = rightDegreeReductionDeltaMin profile input.Delta lift.quality.deltaMin :=
    out85_3.deltaMin_eq
  have hsw : switchingSidesDeltaMin out85_3.algorithm.quality.deltaMin < 1 :=
    lemma92Step3_switchDeltaMin_lt_one family input realization ldData
  -- The §8.6(2) switch is taken from `lemma86OutputLPR_withData`, so that
  -- `out86.algorithm = switchingSidesLPRAlgorithm …`; its card coherence is
  -- `lemma92Step3_targetDomain_card_coherent` (the dimension-`m̃` alphabet).
  let out86d := lemma86OutputLPR_withData
    { algorithm := out85_3.algorithm
      switched_deltaMin_lt_one := hsw
      targetDomain_card_coherent :=
        lemma92Step3_targetDomain_card_coherent family input realization ldData }
  let out86 := out86d.base
  -- Step 5: Lemma 8.5(5) — right-degree reduction, RM-RPR `A₅`.
  have hdm86 : out86.algorithm.quality.deltaMin
      = switchingSidesDeltaMin out85_3.algorithm.quality.deltaMin := out86.deltaMin_eq
  have hred2 : rightDegreeReductionDeltaMin profile input.Delta
      out86.algorithm.quality.deltaMin < 1 := by
    rw [hdm86, switchingSidesDeltaMin, hdm85_3]
    exact rightDegreeReductionDeltaMin_lt_one_of_lt_one hredLift
  -- The §8.5(5) reduction is taken from `lemma85RMRPROutput_withData`, so that
  -- `out85_5.algorithm = section13RMRPRReducedAlgorithm …`.
  let out85_5d := lemma85RMRPROutput_withData family
    { profile := profile, Delta := input.Delta, algorithm := out86.algorithm
      Delta_pos := input.Delta_pos
      reduced_deltaMin_lt_one := hred2 } rfl
  let out85_5 := out85_5d.base
  -- Structural facts: the final target is the power-reduced `D̃` of the lift and the source is the
  -- input `D`. The lift copies `source`, `sourceDomain`, `tupleArity` and `tupleCount` from
  -- `out81.algorithm`, and its target is `powerReductionTarget out81.target`.
  have htgt : out85_5.algorithm.target = lift.target := by
    rw [out85_5.target_eq, out86.target_eq, out85_3.target_eq]
  have hsrcDom : out85_5.algorithm.sourceDomain = input.sourceDomain := by
    rw [out85_5.sourceDomain_eq, out86.sourceDomain_eq, out85_3.sourceDomain_eq]
    show out81.algorithm.sourceDomain = input.sourceDomain
    rw [out81.sourceDomain_eq]
  have hsrc : out85_5.algorithm.source = input.source := by
    rw [out85_5.source_eq, out86.source_eq, out85_3.source_eq]
    show out81.algorithm.source = input.source
    rw [out81.source_eq]
  have hta : out85_5.algorithm.tupleArity = input.tupleArity := by
    rw [out85_5.tupleArity_eq, out86.tupleArity_eq, out85_3.tupleArity_eq]
    show out81.algorithm.tupleArity = input.tupleArity
    rw [out81.tupleArity_eq]
  have htc : out85_5.algorithm.tupleCount = input.tupleCount := by
    rw [out85_5.tupleCount_eq, out86.tupleCount_eq, out85_3.tupleCount_eq]
    show out81.algorithm.tupleCount = input.tupleCount
    rw [out81.tupleCount_eq]
  -- Field size, dimension and degrees of the target `D̃ = powerReductionTarget D₁`.
  have hF81 : out81.algorithm.target.fieldCard = input.source.fieldCard :=
    out81.target_fieldCard_eq
  have hdim81 : out81.algorithm.target.dimension = 4 := out81.target_dimension_eq
  have henc81 : out81.algorithm.target.encodingDegree
      = (input.tupleArity + 1) * input.source.encodingDegree := out81.target_encodingDegree_eq
  have hdec81 : out81.algorithm.target.decodingDegree = input.source.decodingDegree :=
    out81.target_decodingDegree_eq
  -- `lift.target = powerReductionTarget out81.target` definitionally, so its fieldCard/dim/enc
  -- are exactly `out81.target.fieldCard` / `powerReductionTargetDimension out81.target` by `rfl`.
  have htgtF : out85_5.algorithm.target.fieldCard = input.source.fieldCard := by
    rw [htgt]
    show out81.algorithm.target.fieldCard = input.source.fieldCard
    rw [hF81]
  have htgtDim : out85_5.algorithm.target.dimension
      = powerReductionTargetDimension out81.algorithm.target := by
    rw [htgt]; rfl
  have htgtEnc : out85_5.algorithm.target.encodingDegree
      = powerReductionTargetDimension out81.algorithm.target := by
    rw [htgt]; rfl
  -- Degree facts.
  have hdegRight : out85_5.algorithm.params.degRight = profile.T input.Delta := out85_5.degRight_eq
  have hdegLeft : out85_5.algorithm.params.degLeft = profile.T input.Delta ^ (2 : ℕ) := by
    rw [out85_5.degLeft_eq, out86.degLeft_eq, out85_3.degRight_eq]; ring
  refine { algorithm := out85_5.algorithm
           sourceDomain_eq := hsrcDom
           source_eq := hsrc
           target_fieldCard_eq := htgtF
           target_dimension_eq_encodingDegree := by rw [htgtDim, htgtEnc]
           target_dimension_ge_four := ?tgtge4
           target_dimension_le := ?tgtle
           target_dimension_eq_powerReduction := ?tgtdimpr
           target_decodingDegree_eq := ?tgtdec
           tupleArity_eq := hta
           tupleCount_eq := htc
           degLeft_eq := hdegLeft
           degRight_eq := hdegRight
           size_bound := ?size
           block_bound := ?block
           deltaMin_bound := ?deltaMin
           listMax_eq := ?listMax }
  case tgtge4 =>
    rw [htgtDim]
    apply powerReductionTargetDimension_ge_four
    · rw [hdim81]
    · rw [henc81]
      have hep := input.source.encodingDegree_pos
      have h1 : 1 ≤ input.tupleArity + 1 := by omega
      calc 1 = 1 * 1 := by ring
        _ ≤ (input.tupleArity + 1) * input.source.encodingDegree := Nat.mul_le_mul h1 hep
  case tgtdimpr =>
    -- `w = powerReductionTargetDimension out81.target = out81.target.dim · clog₂(out81.target.enc+1)
    --    = 4 · clog₂((k+1)d + 1)`.
    rw [htgtDim]
    unfold powerReductionTargetDimension
    rw [hdim81, henc81]
  case tgtle =>
    rw [htgtDim]
    unfold powerReductionTargetDimension
    rw [hdim81, henc81]
    push_cast
    exact_mod_cast input.c0_dimension_bound
  case tgtdec =>
    rw [htgt]
    -- `lift.target.decodingDegree = out81.target.decodingDegree / out81.target.encodingDegree` (rfl).
    show out81.algorithm.target.decodingDegree / out81.algorithm.target.encodingDegree = _
    simp only [hdec81, henc81]
  case listMax =>
    -- `lift.quality = out81.quality` definitionally.
    have hl2 : ∀ δ : ℝ, lift.quality.listMax.bound δ = twoOverDeltaListMax δ := by
      intro δ
      show out81.algorithm.quality.listMax.bound δ = twoOverDeltaListMax δ
      rw [out81.listMax_eq δ]
    intro δ
    exact lemma91_listMax_eq _ _ _ _
      (fun δ => out85_5.listMax_eq δ) (fun δ => out86.listMax_eq δ)
      (fun δ => out85_3.listMax_eq δ) hl2 δ
  case size =>
    obtain ⟨C₅, hC₅, h85_5size, _⟩ := out85_5.size_bound
    obtain ⟨C₃, hC₃, h85_3size, _⟩ := out85_3.size_bound
    obtain ⟨C₂, c, hC₂, hc, h81size⟩ := out81.size_bound
    -- size₅ ≤ C₅·Δ·size₄, size₄ = size₃ (8.6(2)), size₃ ≤ C₃·Δ·size₂, size₂ = size₁ (lift, defeq).
    -- `lift.params.size = out81.params.size` definitionally (the lift copies `params`).
    have hsizeLift : lift.params.size = out81.algorithm.params.size := rfl
    have hsize86 : out86.algorithm.params.size = out85_3.algorithm.params.size := out86.size_eq
    exact lemma92_size_bridge out85_5.algorithm.params.size out86.algorithm.params.size
      out85_3.algorithm.params.size lift.params.size out81.algorithm.params.size
      input.tupleCount input.source.fieldCard input.source.dimension
      input.Delta C₅ C₃ C₂ c hC₅ hC₃ hC₂ hc h85_5size hsize86 h85_3size hsizeLift h81size
  case block =>
    -- The lift's block is `out81.params.block`; bound it by `block_bound_witness`, as the §8.4(2)
    -- power reduction does.
    obtain ⟨C₂, c, hC₂, hc, hLiftBlock⟩ := block_bound_witness lift.params.block
      ((input.tupleArity + 1) * input.source.encodingDegree) 4 input.source.fieldCard
    obtain ⟨CT, hCT, hTle⟩ := degRight_helper profile input.Delta input.Delta_pos
    -- block₅ = block₄ (8.5(5)), block₄ = degRight₃·block₃ (8.6(2)), block₃ = block₂ = lift.block.
    have hb85_5 : out85_5.algorithm.params.block = out86.algorithm.params.block := out85_5.block_eq
    have hb86 : out86.algorithm.params.block
        = out85_3.algorithm.params.degRight * out85_3.algorithm.params.block := out86.block_eq
    have hb85_3 : out85_3.algorithm.params.block = lift.params.block := out85_3.block_eq
    have hdR85_3 : out85_3.algorithm.params.degRight = profile.T input.Delta := out85_3.degRight_eq
    have hb5eq : ((out85_5.algorithm.params.block : ℕ) : ℝ)
        = ((profile.T input.Delta : ℕ) : ℝ) * ((lift.params.block : ℕ) : ℝ) := by
      rw [hb85_5, hb86, hb85_3, hdR85_3]; push_cast; ring
    exact lemma91_block_bridge out85_5.algorithm.params.block (profile.T input.Delta)
      lift.params.block input.tupleArity input.source.encodingDegree 4
      input.Delta input.source.fieldCard C₂ CT c hC₂ hCT hc hb5eq hTle hLiftBlock
  case deltaMin =>
    -- δ_min₅ = rdr(√(rdr (rmLeftPointReaderDeltaMin source k))); apply the §9.1 witness at K=|F|.
    -- `rmLeftPointReaderDeltaMin source k = rmLeftReaderDeltaMin source |F| k` definitionally
    -- (the point variant has no separate subfield; the subfield term uses `|F|`).
    have hptEq : rmLeftPointReaderDeltaMin input.source input.tupleArity
        = rmLeftReaderDeltaMin input.source input.source.fieldCard input.tupleArity := rfl
    have hdmLift : lift.quality.deltaMin
        = rmLeftPointReaderDeltaMin input.source input.tupleArity :=
      lemma92Step2LiftedLPR_deltaMin_eq family input realization ldData
    have hchain : out85_5.algorithm.quality.deltaMin
        = rightDegreeReductionDeltaMin profile input.Delta
            (Real.sqrt (rightDegreeReductionDeltaMin profile input.Delta
              (rmLeftReaderDeltaMin input.source input.source.fieldCard input.tupleArity))) := by
      rw [out85_5.deltaMin_eq, hdm86, switchingSidesDeltaMin, hdm85_3, hdmLift, hptEq]
    have hkF : input.tupleArity ≤ input.source.fieldCard / 2 := input.tupleArity_le_half_fieldCard
    have hFcard : 2 ≤ input.source.fieldCard := by
      have := input.source.one_lt_fieldCard; omega
    have hdim : 1 ≤ input.source.dimension := by
      have := input.dimension_gt_four; omega
    have hτlt : (1 : ℝ) / Real.rpow ((profile.T input.Delta : ℕ) : ℝ)
        (1 - profile.alpha) < 1 :=
      rightDegreeReduction_invT_lt_one
        (by rw [hdmLift, hptEq] at hredLift; exact hredLift)
    exact lemma91_deltaMin_witness input.source input.source.fieldCard input.tupleArity input.Delta profile
      input.one_le_tupleArity hkF hFcard hdim input.Delta_pos hτlt
      out85_5.algorithm.quality.deltaMin hchain

/-- **Size bound with field exponent `c₂ ≤ 6` for the §9.2 inner construction.**

The size of `lemma92_innerRMRPR_construction_for` is at most `C·N·|F|^{c·m}·Δ²` for some
`0 < C ≤ C_T²·4|F|⁴` and `0 ≤ c ≤ 6`, where `C_T = rightDegreeReductionSizeConst T`. The
`size_bound` field of the output only asserts that some exponent exists, so the bound `c ≤ 6` is
stated here separately; it is used in the size bound of Theorem 14, where the composed outer field
exponent `η = c₁ + c₂·(4b)` needs `c₂ ≤ 6` (`4b` is the inner source dimension, equal to the target
dimension `w` of the §9.3 output). The proof takes `out81.size_bound_cap` (the `c ≤ 6` field of
the §8.1 RM-LPR output) through the capped size estimate `lemma92_size_bridge_capped`, since the
§9.2 right-degree reductions keep the field exponent. -/
theorem lemma92_innerRMRPR_construction_for_size_bound_capped
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ c ≤ 6 ∧
      C ≤ rightDegreeReductionSizeConst family.toRightDegreeReductionProfile *
            rightDegreeReductionSizeConst family.toRightDegreeReductionProfile *
            (4 * (input.source.fieldCard : ℝ) ^ 4) ∧
      (((lemma92_innerRMRPR_construction_for family input realization
          ldData).algorithm.params.size : ℕ) : ℝ) ≤
        C * (input.tupleCount : ℝ) *
          Real.rpow (input.source.fieldCard : ℝ) (c * (input.source.dimension : ℝ)) *
          (input.Delta : ℝ) ^ (2 : ℕ) := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let profile := family.toRightDegreeReductionProfile
  let l81Input : Lemma81RMLPRConstructionInput := lemma92ToLemma81Input input
  let out81d := lemma81Output_withData l81Input
    (lemma92ToLemma81Realization realization) ldData
  let out81 := out81d.base
  let lift := lemma92Step2LiftedLPR family input realization ldData
  have hredLift : rightDegreeReductionDeltaMin profile input.Delta
      lift.quality.deltaMin < 1 :=
    lemma92Step2LiftedLPR_reduced_deltaMin_lt_one family input realization ldData
  let out85_3 := lemma92Step3Out85_3 family input realization ldData
  have hdm85_3 : out85_3.algorithm.quality.deltaMin
      = rightDegreeReductionDeltaMin profile input.Delta lift.quality.deltaMin :=
    out85_3.deltaMin_eq
  have hsw : switchingSidesDeltaMin out85_3.algorithm.quality.deltaMin < 1 :=
    lemma92Step3_switchDeltaMin_lt_one family input realization ldData
  let out86d := lemma86OutputLPR_withData
    { algorithm := out85_3.algorithm
      switched_deltaMin_lt_one := hsw
      targetDomain_card_coherent :=
        lemma92Step3_targetDomain_card_coherent family input realization ldData }
  let out86 := out86d.base
  have hdm86 : out86.algorithm.quality.deltaMin
      = switchingSidesDeltaMin out85_3.algorithm.quality.deltaMin := out86.deltaMin_eq
  have hred2 : rightDegreeReductionDeltaMin profile input.Delta
      out86.algorithm.quality.deltaMin < 1 := by
    rw [hdm86, switchingSidesDeltaMin, hdm85_3]
    exact rightDegreeReductionDeltaMin_lt_one_of_lt_one hredLift
  let out85_5d := lemma85RMRPROutput_withData family
    { profile := profile, Delta := input.Delta, algorithm := out86.algorithm
      Delta_pos := input.Delta_pos
      reduced_deltaMin_lt_one := hred2 } rfl
  let out85_5 := out85_5d.base
  show ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ c ≤ 6 ∧
      C ≤ rightDegreeReductionSizeConst family.toRightDegreeReductionProfile *
            rightDegreeReductionSizeConst family.toRightDegreeReductionProfile *
            (4 * (input.source.fieldCard : ℝ) ^ 4) ∧
      ((out85_5.algorithm.params.size : ℕ) : ℝ) ≤
        C * (input.tupleCount : ℝ) *
          Real.rpow (input.source.fieldCard : ℝ) (c * (input.source.dimension : ℝ)) *
          (input.Delta : ℝ) ^ (2 : ℕ)
  obtain ⟨C₅, hC₅, h85_5size, hC₅bd⟩ := out85_5.size_bound
  obtain ⟨C₃, hC₃, h85_3size, hC₃bd⟩ := out85_3.size_bound
  obtain ⟨C₂, c, hC₂, hc, hccap, hC₂field, h81size⟩ := out81.size_bound_cap
  have hsizeLift : lift.params.size = out81.algorithm.params.size := rfl
  have hsize86 : out86.algorithm.params.size = out85_3.algorithm.params.size := out86.size_eq
  exact lemma92_size_bridge_capped out85_5.algorithm.params.size out86.algorithm.params.size
    out85_3.algorithm.params.size lift.params.size out81.algorithm.params.size
    input.tupleCount input.source.fieldCard input.source.dimension
    input.Delta C₅ C₃ C₂ c 6 hC₅ hC₃ hC₂ hc hccap
    (rightDegreeReductionSizeConst profile) (rightDegreeReductionSizeConst profile)
    (4 * (input.source.fieldCard : ℝ) ^ 4)
    hC₅bd hC₃bd hC₂field h85_5size hsize86 h85_3size hsizeLift h81size

/-- **The `δ_min` chain of the §9.2 inner construction.** The final error
`δ_in = (lemma92_innerRMRPR_construction_for …).algorithm.quality.deltaMin` of the §9.2 RM-RPR
construction is the same `rdr_T(√(rdr_T(·)))` chain as for the §9.1 outer construction
(`lemma91_outerRMRR_construction_for_balanced_deltaMin_chain_eq`), started at the §8.1 RM-LR
threshold `rmLeftReaderDeltaMin input.source |F| k` (the point-reader variant reads its subfield
term at the full field `|F| = input.source.fieldCard`). With this equality the §9.6 absorption
lemma `rightDegreeReductionDeltaMin_chain_scale_lt_one` gives `S·δ_in < 1` from the selector's
fields `δ₀ < (1/B)²` and `τ < 1/B`, as on the outer side. -/
theorem lemma92_innerRMRPR_construction_for_deltaMin_chain_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    (lemma92_innerRMRPR_construction_for family input realization ldData).algorithm.quality.deltaMin
      = rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile input.Delta
          (Real.sqrt (rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile input.Delta
            (rmLeftReaderDeltaMin input.source input.source.fieldCard input.tupleArity))) := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let profile := family.toRightDegreeReductionProfile
  -- Rebuild the same chain `let`s the construction `lemma92_innerRMRPR_construction_for` uses; by
  -- proof irrelevance the rebuilt `out85_5.algorithm` is defeq to the construction's output algorithm.
  let lift := lemma92Step2LiftedLPR family input realization ldData
  have hredLift : rightDegreeReductionDeltaMin profile input.Delta lift.quality.deltaMin < 1 :=
    lemma92Step2LiftedLPR_reduced_deltaMin_lt_one family input realization ldData
  let out85_3 := lemma92Step3Out85_3 family input realization ldData
  have hdm85_3 : out85_3.algorithm.quality.deltaMin
      = rightDegreeReductionDeltaMin profile input.Delta lift.quality.deltaMin :=
    out85_3.deltaMin_eq
  have hsw : switchingSidesDeltaMin out85_3.algorithm.quality.deltaMin < 1 :=
    lemma92Step3_switchDeltaMin_lt_one family input realization ldData
  let out86d := lemma86OutputLPR_withData
    { algorithm := out85_3.algorithm
      switched_deltaMin_lt_one := hsw
      targetDomain_card_coherent :=
        lemma92Step3_targetDomain_card_coherent family input realization ldData }
  let out86 := out86d.base
  have hdm86 : out86.algorithm.quality.deltaMin
      = switchingSidesDeltaMin out85_3.algorithm.quality.deltaMin := out86.deltaMin_eq
  have hred2 : rightDegreeReductionDeltaMin profile input.Delta
      out86.algorithm.quality.deltaMin < 1 := by
    rw [hdm86, switchingSidesDeltaMin, hdm85_3]
    exact rightDegreeReductionDeltaMin_lt_one_of_lt_one hredLift
  let out85_5d := lemma85RMRPROutput_withData family
    { profile := profile, Delta := input.Delta, algorithm := out86.algorithm
      Delta_pos := input.Delta_pos
      reduced_deltaMin_lt_one := hred2 } rfl
  let out85_5 := out85_5d.base
  show out85_5.algorithm.quality.deltaMin = _
  have hdmLift : lift.quality.deltaMin
      = rmLeftPointReaderDeltaMin input.source input.tupleArity :=
    lemma92Step2LiftedLPR_deltaMin_eq family input realization ldData
  have hptEq : rmLeftPointReaderDeltaMin input.source input.tupleArity
      = rmLeftReaderDeltaMin input.source input.source.fieldCard input.tupleArity := rfl
  rw [out85_5.deltaMin_eq, hdm86, switchingSidesDeltaMin, hdm85_3, hdmLift, hptEq]

/-- The §9.2 inner RM-RPR construction has soundness constant at most the §8.1 base constant plus
`5`: the §13/§14 steps add `2`, `1` and `2`. -/
theorem lemma92_innerRMRPR_construction_for_soundnessConstant_le
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    (lemma92_innerRMRPR_construction_for family input realization
      ldData).algorithm.soundnessConstant ≤ ldData.soundnessConstant + 5 := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let profile := family.toRightDegreeReductionProfile
  let out81d := lemma81Output_withData (lemma92ToLemma81Input input)
    (lemma92ToLemma81Realization realization) ldData
  let out81 := out81d.base
  let lift := lemma92Step2LiftedLPR family input realization ldData
  have hredLift : rightDegreeReductionDeltaMin profile input.Delta
      lift.quality.deltaMin < 1 :=
    lemma92Step2LiftedLPR_reduced_deltaMin_lt_one family input realization ldData
  let out85_3 := lemma92Step3Out85_3 family input realization ldData
  have hdm85_3 : out85_3.algorithm.quality.deltaMin
      = rightDegreeReductionDeltaMin profile input.Delta lift.quality.deltaMin :=
    out85_3.deltaMin_eq
  have hsw : switchingSidesDeltaMin out85_3.algorithm.quality.deltaMin < 1 :=
    lemma92Step3_switchDeltaMin_lt_one family input realization ldData
  let out86d := lemma86OutputLPR_withData
    { algorithm := out85_3.algorithm
      switched_deltaMin_lt_one := hsw
      targetDomain_card_coherent :=
        lemma92Step3_targetDomain_card_coherent family input realization ldData }
  let out86 := out86d.base
  have hdm86 : out86.algorithm.quality.deltaMin
      = switchingSidesDeltaMin out85_3.algorithm.quality.deltaMin := out86.deltaMin_eq
  have hred2 : rightDegreeReductionDeltaMin profile input.Delta
      out86.algorithm.quality.deltaMin < 1 := by
    rw [hdm86, switchingSidesDeltaMin, hdm85_3]
    exact rightDegreeReductionDeltaMin_lt_one_of_lt_one hredLift
  let out85_5d := lemma85RMRPROutput_withData family
    { profile := profile, Delta := input.Delta, algorithm := out86.algorithm
      Delta_pos := input.Delta_pos
      reduced_deltaMin_lt_one := hred2 } rfl
  let out85_5 := out85_5d.base
  change out85_5.algorithm.soundnessConstant ≤ ldData.soundnessConstant + 5
  have h86sound :
      out86.algorithm.soundnessConstant = out85_3.algorithm.soundnessConstant + 1 := by
    change out86d.base.algorithm.soundnessConstant = _
    rw [out86d.algorithm_eq]
    rfl
  have hliftSound : lift.soundnessConstant = out81.algorithm.soundnessConstant := rfl
  have hbase : out81.algorithm.soundnessConstant = ldData.soundnessConstant := rfl
  calc
    out85_5.algorithm.soundnessConstant ≤ out86.algorithm.soundnessConstant + 2 :=
      out85_5.soundnessConstant_bound
    _ = out85_3.algorithm.soundnessConstant + 1 + 2 := by rw [h86sound]
    _ ≤ lift.soundnessConstant + 2 + 1 + 2 := by
        linarith [out85_3.soundnessConstant_bound]
    _ = out81.algorithm.soundnessConstant + 5 := by rw [hliftSound]; ring
    _ = ldData.soundnessConstant + 5 := by rw [hbase]

/--
The §9.2 inner RM-RPR construction uses the same `δ_min` witness constant as Lemma 9.1 (it depends
only on the expander family), with `K = |F|`. Theorem 14 uses this constant in its §16/§18 bounds.
-/
theorem lemma92_innerRMRPR_construction_for_deltaMin_constant_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    (lemma92_innerRMRPR_construction_for family input realization ldData).deltaMin_bound.constant =
      max (Real.rpow 64 (1 / 16))
        (Real.rpow (Classical.choose family.toRightDegreeReductionProfile.T_theta_linear)
          (-((1 - family.toRightDegreeReductionProfile.alpha) / 4))) :=
  rfl

@[simp] theorem lemma92_innerRMRPR_construction_for_deltaMin_fieldExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    (lemma92_innerRMRPR_construction_for family input realization ldData).deltaMin_bound.fieldExponent =
      (1 : ℝ) / 16 :=
  rfl

@[simp] theorem lemma92_innerRMRPR_construction_for_deltaMin_subfieldExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    (lemma92_innerRMRPR_construction_for family input realization ldData).deltaMin_bound.subfieldExponent =
      (1 : ℝ) / 64 :=
  rfl

@[simp] theorem lemma92_innerRMRPR_construction_for_deltaMin_decodingExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    (lemma92_innerRMRPR_construction_for family input realization ldData).deltaMin_bound.decodingExponent =
      (1 : ℝ) / 32 :=
  rfl

@[simp] theorem lemma92_innerRMRPR_construction_for_deltaMin_dimensionExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    (lemma92_innerRMRPR_construction_for family input realization ldData).deltaMin_bound.dimensionExponent =
      (5 : ℝ) / 32 :=
  rfl

@[simp] theorem lemma92_innerRMRPR_construction_for_deltaMin_degreeExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    (lemma92_innerRMRPR_construction_for family input realization ldData).deltaMin_bound.degreeExponent =
      (1 - family.toRightDegreeReductionProfile.alpha) / 4 :=
  rfl

/--
**The source domain of the §9.2 inner RM-RPR construction is a Reed–Muller code domain
`⟨F^m, F, RM_{≤d}, RM_{≤d'}⟩`** (the original source `D`, preserved by the whole §9.2 chain).

The output carries `sourceDomain_eq : algorithm.sourceDomain = input.sourceDomain`, and the §9.2
inner realization identifies `input.sourceDomain` with the §10 Reed–Muller domain
(`Lemma92InnerRMRPRDomainRealization.sourceDomain_eq`). The §9.1 analogue is
`lemma91_outerRMRR_sourceDomain_eq_rmCode`. -/
theorem lemma92_innerRMRPR_sourceDomain_eq_rmCode
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    (lemma92_innerRMRPR_construction_for family input realization ldData).algorithm.sourceDomain =
      reedMullerFunctionDomain realization.F input.source.dimension input.source.encodingDegree
        input.source.decodingDegree input.source.encodingDegree_le_decodingDegree := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  rw [(lemma92_innerRMRPR_construction_for family input realization ldData).sourceDomain_eq]
  exact realization.sourceDomain_eq

/--
**The target domain of the §9.2 inner RM-RPR construction is the Reed–Muller code domain
`RM(F, m̃, m̃, ⌊d'/((k+1)d)⌋)`**, with `m̃ = 4·⌈log₂((k+1)d+1)⌉`: the fixed left alphabet `Σ_A` of
the lifted RM-LPR before switching sides, which becomes the target after it.

The proof repeats the five-step `let` chain of `lemma92_innerRMRPR_construction_for`. The final
target domain is `out86.targetDomain` (kept by the §13 RM-RPR reduction by definition), which the
§8.6(2) switching-sides algorithm sets to `switchData.sigmaAFixed = out85_3.uniform.sigmaA`, and
`lemma92Step3_sigmaA_eq` identifies this with the dimension-`m̃` Reed–Muller domain. The §9.1
analogue is `lemma91_outerRMRR_targetDomain_eq_rmCode`. -/
theorem lemma92_innerRMRPR_targetDomain_eq_rmCode
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    (lemma92_innerRMRPR_construction_for family input realization ldData).algorithm.targetDomain =
      reedMullerFunctionDomain realization.F
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (input.source.decodingDegree /
          ((input.tupleArity + 1) * input.source.encodingDegree))
        (by simpa using lemma92_bitBudget_le family input) := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let profile := family.toRightDegreeReductionProfile
  -- Repeat the §9.2 inner chain of `lemma92_innerRMRPR_construction_for` (in the
  -- dimension-`m̃` lift form): out81d → lift → out85_3 → §8.6 switch → §13 reduce.
  let out81d := lemma92Step1Out81d family input realization ldData
  let out81 := out81d.base
  let lift := lemma92Step2LiftedLPR family input realization ldData
  have hredLift : rightDegreeReductionDeltaMin profile input.Delta
      lift.quality.deltaMin < 1 :=
    lemma92Step2LiftedLPR_reduced_deltaMin_lt_one family input realization ldData
  let out85_3 := lemma92Step3Out85_3 family input realization ldData
  have hdm85_3 : out85_3.algorithm.quality.deltaMin
      = rightDegreeReductionDeltaMin profile input.Delta lift.quality.deltaMin :=
    out85_3.deltaMin_eq
  have hsw : switchingSidesDeltaMin out85_3.algorithm.quality.deltaMin < 1 :=
    lemma92Step3_switchDeltaMin_lt_one family input realization ldData
  let out86d := lemma86OutputLPR_withData
    { algorithm := out85_3.algorithm
      switched_deltaMin_lt_one := hsw
      targetDomain_card_coherent :=
        lemma92Step3_targetDomain_card_coherent family input realization ldData }
  let out86 := out86d.base
  have hdm86 : out86.algorithm.quality.deltaMin
      = switchingSidesDeltaMin out85_3.algorithm.quality.deltaMin := out86.deltaMin_eq
  have hred2 : rightDegreeReductionDeltaMin profile input.Delta
      out86.algorithm.quality.deltaMin < 1 := by
    rw [hdm86, switchingSidesDeltaMin, hdm85_3]
    exact rightDegreeReductionDeltaMin_lt_one_of_lt_one hredLift
  let out85_5d := lemma85RMRPROutput_withData family
    { profile := profile, Delta := input.Delta, algorithm := out86.algorithm
      Delta_pos := input.Delta_pos
      reduced_deltaMin_lt_one := hred2 } rfl
  let out85_5 := out85_5d.base
  -- The construction's `.algorithm` is definitionally `out85_5.algorithm`.
  show out85_5.algorithm.targetDomain = _
  -- The §13 reduction keeps the target domain; the §8.6(2) switch sets it to `Σ_A` of `out85_3`.
  rw [out85_5d.algorithm_eq]
  show (out86.algorithm.targetDomain) = _
  rw [out86d.algorithm_eq]
  show out86d.switchData.sigmaAFixed = _
  show out85_3.algorithm.uniform.sigmaA = _
  exact lemma92Step3_sigmaA_eq family input realization ldData

/--
**The target encoding degree of the §9.2 inner construction** is the power-reduced value
`4·⌈log₂((k+1)d+1)⌉`, the dimension `m̃` of the Reed–Muller target domain in
`lemma92_innerRMRPR_targetDomain_eq_rmCode`.

The target is the §12 power reduction of the §8.1 target, which has dimension `4` and encoding
degree `(k+1)d`, and `powerReductionTargetDimension` is `dim·⌈log₂(enc+1)⌉`. -/
theorem lemma92_innerRMRPR_target_encodingDegree
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    (lemma92_innerRMRPR_construction_for family input realization ldData).algorithm.target.encodingDegree =
      4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1) := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let profile := family.toRightDegreeReductionProfile
  let out81d := lemma92Step1Out81d family input realization ldData
  let out81 := out81d.base
  let lift := lemma92Step2LiftedLPR family input realization ldData
  have hredLift : rightDegreeReductionDeltaMin profile input.Delta
      lift.quality.deltaMin < 1 :=
    lemma92Step2LiftedLPR_reduced_deltaMin_lt_one family input realization ldData
  let out85_3 := lemma92Step3Out85_3 family input realization ldData
  have hdm85_3 : out85_3.algorithm.quality.deltaMin
      = rightDegreeReductionDeltaMin profile input.Delta lift.quality.deltaMin :=
    out85_3.deltaMin_eq
  have hsw : switchingSidesDeltaMin out85_3.algorithm.quality.deltaMin < 1 :=
    lemma92Step3_switchDeltaMin_lt_one family input realization ldData
  let out86d := lemma86OutputLPR_withData
    { algorithm := out85_3.algorithm
      switched_deltaMin_lt_one := hsw
      targetDomain_card_coherent :=
        lemma92Step3_targetDomain_card_coherent family input realization ldData }
  let out86 := out86d.base
  have hdm86 : out86.algorithm.quality.deltaMin
      = switchingSidesDeltaMin out85_3.algorithm.quality.deltaMin := out86.deltaMin_eq
  have hred2 : rightDegreeReductionDeltaMin profile input.Delta
      out86.algorithm.quality.deltaMin < 1 := by
    rw [hdm86, switchingSidesDeltaMin, hdm85_3]
    exact rightDegreeReductionDeltaMin_lt_one_of_lt_one hredLift
  let out85_5d := lemma85RMRPROutput_withData family
    { profile := profile, Delta := input.Delta, algorithm := out86.algorithm
      Delta_pos := input.Delta_pos
      reduced_deltaMin_lt_one := hred2 } rfl
  let out85_5 := out85_5d.base
  -- The construction's `.algorithm` is definitionally `out85_5.algorithm`.
  show out85_5.algorithm.target.encodingDegree = _
  -- `out85_5.target = out86.target = out85_3.target = lift.target = powerReductionTarget out81.target`.
  have htgt : out85_5.algorithm.target = lift.target := by
    rw [out85_5.target_eq, out86.target_eq, out85_3.target_eq]
  have hdim81 : out81.algorithm.target.dimension = 4 := out81.target_dimension_eq
  have henc81 : out81.algorithm.target.encodingDegree
      = (input.tupleArity + 1) * input.source.encodingDegree := out81.target_encodingDegree_eq
  -- `lift.target.encodingDegree = powerReductionTargetDimension out81.target` by `rfl`.
  have htgtEnc : out85_5.algorithm.target.encodingDegree
      = powerReductionTargetDimension out81.algorithm.target := by
    rw [htgt]; rfl
  rw [htgtEnc]
  unfold powerReductionTargetDimension
  rw [hdim81, henc81]

/-- **The §12 power-reduction point embedding `φPoint` preserves coordinate `0`.**
`φPoint m₁ b₁ x v = x_{(idx v).1} ^ (2^{(idx v).2})` with `idx = finProdFinEquiv.symm`; at
`v = 0` one has `idx 0 = (0,0)`, so `φPoint x 0 = x 0 ^ (2^0) = x 0`. Hence the §10
coordinate-`0` ancestor-point distinctness survives the `substSigmaA_rmLeftPointReader` lift
(which applies `φPoint` to both `leftEvalPoints` and `leftProjPoints`). -/
theorem φPoint_coord0 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (m₁ b₁ : ℕ) (hm : 0 < m₁) (hb : 0 < b₁) (x : Fin m₁ → F) :
    PCP.MRTwoQuery.PowerReduction.φPoint m₁ b₁ x ⟨0, Nat.mul_pos hm hb⟩ = x ⟨0, hm⟩ := by
  unfold PCP.MRTwoQuery.PowerReduction.φPoint
  norm_num [Fin.divNat, Fin.modNat]

/-- **`φPoint ∘ pointEquivOfEq` preserves coordinate-`0` distinctness.**
The §12 power-reduction lift `substSigmaA_rmLeftPointReader` maps each §10 ancestor point `p`
(valued in the §10 fixed alphabet `SigmaA = RM(F,m₁,d₁,d₁')`, `Point = Fin m₁ → F`) to
`φPoint m₁ b₁ (pointEquivOfEq h p)`. At coordinate `0` this is `(pointEquivOfEq h p) ⟨0,_⟩`
(`φPoint_coord0`), and `pointEquivOfEq h` is a cast (`Equiv.refl` after `subst h`), so two lifted
points differ at coordinate `0` whenever the unlifted §10 points differ there. -/
theorem φPoint_pointEquivOfEq_coord0_ne {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {D : FunctionDomain} {m₁ d₁ d₁' b₁ : ℕ} {hdd' : d₁ ≤ d₁'} (hm : 0 < m₁) (hb : 0 < b₁)
    (h : D = reedMullerFunctionDomain F m₁ d₁ d₁' hdd')
    (p q : D.Point)
    (hpq : (FunctionDomain.pointEquivOfEq h p) ⟨0, hm⟩ ≠
      (FunctionDomain.pointEquivOfEq h q) ⟨0, hm⟩) :
    PCP.MRTwoQuery.PowerReduction.φPoint m₁ b₁
        ((FunctionDomain.pointEquivOfEq h p) : Fin m₁ → F) ⟨0, Nat.mul_pos hm hb⟩ ≠
      PCP.MRTwoQuery.PowerReduction.φPoint m₁ b₁
        ((FunctionDomain.pointEquivOfEq h q) : Fin m₁ → F) ⟨0, Nat.mul_pos hm hb⟩ := by
  exact fun heq => hpq (((φPoint_coord0 m₁ b₁ hm hb _).symm.trans heq).trans
    (φPoint_coord0 m₁ b₁ hm hb _))

open PCP.MRTwoQuery.PowerReduction in
/-- **The §12 lift's `leftEvalPoints` and `leftProjPoints` differ at coordinate `0`, given the
same for the base RM-LPR.** The lift `substSigmaA_rmLeftPointReader` maps each base ancestor
point `p` (in `A`'s fixed alphabet, identified with `RM(F,m₁,d₁,d₁')`) to
`φPoint m₁ b₁ (pointEquivOfEq h p)` (with `b₁ = clog 2 (d₁+1)`), and `φPoint` and
`pointEquivOfEq` both preserve coordinate `0` (`φPoint_pointEquivOfEq_coord0_ne`). For the §9.2
construction the base distinctness `hbase` is `lemma92Step1Out81_lift_hbase`. -/
theorem substSigmaA_rmLeftPointReader_leftEvalProj_coord0_ne
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A : RMLeftPointReaderConstructionAlgorithm)
    (m₁ d₁ d₁' : ℕ) (hdd₁ : d₁ ≤ d₁') (hd₁ : 1 ≤ d₁) (hm : 0 < m₁) (hb : 0 < Nat.clog 2 (d₁ + 1))
    (hSigmaFixed : A.uniform.sigmaA = reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁)
    (hd₂ : m₁ * Nat.clog 2 (d₁ + 1) ≤ d₁' / d₁)
    (target_gap : powerReductionTargetDimension A.target * A.target.encodingDegree ≤
      A.target.decodingDegree)
    (target_dimension_pos : 0 < A.target.dimension)
    (tuple : Fin A.tupleCount →
      Fin A.tupleArity →
      (substSigmaA_rmLeftPointReader A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂ target_gap
        target_dimension_pos).sourceDomain.Point)
    (a aₚ : ((substSigmaA_rmLeftPointReader A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂ target_gap
      target_dimension_pos).instanceOf tuple).evalGraph.base.graph.A)
    (j : Fin A.tupleArity)
    (ξ : ((substSigmaA_rmLeftPointReader A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂ target_gap
      target_dimension_pos).instanceOf tuple).evalGraph.base.graph.Omega)
    (hbase :
      (FunctionDomain.pointEquivOfEq ((A.output_sigmaA_eq tuple).trans hSigmaFixed)
        (A.leftEvalPoints tuple a j)) ⟨0, hm⟩ ≠
      (FunctionDomain.pointEquivOfEq ((A.output_sigmaA_eq tuple).trans hSigmaFixed)
        (A.leftProjPoints tuple aₚ ξ)) ⟨0, hm⟩) :
    (substSigmaA_rmLeftPointReader A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂ target_gap
        target_dimension_pos).leftEvalPoints tuple a j ⟨0, Nat.mul_pos hm hb⟩ ≠
      (substSigmaA_rmLeftPointReader A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂ target_gap
        target_dimension_pos).leftProjPoints tuple aₚ ξ ⟨0, Nat.mul_pos hm hb⟩ := by
  rw [substSigmaA_rmLeftPointReader_leftEvalPoints A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂ target_gap
        target_dimension_pos tuple a j,
      substSigmaA_rmLeftPointReader_leftProjPoints A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂ target_gap
        target_dimension_pos tuple aₚ ξ]
  exact φPoint_pointEquivOfEq_coord0_ne (F := F) (m₁ := m₁) (d₁ := d₁) (d₁' := d₁')
    (b₁ := Nat.clog 2 (d₁ + 1)) hm hb ((A.output_sigmaA_eq tuple).trans hSigmaFixed)
    (A.leftEvalPoints tuple a j) (A.leftProjPoints tuple aₚ ξ) hbase

/--
**The §8.5(3) right-degree reduction preserves the distinctness
`leftProjPoints ≠ leftEvalPoints`.**

The §13(3) reduction copies the left/query side unchanged
(`leftEvalPoints := fun tuple a j => algorithm.leftEvalPoints tuple a j`,
`leftProjPoints := fun tuple a ξ => algorithm.leftProjPoints tuple a ξ`); the pointwise
accessors `leftEvalPoints_pt_heq`/`leftProjPoints_pt_heq` state this as a per-point `HEq` between
the points of the reduced (output) algorithm and those of the input algorithm at the vertices
transported by `instanceOf_A_eq`/`instanceOf_Omega_eq`. Since both transported points lie in the
same type `.SigmaA.Point` of the input, a `≠` between points of the input algorithm gives a `≠`
between points of the reduced algorithm by `eq_of_heq`. The output algorithm is built with
`Classical.choice`, so its points are related to those of the input only through these accessor
fields. -/
theorem lemma85RMLPR_rightDegreeReduction_leftProjEvalPoints_ne
    (inp : Lemma85RMLPRRightDegreeReductionInput)
    (out : Lemma85RMLPRRightDegreeReductionOutput inp)
    (tuple : Fin out.algorithm.tupleCount → Fin out.algorithm.tupleArity →
      out.algorithm.sourceDomain.Point)
    (a aₚ : (out.algorithm.instanceOf tuple).evalGraph.base.graph.A)
    (j : Fin out.algorithm.tupleArity)
    (ξ : (out.algorithm.instanceOf tuple).evalGraph.base.graph.Omega)
    (hInputNe :
      inp.algorithm.leftProjPoints
          (cast (by rw [out.tupleCount_eq, out.tupleArity_eq, out.sourceDomain_eq]) tuple)
          (cast (out.instanceOf_A_eq tuple) aₚ)
          (cast (out.instanceOf_Omega_eq tuple) ξ) ≠
        inp.algorithm.leftEvalPoints
          (cast (by rw [out.tupleCount_eq, out.tupleArity_eq, out.sourceDomain_eq]) tuple)
          (cast (out.instanceOf_A_eq tuple) a)
          (Fin.cast out.tupleArity_eq j)) :
    out.algorithm.leftProjPoints tuple aₚ ξ ≠ out.algorithm.leftEvalPoints tuple a j := by
  intro hcontra
  apply hInputNe
  exact eq_of_heq
    (((out.leftProjPoints_pt_heq tuple aₚ ξ).symm.trans (heq_of_eq hcontra)).trans
      (out.leftEvalPoints_pt_heq tuple a j))

/-- **The §8.5(3) output distinctness at an output edge label, from the input distinctness at the
projected edge label.**

This specializes `lemma85RMLPR_rightDegreeReduction_leftProjEvalPoints_ne` to an output
reader-label `ξ` that is an output graph label `out.algorithm.…graph.label e_out` (the form used
by `section13Reduced_targetEvalPoints_ne_pointSpec`, where the §8.6 swap enumeration feeds
`label (incomingEdge …)` into the inner ancestor point). The §8.5(3) accessor `label_edgeProj_eq`
rewrites `cast (instanceOf_Omega_eq) (out.label e_out)` to the input label
`inp.algorithm.…graph.label (out.edgeProj e_out)`, so the hypothesis `hInputNe` is stated at the
input constrained edge `out.edgeProj e_out`, where the §10 coordinate-`0` distinctness applies
(via `lemma92Step2LiftedLPR_leftEvalProj_coord0_ne` and `Function.ne_iff`). -/
theorem lemma85RMLPR_rightDegreeReduction_leftProjEvalPoints_ne_atEdge
    (inp : Lemma85RMLPRRightDegreeReductionInput)
    (out : Lemma85RMLPRRightDegreeReductionOutput inp)
    (tuple : Fin out.algorithm.tupleCount → Fin out.algorithm.tupleArity →
      out.algorithm.sourceDomain.Point)
    (a aₚ : (out.algorithm.instanceOf tuple).evalGraph.base.graph.A)
    (j : Fin out.algorithm.tupleArity)
    (e_out : (out.algorithm.instanceOf tuple).evalGraph.base.graph.Edge)
    (hInputNe :
      inp.algorithm.leftProjPoints
          (cast (by rw [out.tupleCount_eq, out.tupleArity_eq, out.sourceDomain_eq]) tuple)
          (cast (out.instanceOf_A_eq tuple) aₚ)
          ((inp.algorithm.instanceOf
            (cast (by rw [out.tupleCount_eq, out.tupleArity_eq, out.sourceDomain_eq]) tuple)).evalGraph.base.graph.label
            (out.edgeProj tuple e_out)) ≠
        inp.algorithm.leftEvalPoints
          (cast (by rw [out.tupleCount_eq, out.tupleArity_eq, out.sourceDomain_eq]) tuple)
          (cast (out.instanceOf_A_eq tuple) a)
          (Fin.cast out.tupleArity_eq j)) :
    out.algorithm.leftProjPoints tuple aₚ
        ((out.algorithm.instanceOf tuple).evalGraph.base.graph.label e_out) ≠
      out.algorithm.leftEvalPoints tuple a j := by
  refine lemma85RMLPR_rightDegreeReduction_leftProjEvalPoints_ne inp out tuple a aₚ j
    ((out.algorithm.instanceOf tuple).evalGraph.base.graph.label e_out) ?_
  -- Rewrite the cast output-label to the input label at the projected edge via `label_edgeProj_eq`.
  rw [out.label_edgeProj_eq tuple e_out]
  exact hInputNe

/-- **The §10 base coordinate-`0` ancestor-point distinctness for the algorithm of
`out81 = lemma92Step1Out81d`.**

`out81.algorithm = section10_lemma81Output … = section10RMLPRAlgorithm input.source.dimension
input.source.encodingDegree input.source.decodingDegree input.encodingDegree_gap ldData.scalars
ldData.scalars_injective input.source (section10TargetProfile …) …` (definitionally), so the §10
distinctness theorem `section10RMLPRAlgorithm_leftEvalProj_coord0_distinct` applies: the
coordinate-`0` value `q_j` of a curve node differs from the coordinate-`0` value `t ∈ F∖{q_j}` of a
constrained label. This gives the hypothesis `hbase` of the §12 lift. -/
theorem lemma92Step1Out81_leftEvalProj_coord0_distinct
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization))
    (tuple : Fin (lemma92Step1Out81d family input realization ldData).base.algorithm.tupleCount →
      Fin (lemma92Step1Out81d family input realization ldData).base.algorithm.tupleArity →
      (lemma92Step1Out81d family input realization ldData).base.algorithm.sourceDomain.Point)
    (a a' : ((lemma92Step1Out81d family input realization ldData).base.algorithm.instanceOf
        tuple).evalGraph.base.graph.A)
    (j : Fin (lemma92Step1Out81d family input realization ldData).base.algorithm.tupleArity)
    (e : ((lemma92Step1Out81d family input realization ldData).base.algorithm.instanceOf
        tuple).evalGraph.base.graph.Edge) :
    let _ := realization.fieldF; letI := realization.fintypeF; letI := realization.decEqF
    ((lemma92Step1Out81d family input realization ldData).base.algorithm.leftEvalPoints
        tuple a j) (0 : Fin 4) ≠
      ((lemma92Step1Out81d family input realization ldData).base.algorithm.leftProjPoints
        tuple a' (((lemma92Step1Out81d family input realization ldData).base.algorithm.instanceOf
          tuple).evalGraph.base.graph.label e)) (0 : Fin 4) := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  have : Nonempty (Fin input.tupleCount) := ⟨⟨0, ldData.tupleCount_pos⟩⟩
  have : Nonempty (Section10Right realization.F input.source.dimension) :=
    ⟨fun _ => (0 : realization.F)⟩
  exact section10RMLPRAlgorithm_leftEvalProj_coord0_distinct
    (F := realization.F)
    (m := input.source.dimension) (k := input.tupleArity) (N := input.tupleCount)
    input.source.encodingDegree input.source.decodingDegree input.encodingDegree_gap
    ldData.scalars ldData.scalars_injective
    input.source (section10TargetProfile (lemma92ToLemma81Input input))
    (realization.fieldCard_eq).symm rfl _ input.deltaMin_lt_one
    ldData.soundnessConstant (le_of_lt ldData.soundnessConstant_pos) ldData.soundnessConstant_pos
    ldData.listDecodingData tuple a a' j e

/-- **The hypothesis `hbase` of the §12 lift, from the §10 distinctness.**
The hypothesis `hbase` of the §12-lift coordinate-0 distinctness lemma
`substSigmaA_rmLeftPointReader_leftEvalProj_coord0_ne` is about the `pointEquivOfEq`-transported
§10 base points. For `out81 = lemma92Step1Out81d`, the transport
`H = (output_sigmaA_eq tuple).trans sigmaAFixed_eq` is a chain of `rfl`s (`section10RMLPRAlgorithm`
sets `output_sigmaA_eq := fun _ => rfl`, `lemma81Output_withData` sets `sigmaAFixed_eq := rfl`),
so `pointEquivOfEq H = Equiv.refl` definitionally and the coordinates `⟨0,hm⟩` and `(0 : Fin 4)`
coincide. Hence `lemma92Step1Out81_leftEvalProj_coord0_distinct`, at the level of `Fin 4 → F`, is
the lift's `hbase`. -/
theorem lemma92Step1Out81_lift_hbase
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization))
    (tuple : Fin (lemma92Step1Out81d family input realization ldData).base.algorithm.tupleCount →
      Fin (lemma92Step1Out81d family input realization ldData).base.algorithm.tupleArity →
      (lemma92Step1Out81d family input realization ldData).base.algorithm.sourceDomain.Point)
    (a a' : ((lemma92Step1Out81d family input realization ldData).base.algorithm.instanceOf
        tuple).evalGraph.base.graph.A)
    (j : Fin (lemma92Step1Out81d family input realization ldData).base.algorithm.tupleArity)
    (e : ((lemma92Step1Out81d family input realization ldData).base.algorithm.instanceOf
        tuple).evalGraph.base.graph.Edge)
    (hm : 0 < 4) :
    let _ := realization.fieldF; letI := realization.fintypeF; letI := realization.decEqF
    (FunctionDomain.pointEquivOfEq
        (((lemma92Step1Out81d family input realization ldData).base.algorithm.output_sigmaA_eq
            tuple).trans (lemma92Step1Out81d family input realization ldData).sigmaAFixed_eq)
        ((lemma92Step1Out81d family input realization ldData).base.algorithm.leftEvalPoints
          tuple a j)) ⟨0, hm⟩ ≠
      (FunctionDomain.pointEquivOfEq
        (((lemma92Step1Out81d family input realization ldData).base.algorithm.output_sigmaA_eq
            tuple).trans (lemma92Step1Out81d family input realization ldData).sigmaAFixed_eq)
        ((lemma92Step1Out81d family input realization ldData).base.algorithm.leftProjPoints
          tuple a' (((lemma92Step1Out81d family input realization ldData).base.algorithm.instanceOf
            tuple).evalGraph.base.graph.label e))) ⟨0, hm⟩ := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  exact lemma92Step1Out81_leftEvalProj_coord0_distinct family input realization ldData
    tuple a a' j e

/-- **The §12-lift coordinate-`0` distinctness for the §9.2 construction.**
Applies `substSigmaA_rmLeftPointReader_leftEvalProj_coord0_ne`, with `hbase` from
`lemma92Step1Out81_lift_hbase`, to the lift
`lemma92Step2LiftedLPR = substSigmaA_rmLeftPointReader out81.algorithm 4 ((k+1)·d) d' …`. The
result is the coordinate-`0` distinctness of the lift's `leftEvalPoints` and `leftProjPoints` at a
constrained-edge label `label e`. This is the distinctness at the input of §8.5(3), which
`lemma85RMLPR_rightDegreeReduction_leftProjEvalPoints_ne` transfers to its output. -/
theorem lemma92Step2LiftedLPR_leftEvalProj_coord0_ne
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization))
    (tuple : Fin (lemma92Step2LiftedLPR family input realization ldData).tupleCount →
      Fin (lemma92Step2LiftedLPR family input realization ldData).tupleArity →
      (lemma92Step2LiftedLPR family input realization ldData).sourceDomain.Point)
    (a aₚ : ((lemma92Step2LiftedLPR family input realization ldData).instanceOf
        tuple).evalGraph.base.graph.A)
    (j : Fin (lemma92Step2LiftedLPR family input realization ldData).tupleArity)
    (e : ((lemma92Step2LiftedLPR family input realization ldData).instanceOf
        tuple).evalGraph.base.graph.Edge)
    (hm : 0 < 4)
    (hb : 0 < Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1)) :
    let _ := realization.fieldF; letI := realization.fintypeF; letI := realization.decEqF
    (lemma92Step2LiftedLPR family input realization ldData).leftEvalPoints tuple a j
        ⟨0, Nat.mul_pos hm hb⟩ ≠
      (lemma92Step2LiftedLPR family input realization ldData).leftProjPoints tuple aₚ
        (((lemma92Step2LiftedLPR family input realization ldData).instanceOf
          tuple).evalGraph.base.graph.label e) ⟨0, Nat.mul_pos hm hb⟩ := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  exact substSigmaA_rmLeftPointReader_leftEvalProj_coord0_ne
    (lemma92Step1Out81d family input realization ldData).base.algorithm
    4 ((input.tupleArity + 1) * input.source.encodingDegree) input.source.decodingDegree
    input.encodingDegree_gap
    (Nat.mul_pos (Nat.succ_pos _) input.source.encodingDegree_pos)
    hm hb
    (lemma92Step1Out81d family input realization ldData).sigmaAFixed_eq
    (by simpa using lemma92_bitBudget_le family input)
    (by
      have hpow := input.powerReduction_gap
      have hd : (lemma92Step1Out81d family input realization ldData).base.algorithm.target.dimension
          = 4 := (lemma92Step1Out81d family input realization ldData).base.target_dimension_eq
      have he : (lemma92Step1Out81d family input realization ldData).base.algorithm.target.encodingDegree
          = (input.tupleArity + 1) * input.source.encodingDegree :=
        (lemma92Step1Out81d family input realization ldData).base.target_encodingDegree_eq
      have hdec : (lemma92Step1Out81d family input realization ldData).base.algorithm.target.decodingDegree
          = input.source.decodingDegree :=
        (lemma92Step1Out81d family input realization ldData).base.target_decodingDegree_eq
      unfold powerReductionTargetDimension at hpow ⊢
      rw [hd, he, hdec]
      exact hpow)
    (by rw [(lemma92Step1Out81d family input realization ldData).base.target_dimension_eq]; norm_num)
    tuple a aₚ j
    (((lemma92Step2LiftedLPR family input realization ldData).instanceOf
      tuple).evalGraph.base.graph.label e)
    (lemma92Step1Out81_lift_hbase family input realization ldData tuple a aₚ j e hm)

/-- **The §8.5(3) output distinctness `leftProjPoints ≠ leftEvalPoints` at an output edge label,
for `out85_3 = lemma92Step3Out85_3`.**

Combines the §12-lift coordinate-`0` distinctness `lemma92Step2LiftedLPR_leftEvalProj_coord0_ne`
with the §8.5(3) edge-label transport
`lemma85RMLPR_rightDegreeReduction_leftProjEvalPoints_ne_atEdge`, whose input record has
`.algorithm = lemma92Step2LiftedLPR` (the §12 lift); `Function.ne_iff` turns the coordinate-`0`
`≠` into a `≠` of points at the projected edge. The proof uses only the accessors
`edgeProj`/`label_edgeProj_eq` and the pointwise `HEq` fields, since `out85_3.algorithm` is built
with `Classical.choice`. The result has the shape of the hypothesis `hAne` of
`section13Reduced_targetEvalPoints_ne_pointSpec`. -/
theorem lemma92Step3Out85_3_leftProjEval_ne_atEdge
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization))
    (tuple : Fin (lemma92Step3Out85_3 family input realization ldData).algorithm.tupleCount →
      Fin (lemma92Step3Out85_3 family input realization ldData).algorithm.tupleArity →
      (lemma92Step3Out85_3 family input realization ldData).algorithm.sourceDomain.Point)
    (a aₚ : ((lemma92Step3Out85_3 family input realization ldData).algorithm.instanceOf
        tuple).evalGraph.base.graph.A)
    (j : Fin (lemma92Step3Out85_3 family input realization ldData).algorithm.tupleArity)
    (e_out : ((lemma92Step3Out85_3 family input realization ldData).algorithm.instanceOf
        tuple).evalGraph.base.graph.Edge)
    (hm : 0 < 4)
    (hb : 0 < Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1)) :
    (lemma92Step3Out85_3 family input realization ldData).algorithm.leftProjPoints tuple aₚ
        (((lemma92Step3Out85_3 family input realization ldData).algorithm.instanceOf
          tuple).evalGraph.base.graph.label e_out) ≠
      (lemma92Step3Out85_3 family input realization ldData).algorithm.leftEvalPoints tuple a j := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  -- The §8.5(3) input record (whose `.algorithm` is the §12 lift) and its output.
  let inp : Lemma85RMLPRRightDegreeReductionInput :=
    { profile := family.toRightDegreeReductionProfile
      Delta := input.Delta
      Delta_pos := input.Delta_pos
      algorithm := lemma92Step2LiftedLPR family input realization ldData
      reduced_deltaMin_lt_one :=
        lemma92Step2LiftedLPR_reduced_deltaMin_lt_one family input realization ldData }
  let out := lemma92Step3Out85_3 family input realization ldData
  -- Apply the edge-label transport; `hInputNe` comes from the lift's coordinate-0 distinctness.
  refine lemma85RMLPR_rightDegreeReduction_leftProjEvalPoints_ne_atEdge inp out tuple a aₚ j e_out ?_
  -- `hInputNe`: a full point `≠` on the §12 lift at the projected edge `out.edgeProj tuple e_out`.
  -- The lift lemma gives `leftEvalPoints …⟨0⟩ ≠ leftProjPoints …⟨0⟩`; we need the swapped `≠`.
  intro hcontra
  exact (lemma92Step2LiftedLPR_leftEvalProj_coord0_ne family input realization ldData
    (cast (by rw [out.tupleCount_eq, out.tupleArity_eq, out.sourceDomain_eq]) tuple)
    (cast (out.instanceOf_A_eq tuple) a)
    (cast (out.instanceOf_A_eq tuple) aₚ)
    (Fin.cast out.tupleArity_eq j)
    (out.edgeProj tuple e_out)
    hm hb).symm (congrFun hcontra ⟨0, Nat.mul_pos hm hb⟩)

/--
**The §9.2 inner reader data over the constructed algorithm.** The point-reader analogue of
`lemma91OuterBundle_for`: it repeats the five-step §9.2 inner chain of
`lemma92_innerRMRPR_construction_for` (out81d → lift → out85_3 → §8.6 switch → §13 reduce) and
returns the `RMRPRInnerUniformData` built by `section92GenuineInnerBundle` on the final algorithm.

The return type is defeq to `(lemma92_innerRMRPR_construction_for …).algorithm`: that output's
`.algorithm = out85_5.algorithm = section13RMRPRReducedAlgorithm family input.Delta out86.algorithm
hred2` (`lemma85RMRPROutput_withData.algorithm_eq` is `rfl`), and `out86.algorithm =
switchingSidesLPRAlgorithm out85_3.algorithm out86d.switchData hsw`
(`lemma86OutputLPR_withData.algorithm_eq` is `rfl`).

This is simpler than the outer construction: the value extractor is read off the RM-LPR's own
Def-7.6(2) field-value data, so `section92GenuineInnerBundle` takes neither the value map
`valueAt`/`hvalue` nor the `valueEquiv`/`heval`/`pointSpec` that `lemma91OuterBundle_for` needs. -/
noncomputable def lemma92InnerBundle_for (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    RMRPRInnerUniformData
      (lemma92_innerRMRPR_construction_for family input realization ldData).algorithm := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let profile := family.toRightDegreeReductionProfile
  -- The inner chain of `lemma92_innerRMRPR_construction_for` (in the
  -- dimension-`m̃` lift form): out81d → lift → out85_3 → §8.6 switch → §13 reduce.
  let lift := lemma92Step2LiftedLPR family input realization ldData
  have hredLift : rightDegreeReductionDeltaMin profile input.Delta
      lift.quality.deltaMin < 1 :=
    lemma92Step2LiftedLPR_reduced_deltaMin_lt_one family input realization ldData
  let out85_3 := lemma92Step3Out85_3 family input realization ldData
  have hdm85_3 : out85_3.algorithm.quality.deltaMin
      = rightDegreeReductionDeltaMin profile input.Delta lift.quality.deltaMin :=
    out85_3.deltaMin_eq
  have hsw : switchingSidesDeltaMin out85_3.algorithm.quality.deltaMin < 1 :=
    lemma92Step3_switchDeltaMin_lt_one family input realization ldData
  let out86d := lemma86OutputLPR_withData
    { algorithm := out85_3.algorithm
      switched_deltaMin_lt_one := hsw
      targetDomain_card_coherent :=
        lemma92Step3_targetDomain_card_coherent family input realization ldData }
  have hdm86 : out86d.base.algorithm.quality.deltaMin
      = switchingSidesDeltaMin out85_3.algorithm.quality.deltaMin := out86d.base.deltaMin_eq
  have hred2 : rightDegreeReductionDeltaMin profile input.Delta
      out86d.base.algorithm.quality.deltaMin < 1 := by
    rw [hdm86, switchingSidesDeltaMin, hdm85_3]
    exact rightDegreeReductionDeltaMin_lt_one_of_lt_one hredLift
  -- `out86.algorithm = switchingSidesLPRAlgorithm out85_3.algorithm out86d.switchData hsw`, so
  -- `hred2` refers to the switch algorithm's `δ_min`; the bundle is built on the §13-reduced
  -- switch algorithm, which is `(lemma92_innerRMRPR_construction_for …).algorithm` definitionally.
  exact section92GenuineInnerBundle family input.Delta out85_3.algorithm out86d.switchData hsw hred2

/-- **The §9.4 inner reader data `lemma92InnerBundle_for` satisfies the Def-7.5(1) graph-label
evaluation law.** It follows directly from `section92GenuineInnerBundle_graphLabelEvalLaw`: unlike
the outer analogue `lemma91OuterBundle_for_graphLabelEvalLaw`, `switchBundleLPR` takes no extra
geometric parameters (the value extractor and ancestor point are internal §10 RM-LPR data). -/
theorem lemma92InnerBundle_for_graphLabelEvalLaw (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    RMRPRInnerGraphLabelEvalLaw
      (lemma92_innerRMRPR_construction_for family input realization ldData).algorithm
      (lemma92InnerBundle_for family input realization ldData) := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let profile := family.toRightDegreeReductionProfile
  let out85_3 := lemma92Step3Out85_3 family input realization ldData
  have hsw : switchingSidesDeltaMin out85_3.algorithm.quality.deltaMin < 1 :=
    lemma92Step3_switchDeltaMin_lt_one family input realization ldData
  let out86d := lemma86OutputLPR_withData
    { algorithm := out85_3.algorithm
      switched_deltaMin_lt_one := hsw
      targetDomain_card_coherent :=
        lemma92Step3_targetDomain_card_coherent family input realization ldData }
  have hred2 : rightDegreeReductionDeltaMin profile input.Delta
      out86d.base.algorithm.quality.deltaMin < 1 := by
    have hdm85_3 : out85_3.algorithm.quality.deltaMin
        = rightDegreeReductionDeltaMin profile input.Delta
          (lemma92Step2LiftedLPR family input realization ldData).quality.deltaMin :=
      out85_3.deltaMin_eq
    have hdm86 : out86d.base.algorithm.quality.deltaMin
        = switchingSidesDeltaMin out85_3.algorithm.quality.deltaMin := out86d.base.deltaMin_eq
    rw [hdm86, switchingSidesDeltaMin, hdm85_3]
    exact rightDegreeReductionDeltaMin_lt_one_of_lt_one
      (lemma92Step2LiftedLPR_reduced_deltaMin_lt_one family input realization ldData)
  exact section92GenuineInnerBundle_graphLabelEvalLaw family input.Delta out85_3.algorithm
    out86d.switchData hsw hred2

/-- **The §9.4 inner tree reader satisfies the Def-7.5(1) graph-label evaluation law.**
The tree-reader version of `lemma92InnerBundle_for_graphLabelEvalLaw`; the outer analogue is
`lemma91OuterTreeReader_for_graphLabelEvalLaw`. -/
theorem lemma92InnerTreeReader_for_graphLabelEvalLaw (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    RMRPRTreeReaderGraphLabelEvalLaw
      (lemma92_innerRMRPR_construction_for family input realization ldData).algorithm
      (lemma92InnerTreeReader
        (lemma92_innerRMRPR_construction_for family input realization ldData).algorithm
        (lemma92InnerBundle_for family input realization ldData)) :=
  RMRPRInnerGraphLabelEvalLaw.toTreeReader
    (lemma92_innerRMRPR_construction_for family input realization ldData).algorithm
    (lemma92InnerBundle_for family input realization ldData)
    (lemma92InnerBundle_for_graphLabelEvalLaw family input realization ldData)

/-- **The §9.4 inner tree reader satisfies the Def-7.5(3) function-space projection
surjectivity.** Tree-reader version of the bundle's `leafProjSurj`, via
`lemma92InnerTreeReader_leafProjSurj`. -/
theorem lemma92InnerTreeReader_for_leafProjSurj (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization)) :
    RMRPRTreeReaderLeafProjSurjective
      (lemma92_innerRMRPR_construction_for family input realization ldData).algorithm
      (lemma92InnerTreeReader
        (lemma92_innerRMRPR_construction_for family input realization ldData).algorithm
        (lemma92InnerBundle_for family input realization ldData)) :=
  lemma92InnerTreeReader_leafProjSurj
    (lemma92_innerRMRPR_construction_for family input realization ldData).algorithm
    (lemma92InnerBundle_for family input realization ldData)

/-- **`targetEvalPoints ≠ pointSpec` for the tree reader of the §9.2 inner construction.**

The algorithm `(lemma92_innerRMRPR_construction_for …).algorithm` of the §9.2 inner construction
is the §13 right-degree reduction of the §8.6 switch algorithm
`switchingSidesLPRAlgorithm out85_3.algorithm out86d.switchData hsw` (`rfl`), and its tree reader
is `lemma92InnerTreeReader … (lemma92InnerBundle_for …)` with
`lemma92InnerBundle_for … = section92GenuineInnerBundle …` (`rfl`). So the statement is
`section13Reduced_targetEvalPoints_ne_pointSpec`, whose hypothesis `hAne` is
`lemma92Step3Out85_3_leftProjEval_ne_atEdge` at the §16 edge
`incomingEdge (transportP_AEquiv … a) (… leaf)` and the B-vertex `transportP_BEquiv … b.1`. The
distinctness thus comes from the §10/§12 coordinate-0 geometry. -/
theorem lemma92InnerProducer_targetEvalPoints_ne_pointSpec
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization))
    (tuple : Fin (lemma92_innerRMRPR_construction_for family input realization ldData).algorithm.tupleCount →
      Fin (lemma92_innerRMRPR_construction_for family input realization ldData).algorithm.tupleArity →
      (lemma92_innerRMRPR_construction_for family input realization ldData).algorithm.sourceDomain.Point)
    (a : ((lemma92_innerRMRPR_construction_for family input realization ldData).algorithm.instanceOf
        tuple).evalGraph.base.graph.A)
    (leaf : ((lemma92InnerBundle_for family input realization ldData).treeShape tuple a).Leaf)
    (hpt : Fin (lemma92_innerRMRPR_construction_for family input realization ldData).algorithm.params.depth)
    (b : ((lemma92_innerRMRPR_construction_for family input realization ldData).algorithm.instanceOf
        tuple).evalGraph.base.graph.B)
    (j : Fin (lemma92_innerRMRPR_construction_for family input realization ldData).algorithm.tupleArity)
    (hm : 0 < 4)
    (hb : 0 < Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1)) :
    (lemma92_innerRMRPR_construction_for family input realization ldData).algorithm.targetEvalPoints
        tuple b j ≠
      (lemma92InnerTreeReader (lemma92_innerRMRPR_construction_for family input realization ldData).algorithm
          (lemma92InnerBundle_for family input realization ldData)).pointSpec tuple a leaf hpt := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let profile := family.toRightDegreeReductionProfile
  let out85_3 := lemma92Step3Out85_3 family input realization ldData
  have hsw : switchingSidesDeltaMin out85_3.algorithm.quality.deltaMin < 1 :=
    lemma92Step3_switchDeltaMin_lt_one family input realization ldData
  let out86d := lemma86OutputLPR_withData
    { algorithm := out85_3.algorithm
      switched_deltaMin_lt_one := hsw
      targetDomain_card_coherent :=
        lemma92Step3_targetDomain_card_coherent family input realization ldData }
  have hred2 : rightDegreeReductionDeltaMin profile input.Delta
      (switchingSidesLPRAlgorithm out85_3.algorithm out86d.switchData hsw).quality.deltaMin < 1 := by
    have hdm85_3 : out85_3.algorithm.quality.deltaMin
        = rightDegreeReductionDeltaMin profile input.Delta
          (lemma92Step2LiftedLPR family input realization ldData).quality.deltaMin :=
      out85_3.deltaMin_eq
    have hdm86 : out86d.base.algorithm.quality.deltaMin
        = switchingSidesDeltaMin out85_3.algorithm.quality.deltaMin := out86d.base.deltaMin_eq
    show rightDegreeReductionDeltaMin profile input.Delta
        out86d.base.algorithm.quality.deltaMin < 1
    rw [hdm86, switchingSidesDeltaMin, hdm85_3]
    exact rightDegreeReductionDeltaMin_lt_one_of_lt_one
      (lemma92Step2LiftedLPR_reduced_deltaMin_lt_one family input realization ldData)
  refine section13Reduced_targetEvalPoints_ne_pointSpec family input.Delta out85_3.algorithm
    out86d.switchData hsw hred2 tuple a leaf hpt b j ?_
  exact lemma92Step3Out85_3_leftProjEval_ne_atEdge family input realization ldData tuple
    (transportP_BEquiv (switchingSidesLPRRaw out85_3.algorithm out86d.switchData hsw tuple)
      (out86d.switchData.sigmaA_uniform tuple) b.1)
    (out85_3.algorithm.instanceOf tuple |>.evalGraph.base.graph.left
      ((out86d.switchData.enum tuple).incomingEdge
        (transportP_AEquiv (switchBundleLPRSwapReader out85_3.algorithm out86d.switchData hsw tuple)
          (out86d.switchData.sigmaA_uniform tuple) a)
        ((swapOmegaToLeafEquiv (out85_3.algorithm.instanceOf tuple).evalGraph.base
          (out86d.switchData.enum tuple)).symm leaf)))
    j
    ((out86d.switchData.enum tuple).incomingEdge
      (transportP_AEquiv (switchBundleLPRSwapReader out85_3.algorithm out86d.switchData hsw tuple)
        (out86d.switchData.sigmaA_uniform tuple) a)
      ((swapOmegaToLeafEquiv (out85_3.algorithm.instanceOf tuple).evalGraph.base
        (out86d.switchData.enum tuple)).symm leaf))
    hm hb

/--
Lemma 9.2 of Moshkovitz–Raz: the inner RM-RPR construction algorithm.

There is a global constant `c₀ ≥ 1` and an expander profile `T(Δ) = Θ(Δ)` (the same as in
Lemma 9.1) such that, for every admissible input domain/parameters with a realization and
Lemma 8.1 list-decoding data (`Lemma81RMLPRListDecodingData`), the five-step pipeline (RM-LPR
generation, power reduction, right-degree reduction, switching sides, right-degree reduction)
yields a point-association-uniform RM-RPR construction algorithm with the displayed structural
and quality bounds. The size parameter is larger than Lemma 9.1's (`N·|F|^{O(m)}·Δ²`, no subfield
factor); `δ_min`, `l_max(δ) = 2/δ^15`, `degleft = T(Δ)²`, `degright = T(Δ)` and `depth = 1` are
identical.

The proof applies `lemma92_innerRMRPR_construction_for` with `c₀ = 12` and the right-degree
reduction profile of the bipartite expander family of Lemma 5.3 (`lemma53_bipartiteExpanders`).
The quantifier over `input` and `realization` is inhabited (`lemma92Input_realized_inhabited`).
-/
theorem lemma92_innerRMRPR_construction :
    ∃ (c₀ : ℕ) (profile : RightDegreeReductionProfile), 1 ≤ c₀ ∧
      ∀ (input : Lemma92InnerRMRPRConstructionInput c₀ profile)
        (realization : Lemma92InnerRMRPRDomainRealization input),
        Lemma81RMLPRListDecodingData
            (lemma92ToLemma81Input input)
            (lemma92ToLemma81Realization realization) →
          Nonempty (Lemma92InnerRMRPRConstructionOutput c₀ profile input) := by
  obtain ⟨family⟩ := lemma53_bipartiteExpanders
  exact ⟨12, family.toRightDegreeReductionProfile, by norm_num,
    fun input realization ldData =>
      ⟨lemma92_innerRMRPR_construction_for family input realization ldData⟩⟩

/--
Lemma 16.1 of Moshkovitz–Raz: the composition theorem for two Reed-Muller right readers. The
proof is the target-outer-assignment assembly of Propositions 16.2–16.4 (encoding directly;
list decoding via Lemma 6.8 and the projection step `section16_projectionStep`, the greedy
satisfaction step of Prop 16.4, and the target-outer-assignment cover of Prop 16.2).

The quantifier over `input` is inhabited: `Lemma161CompositionInput_inhabited` exhibits an
admissible input (satisfying `composed_deltaMin_lt_one` and the inner polynomial list bound).
The input carries the §16 geometric realization data, so the theorem is an application of the
§16 construction with the geometry `Section16Geometry.ofInput`. -/
theorem lemma161_rmRightReader_composition (input : Lemma161CompositionInput) :
    Nonempty (Lemma161CompositionOutput input) := by
  exact section16Composition_to_lemma161
    (Section16CompositionInput.ofLemma161 input)
    (Section16Geometry.ofInput (Section16CompositionInput.ofLemma161 input))

/--
Lemma 16.1 with the §16 geometric realization supplied explicitly.

Same conclusion as `lemma161_rmRightReader_composition`, for an arbitrary
`geom : Section16Geometry (Section16CompositionInput.ofLemma161 input)`.
-/
theorem lemma161_rmRightReader_composition_of_section16
    (input : Lemma161CompositionInput)
    (geom : Section16Geometry (Section16CompositionInput.ofLemma161 input)) :
    Nonempty (Lemma161CompositionOutput input) := by
  exact section16Composition_to_lemma161
    (Section16CompositionInput.ofLemma161 input) geom

/-- **The Lemma 16.1 composition output for a fixed input.**

The §16 composition output for `input` itself (not wrapped in `Nonempty`), built from the §16
geometry `Section16Geometry.ofInput`, a definitional function of `input.geometry`. Its
`algorithm`/`outputTree` reduce to `section16ComposedAlgorithm`/`section16ComposedTreeReader`, so
the §9.3 construction can use the composed tree reader itself instead of one obtained by
`Classical.choice`. -/
noncomputable def lemma161CompositionOutput_det (input : Lemma161CompositionInput) :
    Lemma161CompositionOutput input :=
  Section16CompositionOutput.toLemma161
    (section16CompositionOutput (Section16CompositionInput.ofLemma161 input)
      (Section16Geometry.ofInput (Section16CompositionInput.ofLemma161 input)))


end

end
end PCP.MRTwoQuery
