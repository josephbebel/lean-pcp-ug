import PCP.MRTwoQuery.Statements.Lemma87

/-!
# Lemma 9.1: the outer RM-RR construction

Lemma 9.1 of Moshkovitz–Raz (MR), "Two Query PCP with Sub-Constant Error", constructs the outer
RM-RR (Reed–Muller right-reader) by a chain of five steps: Lemma 8.2 (an RM-LR, Reed–Muller
left-reader, built on the low-degree test), Lemma 8.4(1) (power reduction), Lemma 8.5(1)
(right-degree reduction), Lemma 8.6(1) (switching sides) and Lemma 8.5(4) (right-degree reduction
of the RM-RR).  This file defines the steps and the construction
`lemma91_outerRMRR_construction_for` for a fixed input, as a definition whose output algorithm
unfolds to the result of the chain, and builds on it the outer tree geometry
`lemma91OuterBundle_for` (an `RMRROuterUniformData`).

## Main definitions and results

* Accessors for the exponents and the constant of the §9.1 `δ_min` bound
  `lemma91_deltaMin_witness`.
* `HEq` lemmas showing that the value identifications of the §10 construction are identity
  transports of the field `F` (`leftEvalValueEquiv_extract`, `leftProjEncode_extract`).
* The steps `lemma91Step1Out82d`, `lemma91Step2Lifted`, `lemma91Step3Out85_1` and
  `lemma91Step4SwitchData`.  Step 2 also replaces the left alphabet by the Reed–Muller domain of
  dimension `4b`.
* `lemma91_outerRMRR_construction_for`, with the constant and exponents of its `δ_min` bound.
* `lemma91OuterBundle_for`, with the Def 7.5 graph-label evaluation law used in §18
  (`lemma91OuterBundle_for_graphLabelEvalLaw`, `lemma91OuterTreeReader_for_graphLabelEvalLaw`).
* `lemma91_outerRMRR_sourceDomain_eq_rmCode`, `lemma91_outerRMRR_targetDomain_eq_rmCode`: the
  source and target domains of the construction are Reed–Muller code domains.
-/

namespace PCP.MRTwoQuery
section

noncomputable section
/-! ### Exponents of the §9.1 `δ_min` bound

The exponents of `lemma91_deltaMin_witness`, each by `rfl`. -/

section Lemma91DeltaMinAccessors
variable (source : ReedMullerDomainProfile) (K k Delta : ℕ)
  (profile : RightDegreeReductionProfile)
  (hk : 1 ≤ k) (hkF : k ≤ source.fieldCard / 2) (hFcard : 2 ≤ source.fieldCard)
  (hdim : 1 ≤ source.dimension) (hΔ : 1 ≤ Delta)
  (hτlt : (1 : ℝ) / Real.rpow ((profile.T Delta : ℕ) : ℝ) (1 - profile.alpha) < 1)
  (deltaMin : ℝ)
  (hdm : deltaMin =
    rightDegreeReductionDeltaMin profile Delta
      (Real.sqrt (rightDegreeReductionDeltaMin profile Delta
        (rmLeftReaderDeltaMin source K k))))

@[simp] theorem lemma91_deltaMin_witness_fieldExponent_eq :
    (lemma91_deltaMin_witness source K k Delta profile hk hkF hFcard hdim hΔ hτlt
      deltaMin hdm).fieldExponent = 1 / 16 := rfl

@[simp] theorem lemma91_deltaMin_witness_subfieldExponent_eq :
    (lemma91_deltaMin_witness source K k Delta profile hk hkF hFcard hdim hΔ hτlt
      deltaMin hdm).subfieldExponent = 1 / 64 := rfl

@[simp] theorem lemma91_deltaMin_witness_decodingExponent_eq :
    (lemma91_deltaMin_witness source K k Delta profile hk hkF hFcard hdim hΔ hτlt
      deltaMin hdm).decodingExponent = 1 / 32 := rfl

@[simp] theorem lemma91_deltaMin_witness_dimensionExponent_eq :
    (lemma91_deltaMin_witness source K k Delta profile hk hkF hFcard hdim hΔ hτlt
      deltaMin hdm).dimensionExponent = 5 / 32 := rfl

@[simp] theorem lemma91_deltaMin_witness_degreeExponent_eq :
    (lemma91_deltaMin_witness source K k Delta profile hk hkF hFcard hdim hΔ hτlt
      deltaMin hdm).degreeExponent = (1 - profile.alpha) / 4 := rfl

/-- The constant of the §9.1 `δ_min` bound `lemma91_deltaMin_witness` is
`max (64^{1/16}) (cT^{-(1-α)/4})`, where `cT = Classical.choose profile.T_theta_linear`.  It depends
only on the right-degree reduction profile, not on `source`, `K`, `k`, `Delta` or `deltaMin`, so the
constants of the §9.1 and §9.2 bounds in `section96_composed_deltaMin_witness` are uniform over a
family. -/
theorem lemma91_deltaMin_witness_constant_eq :
    (lemma91_deltaMin_witness source K k Delta profile hk hkF hFcard hdim hΔ hτlt
      deltaMin hdm).constant =
      max (Real.rpow 64 (1 / 16))
        (Real.rpow (Classical.choose profile.T_theta_linear) (-((1 - profile.alpha) / 4))) :=
  rfl

end Lemma91DeltaMinAccessors

/-- The Lemma 8.2 RM-LR input induced by a §9.1 outer-RM-RR input (Step 1 of the
§9.1 chain, `D ↦ D₁`). -/
@[reducible] def lemma91ToLemma82Input {c₀ : ℕ} {profile : RightDegreeReductionProfile}
    (input : Lemma91OuterRMRRConstructionInput c₀ profile) :
    Lemma82RMLRConstructionInput :=
  { sourceDomain := input.sourceDomain, source := input.source
    subfieldCard := input.subfieldCard
    one_lt_subfieldCard := input.one_lt_subfieldCard
    tupleArity := input.tupleArity, tupleCount := input.tupleCount
    dimension_gt_four := input.dimension_gt_four
    tupleArity_lt_fieldCard := by
      have h := input.tupleArity_le_half_fieldCard
      have hF : 1 < input.source.fieldCard := input.source.one_lt_fieldCard
      omega
    decodingDegree_condition := input.encodingDegree_gap
    deltaMin_lt_one := input.deltaMin_lt_one }

/-- The Lemma 8.2 domain realization induced by a §9.1 outer realization. -/
@[reducible] def lemma91ToLemma82Realization {c₀ : ℕ} {profile : RightDegreeReductionProfile}
    {input : Lemma91OuterRMRRConstructionInput c₀ profile}
    (realization : Lemma91OuterRMRRDomainRealization input) :
    Lemma82RMLRDomainRealization (lemma91ToLemma82Input input) :=
  { K := realization.K
    F := realization.F
    fieldK := realization.fieldK
    fieldF := realization.fieldF
    algebraKF := realization.algebraKF
    fintypeK := realization.fintypeK
    fintypeF := realization.fintypeF
    decEqF := realization.decEqF
    subfieldCard_eq := realization.subfieldCard_eq
    fieldCard_eq := realization.fieldCard_eq
    sourceDomain_eq := realization.sourceDomain_eq }

/-- If `SV.Value = F = Src.Value` and `L : SV.Value ≃ Src.Value` is `HEq` to `Equiv.refl F`, then
`L y` is `HEq` to `y` for every `y`.  It applies to the value identification `leftEvalValueEquiv`,
which the §10 construction sets to the identity of `F`. -/
theorem leftEvalValueEquiv_pin_apply
    {SV Src : FunctionDomain} {F : Type}
    (hsv : SV.Value = F) (hsrcv : Src.Value = F)
    (L : SV.Value ≃ Src.Value) (hheq : HEq L (Equiv.refl F)) (y : SV.Value) :
    HEq (L y) y := by
  -- Replace both value types by `F`; then `L = Equiv.refl F`.
  revert L hheq y
  generalize SV.Value = A at hsv ⊢
  generalize Src.Value = B at hsrcv ⊢
  subst hsv
  subst hsrcv
  intro L hheq y
  rw [eq_of_heq hheq]
  rfl

/-- `valueEquivOfEq h x` is `HEq` to `x`. -/
theorem valueEquivOfEq_apply_heq {D E : FunctionDomain} (h : D = E) (x : D.Value) :
    HEq (FunctionDomain.valueEquivOfEq h x) x := by subst h; rfl

/-- `(valueEquivOfEq h).symm x` is `HEq` to `x`. -/
theorem valueEquivOfEq_symm_apply_heq {D E : FunctionDomain} (h : D = E) (x : E.Value) :
    HEq ((FunctionDomain.valueEquivOfEq h).symm x) x := by subst h; rfl


/-- `(Equiv.cast h).symm x` is `HEq` to `x`. -/
theorem cast_symm_apply_heq {A B : Type} (h : A = B) (x : B) :
    HEq ((Equiv.cast h).symm x) x := by subst h; rfl

/-- `Equiv.cast h x` is `HEq` to `x`. -/
theorem cast_apply_heq {A B : Type} (h : A = B) (x : A) :
    HEq (Equiv.cast h x) x := by subst h; rfl

/-- Pointwise form of an `HEq` between families of equivalences: if `E1 ≍ Eb`, the index types
and the value families agree (`hT`, `hS`, `hSrc`), and every `Eb t` is `HEq` to `Equiv.refl F`,
then so is `E1 tuple`. -/
theorem leftEvalValueEquiv_extract
    {T1 T2 : Type} {S1 : T1 → Type} {Src1 : Type} {F : Type}
    {Sb : T2 → Type} {Srcb : Type}
    (hT : T1 = T2) (hS : HEq S1 Sb) (hSrc : Src1 = Srcb)
    (E1 : (t : T1) → S1 t ≃ Src1)
    (Eb : (t : T2) → Sb t ≃ Srcb)
    (hfun : HEq E1 Eb)
    (tuple : T1)
    (hbase : ∀ t, HEq (Eb t) (Equiv.refl F)) :
    HEq (E1 tuple) (Equiv.refl F) := by
  subst hT
  subst hSrc
  have hSe : S1 = Sb := eq_of_heq hS
  subst hSe
  have hEe : E1 = Eb := eq_of_heq hfun
  subst hEe
  exact hbase tuple

/--
Pointwise form of an `HEq` between families of projection encoders (the analogue of
`leftEvalValueEquiv_extract` for `leftProjEncode`): if `E1 ≍ Eb`, the index types and value
families agree, and every `Eb t` is `HEq` to `fieldValueDecoded`, then so is `E1 tuple`.  Lemmas
8.4 and 8.5 copy `leftProjEncode`, and the §10 construction sets it to `fieldValueDecoded`.
-/
theorem leftProjEncode_extract
    {T1 T2 : Type} {S1 : T1 → Type} {Target1 : Type} {F : Type}
    [Fintype F] [DecidableEq F]
    {Sb : T2 → Type} {Targetb : Type}
    (hT : T1 = T2) (hS : HEq S1 Sb) (hTarget : Target1 = Targetb)
    (E1 : (t : T1) → S1 t → Target1)
    (Eb : (t : T2) → Sb t → Targetb)
    (hfun : HEq E1 Eb)
    (tuple : T1)
    (hbase : ∀ t, HEq (Eb t) (fun v : F => fieldValueDecoded v)) :
    HEq (E1 tuple) (fun v : F => fieldValueDecoded v) := by
  subst hT
  subst hTarget
  have hSe : S1 = Sb := eq_of_heq hS
  subst hSe
  have hEe : E1 = Eb := eq_of_heq hfun
  subst hEe
  exact hbase tuple

/-- If a projection encoder `E` is `HEq` to the §10 one-point encoder `fieldValueDecoded`, then the
field value of `E v`, transported to `fieldValueFunctionDomain F`, is `v` transported to `F`.

This is the pointwise identity behind the §9.1 leaf-evaluation law: the graph projection records
`fieldValueDecoded v`, while the leaf table records the field value of that one-point message.
-/
theorem leftProjEncode_fieldValueOfDecoded_of_heq
    {Sigma Target : FunctionDomain} {F : Type} [Fintype F] [DecidableEq F]
    (hSigma : Sigma.Value = F)
    (hTarget : Target = fieldValueFunctionDomain F)
    (E : Sigma.Value → Target.Decoded)
    (hE : HEq E (fun v : F => fieldValueDecoded v))
    (v : Sigma.Value) :
    fieldValueOfDecoded (FunctionDomain.decodedEquivOfEq hTarget (E v)) =
      Equiv.cast hSigma v := by
  subst hTarget
  generalize Sigma.Value = S at hSigma E hE v
  subst hSigma
  rw [eq_of_heq hE]
  exact fieldValueOfDecoded_fieldValueDecoded v

/-- Step 1 of Lemma 9.1: the Lemma 8.2 output `lemma82Output_withData`, which exposes the §10
equations for its domains. -/
noncomputable def lemma91Step1Out82d
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    Lemma82RMLROutputWithData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization) :=
  lemma82Output_withData (lemma91ToLemma82Input input)
    (lemma91ToLemma82Realization realization) ldData

/-- Step 2 of Lemma 9.1: Lemma 8.4 power reduction applied to the Step-1 RM-LR. -/
noncomputable def lemma91Step2Out84
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    Lemma84PowerReductionOutput
      { algorithm := (lemma91Step1Out82d family input realization ldData).base.algorithm
        gap_condition := by
          let out82 := (lemma91Step1Out82d family input realization ldData).base
          have hd : out82.algorithm.target.dimension = 4 := out82.target_dimension_eq
          have he : out82.algorithm.target.encodingDegree
              = (input.tupleArity + 1) * input.source.encodingDegree :=
            out82.target_encodingDegree_eq
          have hdec : out82.algorithm.target.decodingDegree = input.source.decodingDegree :=
            out82.target_decodingDegree_eq
          have hpow := input.powerReduction_gap
          unfold powerReductionTargetDimension at hpow ⊢
          rw [hd, he, hdec]
          exact hpow
        target_dimension_pos := by
          let out82 := (lemma91Step1Out82d family input realization ldData).base
          rw [out82.target_dimension_eq]
          norm_num } :=
  (lemma84_powerReduction
      { algorithm := (lemma91Step1Out82d family input realization ldData).base.algorithm
        gap_condition := by
          let out82 := (lemma91Step1Out82d family input realization ldData).base
          have hd : out82.algorithm.target.dimension = 4 := out82.target_dimension_eq
          have he : out82.algorithm.target.encodingDegree
              = (input.tupleArity + 1) * input.source.encodingDegree :=
            out82.target_encodingDegree_eq
          have hdec : out82.algorithm.target.decodingDegree = input.source.decodingDegree :=
            out82.target_decodingDegree_eq
          have hpow := input.powerReduction_gap
          unfold powerReductionTargetDimension at hpow ⊢
          rw [hd, he, hdec]
          exact hpow
        target_dimension_pos := by
          let out82 := (lemma91Step1Out82d family input realization ldData).base
          rw [out82.target_dimension_eq]
          norm_num }).some

/-! ### Step 2 with the left alphabet replaced

The power reduction `lemma91Step2Out84` changes only the `target` profile, so the alphabet
`sigmaAFixed` stays the dimension-4 Reed–Muller domain of §10.  By Def 7.5 and Lemma 8.6, the
corresponding alphabet of the switched RM-RR must be the reduced domain
`𝒟̃ = RM(F, 4b, 4b, ⌊d'/((k+1)d)⌋)`, of dimension `4b = powerReductionTargetDimension`.  The chain
therefore uses `substSigmaA_rmLeftReader`, which performs the same power reduction of the `target`
profile as `lemma84_powerReduction` and replaces `sigmaAFixed` by this domain, with the point
transports of Def 7.5(4)/(5).  Its quality, source, target, domains and parameters are those of
`lemma91Step2Out84`, so the `δ_min` computation is unchanged. -/

/-- The §12 side condition `4·⌈log₂((k+1)d+1)⌉ ≤ ⌊d'/((k+1)d)⌋` for a §9.1 input, from its field
`powerReduction_gap`. -/
theorem lemma91_bitBudget_le
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile) :
    4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1) ≤
      input.source.decodingDegree /
        ((input.tupleArity + 1) * input.source.encodingDegree) := by
  have hpos : 0 < (input.tupleArity + 1) * input.source.encodingDegree :=
    Nat.mul_pos (Nat.succ_pos _) input.source.encodingDegree_pos
  have hpow := input.powerReduction_gap
  unfold powerReductionTargetDimension at hpow
  exact (Nat.le_div_iff_mul_le hpos).2 hpow

/-- Step 2 of Lemma 9.1 with the alphabet replaced: the Step-1 RM-LR with `sigmaAFixed` replaced by
the Reed–Muller domain `RM(F, 4b, 4b, ⌊d'/((k+1)d)⌋)` (`substSigmaA_rmLeftReader`), and the same
power reduction of the `target` profile as `lemma91Step2Out84`. -/
noncomputable def lemma91Step2Lifted
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    RMLeftReaderConstructionAlgorithm := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let out82d := lemma91Step1Out82d family input realization ldData
  let out82 := out82d.base
  exact substSigmaA_rmLeftReader (F := realization.F) out82.algorithm
    4 ((input.tupleArity + 1) * input.source.encodingDegree) input.source.decodingDegree
    input.encodingDegree_gap
    (Nat.mul_pos (Nat.succ_pos _) input.source.encodingDegree_pos)
    out82d.sigmaAFixed_eq
    (by simpa using lemma91_bitBudget_le family input)
    (by
      have hd : out82.algorithm.target.dimension = 4 := out82.target_dimension_eq
      have he : out82.algorithm.target.encodingDegree
          = (input.tupleArity + 1) * input.source.encodingDegree :=
        out82.target_encodingDegree_eq
      have hdec : out82.algorithm.target.decodingDegree = input.source.decodingDegree :=
        out82.target_decodingDegree_eq
      have hpow := input.powerReduction_gap
      unfold powerReductionTargetDimension at hpow ⊢
      rw [hd, he, hdec]
      exact hpow)
    (by rw [out82.target_dimension_eq]; norm_num)

/-- Step 2 of Lemma 9.1: the hypothesis of Lemma 8.5 for the power-reduced RM-LR,
`rightDegreeReductionDeltaMin profile Δ δ_min < 1`. -/
theorem lemma91Step2Reduced_deltaMin_lt_one
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile input.Delta
      (lemma91Step2Out84 family input realization ldData).algorithm.quality.deltaMin < 1 := by
  let out82 := (lemma91Step1Out82d family input realization ldData).base
  let out84 := lemma91Step2Out84 family input realization ldData
  have hq84 : out84.algorithm.quality = out82.algorithm.quality := out84.quality_eq
  have hdm84 : out84.algorithm.quality.deltaMin
      = rmLeftReaderDeltaMin input.source input.subfieldCard input.tupleArity := by
    rw [hq84, out82.deltaMin_eq]
  rw [hdm84]
  exact input.reduced_deltaMin_lt_one

/-- Replacing the alphabet keeps `quality`, so `quality.deltaMin` of `lemma91Step2Lifted` is the
§10 value `rmLeftReaderDeltaMin`. -/
theorem lemma91Step2Lifted_deltaMin_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    (lemma91Step2Lifted family input realization ldData).quality.deltaMin
      = rmLeftReaderDeltaMin input.source input.subfieldCard input.tupleArity := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let out82 := (lemma91Step1Out82d family input realization ldData).base
  -- `lemma91Step2Lifted` copies `quality` from the Step-1 output.
  show out82.algorithm.quality.deltaMin = _
  exact out82.deltaMin_eq

/-- Step 2 of Lemma 9.1: the hypothesis of Lemma 8.5,
`rightDegreeReductionDeltaMin profile Δ δ_min < 1`, for `lemma91Step2Lifted`. -/
theorem lemma91Step2Lifted_reduced_deltaMin_lt_one
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile input.Delta
      (lemma91Step2Lifted family input realization ldData).quality.deltaMin < 1 := by
  rw [lemma91Step2Lifted_deltaMin_eq family input realization ldData]
  exact input.reduced_deltaMin_lt_one

/-- Step 3 of Lemma 9.1: Lemma 8.5 right-degree reduction applied to the Step-2 RM-LR
`lemma91Step2Lifted`. -/
noncomputable def lemma91Step3Out85_1
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    Lemma85RMLRRightDegreeReductionOutput
      { profile := family.toRightDegreeReductionProfile
        Delta := input.Delta
        Delta_pos := input.Delta_pos
        algorithm := lemma91Step2Lifted family input realization ldData
        reduced_deltaMin_lt_one :=
          lemma91Step2Lifted_reduced_deltaMin_lt_one family input realization ldData } := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  exact (lemma85_rmLRRightDegreeReduction family
      { profile := family.toRightDegreeReductionProfile
        Delta := input.Delta
        Delta_pos := input.Delta_pos
        algorithm := lemma91Step2Lifted family input realization ldData
        reduced_deltaMin_lt_one :=
          lemma91Step2Lifted_reduced_deltaMin_lt_one family input realization ldData } rfl).some

/-- Step 4 of Lemma 9.1: the hypothesis `switchingSidesDeltaMin δ_min < 1` of Lemma 8.6 for the
Step-3 RM-LR. -/
theorem lemma91Step3_switchDeltaMin_lt_one
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    switchingSidesDeltaMin
      (lemma91Step3Out85_1 family input realization ldData).algorithm.quality.deltaMin < 1 := by
  let lift := lemma91Step2Lifted family input realization ldData
  let out85_1 := lemma91Step3Out85_1 family input realization ldData
  have hred1 := lemma91Step2Lifted_reduced_deltaMin_lt_one family input realization ldData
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

/-- The fixed left alphabet of the Step-3 RM-LR is the Reed–Muller domain
`RM(F, 4b, 4b, ⌊d'/((k+1)d)⌋)` set by `substSigmaA_rmLeftReader`. -/
theorem lemma91Step3_sigmaAFixed_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    (lemma91Step3Out85_1 family input realization ldData).algorithm.sigmaAFixed =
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
  let out85_1 := lemma91Step3Out85_1 family input realization ldData
  rw [out85_1.sigmaAFixed_eq]
  -- `substSigmaA_rmLeftReader` (with `m₁ = 4`) sets `sigmaAFixed` to
  -- `RM(F, 4b, 4b, ⌊d'/((k+1)d)⌋)`, where `4b = 4·clog 2 (d₁+1)`.
  rfl

/-- The point space of a Reed-Muller function domain `RM(F, m, d, d')` has cardinality
`|F|^m` (`Point = ManifoldAmbient F m = Fin m → F`). -/
theorem reedMullerFunctionDomain_point_card
    {F : Type} [Field F] [Fintype F] [DecidableEq F] (m d d' : ℕ) (h : d ≤ d') :
    Fintype.card (reedMullerFunctionDomain F m d d' h).Point = Fintype.card F ^ m := by
  show Fintype.card (Fin m → F) = _
  simp

/-- Cardinality coherence of the Step-3 RM-LR: its alphabet
`sigmaAFixed = RM(F, 4b, 4b, ⌊d'/((k+1)d)⌋)` has `|F|^{4b}` points, matching the field size and the
dimension of its `target` profile.  It gives the field `targetDomain_card_coherent` of the
switching-sides input. -/
theorem lemma91Step3_targetDomain_card_coherent
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    Fintype.card (lemma91Step3Out85_1 family input realization ldData).algorithm.sigmaAFixed.Point
      = (lemma91Step3Out85_1 family input realization ldData).algorithm.target.fieldCard ^
          (lemma91Step3Out85_1 family input realization ldData).algorithm.target.dimension := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let out82 := (lemma91Step1Out82d family input realization ldData).base
  let out85_1 := lemma91Step3Out85_1 family input realization ldData
  -- Left side: `RM(F, 4b, …)` has `|F|^{4b}` points.
  rw [lemma91Step3_sigmaAFixed_eq family input realization ldData,
      reedMullerFunctionDomain_point_card]
  -- Right side: the `target` profile is the power reduction of the Step-1 target, with field size
  -- `|F|` and dimension `4·clog₂((k+1)d+1) = 4b`.
  have htgtFC : out85_1.algorithm.target.fieldCard = Fintype.card realization.F := by
    rw [out85_1.target_eq]
    show out82.algorithm.target.fieldCard = _
    rw [out82.target_fieldCard_eq, realization.fieldCard_eq]
  have htgtDim : out85_1.algorithm.target.dimension
      = 4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1) := by
    rw [out85_1.target_eq]
    show powerReductionTargetDimension out82.algorithm.target = _
    unfold powerReductionTargetDimension
    rw [out82.target_dimension_eq, out82.target_encodingDegree_eq]
  rw [htgtFC, htgtDim]

/-- Step 4 of Lemma 9.1: the Lemma 8.6 switching-sides output (`lemma86Output_withData`) for the
Step-3 RM-LR, with its switching data (label enumeration and alphabet equations) exposed. -/
noncomputable def lemma91Step4SwitchData
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    Lemma86SwitchingSidesOutputWithData
      { algorithm := (lemma91Step3Out85_1 family input realization ldData).algorithm
        switched_deltaMin_lt_one :=
          lemma91Step3_switchDeltaMin_lt_one family input realization ldData
        targetDomain_card_coherent :=
          lemma91Step3_targetDomain_card_coherent family input realization ldData } :=
  lemma86Output_withData
    { algorithm := (lemma91Step3Out85_1 family input realization ldData).algorithm
      switched_deltaMin_lt_one :=
        lemma91Step3_switchDeltaMin_lt_one family input realization ldData
      targetDomain_card_coherent :=
        lemma91Step3_targetDomain_card_coherent family input realization ldData }

/-- The target domain of the Step-3 RM-LR is the one-point field-value domain
`fieldValueFunctionDomain F` of §10. -/
theorem lemma91Step3_targetDomain_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    (lemma91Step3Out85_1 family input realization ldData).algorithm.targetDomain =
      fieldValueFunctionDomain realization.F := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let out82d := lemma91Step1Out82d family input realization ldData
  let out85_1 := lemma91Step3Out85_1 family input realization ldData
  rw [out85_1.targetDomain_eq]
  -- `substSigmaA_rmLeftReader` copies `targetDomain`.
  show out82d.base.algorithm.targetDomain = _
  exact out82d.targetDomain_eq


/-- The source domain of the Step-3 RM-LR is the Reed–Muller domain of the §9.1 source. -/
theorem lemma91Step3_sourceDomain_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    (lemma91Step3Out85_1 family input realization ldData).algorithm.sourceDomain =
      reedMullerFunctionDomain realization.F input.source.dimension input.source.encodingDegree
        input.source.decodingDegree input.source.encodingDegree_le_decodingDegree := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let out82 := (lemma91Step1Out82d family input realization ldData).base
  let out85_1 := lemma91Step3Out85_1 family input realization ldData
  rw [out85_1.sourceDomain_eq]
  -- `substSigmaA_rmLeftReader` copies `sourceDomain`.
  show out82.algorithm.sourceDomain = _
  rw [out82.sourceDomain_eq]
  exact (lemma91ToLemma82Realization realization).sourceDomain_eq

/-- The source values of the Step-3 RM-LR are the field `F`. -/
theorem lemma91Step3_sourceValue_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    (lemma91Step3Out85_1 family input realization ldData).algorithm.sourceDomain.Value =
      realization.F := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  rw [lemma91Step3_sourceDomain_eq family input realization ldData]
  rfl

/-- The switching data of Step 4 has the same fixed left alphabet as the Step-3 RM-LR, the
Reed–Muller domain `RM(F, 4b, 4b, ⌊d'/((k+1)d)⌋)`. -/
theorem lemma91Step4_switchSigmaFixed_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    (lemma91Step4SwitchData family input realization ldData).switchData.sigmaAFixed =
      reedMullerFunctionDomain realization.F
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (input.source.decodingDegree /
          ((input.tupleArity + 1) * input.source.encodingDegree))
        (by simpa using lemma91_bitBudget_le family input) :=
  lemma91Step3_sigmaAFixed_eq family input realization ldData

/-- The value identification of the §9.1 outer geometry, from the values of the switched left
alphabet to the source values (both are `F`): `valueEquivOfEq` followed by an `Equiv.cast`. -/
noncomputable def lemma91Step3ValueEquiv
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    (lemma91Step4SwitchData family input realization ldData).switchData.sigmaAFixed.Value ≃
      (lemma91Step3Out85_1 family input realization ldData).algorithm.sourceDomain.Value :=
  (FunctionDomain.valueEquivOfEq
      (lemma91Step4_switchSigmaFixed_eq family input realization ldData)).trans
    (Equiv.cast (lemma91Step3_sourceValue_eq family input realization ldData)).symm

/-- `lemma91Step3ValueEquiv x` is `HEq` to `x`, since both of its factors are type transports. -/
theorem lemma91Step3ValueEquiv_apply_heq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization))
    (x : (lemma91Step4SwitchData family input realization ldData).switchData.sigmaAFixed.Value) :
    HEq (lemma91Step3ValueEquiv family input realization ldData x) x := by
  unfold lemma91Step3ValueEquiv
  exact (cast_symm_apply_heq (lemma91Step3_sourceValue_eq family input realization ldData) _).trans
    (valueEquivOfEq_apply_heq
      (lemma91Step4_switchSigmaFixed_eq family input realization ldData) x)

/--
For the Step-3 RM-LR, the switched algorithm's `targetEvalValueEquiv` is `lemma91Step3ValueEquiv`
at every tuple: the transport of field values from the switched left alphabet back to the source
values.

Lemma 8.2 starts with the identity value identification over `F`, Lemmas 8.4 and 8.5(1) preserve
it up to `HEq`, and the remaining factors are the casts `sigmaAFixed = RM(F, …)` and
`sourceDomain.Value = F`.
-/
theorem lemma91_step3_targetEvalValueEquiv_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    let out85_1 := lemma91Step3Out85_1 family input realization ldData
    let out86d := lemma91Step4SwitchData family input realization ldData
    ∀ tuple : Fin out85_1.algorithm.tupleCount → Fin out85_1.algorithm.tupleArity →
        out85_1.algorithm.sourceDomain.Point,
      ((switchingSidesAlgorithm out85_1.algorithm out86d.switchData
        (lemma91Step3_switchDeltaMin_lt_one family input realization ldData)).outerUniform).targetEvalValueEquiv
          tuple =
        lemma91Step3ValueEquiv family input realization ldData := by
  classical
  let _ := realization.fieldK
  let _ := realization.fieldF
  let _ := realization.algebraKF
  let _ := realization.fintypeK
  let _ := realization.fintypeF
  let _ := realization.decEqF
  dsimp
  let out82d := lemma91Step1Out82d family input realization ldData
  let out82 := out82d.base
  let lift := lemma91Step2Lifted family input realization ldData
  let out85_1 := lemma91Step3Out85_1 family input realization ldData
  let out86d := lemma91Step4SwitchData family input realization ldData
  have hsigmaA : out85_1.algorithm.sigmaAFixed =
      reedMullerFunctionDomain realization.F
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (input.source.decodingDegree /
          ((input.tupleArity + 1) * input.source.encodingDegree))
        (by simpa using lemma91_bitBudget_le family input) :=
    lemma91Step3_sigmaAFixed_eq family input realization ldData
  have hsigmaA_dat : out86d.switchData.sigmaAFixed =
      reedMullerFunctionDomain realization.F
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (input.source.decodingDegree /
          ((input.tupleArity + 1) * input.source.encodingDegree))
        (by simpa using lemma91_bitBudget_le family input) :=
    lemma91Step4_switchSigmaFixed_eq family input realization ldData
  have hsrcVal : out85_1.algorithm.sourceDomain.Value = realization.F :=
    lemma91Step3_sourceValue_eq family input realization ldData
  intro tuple
  -- `HEq` chain of the value identifications from Step 3 back to Step 1, where it is the identity;
  -- the alphabet replacement step is `substSigmaA_rmLeftReader_leftEvalValueEquiv_heq`.
  have hfun : HEq (fun t => out85_1.algorithm.leftEvalValueEquiv t)
                  (fun t => out82.algorithm.leftEvalValueEquiv t) :=
    out85_1.leftEvalValueEquiv_heq.trans
      (substSigmaA_rmLeftReader_leftEvalValueEquiv_heq (F := realization.F) out82.algorithm
        4 ((input.tupleArity + 1) * input.source.encodingDegree) input.source.decodingDegree
        input.encodingDegree_gap
        (Nat.mul_pos (Nat.succ_pos _) input.source.encodingDegree_pos)
        out82d.sigmaAFixed_eq _ _ _)
  have hT : (Fin out85_1.algorithm.tupleCount → Fin out85_1.algorithm.tupleArity →
          out85_1.algorithm.sourceDomain.Point)
        = (Fin out82.algorithm.tupleCount → Fin out82.algorithm.tupleArity →
          out82.algorithm.sourceDomain.Point) := by
    -- `substSigmaA_rmLeftReader` copies `tupleCount`, `tupleArity` and `sourceDomain`.
    rw [out85_1.tupleCount_eq, out85_1.tupleArity_eq, out85_1.sourceDomain_eq]
    rfl
  have hSrc : out85_1.algorithm.sourceDomain.Value = out82.algorithm.sourceDomain.Value := by
    rw [out85_1.sourceDomain_eq]
    rfl
  have hsigA85 : ∀ t, (out85_1.algorithm.instanceOf t).SigmaA.Value =
      out85_1.algorithm.sigmaAFixed.Value := fun t => by
    rw [out85_1.algorithm.output_sigmaA_eq t]
  have hsigA82 : ∀ t, (out82.algorithm.instanceOf t).SigmaA.Value =
      out82.algorithm.sigmaAFixed.Value := fun t => by
    rw [out82.algorithm.output_sigmaA_eq t]
  have hsigEq : out85_1.algorithm.sigmaAFixed.Value = out82.algorithm.sigmaAFixed.Value := by
    -- Both value types are `realization.F`.
    rw [hsigmaA]; rw [out82d.sigmaAFixed_eq]; rfl
  have hS : HEq (fun t => (out85_1.algorithm.instanceOf t).SigmaA.Value)
                (fun t => (out82.algorithm.instanceOf t).SigmaA.Value) := by
    refine Function.hfunext hT (fun a a' _ => ?_)
    rw [hsigA85 a, hsigA82 a', hsigEq]
  have hbase : ∀ t, HEq (out82.algorithm.leftEvalValueEquiv t) (Equiv.refl realization.F) := by
    intro t
    have hb : out82.algorithm.leftEvalValueEquiv t =
        Equiv.refl out82.algorithm.sourceDomain.Value := rfl
    have hsrcb : out82.algorithm.sourceDomain.Value = realization.F := by
      rw [← hSrc]
      exact hsrcVal
    rw [hb]
    exact hsrcb ▸ HEq.rfl
  have hheq : HEq (out85_1.algorithm.leftEvalValueEquiv tuple) (Equiv.refl realization.F) :=
    leftEvalValueEquiv_extract hT hS hSrc out85_1.algorithm.leftEvalValueEquiv
      out82.algorithm.leftEvalValueEquiv hfun tuple hbase
  have hsv : (out85_1.algorithm.instanceOf tuple).SigmaA.Value = realization.F := by
    rw [out85_1.algorithm.output_sigmaA_eq tuple, hsigmaA]
    rfl
  have hvE : ∀ x, HEq (lemma91Step3ValueEquiv family input realization ldData x) x := by
    intro x
    unfold lemma91Step3ValueEquiv
    show HEq ((Equiv.cast hsrcVal).symm ((FunctionDomain.valueEquivOfEq hsigmaA_dat) x)) x
    exact (cast_symm_apply_heq hsrcVal _).trans (valueEquivOfEq_apply_heq hsigmaA_dat x)
  show (FunctionDomain.valueEquivOfEq (out85_1.algorithm.output_sigmaA_eq tuple)).symm.trans
      (out85_1.algorithm.leftEvalValueEquiv tuple) =
    lemma91Step3ValueEquiv family input realization ldData
  apply Equiv.ext
  intro s
  apply eq_of_heq
  simp only [Equiv.trans_apply]
  refine HEq.trans
    (leftEvalValueEquiv_pin_apply hsv hsrcVal (out85_1.algorithm.leftEvalValueEquiv tuple)
      hheq _) ?_
  exact (valueEquivOfEq_symm_apply_heq (out85_1.algorithm.output_sigmaA_eq tuple) s).trans
    (hvE s).symm

/-- The value extractor of the §9.1 outer geometry: a decoded message of the one-point
field-value target domain is sent to its field value, viewed in the switched left alphabet. -/
noncomputable def lemma91Step3ValueAt
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization))
    (_tuple : Fin (lemma91Step3Out85_1 family input realization ldData).algorithm.tupleCount →
      Fin (lemma91Step3Out85_1 family input realization ldData).algorithm.tupleArity →
        (lemma91Step3Out85_1 family input realization ldData).algorithm.sourceDomain.Point)
    (r : (lemma91Step3Out85_1 family input realization ldData).algorithm.targetDomain.Decoded) :
    (lemma91Step4SwitchData family input realization ldData).switchData.sigmaAFixed.Value := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  exact
    (FunctionDomain.valueEquivOfEq
      (lemma91Step4_switchSigmaFixed_eq family input realization ldData)).symm
        (fieldValueOfDecoded
          ((FunctionDomain.decodedEquivOfEq
            (lemma91Step3_targetDomain_eq family input realization ldData)) r))

/--
Lemma 9.1 for a fixed admissible input: the outer RM-RR construction as the five-step chain

  Lemma 8.2 (RM-LR generation, `D ↦ D₁`)  →  Lemma 8.4(1) (power reduction, `D₁ ↦ D̃`)
    →  Lemma 8.5(1) (right-degree reduction, right-regular RM-LR)
    →  Lemma 8.6(1) (switching sides, RM-RR)
    →  Lemma 8.5(4) (right-degree reduction, RM-RR).

Each output feeds the next input.  Every output bound is derived from the chained outputs: the
size via `lemma91_size_bridge`, the block length via `lemma91_block_bridge`, the degrees from the
switching and reduction equations, the target dimension via
`powerReductionTargetDimension_ge_four` and the input's `c0_dimension_bound`, `l_max` via
`lemma91_listMax_eq`, and `δ_min` via `lemma91_deltaMin_witness`.

Lemma 8.2 (`lemma82_rmLeftReader_construction`) uses the list decoding of the low-degree test,
Theorem 18 (`theorem18_exists_candidates_for_all_oracles`), supplied as `ldData`
(`Lemma82RMLRListDecodingData`); the other steps need only the expander family.  Inputs with a
realization exist (`lemma91Input_realized_inhabited`).

The construction is a `def` returning the output record (not a `Nonempty`), so its `.algorithm`
unfolds to the §13 right-degree reduction of the switched RM-LR.  `lemma91OuterBundle_for` uses
this to place the outer geometry `section91GenuineOuterBundle` on it.
-/
noncomputable def lemma91_outerRMRR_construction_for (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    Lemma91OuterRMRRConstructionOutput 12 family.toRightDegreeReductionProfile input := by
  classical
  let _ := realization.fieldK
  let _ := realization.fieldF
  let _ := realization.algebraKF
  let _ := realization.fintypeK
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let profile := family.toRightDegreeReductionProfile
  -- Step 1: Lemma 8.2, RM-LRs `A₁ : D ↦ D₁`, with the list-decoding data `ldData`.
  -- `lemma82Output_withData` exposes `targetDomain = fieldValueFunctionDomain F` and
  -- `sigmaAFixed = reedMullerFunctionDomain F 4 ((k+1)·d) d'` by `rfl`.
  let out82d := lemma82Output_withData (lemma91ToLemma82Input input)
    (lemma91ToLemma82Realization realization) ldData
  let out82 := out82d.base
  -- Step 2: Lemma 8.4(1), power reduction `A₂ : D ↦ D̃`.  `.some` rather than `obtain`, since a
  -- `Nonempty` cannot be eliminated into the data this `def` returns.
  let out84 := (lemma84_powerReduction
    { algorithm := out82.algorithm
      gap_condition := by
        have hd : out82.algorithm.target.dimension = 4 := out82.target_dimension_eq
        have he : out82.algorithm.target.encodingDegree
            = (input.tupleArity + 1) * input.source.encodingDegree :=
          out82.target_encodingDegree_eq
        have hdec : out82.algorithm.target.decodingDegree = input.source.decodingDegree :=
          out82.target_decodingDegree_eq
        have hpow := input.powerReduction_gap
        unfold powerReductionTargetDimension at hpow ⊢
        rw [hd, he, hdec]
        simpa using hpow
      target_dimension_pos := by rw [out82.target_dimension_eq]; norm_num }).some
  -- Step 2 with the alphabet replaced (`substSigmaA_rmLeftReader`): the same power reduction of the
  -- `target` profile as `out84`, with `sigmaAFixed` the Reed–Muller domain of dimension `4b`.  Its
  -- `target` is that of `out84` and its `quality` that of `out82`, definitionally.
  let lift := lemma91Step2Lifted family input realization ldData
  -- Step 3: Lemma 8.5(1), right-degree reduction of `lift`, a right-regular RM-LR `A₃`.
  have hq84 : out84.algorithm.quality = out82.algorithm.quality := out84.quality_eq
  have hdm84 : out84.algorithm.quality.deltaMin
      = rmLeftReaderDeltaMin input.source input.subfieldCard input.tupleArity := by
    rw [hq84, out82.deltaMin_eq]
  have hredLift : rightDegreeReductionDeltaMin profile input.Delta
      lift.quality.deltaMin < 1 :=
    lemma91Step2Lifted_reduced_deltaMin_lt_one family input realization ldData
  let out85_1 := (lemma85_rmLRRightDegreeReduction family
    { profile := profile, Delta := input.Delta, algorithm := lift
      Delta_pos := input.Delta_pos
      reduced_deltaMin_lt_one := hredLift } rfl).some
  -- Step 4: Lemma 8.6(1), switching sides, RM-RR `A₄`.
  have hdm85_1 : out85_1.algorithm.quality.deltaMin
      = rightDegreeReductionDeltaMin profile input.Delta lift.quality.deltaMin :=
    out85_1.deltaMin_eq
  have hsw : switchingSidesDeltaMin out85_1.algorithm.quality.deltaMin < 1 := by
    rw [switchingSidesDeltaMin, hdm85_1]
    calc Real.sqrt (rightDegreeReductionDeltaMin profile input.Delta
            lift.quality.deltaMin)
        < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt (rightDegreeReductionDeltaMin_nonneg _ _ _) hredLift
      _ = 1 := Real.sqrt_one
  -- `lemma86Output_withData` exposes `out86.algorithm = switchingSidesAlgorithm …`
  -- definitionally.
  let out86d := lemma86Output_withData
    { algorithm := out85_1.algorithm
      switched_deltaMin_lt_one := hsw
      targetDomain_card_coherent :=
        lemma91Step3_targetDomain_card_coherent family input realization ldData }
  let out86 := out86d.base
  -- Step 5: Lemma 8.5(4), right-degree reduction, RM-RR `A₅`.
  have hdm86 : out86.algorithm.quality.deltaMin
      = switchingSidesDeltaMin out85_1.algorithm.quality.deltaMin := out86.deltaMin_eq
  have hred2 : rightDegreeReductionDeltaMin profile input.Delta
      out86.algorithm.quality.deltaMin < 1 := by
    rw [hdm86, switchingSidesDeltaMin, hdm85_1]
    exact rightDegreeReductionDeltaMin_lt_one_of_lt_one hredLift
  -- `lemma85RMRROutput_withData` exposes
  -- `out85_4.algorithm = section13RMRRReducedAlgorithm …` definitionally.
  let out85_4d := lemma85RMRROutput_withData family
    { profile := profile, Delta := input.Delta, algorithm := out86.algorithm
      Delta_pos := input.Delta_pos
      reduced_deltaMin_lt_one := hred2 } rfl
  let out85_4 := out85_4d.base
  -- The final target is the power-reduced `D̃ = powerReductionTarget D₁` of Step 2, and the final
  -- source is the input `D`.
  have htgt : out85_4.algorithm.target = lift.target := by
    rw [out85_4.target_eq, out86.target_eq, out85_1.target_eq]
  have hsrc : out85_4.algorithm.source = input.source := by
    rw [out85_4.source_eq, out86.source_eq, out85_1.source_eq]
    -- The Step-2 algorithm copies `source` from the Step-1 output.
    show out82.algorithm.source = input.source
    rw [out82.source_eq]
  have hta : out85_4.algorithm.tupleArity = input.tupleArity := by
    rw [out85_4.tupleArity_eq, out86.tupleArity_eq, out85_1.tupleArity_eq]
    show out82.algorithm.tupleArity = input.tupleArity
    rw [out82.tupleArity_eq]
  have htc : out85_4.algorithm.tupleCount = input.tupleCount := by
    rw [out85_4.tupleCount_eq, out86.tupleCount_eq, out85_1.tupleCount_eq]
    show out82.algorithm.tupleCount = input.tupleCount
    rw [out82.tupleCount_eq]
  -- Field size, dimension and degrees of the target `powerReductionTarget D₁`.
  have hF82 : out82.algorithm.target.fieldCard = input.source.fieldCard :=
    out82.target_fieldCard_eq
  have hdim82 : out82.algorithm.target.dimension = 4 := out82.target_dimension_eq
  have henc82 : out82.algorithm.target.encodingDegree
      = (input.tupleArity + 1) * input.source.encodingDegree := out82.target_encodingDegree_eq
  have hdec82 : out82.algorithm.target.decodingDegree = input.source.decodingDegree :=
    out82.target_decodingDegree_eq
  -- The Step-2 target is `powerReductionTarget out82.target`, so its field size and dimension are
  -- `out82.target.fieldCard` and `powerReductionTargetDimension out82.target`.
  have htgtF : out85_4.algorithm.target.fieldCard = input.source.fieldCard := by
    rw [htgt]
    show out82.algorithm.target.fieldCard = input.source.fieldCard
    rw [hF82]
  have htgtDim : out85_4.algorithm.target.dimension
      = powerReductionTargetDimension out82.algorithm.target := by
    rw [htgt]; rfl
  have htgtEnc : out85_4.algorithm.target.encodingDegree
      = powerReductionTargetDimension out82.algorithm.target := by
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
    -- `powerReductionTargetDimension D₁ = 4·⌈log((k+1)d+1)⌉ ≤ c₀·log((k+1)d)`.
    unfold powerReductionTargetDimension
    rw [hdim82, henc82]
    push_cast
    exact_mod_cast input.c0_dimension_bound
  case tgtdimpr =>
    rw [htgtDim]
    -- `powerReductionTargetDimension D₁ = 4·⌈log₂((k+1)d+1)⌉`.
    unfold powerReductionTargetDimension
    rw [hdim82, henc82]
  case tgtdec =>
    rw [htgt]
    -- The Step-2 decoding degree is `out82.target.decodingDegree / out82.target.encodingDegree`.
    show out82.algorithm.target.decodingDegree / out82.algorithm.target.encodingDegree = _
    simp only [hdec82, henc82]
  case listMax =>
    -- `l₅ = rdr(rdr(rdr(2/δ))) = 2/δ^15`; the Step-2 algorithm has the quality of `out82`.
    have hl2 : ∀ δ : ℝ, lift.quality.listMax.bound δ = twoOverDeltaListMax δ := by
      intro δ
      show out82.algorithm.quality.listMax.bound δ = twoOverDeltaListMax δ
      rw [out82.listMax_eq δ]
    intro δ
    exact lemma91_listMax_eq _ _ _ _
      (fun δ => out85_4.listMax_eq δ) (fun δ => out86.listMax_eq δ)
      (fun δ => out85_1.listMax_eq δ) hl2 δ
  case size =>
    obtain ⟨C₅, hC₅, h85_4size, _⟩ := out85_4.size_bound
    obtain ⟨C₃, hC₃, h85_1size⟩ := out85_1.size_bound
    obtain ⟨C₂, c, hC₂, hc, h82size⟩ := out82.size_bound
    -- `size₅ ≤ C₅·Δ·size₄`, `size₄ = size₃` (Lemma 8.6), `size₃ ≤ C₃·Δ·size₂`, `size₂ = size₁`
    -- (the Step-2 algorithm copies `params`).
    have hsizeLift : lift.params.size = out82.algorithm.params.size := rfl
    have hsize86 : out86.algorithm.params.size = out85_1.algorithm.params.size := out86.size_eq
    refine lemma91_size_bridge out85_4.algorithm.params.size out86.algorithm.params.size
      out85_1.algorithm.params.size lift.params.size out82.algorithm.params.size
      input.tupleCount input.source.fieldCard input.subfieldCard input.source.dimension
      input.Delta C₅ C₃ C₂ c hC₅ hC₃ hC₂ hc ?_ hsize86 ?_ hsizeLift ?_
    · exact h85_4size
    · exact h85_1size
    · -- The Lemma 8.2 size bound.
      have hfpow : ((input.source.fieldCard ^ input.source.dimension : ℕ) : ℝ)
          = Real.rpow (input.source.fieldCard : ℝ) (input.source.dimension : ℝ) := by
        rw [show Real.rpow (input.source.fieldCard : ℝ) (input.source.dimension : ℝ)
              = (input.source.fieldCard : ℝ) ^ (input.source.dimension : ℝ) from rfl,
            Real.rpow_natCast]
        push_cast; ring
      calc ((out82.algorithm.params.size : ℕ) : ℝ)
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
    -- The Step-2 block length is that of `out82`; bound it as `lemma84_powerReduction` bounds
    -- `out84.block`, by `block_bound_witness` with `c = 0`.
    obtain ⟨C₂, c, hC₂, hc, hLiftBlock⟩ := block_bound_witness lift.params.block
      ((input.tupleArity + 1) * input.source.encodingDegree) 4 input.source.fieldCard
    obtain ⟨CT, hCT, hTle⟩ := degRight_helper profile input.Delta input.Delta_pos
    -- `block₅ = block₄` (Lemma 8.5(4)), `block₄ = degRight₃·block₃` (Lemma 8.6), `block₃ = block₂`.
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
    -- `δ_min₅ = rdr(√(rdr(rmLeftReaderDeltaMin source |K| k)))`; apply the witness.
    have hdmLift : lift.quality.deltaMin
        = rmLeftReaderDeltaMin input.source input.subfieldCard input.tupleArity :=
      lemma91Step2Lifted_deltaMin_eq family input realization ldData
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

/-- The constant of the `δ_min` bound of `lemma91_outerRMRR_construction_for` is
`max (64^{1/16}) (cT^{-(1-α)/4})`, which depends only on the family (as in
`lemma91_deltaMin_witness_constant_eq`). -/
theorem lemma91_outerRMRR_construction_for_deltaMin_constant_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    (lemma91_outerRMRR_construction_for family input realization ldData).deltaMin_bound.constant =
      max (Real.rpow 64 (1 / 16))
        (Real.rpow (Classical.choose family.toRightDegreeReductionProfile.T_theta_linear)
          (-((1 - family.toRightDegreeReductionProfile.alpha) / 4))) :=
  rfl

theorem lemma91_outerRMRR_construction_for_deltaMin_fieldExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    (lemma91_outerRMRR_construction_for family input realization ldData).deltaMin_bound.fieldExponent =
      (1 : ℝ) / 16 :=
  rfl

theorem lemma91_outerRMRR_construction_for_deltaMin_subfieldExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    (lemma91_outerRMRR_construction_for family input realization ldData).deltaMin_bound.subfieldExponent =
      (1 : ℝ) / 64 :=
  rfl

theorem lemma91_outerRMRR_construction_for_deltaMin_decodingExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    (lemma91_outerRMRR_construction_for family input realization ldData).deltaMin_bound.decodingExponent =
      (1 : ℝ) / 32 :=
  rfl

theorem lemma91_outerRMRR_construction_for_deltaMin_dimensionExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    (lemma91_outerRMRR_construction_for family input realization ldData).deltaMin_bound.dimensionExponent =
      (5 : ℝ) / 32 :=
  rfl

theorem lemma91_outerRMRR_construction_for_deltaMin_degreeExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    (lemma91_outerRMRR_construction_for family input realization ldData).deltaMin_bound.degreeExponent =
      (1 - family.toRightDegreeReductionProfile.alpha) / 4 :=
  rfl

/-! ### The §9.1 outer tree geometry

`lemma91OuterBundle_for` repeats the five-step chain of `lemma91_outerRMRR_construction_for`
(its algorithm is definitionally the construction's) and places `section91GenuineOuterBundle` on
it, with the following §10 field-value data:

* `valueAt` (`lemma91Step3ValueAt`): the field value of a decoded one-point message, viewed in the
  switched left alphabet; injective by `fieldValue_decoded_eq_iff_value`;
* `valueEquiv`: the composite of the two identifications of the value types with `F`;
* `heval`: the switched algorithm's `targetEvalValueEquiv` equals `valueEquiv` at every tuple,
  because the §10 `leftEvalValueEquiv` is `Equiv.refl F` and Lemmas 8.4 and 8.5 preserve it;
* `pointSpecData`: the ancestor point of a leaf, the `leftProjPoints` point of the corresponding
  incoming edge;
* the constant messages `lemma91OuterConstMsg`. -/

/-- The constant messages of the §9.1 outer target domain: the fixed alphabet `sigmaAFixed` is the
Reed–Muller domain of dimension `4b` (`lemma91Step4_switchSigmaFixed_eq`), and the message of a
value `v` is the constant polynomial `C v`. -/
noncomputable def lemma91OuterConstMsg (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    (lemma91Step4SwitchData family input realization ldData).switchData.sigmaAFixed.Value →
      (lemma91Step4SwitchData family input realization ldData).switchData.sigmaAFixed.Decoded := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  exact fun v => (FunctionDomain.decodedEquivOfEq
      (lemma91Step4_switchSigmaFixed_eq family input realization ldData).symm)
    (reedMullerDecodedEval _
      (MvPolynomial.C
        ((FunctionDomain.valueEquivOfEq
          (lemma91Step4_switchSigmaFixed_eq family input realization ldData) v : realization.F)))
      ((MvPolynomial.totalDegree_C _).le.trans (Nat.zero_le _)))

theorem lemma91OuterConstMsg_apply (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization))
    (v : (lemma91Step4SwitchData family input realization ldData).switchData.sigmaAFixed.Value)
    (p : (lemma91Step4SwitchData family input realization ldData).switchData.sigmaAFixed.Point) :
    (lemma91OuterConstMsg family input realization ldData v).1 p = v := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  unfold lemma91OuterConstMsg
  rw [FunctionDomain.decodedEquivOfEq_apply]
  simp only [reedMullerDecodedEval]
  -- `valueEquivOfEq h.symm ∘ valueEquivOfEq h = id`.
  have hcancel : ∀ {D E : FunctionDomain} (h : D = E) (x : D.Value),
      (FunctionDomain.valueEquivOfEq h.symm) ((FunctionDomain.valueEquivOfEq h) x) = x := by
    intro D E h x; subst h; rfl
  exact (congrArg _ (MvPolynomial.eval_C _)).trans (hcancel _ v)

/-- The §9.1 outer tree geometry `RMRROuterUniformData` on the algorithm of
`lemma91_outerRMRR_construction_for`: `section91GenuineOuterBundle` with the §10 field-value data
described above. -/
noncomputable def lemma91OuterBundle_for (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    RMRROuterUniformData
      (lemma91_outerRMRR_construction_for family input realization ldData).algorithm := by
  classical
  let _ := realization.fieldK
  let _ := realization.fieldF
  let _ := realization.algebraKF
  let _ := realization.fintypeK
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let profile := family.toRightDegreeReductionProfile
  -- Step 1.
  let out82d := lemma91Step1Out82d family input realization ldData
  let out82 := out82d.base
  -- Step 2, with the alphabet replaced.
  let lift := lemma91Step2Lifted family input realization ldData
  have hredLift : rightDegreeReductionDeltaMin profile input.Delta
      lift.quality.deltaMin < 1 :=
    lemma91Step2Lifted_reduced_deltaMin_lt_one family input realization ldData
  -- Step 3.
  let out85_1 := lemma91Step3Out85_1 family input realization ldData
  have hdm85_1 : out85_1.algorithm.quality.deltaMin
      = rightDegreeReductionDeltaMin profile input.Delta lift.quality.deltaMin :=
    out85_1.deltaMin_eq
  have hsw : switchingSidesDeltaMin out85_1.algorithm.quality.deltaMin < 1 :=
    lemma91Step3_switchDeltaMin_lt_one family input realization ldData
  -- Step 4 (switching sides).
  let out86d := lemma91Step4SwitchData family input realization ldData
  let out86 := out86d.base
  have hdm86 : out86.algorithm.quality.deltaMin
      = switchingSidesDeltaMin out85_1.algorithm.quality.deltaMin := out86.deltaMin_eq
  have hred2 : rightDegreeReductionDeltaMin profile input.Delta
      out86.algorithm.quality.deltaMin < 1 := by
    rw [hdm86, switchingSidesDeltaMin, hdm85_1]
    exact rightDegreeReductionDeltaMin_lt_one_of_lt_one hredLift
  -- The §10 field-value domains of the Step-3 RM-LR.
  have htgtDom : out85_1.algorithm.targetDomain = fieldValueFunctionDomain realization.F :=
    lemma91Step3_targetDomain_eq family input realization ldData
  have hsigmaA : out85_1.algorithm.sigmaAFixed
      = reedMullerFunctionDomain realization.F
          (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
          (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
          (input.source.decodingDegree /
            ((input.tupleArity + 1) * input.source.encodingDegree))
          (by simpa using lemma91_bitBudget_le family input) :=
    lemma91Step3_sigmaAFixed_eq family input realization ldData
  -- The switching data has the alphabet of the Step-3 RM-LR.
  have hsigmaA_dat : out86d.switchData.sigmaAFixed
      = reedMullerFunctionDomain realization.F
          (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
          (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
          (input.source.decodingDegree /
            ((input.tupleArity + 1) * input.source.encodingDegree))
          (by simpa using lemma91_bitBudget_le family input) :=
    lemma91Step4_switchSigmaFixed_eq family input realization ldData
  -- The source domain of the Step-3 RM-LR is the §10 Reed–Muller domain, by the `sourceDomain_eq`
  -- equations of the steps and of the realization.
  have hsrcDom : out85_1.algorithm.sourceDomain =
      reedMullerFunctionDomain realization.F input.source.dimension input.source.encodingDegree
        input.source.decodingDegree input.source.encodingDegree_le_decodingDegree := by
    rw [out85_1.sourceDomain_eq]
    show out82.algorithm.sourceDomain = _
    rw [out82.sourceDomain_eq]
    exact (lemma91ToLemma82Realization realization).sourceDomain_eq
  have hsrcVal : out85_1.algorithm.sourceDomain.Value = realization.F := by
    rw [hsrcDom]; rfl
  -- The §10 field-value data.
  let valueAt :
      ∀ _tuple : Fin out85_1.algorithm.tupleCount → Fin out85_1.algorithm.tupleArity →
        out85_1.algorithm.sourceDomain.Point,
        out85_1.algorithm.targetDomain.Decoded → out86d.switchData.sigmaAFixed.Value :=
    lemma91Step3ValueAt family input realization ldData
  have hvalue : ∀ (tuple : Fin out85_1.algorithm.tupleCount → Fin out85_1.algorithm.tupleArity →
        out85_1.algorithm.sourceDomain.Point)
      (r r' : out85_1.algorithm.targetDomain.Decoded),
      valueAt tuple r = valueAt tuple r' → r = r' := by
    intro _t r r' h
    have h1 := (FunctionDomain.valueEquivOfEq hsigmaA_dat).symm.injective h
    -- The field values at the unique point `()` agree.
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
    -- The switched algorithm's `targetEvalValueEquiv tuple` is
    -- `(valueEquivOfEq (dat.sigmaA_uniform tuple)).symm.trans (leftEvalValueEquiv tuple)`, and the
    -- §10 construction sets `leftEvalValueEquiv = Equiv.refl F`.  Follow the `HEq` chain back to
    -- Step 1 and reconcile the remaining casts (`leftEvalValueEquiv_extract`,
    -- `leftEvalValueEquiv_pin_apply`).
    -- (1) The `HEq` chain from Step 3 back to Step 1.
    have hfun : HEq (fun t => out85_1.algorithm.leftEvalValueEquiv t)
                    (fun t => out82.algorithm.leftEvalValueEquiv t) :=
      out85_1.leftEvalValueEquiv_heq.trans
        (substSigmaA_rmLeftReader_leftEvalValueEquiv_heq (F := realization.F) out82.algorithm
          4 ((input.tupleArity + 1) * input.source.encodingDegree) input.source.decodingDegree
          input.encodingDegree_gap
          (Nat.mul_pos (Nat.succ_pos _) input.source.encodingDegree_pos)
          out82d.sigmaAFixed_eq _ _ _)
    -- (2) The index types and value families of the two families agree.
    have hT : (Fin out85_1.algorithm.tupleCount → Fin out85_1.algorithm.tupleArity →
            out85_1.algorithm.sourceDomain.Point)
          = (Fin out82.algorithm.tupleCount → Fin out82.algorithm.tupleArity →
            out82.algorithm.sourceDomain.Point) := by
      rw [out85_1.tupleCount_eq, out85_1.tupleArity_eq, out85_1.sourceDomain_eq]
      rfl
    have hSrc : out85_1.algorithm.sourceDomain.Value = out82.algorithm.sourceDomain.Value := by
      rw [out85_1.sourceDomain_eq]
      rfl
    have hsigA85 : ∀ t, (out85_1.algorithm.instanceOf t).SigmaA.Value
        = out85_1.algorithm.sigmaAFixed.Value := fun t => by
      rw [out85_1.algorithm.output_sigmaA_eq t]
    have hsigA82 : ∀ t, (out82.algorithm.instanceOf t).SigmaA.Value
        = out82.algorithm.sigmaAFixed.Value := fun t => by
      rw [out82.algorithm.output_sigmaA_eq t]
    have hsigEq : out85_1.algorithm.sigmaAFixed.Value = out82.algorithm.sigmaAFixed.Value := by
      rw [hsigmaA]; rw [out82d.sigmaAFixed_eq]; rfl
    have hS : HEq (fun t => (out85_1.algorithm.instanceOf t).SigmaA.Value)
                  (fun t => (out82.algorithm.instanceOf t).SigmaA.Value) := by
      refine Function.hfunext hT (fun a a' _ => ?_)
      rw [hsigA85 a, hsigA82 a', hsigEq]
    -- (3) The pointwise identity transport.
    have hbase : ∀ t, HEq (out82.algorithm.leftEvalValueEquiv t) (Equiv.refl realization.F) := by
      intro t
      have hb : out82.algorithm.leftEvalValueEquiv t
          = Equiv.refl out82.algorithm.sourceDomain.Value := rfl
      have hsrcb : out82.algorithm.sourceDomain.Value = realization.F := by
        rw [← hSrc]; exact hsrcVal
      rw [hb]
      exact hsrcb ▸ HEq.rfl
    have hheq : HEq (out85_1.algorithm.leftEvalValueEquiv tuple) (Equiv.refl realization.F) :=
      leftEvalValueEquiv_extract hT hS hSrc out85_1.algorithm.leftEvalValueEquiv
        out82.algorithm.leftEvalValueEquiv hfun tuple hbase
    -- (4) `SigmaA.Value = F` at this tuple.
    have hsv : (out85_1.algorithm.instanceOf tuple).SigmaA.Value = realization.F := by
      rw [out85_1.algorithm.output_sigmaA_eq tuple, hsigmaA]; rfl
    -- (5) `L` is the identity transport, so both sides are `HEq` to `s`.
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
      -- The ancestor point of leaf `leaf`: with `i` its incoming-edge index and `e` the `i`-th
      -- incoming edge of the transported vertex `b`, the point `leftProjPoints (left e) (label e)`,
      -- cast from `Σ_A` to `sigmaAFixed`.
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
    (lemma91OuterConstMsg family input realization ldData)
    (lemma91OuterConstMsg_apply family input realization ldData)
    valueAt hvalue valueEquiv heval pointSpecData (fun _ _ _ _ => rfl)

/--
The source domain of the §9.1 outer RM-RR construction is the Reed–Muller code domain
`⟨F^m, F, RM_{≤d}, RM_{≤d'}⟩` of the input.

Every step keeps `sourceDomain`: `lemma84_powerReduction` and `lemma85_rmLRRightDegreeReduction`
record `sourceDomain_eq`, and `switchingSidesAlgorithm` and `section13RMRRReducedAlgorithm` copy it
definitionally; `lemma91Step3_sourceDomain_eq` identifies it.  The §16 geometry uses this fact
(the realization field `outerSourceDomain_eq_rmCode`): an encoded source message then comes with a
polynomial witness.
-/
theorem lemma91_outerRMRR_sourceDomain_eq_rmCode
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    (lemma91_outerRMRR_construction_for family input realization ldData).algorithm.sourceDomain =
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
  -- Repeat the five-step chain of `lemma91_outerRMRR_construction_for`; the resulting algorithm is
  -- definitionally the construction's.
  let out82d := lemma91Step1Out82d family input realization ldData
  let out82 := out82d.base
  let lift := lemma91Step2Lifted family input realization ldData
  have hredLift : rightDegreeReductionDeltaMin profile input.Delta
      lift.quality.deltaMin < 1 :=
    lemma91Step2Lifted_reduced_deltaMin_lt_one family input realization ldData
  let out85_1 := lemma91Step3Out85_1 family input realization ldData
  have hdm85_1 : out85_1.algorithm.quality.deltaMin
      = rightDegreeReductionDeltaMin profile input.Delta lift.quality.deltaMin :=
    out85_1.deltaMin_eq
  have hsw : switchingSidesDeltaMin out85_1.algorithm.quality.deltaMin < 1 :=
    lemma91Step3_switchDeltaMin_lt_one family input realization ldData
  let out86d := lemma91Step4SwitchData family input realization ldData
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
  show out85_4.algorithm.sourceDomain =
    reedMullerFunctionDomain realization.F input.source.dimension input.source.encodingDegree
      input.source.decodingDegree input.source.encodingDegree_le_decodingDegree
  -- Step 5 (`section13RMRRReducedAlgorithm`) and Step 4 (`switchingSidesAlgorithm`) copy
  -- `sourceDomain`.
  rw [out85_4d.algorithm_eq]
  show (out86.algorithm.sourceDomain) = _
  rw [out86d.algorithm_eq]
  exact lemma91Step3_sourceDomain_eq family input realization ldData

/--
The target domain of the §9.1 outer RM-RR construction is the Reed–Muller code domain
`⟨F^{4b}, F, RM_{≤4b}, RM_{≤⌊d'/((k+1)d)⌋}⟩`: the fixed left alphabet `Σ_A` of the RM-LR before
switching sides, which becomes the target after switching.

`switchingSidesAlgorithm` sets `targetDomain := dat.sigmaAFixed`, `section13RMRRReducedAlgorithm`
copies `targetDomain`, and `lemma91Step4_switchSigmaFixed_eq` identifies `sigmaAFixed`.  This
gives the realization field `outerTargetDomain_eq_rmCode`.
-/
theorem lemma91_outerRMRR_targetDomain_eq_rmCode
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    (lemma91_outerRMRR_construction_for family input realization ldData).algorithm.targetDomain =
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
  -- Repeat the five-step chain (the algorithm is definitionally the construction's).
  let out82d := lemma91Step1Out82d family input realization ldData
  let out82 := out82d.base
  let lift := lemma91Step2Lifted family input realization ldData
  have hredLift : rightDegreeReductionDeltaMin profile input.Delta
      lift.quality.deltaMin < 1 :=
    lemma91Step2Lifted_reduced_deltaMin_lt_one family input realization ldData
  let out85_1 := lemma91Step3Out85_1 family input realization ldData
  have hdm85_1 : out85_1.algorithm.quality.deltaMin
      = rightDegreeReductionDeltaMin profile input.Delta lift.quality.deltaMin :=
    out85_1.deltaMin_eq
  have hsw : switchingSidesDeltaMin out85_1.algorithm.quality.deltaMin < 1 :=
    lemma91Step3_switchDeltaMin_lt_one family input realization ldData
  let out86d := lemma91Step4SwitchData family input realization ldData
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
  -- Step 5 copies `targetDomain`, and Step 4 (`switchingSidesAlgorithm`) sets it to
  -- `out86d.switchData.sigmaAFixed`.
  rw [out85_4d.algorithm_eq]
  show (out86.algorithm.targetDomain) = _
  rw [out86d.algorithm_eq]
  -- This is the Reed–Muller domain by `lemma91Step4_switchSigmaFixed_eq`.
  exact lemma91Step4_switchSigmaFixed_eq family input realization ldData

/--
For the Step-3 RM-LR, before switching sides, the Def 7.5(5) projection encoder `leftProjEncode`
is still the §10 one-point field-value encoder `fieldValueDecoded`, up to `HEq`.

Construction 2 of §10 sets `leftProjEncode = fieldValueDecoded`, the Lemma 8.4 power reduction
copies the encoder, and the Lemma 8.5(1) right-degree reduction copies it again.  This gives the
outer leaf-evaluation law used for the §18 satisfaction transfer.
-/
theorem lemma91_step3_leftProjEncode_heq
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    let _ := realization.fieldF
    let _ := realization.fintypeF
    let _ := realization.decEqF
    let out85_1 := lemma91Step3Out85_1 family input realization ldData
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
  let out82d := lemma91Step1Out82d family input realization ldData
  let out82 := out82d.base
  let out85_1 := lemma91Step3Out85_1 family input realization ldData
  -- `HEq` chain from Step 3 back to Step 1; the alphabet replacement step is
  -- `substSigmaA_rmLeftReader_leftProjEncode_heq`.
  have hfun : HEq (fun t => out85_1.algorithm.leftProjEncode t)
                  (fun t => out82.algorithm.leftProjEncode t) :=
    out85_1.leftProjEncode_heq.trans
      (substSigmaA_rmLeftReader_leftProjEncode_heq (F := realization.F) out82.algorithm
        4 ((input.tupleArity + 1) * input.source.encodingDegree) input.source.decodingDegree
        input.encodingDegree_gap
        (Nat.mul_pos (Nat.succ_pos _) input.source.encodingDegree_pos)
        out82d.sigmaAFixed_eq _ _ _)
  have hsigmaA : out85_1.algorithm.sigmaAFixed =
      reedMullerFunctionDomain realization.F
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
        (input.source.decodingDegree /
          ((input.tupleArity + 1) * input.source.encodingDegree))
        (by simpa using lemma91_bitBudget_le family input) :=
    lemma91Step3_sigmaAFixed_eq family input realization ldData
  have hT : (Fin out85_1.algorithm.tupleCount → Fin out85_1.algorithm.tupleArity →
          out85_1.algorithm.sourceDomain.Point)
        = (Fin out82.algorithm.tupleCount → Fin out82.algorithm.tupleArity →
          out82.algorithm.sourceDomain.Point) := by
    rw [out85_1.tupleCount_eq, out85_1.tupleArity_eq, out85_1.sourceDomain_eq]
    rfl
  have hsigA85 : ∀ t, (out85_1.algorithm.instanceOf t).SigmaA.Value
      = out85_1.algorithm.sigmaAFixed.Value := fun t => by
    rw [out85_1.algorithm.output_sigmaA_eq t]
  have hsigA82 : ∀ t, (out82.algorithm.instanceOf t).SigmaA.Value
      = out82.algorithm.sigmaAFixed.Value := fun t => by
    rw [out82.algorithm.output_sigmaA_eq t]
  have hsigEq : out85_1.algorithm.sigmaAFixed.Value = out82.algorithm.sigmaAFixed.Value := by
    rw [hsigmaA]; rw [out82d.sigmaAFixed_eq]; rfl
  have hS : HEq (fun t => (out85_1.algorithm.instanceOf t).SigmaA.Value)
                (fun t => (out82.algorithm.instanceOf t).SigmaA.Value) := by
    refine Function.hfunext hT (fun a a' _ => ?_)
    rw [hsigA85 a, hsigA82 a', hsigEq]
  have hTarget : out85_1.algorithm.targetDomain.Decoded = out82.algorithm.targetDomain.Decoded := by
    rw [out85_1.targetDomain_eq]
    rfl
  intro tuple
  exact
    leftProjEncode_extract hT hS hTarget
      out85_1.algorithm.leftProjEncode out82.algorithm.leftProjEncode hfun tuple
      (lemma82Output_withData_leftProjEncode_heq
        (lemma91ToLemma82Input input) (lemma91ToLemma82Realization realization) ldData)

/--
For the Step-3 RM-LR, the value extractor `lemma91Step3ValueAt` sends the projection encoding
`leftProjEncode v` to `v` transported to the switched alphabet.

This is the hypothesis `hvalueAtEncode` of `switchBundle_graphProj_pointSpec_eq_leafEvalOf`: the
§10 encoder is `fieldValueDecoded`, Lemmas 8.4 and 8.5 preserve it, and
`fieldValueOfDecoded (fieldValueDecoded v) = v`.
-/
theorem lemma91_step3_valueAt_leftProjEncode
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    let out85_1 := lemma91Step3Out85_1 family input realization ldData
    let out86d := lemma91Step4SwitchData family input realization ldData
    ∀ (tuple : Fin out85_1.algorithm.tupleCount → Fin out85_1.algorithm.tupleArity →
          out85_1.algorithm.sourceDomain.Point)
      (v : (out85_1.algorithm.instanceOf tuple).SigmaA.Value),
      lemma91Step3ValueAt family input realization ldData tuple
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
  let out85_1 := lemma91Step3Out85_1 family input realization ldData
  let out86d := lemma91Step4SwitchData family input realization ldData
  have htgtDom : out85_1.algorithm.targetDomain = fieldValueFunctionDomain realization.F :=
    lemma91Step3_targetDomain_eq family input realization ldData
  have hsigmaA : out85_1.algorithm.sigmaAFixed
      = reedMullerFunctionDomain realization.F
          (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
          (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
          (input.source.decodingDegree /
            ((input.tupleArity + 1) * input.source.encodingDegree))
          (by simpa using lemma91_bitBudget_le family input) :=
    lemma91Step3_sigmaAFixed_eq family input realization ldData
  have hsigmaA_dat : out86d.switchData.sigmaAFixed
      = reedMullerFunctionDomain realization.F
          (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
          (4 * Nat.clog 2 ((input.tupleArity + 1) * input.source.encodingDegree + 1))
          (input.source.decodingDegree /
            ((input.tupleArity + 1) * input.source.encodingDegree))
          (by simpa using lemma91_bitBudget_le family input) :=
    lemma91Step4_switchSigmaFixed_eq family input realization ldData
  intro tuple v
  have hsigmaValue : (out85_1.algorithm.instanceOf tuple).SigmaA.Value = realization.F := by
    rw [out85_1.algorithm.output_sigmaA_eq tuple, hsigmaA]
    rfl
  have henc :
      HEq (out85_1.algorithm.leftProjEncode tuple)
        (fun v : realization.F => fieldValueDecoded v) :=
    lemma91_step3_leftProjEncode_heq family input realization ldData tuple
  have hfield :
      fieldValueOfDecoded
          (FunctionDomain.decodedEquivOfEq htgtDom
            (out85_1.algorithm.leftProjEncode tuple v)) =
        Equiv.cast hsigmaValue v :=
    leftProjEncode_fieldValueOfDecoded_of_heq hsigmaValue htgtDom
      (out85_1.algorithm.leftProjEncode tuple) henc v
  unfold lemma91Step3ValueAt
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

/--
The §9.1 outer geometry `lemma91OuterBundle_for` satisfies the Def 7.5 graph-label
codeword-evaluation law `RMRROuterGraphLabelEvalLaw`: `proj a σ ξ` evaluated at the ancestor point
of the leaf `omegaToLeafEquiv (readerOmega ξ)` is the value `leafEvalOf` there.  It follows from
`section91GenuineOuterBundle_graphLabelEvalLaw` and `lemma91_step3_valueAt_leftProjEncode`; it is
used in §18.
-/
theorem lemma91OuterBundle_for_graphLabelEvalLaw
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    RMRROuterGraphLabelEvalLaw
      (lemma91_outerRMRR_construction_for family input realization ldData).algorithm
      (lemma91OuterBundle_for family input realization ldData) := by
  classical
  let _ := realization.fieldK
  let _ := realization.fieldF
  let _ := realization.algebraKF
  let _ := realization.fintypeK
  let _ := realization.fintypeF
  let _ := realization.decEqF
  unfold lemma91OuterBundle_for
  dsimp
  exact section91GenuineOuterBundle_graphLabelEvalLaw family input.Delta
    (lemma91Step3Out85_1 family input realization ldData).algorithm
    (lemma91Step4SwitchData family input realization ldData).switchData
    (lemma91Step3_switchDeltaMin_lt_one family input realization ldData)
    (by
      let out86d := lemma91Step4SwitchData family input realization ldData
      let out86 := out86d.base
      let lift := lemma91Step2Lifted family input realization ldData
      let out85_1 := lemma91Step3Out85_1 family input realization ldData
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
        (lemma91Step2Lifted_reduced_deltaMin_lt_one family input realization ldData))
    (lemma91OuterConstMsg family input realization ldData)
    (lemma91OuterConstMsg_apply family input realization ldData)
    (lemma91Step3ValueAt family input realization ldData)
    (by
      intro tuple r r' h
      unfold lemma91Step3ValueAt at h
      have h1 := (FunctionDomain.valueEquivOfEq
        (lemma91Step4_switchSigmaFixed_eq family input realization ldData)).symm.injective h
      have h1' : ((FunctionDomain.decodedEquivOfEq
            (lemma91Step3_targetDomain_eq family input realization ldData)) r).1 ()
          = ((FunctionDomain.decodedEquivOfEq
            (lemma91Step3_targetDomain_eq family input realization ldData)) r').1 () := h1
      have h2 : ((FunctionDomain.decodedEquivOfEq
            (lemma91Step3_targetDomain_eq family input realization ldData)) r)
          = (FunctionDomain.decodedEquivOfEq
            (lemma91Step3_targetDomain_eq family input realization ldData)) r' :=
        (fieldValue_decoded_eq_iff_value _ _).mpr h1'
      exact (FunctionDomain.decodedEquivOfEq
        (lemma91Step3_targetDomain_eq family input realization ldData)).injective h2)
    (lemma91Step3ValueEquiv family input realization ldData)
    (lemma91_step3_targetEvalValueEquiv_eq family input realization ldData)
    (fun tuple a leaf _i =>
      let out85_1 := lemma91Step3Out85_1 family input realization ldData
      let out86d := lemma91Step4SwitchData family input realization ldData
      let hsw := lemma91Step3_switchDeltaMin_lt_one family input realization ldData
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
    (lemma91_step3_valueAt_leftProjEncode family input realization ldData)

/--
The §9.1 outer tree reader `lemma91OuterTreeReader … (lemma91OuterBundle_for …)` satisfies the
graph-label evaluation law `RMRRTreeReaderGraphLabelEvalLaw` used in §18: the tree-reader form of
`lemma91OuterBundle_for_graphLabelEvalLaw`.
-/
theorem lemma91OuterTreeReader_for_graphLabelEvalLaw
    (family : BipartiteExpanderFamily)
    (input : Lemma91OuterRMRRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma91OuterRMRRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input input)
      (lemma91ToLemma82Realization realization)) :
    RMRRTreeReaderGraphLabelEvalLaw
      (lemma91_outerRMRR_construction_for family input realization ldData).algorithm
      (lemma91OuterTreeReader
        (lemma91_outerRMRR_construction_for family input realization ldData).algorithm
        (lemma91_outerRMRR_construction_for family input realization ldData).depth_eq
        (lemma91OuterBundle_for family input realization ldData)) := by
  exact RMRROuterGraphLabelEvalLaw.toTreeReader
    (lemma91_outerRMRR_construction_for family input realization ldData).algorithm
    (lemma91_outerRMRR_construction_for family input realization ldData).depth_eq
    (lemma91OuterBundle_for family input realization ldData)
    (lemma91OuterBundle_for_graphLabelEvalLaw family input realization ldData)


end

end
end PCP.MRTwoQuery
