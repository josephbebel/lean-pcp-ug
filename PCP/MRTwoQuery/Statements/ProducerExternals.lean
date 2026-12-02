import PCP.MRTwoQuery.Statements.R2Producer

/-!
# Lemma 9.5: composition realization and the §9.6 external inputs

For §9.5 of Moshkovitz–Raz, "Two Query PCP with Sub-Constant Error": the composition
realization datum `Lemma95CompositionRealization` and the composition data built from it, the
§9.3 outer input and output derived from a §9.5 input, the §9.6 inputs
`Lemma95Section96Externals` (and the balanced §9.3 version), the §9.4 inner input data
`Lemma95InnerInputData`, the §18 composition core with its reconstruction law, and the R2
realization `lemma95_r2Realization`.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

/--
**§9.5 composition realization datum.**

The §9.5 analogue of `Lemma93CompositionRealization`: the §18 composition over the §9.3/§9.4
graphs, i.e. the `Section18CompositionInput` (outer = §9.3 final RM-RR, inner = §9.4 inner
RM ⋄ Had-LR), the RM ⋄ Had codeword `Section18Geometry`, and the per-tuple `Section18Section9`
(reading and outer-target σ-construction), together with the §9.5 numeric output witnesses
(source/arity/count matches and the five size/block/degLeft/degRight/`δ_min` bounds).

The §18 soundness (Props. 18.2–18.4) is proved inside
`lemma181_rmRight_hadamardLeft_composition_of_section9` (used by the construction below), so no
soundness or codeword-agreement law is a field. The fields are the §18 geometry over the
§9.3/§9.4 graphs (`geometry`/`section9`, called R2: the decomposition of the codewords along
`FunctionDomain ↔ F^m × L^τ` and the `satisfaction_consistency` σ-construction) and the numeric
bounds depending on the §9.3/§9.4 outputs (called R1). -/
structure Lemma95CompositionRealization
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInput family.toRightDegreeReductionProfile
      lemma93PolyQ) where
  /-- The §18 composition input over the reshaped §9.3/§9.4 graphs. -/
  composition : Section18CompositionInput
  /-- The RM ⋄ Had codeword geometry of `composition` (R2: the §9.4 inner codeword view). -/
  geometry : Section18Geometry composition
  /-- The per-tuple §18 `Section18Section9` data (reading and outer-target σ-construction). -/
  section9 : ∀ tupleD, Section18Section9 composition geometry tupleD
  /-- The §18 composed `F^m × L^τ` domain is the §9.5 input domain. Since the §18 output uses
  `section18ComposedAlgorithm`, this is the source-domain identity of the composed algorithm. -/
  composedDomain_eq : geometry.composedDomain = input.sourceDomain
  /-- The composed RM ⋄ Had source profile is the §9.5 source profile. -/
  source_eq : composition.outerDiamond = input.source
  /-- The outer tuple arity is the §9.5 arity `k`. -/
  tupleArity_eq : composition.outer.tupleArity = input.tupleArity
  /-- The outer tuple count is the §9.5 count `N`. -/
  tupleCount_eq : composition.outer.tupleCount = input.tupleCount
  /-- The composed right alphabet is the inner §9.4 right alphabet, whose cardinality is `|L|`. -/
  rightAlphabet_card_eq :
    @Fintype.card composition.inner.uniformStructure.SigmaB.Decoded inferInstance =
      input.source.subfieldCard
  /-- The §9.5 displayed size bound (R1). -/
  size_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((composition.outer.params.size * composition.inner.params.size : ℕ) : ℝ) ≤
        C *
          (((input.tupleCount +
            input.source.rm.fieldCard ^ input.source.rm.dimension : ℕ) : ℝ)) *
          Real.rpow (input.source.rm.fieldCard : ℝ)
            (c * ((input.source.rm.dimension + input.tupleArity + input.Delta +
              Nat.clog 2 (input.source.rm.encodingDegree + 2) : ℕ) : ℝ)) *
          Real.rpow (input.subfieldKCard : ℝ)
            (2 * (input.source.rm.dimension : ℝ))
  /-- The §9.5 displayed block bound (R1). -/
  block_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((composition.outer.params.degLeft * composition.inner.params.block : ℕ) : ℝ) ≤
        C * Real.rpow (input.Delta : ℝ) c * (input.tupleArity : ℝ) *
          PCP.logNatSize input.source.subfieldCard
  /-- The §9.5 displayed left-degree bound (R1). -/
  degLeft_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((composition.outer.params.degLeft * composition.inner.params.degLeft : ℕ) : ℝ) ≤
        Real.rpow (input.source.subfieldCard : ℝ)
          (C * (input.tupleArity : ℝ) * Real.rpow (input.Delta : ℝ) c)
  /-- The §9.5 displayed right-degree bound (R1). -/
  degRight_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((composition.outer.params.degRight * composition.inner.params.degRight : ℕ) : ℝ) ≤
        C * Real.rpow (input.Delta : ℝ) c
  /-- The §9.5 final four-term `δ_min` witness (R1). -/
  deltaMin_bound :
    FinalRMHadDeltaBoundWitness
      (lemma181CompositionDeltaMin composition.toLemma181Input
        (lemma181ExplicitExponent composition.toLemma181Input))
      input.source.subfieldCard input.source.rm.decodingDegree input.tupleArity
      input.Delta input.source.rm.fieldCard input.subfieldKCard input.source.rm.dimension

/--
**§9.5 composition data from a realization datum.**

Builds the `Lemma95CompositionBridge` from a `Lemma95CompositionRealization` by applying the §18
output constructor `section18CompositionOutputOfSection9` to the datum's
`composition`/`geometry`/`section9`, and copying the source/arity/count matches and the five
numeric bounds from the datum. The §18 soundness is proved in the same construction as
`lemma181_rmRight_hadamardLeft_composition_of_section9`, and no soundness law is assumed.
Analogue of `lemma93_compositionBridge_of_realization`. -/
noncomputable def lemma95_compositionBridge_of_data
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInput family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (data : Lemma95CompositionRealization family input) :
    Lemma95CompositionBridge family.toRightDegreeReductionProfile lemma93PolyQ input :=
  { composition := data.composition
    exponent := lemma181ExplicitExponent data.composition.toLemma181Input
    composed := section18CompositionOutputOfSection9 data.composition data.geometry data.section9
    algorithm_sourceDomain_eq := data.composedDomain_eq
    source_eq := data.source_eq
    tupleArity_eq := data.tupleArity_eq
    tupleCount_eq := data.tupleCount_eq
    rightAlphabet_card_eq := data.rightAlphabet_card_eq
    size_bound := data.size_bound
    block_bound := data.block_bound
    degLeft_bound := data.degLeft_bound
    degRight_bound := data.degRight_bound
    deltaMin_bound := data.deltaMin_bound }

/--
**The §9.5 realization datum from R2 and R1 data.**

The §9.5 analogue of `section96Lemma93Realization_concrete_genuine`: assembles a
`Lemma95CompositionRealization` (the input of `lemma95_compositionBridge_of_data`) from
`Lemma95R2Data`, which supplies the §18 composition geometry (the `Section18CompositionInput`,
its RM ⋄ Had codeword `Section18Geometry`, and the per-tuple `section9` data), and
`Lemma95R1Data`, which supplies the source/domain matches and the five §9.5 numeric product
absorptions for that composition, as needed by Theorem 14.

The input `input : Lemma95FinalRMHadLRConstructionInput` allows an arbitrary
`sourceDomain`/`source`, so:
* `source_eq : composition.outerDiamond = input.source` is false for an arbitrary `composition`
  and has to be a hypothesis;
* the concrete geometry over `ZMod 29` (`honestGeom`/`honestSection9`) cannot be used for an
  unrelated abstract `input`;
* the inner reader of that geometry satisfies `listDecoding` only because its admissible
  δ-interval is empty at `|L| = 29 < 64` (with `δ_min = 1/100`); at the §9.6-selected
  `|L| = p^k ≥ 64` one needs the Lemma 9.4 Hadamard-linearity list decoder.

The §18 soundness (Props. 18.2–18.4) is proved by the §18 construction in
`section18CompositionOutputOfSection9` / `lemma181_rmRight_hadamardLeft_composition_of_section9`. -/
noncomputable def lemma95Realization_concrete
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInput family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (r2 : Lemma95R2Data)
    (r1 : Lemma95R1Data family input r2) :
    Lemma95CompositionRealization family input :=
  { composition := r2.composition
    geometry := r2.geometry
    section9 := r2.section9
    composedDomain_eq := by
      change r2.composed.algorithm.sourceDomain = input.sourceDomain
      exact r1.algorithm_sourceDomain_eq
    source_eq := r1.source_eq
    tupleArity_eq := r1.tupleArity_eq
    tupleCount_eq := r1.tupleCount_eq
    rightAlphabet_card_eq := r1.rightAlphabet_card_eq
    size_bound := r1.size_bound
    block_bound := r1.block_bound
    degLeft_bound := r1.degLeft_bound
    degRight_bound := r1.degRight_bound
    deltaMin_bound := r1.deltaMin_bound }

/--
**§9.5 composition data from R2 and R1 data.**

Composes `lemma95_compositionBridge_of_data` with `lemma95Realization_concrete`: given R2
geometry data and R1 matching/numeric data, it gives the `Lemma95CompositionBridge`. The §9.5
analogue of `section96Lemma93Realization_concrete_genuine`. -/
noncomputable def lemma95_compositionBridge_concrete
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInput family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (r2 : Lemma95R2Data)
    (r1 : Lemma95R1Data family input r2) :
    Lemma95CompositionBridge family.toRightDegreeReductionProfile lemma93PolyQ input :=
  lemma95_compositionBridge_of_data family input
    (lemma95Realization_concrete family input r2 r1)

/--
**The §9.3 outer input derived from a §9.5 input.** The paper: "Let 𝒟 be the Reed-Muller domain
associated with 𝒟◇. Invoke Lemma 9.3 on the domain 𝒟, the subfield 𝕂 …".

The §9.3 outer Reed-Muller input is obtained from the §9.5 RM ⋄ Had input: its `source` is the
RM part `input.input.source.rm`, its subfield size is that of the auxiliary subfield `𝕂` of §9.5,
and its source `FunctionDomain` is `reedMullerFunctionDomain` over the realized field `𝔽`. All
§9.3 side conditions carry over from the §9.5 input (same `k`, `Δ`, `T(Δ) ≤ |𝔽|/2`, decoding
condition, and `log(kd) ≤ m^{o(1)}` witness; the polynomial `q` is `lemma93PolyQ` in both). -/
noncomputable def lemma95_outerInput
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ) :
    Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ :=
  let := input.realization.fieldF
  let := input.realization.fintypeF
  let := input.realization.decEqF
  let := input.realization.fieldK
  let := input.realization.fintypeK
  let := input.realization.algebraKF
  { input :=
      { sourceDomain :=
          reedMullerFunctionDomain input.realization.F input.input.source.rm.dimension
            input.input.source.rm.encodingDegree input.input.source.rm.decodingDegree
            input.input.source.rm.encodingDegree_le_decodingDegree
        source := input.input.source.rm
        subfieldCard := input.input.subfieldKCard
        tupleArity := input.input.tupleArity
        tupleCount := input.input.tupleCount
        Delta := input.input.Delta
        one_lt_subfieldCard := input.input.one_lt_subfieldKCard
        subfieldCard_le_fieldCard := input.input.subfieldK_le_fieldCard
        dimension_gt_four := input.input.dimension_gt_four
        one_le_tupleArity := input.input.one_le_tupleArity
        Delta_pos := input.input.Delta_pos
        tupleArity_add_T_le_half_fieldCard := input.input.tupleArity_add_T_le_half_fieldCard
        decoding_condition := input.input.decoding_condition
        log_kd_subpower := input.input.log_kd_subpower }
    realization :=
      { K := input.realization.K
        F := input.realization.F
        fieldK := input.realization.fieldK
        fieldF := input.realization.fieldF
        algebraKF := input.realization.algebraKF
        fintypeK := input.realization.fintypeK
        fintypeF := input.realization.fintypeF
        decEqF := input.realization.decEqF
        subfieldCard_eq := input.realization.subfieldK_card_eq
        fieldCard_eq := input.realization.fieldCard_eq
        sourceDomain_eq := rfl } }

/--
**The balanced outer list-decoding record at the §9.6 selection, from the MR21 / Theorem 18
regime.**

Produces the §9.1 outer balanced max-degree record `Lemma82BalancedMaxDegreeMR21Data` over the
outer realization of the §9.6 selector (`sel.selected.toOuterRealization`), from the balanced
MR21 / Theorem 18 low-degree-test regime `Section10BalancedMR21Regime` (the `𝕂 ⊊ 𝔽` regime used by
`theorem18_exists_candidates_for_all_oracles` via
`section10_balancedListDecodingClause_of_theorem18`), the balanced-curve nodes, and the Lemma
10.1 curve-count inequality. With it, the §9.5 chain takes as input the MR21 balanced regime and
the balanced-curve count rather than the full record. -/
theorem lemma82BalancedMaxDegreeMR21Data_of_theorem18
    (family : BipartiteExpanderFamily) {α ε : ℝ} {n k N : ℕ}
    (sel : Section96SelectedParametersFor family.toRightDegreeReductionProfile α n k N ε)
    (tupleCount_pos :
      0 < (lemma91ToLemma82Input sel.selected.toOuterRealization.fst).tupleCount)
    (scalars :
      let := (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).fieldF
      Fin ((lemma91ToLemma82Input sel.selected.toOuterRealization.fst).tupleArity + 1) →
        (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).F)
    (scalars_injective : Function.Injective scalars)
    (εCurve : ℝ) (εCurve_pos : 0 < εCurve) (εCurve_le_one : εCurve ≤ 1)
    (curveMultiplicity : ℕ) (curveMultiplicity_pos : 0 < curveMultiplicity)
    (curveCount :
      let := (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).fieldF
      let := (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).fintypeF
      ((Fintype.card
            (Fin (lemma91ToLemma82Input sel.selected.toOuterRealization.fst).source.dimension →
              (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).F) : ℕ) : ℝ) /
          εCurve ^ (2 : ℕ) ≤
        (((lemma91ToLemma82Input sel.selected.toOuterRealization.fst).tupleCount *
            curveMultiplicity : ℕ) : ℝ))
    (curveCount_upper :
      let := (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).fieldF
      let := (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).fintypeF
      (lemma91ToLemma82Input sel.selected.toOuterRealization.fst).tupleCount *
          curveMultiplicity ≤
        (lemma91ToLemma82Input sel.selected.toOuterRealization.fst).tupleCount +
          Fintype.card (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).F ^
            ((lemma91ToLemma82Input sel.selected.toOuterRealization.fst).source.dimension + 2))
    (regime :
      let := (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).fieldK
      let := (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).fieldF
      let := (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).algebraKF
      let := (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).fintypeK
      let := (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).fintypeF
      let := (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).decEqF
      Section10BalancedMR21Regime
        (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).K
        (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).F
        (lemma91ToLemma82Input sel.selected.toOuterRealization.fst).source
        (lemma91ToLemma82Input sel.selected.toOuterRealization.fst).tupleArity εCurve) :
    Nonempty (Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.selected.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd)) :=
  ⟨lemma82BalancedMaxDegreeMR21Data_of_balancedRegime
    (lemma91ToLemma82Input sel.selected.toOuterRealization.fst)
    (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd)
    tupleCount_pos scalars scalars_injective εCurve εCurve_pos εCurve_le_one
    curveMultiplicity curveMultiplicity_pos curveCount curveCount_upper regime⟩

/--
**The inner list-decoding record at the §9.6 selection, from the MR21 / Theorem 18 regime.**

Produces the §9.2 inner RM-LPR list-decoding record `Lemma81RMLPRListDecodingData` over the inner
realization of the §9.6 selector (`sel.selected.toInnerRealization`), from the exact MR21 /
Theorem 18 low-degree-test regime `Section10ExactMR21Regime` (the `K = F` regime used by
`theorem18_exists_candidates_for_all_oracles` via `section10_listDecodingClause_of_theorem18`)
and the §10 balancing-curve nodes, via `lemma81RMLPRListDecodingData_of_exactMR21`. With it, the
§9.5 chain takes the MR21 exact regime as input rather than the full record. -/
theorem lemma81RMLPRListDecodingData_of_theorem18
    (family : BipartiteExpanderFamily) {α ε : ℝ} {n k N : ℕ}
    (sel : Section96SelectedParametersFor family.toRightDegreeReductionProfile α n k N ε)
    (mr21 : Lemma81RMLPRExactMR21Data
      (lemma92ToLemma81Input sel.selected.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd)) :
    Nonempty (Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.selected.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd)) :=
  ⟨lemma81RMLPRListDecodingData_of_exactMR21
    (lemma92ToLemma81Input sel.selected.toInnerRealization.fst)
    (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd) mr21⟩

/-- The selected field-size budget `16 * d + 1 ≤ F` implies the §9.3/§16
inner-code distance smallness condition `4 * sqrt (d / F) < 1`. -/
theorem four_mul_sqrt_nat_ratio_lt_one_of_sixteen_mul_add_one_le
    {d F : ℕ} (hFpos : 0 < F) (hlarge : 16 * d + 1 ≤ F) :
    (2 : ℝ) * (2 : ℝ) * Real.sqrt ((d : ℝ) / (F : ℝ)) < 1 := by
  have hFposR : 0 < (F : ℝ) := by exact_mod_cast hFpos
  have hstrictNat : 16 * d < F := by omega
  have hstrictR : (16 * d : ℝ) < (F : ℝ) := by exact_mod_cast hstrictNat
  have hratio_lt : (d : ℝ) / (F : ℝ) < (1 : ℝ) / 16 := by
    rw [div_lt_iff₀ hFposR]
    exact ratio_lt_one_sixteen_of_sixteen_mul_lt hstrictR
  have hratio_nonneg : 0 ≤ (d : ℝ) / (F : ℝ) := by positivity
  have hsqrt_quarter : Real.sqrt ((1 : ℝ) / 16) = (1 : ℝ) / 4 := by
    rw [Real.sqrt_eq_iff_eq_sq
      (by norm_num : 0 ≤ (1 : ℝ) / 16)
      (by norm_num : 0 ≤ (1 : ℝ) / 4)]
    norm_num
  have hsqrt_lt : Real.sqrt ((d : ℝ) / (F : ℝ)) < (1 : ℝ) / 4 := by
    calc
      Real.sqrt ((d : ℝ) / (F : ℝ)) < Real.sqrt ((1 : ℝ) / 16) :=
        Real.sqrt_lt_sqrt hratio_nonneg hratio_lt
      _ = (1 : ℝ) / 4 := hsqrt_quarter
  exact four_mul_lt_one_of_lt_quarter hsqrt_lt

/-- **The §16 outer absorption condition `8·δ_min,out < 1` from the absorption-strength fields of
the §9.6 selector.**
The `δ_min,out` of the balanced §9.1 outer construction is the chain
`rdr_T(√(rdr_T(rmLeftReaderDeltaMin source |𝕂| k)))`
(`lemma91_outerRMRR_construction_for_balanced_deltaMin_chain_eq`). The selector's
`outerDeltaMin_absorb` (`δ₀ < 1/4096²`) and `outerReducedTau_absorb` (`τ < 1/4096`) give, by
`rightDegreeReductionDeltaMin_chain_lt_eighth`, `δ_min,out < 1/8`, i.e. `8·δ_min,out < 1`. -/
theorem section96_composed_outerDeltaMin_budget_of_absorb
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd)) :
    8 * (section96RunOuterProducer_balanced family sel balancedData).algorithm.quality.deltaMin
      < 1 := by
  have hchain :
      (section96RunOuterProducer_balanced family sel balancedData).algorithm.quality.deltaMin =
        rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile sel.Delta
          (Real.sqrt (rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile sel.Delta
            (rmLeftReaderDeltaMin sel.source (sel.fieldPrime ^ sel.subfieldDegree)
              sel.tupleArity))) := by
    have := lemma91_outerRMRR_construction_for_balanced_deltaMin_chain_eq family
      sel.toOuterRealization.fst sel.toOuterRealization.snd balancedData
    simpa [section96RunOuterProducer_balanced] using this
  rw [hchain]
  -- The §9.6 selector has the stronger absorption fields `< 1/B²`, `< 1/B`
  -- (`B = section96AbsorbBase = 2^105`); weaken them to the `1/4096` strength used by
  -- `rightDegreeReductionDeltaMin_chain_lt_eighth` by transitivity (`4096 < B`).
  have hb4096 := section96AbsorbBase_ge_4096
  have hB4096 : (4096 : ℝ) ^ 2 ≤ (section96AbsorbBase : ℝ) ^ 2 :=
    square_le_square_of_nonneg_le (by norm_num) hb4096
  have habsorb :
      rmLeftReaderDeltaMin sel.source (sel.fieldPrime ^ sel.subfieldDegree) sel.tupleArity <
        (1 : ℝ) / 4096 ^ 2 := by
    refine lt_of_lt_of_le sel.outerDeltaMin_absorb ?_
    exact one_div_le_one_div_of_le (by norm_num) hB4096
  have hτ :
      (1 : ℝ) / Real.rpow (family.toRightDegreeReductionProfile.T sel.Delta : ℝ)
          (1 - family.toRightDegreeReductionProfile.alpha) < (1 : ℝ) / 4096 := by
    refine lt_of_lt_of_le sel.outerReducedTau_absorb ?_
    exact one_div_le_one_div_of_le (by norm_num) hb4096
  have hnn : 0 ≤ rmLeftReaderDeltaMin sel.source (sel.fieldPrime ^ sel.subfieldDegree)
      sel.tupleArity := by
    rw [rmLeftReaderDeltaMin]
    exact le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have hlt :
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile sel.Delta
        (Real.sqrt (rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile sel.Delta
          (rmLeftReaderDeltaMin sel.source (sel.fieldPrime ^ sel.subfieldDegree)
            sel.tupleArity))) < (1 : ℝ) / 8 :=
    rightDegreeReductionDeltaMin_chain_lt_eighth hnn habsorb hτ
  linarith

/--
**The balanced §9.3 inputs over the large-prime selector.**

Given the §9.6 large-prime selector `sel` and the two MR21 / Theorem 18 inputs (`balancedData`,
`ldDataInner`, over `sel.selected.toOuterRealization`/`toInnerRealization`), this assembles the
§9.3 `Lemma93Section96Externals_balanced` over the §9.3 input derived from the §9.5 input
`lemma95R2Input_of_selected family sel`.

Since the §9.5 input is built from `sel` (its `source.rm = sel.selected.source`, its field
`F = GaloisField p τ` is the selector's), every parameter-coherence field
(`selected_source_eq`/`tupleArity`/`tupleCount`/`Delta`/`sourceDomain`) holds by construction
(`rfl`, or the balanced source-domain lemma). The §9.3 inner-code distance condition
`4·√(d'/|𝔽|) < 1` follows from the selected field bound `16 * d' + 1 ≤ |F|`, and the outer
absorption condition `8·δ_out < 1` from the selector's absorption-strength fields
(`section96_composed_outerDeltaMin_budget_of_absorb`). -/
noncomputable def lemma93Section96Externals_balanced_of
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
      (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd)) :
    Lemma93Section96Externals_balanced family
      (lemma95_outerInput family (lemma95R2Input_of_selected family sel hdec hsub)) where
  selected := sel.selected
  selected_source_eq := rfl
  selected_tupleArity_eq := sel.tupleArity_eq
  selected_tupleCount_eq := sel.tupleCount_eq
  selected_Delta_eq := rfl
  selected_subfieldCard_eq := rfl
  balancedData := balancedData
  ldDataInner := ldDataInner
  selected_sourceDomain_eq := by
    -- The source domain of the balanced outer construction is `RM(F, m, d, d')` over the selector's
    -- field, which is the §9.3 input's `reedMullerFunctionDomain` by construction.
    show (lemma91_outerRMRR_construction_for_balanced family
        sel.selected.toOuterRealization.fst sel.selected.toOuterRealization.snd
        balancedData).algorithm.sourceDomain = _
    rw [lemma91_outerRMRR_sourceDomain_eq_rmCode_balanced family
      sel.selected.toOuterRealization.fst sel.selected.toOuterRealization.snd balancedData]
    rfl
  composed_outerDeltaMin_budget :=
    -- §9.6 Corollary 17 outer absorption condition `8·δ_min,out < 1`,
    -- from the selector's absorption-strength fields `outerDeltaMin_absorb` (`δ₀ < 1/4096²`)
    -- and `outerReducedTau_absorb` (`τ < 1/4096`) via the `rdr_T(√(rdr_T(·)))` chain
    -- (`section96_composed_outerDeltaMin_budget_of_absorb`).
    section96_composed_outerDeltaMin_budget_of_absorb family sel.selected balancedData
  composed_distance_budget := by
    -- §9.6 Corollary 17 inner-code distance condition `4·√(d'/|𝔽|) < 1`, i.e.
    -- `16·d' < |𝔽|`. The target decoding degree of the balanced outer construction is at most
    -- the selected source `d'`, and its target field is the selected field, so the selector's
    -- field bound gives the §16 condition.
    let outerP := section96RunOuterProducer_balanced family sel.selected balancedData
    have hdc_le :
        outerP.algorithm.target.decodingDegree ≤ sel.selected.source.decodingDegree := by
      rw [outerP.target_decodingDegree_eq, Section96SelectedParameters.toOuterRealization_source]
      exact Nat.div_le_self _ _
    have hfield :
        outerP.algorithm.target.fieldCard = sel.selected.source.fieldCard := by
      rw [outerP.target_fieldCard_eq]
      rfl
    have htarget :
        16 * outerP.algorithm.target.decodingDegree + 1 ≤
          outerP.algorithm.target.fieldCard := by
      rw [hfield]
      omega
    have htargetDecPos : 0 < outerP.algorithm.target.decodingDegree :=
      Nat.lt_of_lt_of_le outerP.algorithm.target.encodingDegree_pos
        outerP.algorithm.target.encodingDegree_le_decodingDegree
    have htargetFieldPos : 0 < outerP.algorithm.target.fieldCard :=
      Nat.lt_of_lt_of_le htargetDecPos outerP.algorithm.target.decodingDegree_lt_fieldCard.le
    exact four_mul_sqrt_nat_ratio_lt_one_of_sixteen_mul_add_one_le
      htargetFieldPos
      htarget

/--
**The balanced §9.3 inputs from the MR21 / Theorem 18 regimes.**

The form of `lemma93Section96Externals_balanced_of` that takes, instead of the two list-decoding
records (`Lemma82BalancedMaxDegreeMR21Data` / `Lemma81RMLPRListDecodingData`), the MR21 / Theorem
18 regimes (`Section10BalancedMR21Regime` for the outer `𝕂 ⊊ 𝔽` balanced reader with the
balanced-curve count, and `Lemma81RMLPRExactMR21Data` for the inner `K = F` exact reader), builds
the two records by `lemma82BalancedMaxDegreeMR21Data_of_theorem18` /
`lemma81RMLPRListDecodingData_of_theorem18`, and then applies
`lemma93Section96Externals_balanced_of`. These regimes are the hypotheses of
`theorem18_exists_candidates_for_all_oracles` (via
`section10_balancedListDecodingClause_of_theorem18` / `section10_listDecodingClause_of_theorem18`),
the low-degree-test input of the construction. -/
noncomputable def lemma93Section96Externals_balanced_of_regimes
    (family : BipartiteExpanderFamily) {α ε : ℝ} {n k N : ℕ}
    (sel : Section96SelectedParametersFor family.toRightDegreeReductionProfile α n k N ε)
    (hdec : sel.selected.source.encodingDegree *
        lemma93PolyQ k (Nat.clog 2 (sel.selected.source.encodingDegree + 2))
          sel.selected.Delta ≤ sel.selected.source.decodingDegree)
    (hsub : SubpowerLogProductWitness
        sel.selected.source.dimension k sel.selected.source.encodingDegree)
    (hdistance :
      16 * sel.selected.source.decodingDegree + 1 ≤ sel.selected.source.fieldCard)
    (tupleCount_pos :
      0 < (lemma91ToLemma82Input sel.selected.toOuterRealization.fst).tupleCount)
    (scalars :
      let := (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).fieldF
      Fin ((lemma91ToLemma82Input sel.selected.toOuterRealization.fst).tupleArity + 1) →
        (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).F)
    (scalars_injective : Function.Injective scalars)
    (εCurve : ℝ) (εCurve_pos : 0 < εCurve) (εCurve_le_one : εCurve ≤ 1)
    (curveMultiplicity : ℕ) (curveMultiplicity_pos : 0 < curveMultiplicity)
    (curveCount :
      let := (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).fieldF
      let := (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).fintypeF
      ((Fintype.card
            (Fin (lemma91ToLemma82Input sel.selected.toOuterRealization.fst).source.dimension →
              (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).F) : ℕ) : ℝ) /
          εCurve ^ (2 : ℕ) ≤
        (((lemma91ToLemma82Input sel.selected.toOuterRealization.fst).tupleCount *
            curveMultiplicity : ℕ) : ℝ))
    (curveCount_upper :
      let := (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).fieldF
      let := (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).fintypeF
      (lemma91ToLemma82Input sel.selected.toOuterRealization.fst).tupleCount *
          curveMultiplicity ≤
        (lemma91ToLemma82Input sel.selected.toOuterRealization.fst).tupleCount +
          Fintype.card (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).F ^
            ((lemma91ToLemma82Input sel.selected.toOuterRealization.fst).source.dimension + 2))
    (regime :
      let := (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).fieldK
      let := (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).fieldF
      let := (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).algebraKF
      let := (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).fintypeK
      let := (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).fintypeF
      let := (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).decEqF
      Section10BalancedMR21Regime
        (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).K
        (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd).F
        (lemma91ToLemma82Input sel.selected.toOuterRealization.fst).source
        (lemma91ToLemma82Input sel.selected.toOuterRealization.fst).tupleArity εCurve)
    (innerMR21 : Lemma81RMLPRExactMR21Data
      (lemma92ToLemma81Input sel.selected.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd)) :
    Lemma93Section96Externals_balanced family
      (lemma95_outerInput family (lemma95R2Input_of_selected family sel hdec hsub)) :=
  lemma93Section96Externals_balanced_of family sel hdec hsub hdistance
    (lemma82BalancedMaxDegreeMR21Data_of_theorem18 family sel
      tupleCount_pos scalars scalars_injective εCurve εCurve_pos εCurve_le_one
      curveMultiplicity curveMultiplicity_pos curveCount curveCount_upper regime).some
    (lemma81RMLPRListDecodingData_of_theorem18 family sel innerMR21).some

/--
**§9.5 inner RM ⋄ Had source profile.** The paper: "Let 𝒟₁◇ be the RM ⋄ Had domain associated
with 𝒟₁ for the subfield 𝕃. Denote τ = [𝔽 : 𝕃]".

The §9.4 inner source profile is the RM ⋄ Had domain over the target Reed-Muller domain
`𝒟₁ = outerOutput.algorithm.target` of the §9.3 output, with subfield size `|𝕃|` and extension
degree `τ` from the §9.5 input. It is computed from the §9.3 output; only the numerical side
conditions (`w > 2`, the `δ_min` smallness, etc.) are §9.6 inputs, as for the §9.3 field
`composed_outerDeltaMin_budget`. -/
noncomputable def lemma95_innerSource
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        (lemma95_outerInput family input).input) :
    RMHadamardDomainProfile where
  rm := outerOutput.algorithm.target
  subfieldCard := input.input.source.subfieldCard
  extensionDegree := input.input.source.extensionDegree
  one_lt_subfieldCard := input.input.source.one_lt_subfieldCard
  extensionDegree_pos := input.input.source.extensionDegree_pos

/--
**§9.5 low-degree-test and parameter-selection inputs.**

As `Lemma93Section96Externals`, this collects the two inputs the §9.5 composition uses through its
§9.3 outer construction:
* the §9.6 Corollary 17 selected parameters (the field-size conditions `δ_min < 1`); and
* the MR21 Theorem 18 outer/inner low-degree-test list-decoding data.

These are external theorems and parameter choices, as on the §9.3 side. The §9.4 inner
construction (`lemma94_profiled_faithful_for`) obtains its list decoding through the
§8.3/§8.7/§8.5 chain, so no separate inner list-decoding input is needed. -/
structure Lemma95Section96Externals
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ) where
  /-- The §9.3 outer inputs, over the derived outer input `lemma95_outerInput family input`
  (the paper: "Invoke Lemma 9.3 on the domain 𝒟"). -/
  outer : Lemma93Section96Externals family (lemma95_outerInput family input)
  /-- **§9.6 dimension condition (`m > 4`): the §9.4 random-filler budget.** The inner §9.4 reader
  needs at least `k′ + 2` Hadamard coordinate directions, where `k′ = degleft_out·k + depth_out + 1`
  is the §9.6 inner arity. This is the §9.6 choice of a large RM dimension (`m > 4`); it does not
  follow from the §18 smallness fields, and is a parameter-selection condition like the §9.3
  `composed_*_budget` fields. Stated over the inner source `lemma95_innerSource` of the §9.3 output
  (the RM ⋄ Had domain `𝒟₁◇` over the outer target `𝒟₁`). -/
  inner_tupleArity_add_two_le_hadamardDimension :
    (lemma93_output_ofBridge
          (lemma93_compositionBridge family (lemma95_outerInput family input) outer)).algorithm.params.degLeft *
        (lemma93_output_ofBridge
          (lemma93_compositionBridge family (lemma95_outerInput family input) outer)).algorithm.tupleArity +
        (lemma93_output_ofBridge
          (lemma93_compositionBridge family (lemma95_outerInput family input) outer)).algorithm.params.depth +
        1 + 2 ≤
      rmHadAssociatedHadamardDimension
        (lemma95_innerSource family input
          (lemma93_output_ofBridge
            (lemma93_compositionBridge family (lemma95_outerInput family input) outer)))
  /-- **§9.6 dimension condition (`m > 4`): the §11 random-filler budget.** The §11 random-filler
  step needs at least four Hadamard coordinate directions; the RM dimension is chosen large in
  §9.6 (`m > 4`). -/
  inner_four_le_hadamardDimension :
    4 ≤
      rmHadAssociatedHadamardDimension
        (lemma95_innerSource family input
          (lemma93_output_ofBridge
            (lemma93_compositionBridge family (lemma95_outerInput family input) outer)))
  /-- **§9.6 Corollary 17 field-size condition: inner Had-LR `δ_min`.** The minimal distance
  `hadLRDeltaMin` of the inner Hadamard-LR over the inner source of the §9.3 output is `< 1`.
  This is the choice `(1/|𝕃|)^{Ω(1)} ≤ ε` (`|𝕃|` large enough that the inner Had-LR error term is
  below 1), of the same kind as the §9.3 `composed_outerDeltaMin_budget`. -/
  inner_hadLRDeltaMin_lt_one :
    hadLRDeltaMin
        { fieldCard :=
            (lemma95_innerSource family input
              (lemma93_output_ofBridge
                (lemma93_compositionBridge family (lemma95_outerInput family input) outer))).subfieldCard
          dimension :=
            rmHadAssociatedHadamardDimension
              (lemma95_innerSource family input
                (lemma93_output_ofBridge
                  (lemma93_compositionBridge family (lemma95_outerInput family input) outer)))
          one_lt_fieldCard :=
            (lemma95_innerSource family input
              (lemma93_output_ofBridge
                (lemma93_compositionBridge family (lemma95_outerInput family input) outer))).one_lt_subfieldCard
          fieldCard_prime := input.input.subfieldL_prime } < 1
  /-- **§9.6 Corollary 17 field-size condition: §8.5(2) reduced `δ_min`.** The right-degree-reduced
  (§8.5(2)) inner `δ_min` over the inner source of the §9.3 output is `< 1`. This is the combined
  choice `(1/|𝕃|)^{Ω(1)}`, `(1/Δ)^{Ω(1)} ≤ ε` of large field and `Δ`. -/
  inner_reduced_deltaMin_lt_one :
    rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile input.input.Delta
        (hadLRDeltaMin
          { fieldCard :=
              (lemma95_innerSource family input
                (lemma93_output_ofBridge
                  (lemma93_compositionBridge family (lemma95_outerInput family input) outer))).subfieldCard
            dimension :=
              rmHadAssociatedHadamardDimension
                (lemma95_innerSource family input
                  (lemma93_output_ofBridge
                    (lemma93_compositionBridge family (lemma95_outerInput family input) outer)))
            one_lt_fieldCard :=
              (lemma95_innerSource family input
                (lemma93_output_ofBridge
                  (lemma93_compositionBridge family (lemma95_outerInput family input) outer))).one_lt_subfieldCard
            fieldCard_prime := input.input.subfieldL_prime }) < 1
  /-- **§9.6 coherence of the outer field tower (the joint instantiation of Corollary 17).** The
  field `𝔽 = GaloisField p^τ` of the inner tower of the §9.6 selector
  (`outer.selected.toInnerRealization.snd.F`, over which the §9.1/§9.2 constructions run) is the
  field over which the §9.5 input realization is given (`input.realization.F`). This is the
  analogue of `Lemma93Section96Externals.selected_source_eq`: the Corollary 17 step chooses
  `𝔽 = GF(p^{g₁g₂})` and realizes the §9.5 input over it, so the two fields are the same finite
  field. It is stated as a type equality together with the `Field`/`Fintype`/`DecidableEq`
  instance coherences (the data on which the field argument of `reedMullerFunctionDomain`
  depends), and not as an equality of domains, which would be an output of the construction. -/
  selected_F_eq :
    outer.selected.toInnerRealization.snd.F = input.realization.F
  selected_fieldF_heq :
    HEq outer.selected.toInnerRealization.snd.fieldF input.realization.fieldF
  selected_fintypeF_heq :
    HEq outer.selected.toInnerRealization.snd.fintypeF input.realization.fintypeF
  selected_decEqF_heq :
    HEq outer.selected.toInnerRealization.snd.decEqF input.realization.decEqF

/--
**The §9.3 outer output for a §9.5 input.** The paper: "to obtain a Reed-Muller domain 𝒟₁ … and
a (𝒟,k,N)-RM-RR construction algorithm 𝒜_out reducing 𝒟 ↦ 𝒟₁".

Builds the §9.3 final outer RM-RR output by running the §9.3 construction
(`lemma93_compositionBridge` → `lemma93_output_ofBridge`) on the derived outer input
`lemma95_outerInput family input`, with the `Lemma93Section96Externals` inputs. Its `.algorithm`
is `bridge.composed.algorithm` (the §16 composed algorithm for the fixed geometry), so
`composition.outer` is the concrete output needed by the geometry fields of the realization. -/
noncomputable def lemma95_outerOutput
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95Section96Externals family input) :
    Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
      (lemma95_outerInput family input).input :=
  lemma93_output_ofBridge
    (lemma93_compositionBridge family (lemma95_outerInput family input) externals.outer)

/-- The `δ_min` witness of the concrete §9.3 outer RM-RR output has field exponent `1/16`, the
exponent of the §9.2 inner construction, passed through the §16 composition. This holds by `rfl`
because the `deltaMin_bound` constructions set the exponent fields directly (not behind an
`Eq.mpr` cast). -/
@[simp] theorem lemma95_outerOutput_deltaMin_bound_fieldExponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95Section96Externals family input) :
    (lemma95_outerOutput family input externals).deltaMin_bound.fieldExponent = (1:ℝ)/16 := rfl

/--
**§9.5 inner §9.4 input data.** The paper: "Invoke Lemma 9.4 on the domain 𝒟₁◇ and the natural
numbers k′ and |𝔽|^{w+1}".

Collects the §9.4 inner `Lemma94InputProfiled` over the inner source `𝒟₁◇`
(`lemma95_innerSource`), its faithful RM ⋄ Had realization, and the alignment equalities used by
R2 (`inner_source_rm_eq`/`inner_subfield_eq`/`inner_extensionDegree_eq`/`inner_Delta_eq`/
`inner_tupleArity_eq`/`inner_tupleCount_eq`). The arity `k′ = degleft_out·k + depth_out + 1` and
count `|𝔽|^{w+1}` are the values displayed in the paper; the side conditions of the §9.4 input
(`w > 2` etc.) are §9.6 inputs. -/
structure Lemma95InnerInputData
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        (lemma95_outerInput family input).input) where
  innerInput : Lemma94InputProfiled family.toRightDegreeReductionProfile
  innerRealization : Lemma94InputProfiledFaithfulRMHadRealization innerInput
  source_eq : innerInput.source = lemma95_innerSource family input outerOutput
  Delta_eq : innerInput.Delta = input.input.Delta
  tupleArity_eq :
    innerInput.tupleArity =
      outerOutput.algorithm.params.degLeft * outerOutput.algorithm.tupleArity +
        outerOutput.algorithm.params.depth + 1
  tupleCount_eq :
    innerInput.tupleCount =
      outerOutput.algorithm.target.fieldCard ^ (outerOutput.algorithm.target.dimension + 1)

namespace Lemma95InnerInputData

variable {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    {outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        (lemma95_outerInput family input).input}

/-- The §9.4 inner output, from the faithful §9.4 construction `lemma94_profiled_faithful_for` on
the inner input and realization. -/
noncomputable def innerOutput (d : Lemma95InnerInputData family input outerOutput) :
    Lemma94OutputProfiled family.toRightDegreeReductionProfile d.innerInput :=
  lemma94_profiled_faithful_for family d.innerInput d.innerRealization

set_option maxHeartbeats 1000000 in
/-- **The list-size exponent of the §9.4 inner output is `7`.** Since
`lemma94_profiled_faithful_for` is a transparent `noncomputable def`, the inner output's
`listMax_polynomial` is `listMax_helper …`, which sets `exponent := 7` (the `(1/δ)·l_max(δ²)`
reduction of the Had-LR list size `2/δ³`), so the exponent holds by `rfl`. -/
theorem inner_listMax_exponent_eq (d : Lemma95InnerInputData family input outerOutput) :
    d.innerOutput.listMax_polynomial.exponent = 7 :=
  rfl

/-- The §9.4 inner output's list-size constant is `2` from `listMax_helper`. -/
theorem inner_listMax_constant_eq (d : Lemma95InnerInputData family input outerOutput) :
    d.innerOutput.listMax_polynomial.constant = 2 :=
  rfl

/-- The `δ_min` witness of the §9.4 inner output has subfield exponent `1/12`.
`d.innerOutput = lemma94_profiled_faithful_for …`, whose `deltaMin_bound` is
`rmHadInnerDeltaWitness …` (subfield exponent `1/12`), so this holds by `rfl`. -/
theorem inner_deltaMin_bound_subfieldExponent_eq
    (d : Lemma95InnerInputData family input outerOutput) :
    d.innerOutput.deltaMin_bound.subfieldExponent = (1:ℝ)/12 :=
  rfl

/-- The `δ_min` witness of the §9.4 inner output has degree exponent `1 - α` (the
right-degree-reduction decay `(1/Δ)^{1-α}` of `rmHadInnerDeltaWitness`). -/
theorem inner_deltaMin_bound_degreeExponent_eq
    (d : Lemma95InnerInputData family input outerOutput) :
    d.innerOutput.deltaMin_bound.degreeExponent
      = 1 - family.toRightDegreeReductionProfile.alpha :=
  rfl

/-- The `δ_min` witness of the §9.4 inner output has the family-only constant of
`rmHadInnerDeltaWitness`. -/
theorem inner_deltaMin_bound_constant_eq
    (d : Lemma95InnerInputData family input outerOutput) :
    d.innerOutput.deltaMin_bound.constant =
      max (Real.sqrt 2)
        (Real.rpow (1 / family.toRightDegreeReductionProfile.T_theta_linear.choose)
          (1 - family.toRightDegreeReductionProfile.alpha)) :=
  rfl

/-- `inner_source_rm_eq`: the inner RM part is the §9.3 output target. -/
theorem inner_source_rm_eq (d : Lemma95InnerInputData family input outerOutput) :
    d.innerInput.source.rm = outerOutput.algorithm.target := by
  rw [d.source_eq]; rfl

/-- `inner_subfield_eq`: the inner subfield card is `|𝕃|`. -/
theorem inner_subfield_eq (d : Lemma95InnerInputData family input outerOutput) :
    d.innerInput.source.subfieldCard = input.input.source.subfieldCard := by
  rw [d.source_eq]; rfl

/-- `inner_extensionDegree_eq`: the inner extension degree is `τ`. -/
theorem inner_extensionDegree_eq (d : Lemma95InnerInputData family input outerOutput) :
    d.innerInput.source.extensionDegree = input.input.source.extensionDegree := by
  rw [d.source_eq]; rfl

end Lemma95InnerInputData

/-- **Field-size identity of the §9.4 inner source.** The identity `|𝔽| = |𝕃|^τ` for the inner
RM ⋄ Had source holds over the tower `input.realization`: `|𝔽| = card F =
input.input.source.rm.fieldCard = outerOutput.algorithm.target.fieldCard` (the §9.3 RM-RR keeps
the field, `target_fieldCard_eq`), and the §15 basis gives `card F = card L ^ τ`
(`rmHadFieldCard_eq_subfieldCard_pow`), with `card L = |𝕃|`. This is the side condition
`fieldCard_eq_subfield_pow` of the §9.4 input, proved here. -/
theorem lemma95_innerSource_fieldCard_eq_subfield_pow
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        (lemma95_outerInput family input).input) :
    ((lemma95_innerSource family input outerOutput).rm.fieldCard : ℝ) =
      ((lemma95_innerSource family input outerOutput).subfieldCard : ℝ) ^
        (lemma95_innerSource family input outerOutput).extensionDegree := by
  let := input.realization.fieldF
  let := input.realization.fieldL
  let := input.realization.fintypeF
  let := input.realization.fintypeL
  let := input.realization.algebraLF
  have hpow : Fintype.card input.realization.F =
      Fintype.card input.realization.L ^ input.input.source.extensionDegree :=
    rmHadFieldCard_eq_subfieldCard_pow input.realization.basis
  have hF : (lemma95_innerSource family input outerOutput).rm.fieldCard =
      Fintype.card input.realization.F := by
    rw [input.realization.fieldCard_eq]
    exact outerOutput.target_fieldCard_eq
  have hL : (lemma95_innerSource family input outerOutput).subfieldCard =
      Fintype.card input.realization.L :=
    input.realization.subfieldL_card_eq.symm
  rw [hF, hL]
  show (Fintype.card input.realization.F : ℝ) =
    (Fintype.card input.realization.L : ℝ) ^ (lemma95_innerSource family input outerOutput).extensionDegree
  rw [hpow]
  push_cast
  rfl

/--
**The §9.5 inner §9.4 input.** The paper: "Invoke Lemma 9.4 on the domain 𝒟₁◇ and the natural
numbers k′ and |𝔽|^{w+1}".

The §9.4 `Lemma94InputProfiled` over the inner source `𝒟₁◇` of the §9.3 output
(`lemma95_innerSource`), with arity `k′ = degleft_out·k + depth_out + 1` and count `|𝔽|^{w+1}`
(the values in the paper), and `Δ` from the §9.5 input. The `sourceDomain` is the two-degree
RM ⋄ Had code domain `codeInnerDomWithDegree2` over the field tower `input.realization`, so the
§9.4 realization (`lemma95_innerRealization`) and `lemma95_r2_innerSourceDomain_eq_inputCode` use
the same `input.realization.vecOf`. Side conditions: positivity and arithmetic are proved here;
`subfieldCard_prime` comes from `subfieldL_prime` of the §9.5 input; `fieldCard_eq_subfield_pow`
from `input.realization` (`lemma95_innerSource_fieldCard_eq_subfield_pow`); and the four §9.6
size conditions are fields of `Lemma95Section96Externals`. -/
noncomputable def lemma95_innerInput
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        (lemma95_outerInput family input).input)
    (externals : Lemma95Section96Externals family input)
    (houterOutput :
      outerOutput =
        lemma93_output_ofBridge
          (lemma93_compositionBridge family (lemma95_outerInput family input) externals.outer)) :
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
**The §9.5 inner faithful RM ⋄ Had realization, over the tower `input.realization`.**

The §9.4 inner realization is built from `input.realization`: `F`/`L`/instances, `vecOf`, `basis`,
and `coefficientCoord := coefficientCoordEncEquiv` (the general §15 coefficient-block coordinate
system) are those of the tower, so the inner source domain is `codeInnerDomWithDegree2` over
`input.realization.vecOf`, the form used by `lemma95_r2_innerSourceDomain_eq_inputCode`. No
`Fin.cast` is needed because `(lemma95_innerSource …).extensionDegree =
input.input.source.extensionDegree` definitionally. -/
noncomputable def lemma95_innerRealization
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        (lemma95_outerInput family input).input)
    (externals : Lemma95Section96Externals family input)
    (houterOutput :
      outerOutput =
        lemma93_output_ofBridge
          (lemma93_compositionBridge family (lemma95_outerInput family input) externals.outer)) :
    Lemma94InputProfiledFaithfulRMHadRealization
      (lemma95_innerInput family input outerOutput externals houterOutput) :=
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
**The §9.5 inner §9.4 data (`Lemma95InnerInputData`), over the tower `input.realization`.**

Collects `lemma95_innerInput` and `lemma95_innerRealization` with the alignment equalities used
by R2. `source_eq`/`Delta_eq`/`tupleArity_eq`/`tupleCount_eq` hold by construction (`rfl`). -/
noncomputable def lemma95_innerData
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        (lemma95_outerInput family input).input)
    (externals : Lemma95Section96Externals family input)
    (houterOutput :
      outerOutput =
        lemma93_output_ofBridge
          (lemma93_compositionBridge family (lemma95_outerInput family input) externals.outer)) :
    Lemma95InnerInputData family input outerOutput where
  innerInput := lemma95_innerInput family input outerOutput externals houterOutput
  innerRealization := lemma95_innerRealization family input outerOutput externals houterOutput
  source_eq := rfl
  Delta_eq := rfl
  tupleArity_eq := rfl
  tupleCount_eq := rfl

/-- **The §9.2 inner point distinctness `targetEvalPoints ≠ pointSpec` for the §9.3 composition.**
This is the hypothesis `hInnerNe` of `section16ComposedPointSpec_omegaToLeaf_coord0_ne`. The
composition's `inner`/`innerTree` are the §13-reduced switch algorithm of the §9.2 construction
and its §13 bundle (definitionally), so `innerTree.pointSpec = (switchBundleLPR out85_3.algorithm
…).pointSpec` and `inner.targetEvalPoints tuple b j = (switchingSidesLPRAlgorithm out85_3.algorithm
…).targetEvalPoints tuple b.1 j`. Then `switchBundleLPR_pointSpec_ne_targetEvalPoints` reduces the
inner `≠` to the `leftProjPoints ≠ leftEvalPoints` of `out85_3`
(`lemma92Step3Out85_3_leftProjEval_ne_atEdge`) at the incoming edge of the swap. -/
theorem lemma95_compositionCore_innerNe
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95Section96Externals family input)
    (tuple : Fin (lemma161CompositionOutput_det
        (lemma93_compositionBridge family (lemma95_outerInput family input)
          externals.outer).composition).algorithm.tupleCount →
      Fin (lemma161CompositionOutput_det
        (lemma93_compositionBridge family (lemma95_outerInput family input)
          externals.outer).composition).algorithm.tupleArity →
      (lemma161CompositionOutput_det
        (lemma93_compositionBridge family (lemma95_outerInput family input)
          externals.outer).composition).algorithm.sourceDomain.Point)
    (a : ((lemma161CompositionOutput_det
        (lemma93_compositionBridge family (lemma95_outerInput family input)
          externals.outer).composition).algorithm.instanceOf tuple).evalGraph.graph.A)
    (i_out : Fin (Section16CompositionInput.ofLemma161
        (lemma93_compositionBridge family (lemma95_outerInput family input)
          externals.outer).composition).numeric.outer.params.degLeft)
    (xi_in : (Section16Geometry.ofInput (Section16CompositionInput.ofLemma161
        (lemma93_compositionBridge family (lemma95_outerInput family input)
          externals.outer).composition)).innerOmega) :
    let inputS16 := Section16CompositionInput.ofLemma161
      (lemma93_compositionBridge family (lemma95_outerInput family input) externals.outer).composition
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
              (lemma93_compositionBridge family (lemma95_outerInput family input)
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
  -- Here `inputS16.numeric = composition` by `rfl`, so the §16 query data instantiate the general
  -- law `lemma93_compositionBridge_inner_targetEvalPoints_ne_pointSpec`; the distinctness comes
  -- from the coordinate-0 geometry of §10/§12.
  exact lemma93_compositionBridge_inner_targetEvalPoints_ne_pointSpec family
    (lemma95_outerInput family input) externals.outer _ _ _ _ _ _

set_option maxHeartbeats 1000000 in
/-- **The §9.3 composed Def-7.5(5) reconstruction law for the §9.5 construction.**
Obtained from `lemma161CompositionOutput_det_reconstructLaw_of_rmCode`, with:
* `hInnerGL`/`hInnerSurj`: the inner laws through the §9.3 composition data;
* `hdepth = 2`: `Lemma161CompositionOutput.depth_eq` and outer depth `1`;
* `heq`: the composed target is the RM code (`algorithm_targetDomain_eq` and
  `lemma92_innerRMRPR_targetDomain_eq_rmCode`);
* `hdistinct`: the coordinate-`0` ancestor-point distinctness carried from §10 through §12 to §16
  (`section16ComposedPointSpec_omegaToLeaf_coord0_ne`,
  `switchBundleLPR_pointSpec_ne_targetEvalPoints`
  and `lemma92Step3Out85_3_leftProjEval_ne_atEdge`). -/
theorem lemma95_compositionCore_reconstruct
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95Section96Externals family input) :
    RMRRTreeReaderReconstructLaw
      (lemma161CompositionOutput_det
        (lemma93_compositionBridge family (lemma95_outerInput family input)
          externals.outer).composition).algorithm
      (lemma161CompositionOutput_det
        (lemma93_compositionBridge family (lemma95_outerInput family input)
          externals.outer).composition).outputTree := by
  classical
  set bridge := lemma93_compositionBridge family (lemma95_outerInput family input)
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
    (lemma93_compositionBridge_inner_graphLabelEvalLaw family (lemma95_outerInput family input)
      externals.outer)
    (lemma93_compositionBridge_inner_leafProjSurj family (lemma95_outerInput family input)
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
    -- `section16ComposedPointSpec_omegaToLeaf_coord0_ne` gives the distinctness of the composed
    -- prefix (⟨0⟩) and final (⟨1⟩) ancestor points, given the §9.2 inner `≠` `hInnerNe` (below).
    have hHOP2 :=
      section16ComposedPointSpec_omegaToLeaf_coord0_ne
        (Section16CompositionInput.ofLemma161 composition)
        (Section16Geometry.ofInput (Section16CompositionInput.ofLemma161 composition))
        tuple a i_out xi_in
        ⟨0, by rw [hdepth2]; exact Nat.zero_lt_two⟩
        ⟨1, by rw [hdepth2]; exact Nat.one_lt_two⟩
        bridge.outer_depth_eq rfl rfl
        (lemma95_compositionCore_innerNe family input externals tuple a i_out xi_in)
    -- Lift the full-point `≠` through the injective `pointEquivOfEq heq` and extract a coordinate.
    refine (Function.ne_iff).mp ((FunctionDomain.pointEquivOfEq heq).injective.ne ?_)
    exact hHOP2

/--
**The §18 composition core data for the §9.5 construction, from the §9.3 composition data.**

Builds the `Lemma95R2CompositionCoreData` over the §9.3 outer output `outerOutput` and the §9.4
inner output `innerData.innerOutput`:
* `outerTree` and its four Def-7.5 laws are the composed §9.3 RM-RR reader carried by
  `bridge.composed = lemma161CompositionOutput_det composition`. The parameter `houterOutput`
  (`rfl` at the call site) identifies `outerOutput` with `lemma93_output_ofBridge bridge`, whose
  `.algorithm = bridge.composed.algorithm` (`rfl`), so a reader over `bridge.composed.algorithm`
  transports to `outerOutput.algorithm`. The law `lemma161CompositionOutput_det_omegaToLeafSurj`
  needs no hypotheses; the graph-label evaluation and leaf-projection laws come from the §9.2
  inner laws through the composition data, and the reconstruction law is
  `lemma95_compositionCore_reconstruct`.
* `outer_depth_lt_decoding` and the four `Lemma161DeltaMin`-style smallness inequalities are the
  §9.6 Corollary 17 field-size conditions (`Lemma95CompositionCoreExternals`).
-/
noncomputable def lemma95_compositionCore
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        (lemma95_outerInput family input).input)
    (externals : Lemma95Section96Externals family input)
    (houterOutput :
      outerOutput =
        lemma93_output_ofBridge
          (lemma93_compositionBridge family (lemma95_outerInput family input) externals.outer))
    (innerData : Lemma95InnerInputData family input outerOutput)
    (coreExternals :
      Lemma95CompositionCoreExternals outerOutput innerData.innerOutput) :
    Lemma95R2CompositionCoreData outerOutput innerData.innerOutput := by
  subst houterOutput
  exact
    { outerTree :=
        (lemma93_compositionBridge family (lemma95_outerInput family input)
            externals.outer).composed.outputTree
      outerTree_graphLabelEval :=
        -- The §9.3 composed Def-7.5(1) graph-label evaluation law, from the
        -- §9.2 inner law through the composition data
        -- (`lemma93_compositionBridge_inner_graphLabelEvalLaw`).
        lemma161CompositionOutput_det_graphLabelEvalLaw
          (lemma93_compositionBridge family (lemma95_outerInput family input)
            externals.outer).composition
          (lemma93_compositionBridge_inner_graphLabelEvalLaw family
            (lemma95_outerInput family input) externals.outer)
      outerTree_reconstruct :=
        -- The §9.3 composed Def-7.5(5) reconstruction law, from
        -- the distinctness carried from §10 through §12 to §16.
        lemma95_compositionCore_reconstruct family input externals
      outerTree_leafProjSurj :=
        -- The §9.3 composed Def-7.5(3) leaf-projection surjectivity, from
        -- the §9.2 inner law through the composition data
        -- (`lemma93_compositionBridge_inner_leafProjSurj`).
        lemma161CompositionOutput_det_leafProjSurjective
          (lemma93_compositionBridge family (lemma95_outerInput family input)
            externals.outer).composition
          (lemma93_compositionBridge_inner_leafProjSurj family
            (lemma95_outerInput family input) externals.outer)
      outerTree_omegaToLeafSurj :=
        lemma161CompositionOutput_det_omegaToLeafSurj
          (lemma93_compositionBridge family (lemma95_outerInput family input)
            externals.outer).composition
      outer_depth_lt_decoding := coreExternals.outer_depth_lt_decoding
      inner_deltaMin_small := coreExternals.inner_deltaMin_small
      inner_code_small := coreExternals.inner_code_small }

/--
**The §9.5 §18 composition.** The paper: "Apply Lemma 8.9 on the outer algorithm 𝒜_out and the
inner algorithm 𝒜_in to obtain a (𝒟◇,k,N) construction algorithm 𝒜".

Assembles the §18 `Section18CompositionInput` from the §9.3 outer output, the §9.4 inner data
(`Lemma95InnerInputData`, with `innerOutput` and the alignment equalities), and the composition
core `compositionCore` (composed-tree reconstruction and smallness). The composed `outer`/`inner`
graphs are the §9.3/§9.4 outputs (`composition.outer = outerOutput.algorithm` and
`composition.inner = innerData.innerOutput.algorithm` hold by `rfl`), and the §18 domain
alignment equalities come from the alignment lemmas of the inner data. -/
noncomputable def lemma95_composition
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        (lemma95_outerInput family input).input)
    (innerData : Lemma95InnerInputData family input outerOutput)
    (compositionCore :
      Lemma95R2CompositionCoreData outerOutput innerData.innerOutput) :
    Section18CompositionInput :=
  compositionCore.toComposition
    (input := input) (outer_source_eq := rfl)
    (inner_source_rm_eq := innerData.inner_source_rm_eq)
    (inner_subfield_eq := innerData.inner_subfield_eq)
    (inner_extensionDegree_eq := innerData.inner_extensionDegree_eq)
    (inner_tupleArity_eq := innerData.tupleArity_eq)
    (inner_tupleCount_eq := innerData.tupleCount_eq)

/-- The outer graph of the assembled §18 composition is the §9.3 output. -/
theorem lemma95_composition_outer_eq
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    {outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        (lemma95_outerInput family input).input}
    (innerData : Lemma95InnerInputData family input outerOutput)
    (compositionCore : Lemma95R2CompositionCoreData outerOutput innerData.innerOutput) :
    (lemma95_composition family input outerOutput innerData compositionCore).outer =
      outerOutput.algorithm :=
  rfl

/-- The inner graph of the assembled §18 composition is the §9.4 output. -/
theorem lemma95_composition_inner_eq
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    {outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        (lemma95_outerInput family input).input}
    (innerData : Lemma95InnerInputData family input outerOutput)
    (compositionCore : Lemma95R2CompositionCoreData outerOutput innerData.innerOutput) :
    (lemma95_composition family input outerOutput innerData compositionCore).inner =
      innerData.innerOutput.algorithm :=
  rfl

/-- The §9.3 outer source domain of the §9.5 composition is the two-degree Reed-Muller code
domain over the original `F^m` source (the content of the realization field
`outerSourceDomain_eq_rmCode`, stated as a lemma for use in the transport equivalences). -/
theorem lemma95_r2_outerSourceDomain_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        (lemma95_outerInput family input).input)
    (innerData : Lemma95InnerInputData family input outerOutput)
    (compositionCore : Lemma95R2CompositionCoreData outerOutput innerData.innerOutput) :
    (lemma95_composition family input outerOutput innerData compositionCore).outer.sourceDomain =
      @reedMullerFunctionDomain input.realization.F input.realization.fieldF
        input.realization.fintypeF input.realization.decEqF
        (lemma95_composition family input outerOutput innerData compositionCore).outer.source.dimension
        input.input.source.rm.encodingDegree input.input.source.rm.decodingDegree
        input.input.source.rm.encodingDegree_le_decodingDegree := by
  rw [lemma95_composition_outer_eq, outerOutput.source_eq, outerOutput.sourceDomain_eq]
  rfl

/-- The §9.5 composed source domain is the two-degree RM-Hadamard code domain over the §9.3 outer
source dimension (the content of the realization field `composedDomain_eq_code`, stated as a
lemma for use in the transport equivalences). -/
theorem lemma95_r2_composedDomain_eq_code
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        (lemma95_outerInput family input).input)
    (innerData : Lemma95InnerInputData family input outerOutput)
    (compositionCore : Lemma95R2CompositionCoreData outerOutput innerData.innerOutput) :
    input.input.sourceDomain =
      @ConcreteInnerRMHad.codeInnerDomWithDegree2 input.realization.F input.realization.L
        input.realization.fieldF input.realization.fintypeF input.realization.decEqF
        input.realization.fieldL input.realization.fintypeL input.realization.decEqL
        (lemma95_composition family input outerOutput innerData compositionCore).inner.source.extensionDegree
        input.input.source.rm.encodingDegree input.input.source.rm.decodingDegree
        (lemma95_composition family input outerOutput innerData compositionCore).outer.source.dimension
        input.input.source.rm.encodingDegree_le_decodingDegree
        (fun x i =>
          input.realization.vecOf x
            (Fin.cast
              ((lemma95_composition family input outerOutput innerData compositionCore).inner_extensionDegree_eq) i)) := by
  let := input.realization.fieldF
  let := input.realization.fieldL
  let := input.realization.fintypeF
  let := input.realization.fintypeL
  let := input.realization.decEqF
  let := input.realization.decEqL
  rw [input.realization.sourceDomain_eq,
    lemma95_composition_outer_eq, outerOutput.source_eq]
  exact codeInnerDomWithDegree2_cast_tau
    ((lemma95_composition family input outerOutput innerData compositionCore).inner_extensionDegree_eq)
    _ _ _ _ _

/-- **The outer target domain of the §9.5 composition (the hypothesis `houterTargetDomain_eq` of
`lemma95_r2Realization`).**

For the concrete §9.5 outer output `lemma95_outerOutput family input externals`
(`= lemma93_output_ofBridge (lemma93_compositionBridge family (lemma95_outerInput family input)
externals.outer)`), the outer target domain of the §18 composition is the two-degree Reed-Muller
code domain over `input.realization.F`, with dimension `outer.target.dimension`, encoding degree
`inner.source.rm.encodingDegree` and decoding degree `inner.source.rm.decodingDegree`.

The chain `outer.targetDomain = outerOutput.algorithm.targetDomain = bridge.composed.targetDomain
= bridge.composition.inner.targetDomain = section96GeometryInner.targetDomain = RM(F_sel, 4b, 4b,
d'/((k+1)d))` (§9.2 `lemma92_innerRMRPR_targetDomain_eq_rmCode`) determines the left side. The
remaining equality `RM(F_sel, …) = RM(input.realization.F, target.encodingDegree, …)` follows from:
* the degree identities of the §9.2 target: `target.encodingDegree = 4b` and
  `target.decodingDegree = d'/((k+1)d)` (`section96RunInnerProducer_target_{encodingDegree,
  decodingDegree}`; `outerOutput.algorithm.target` is the inner construction's `.target` by
  `rfl`), so the two RM profiles agree except for the field;
* the §9.6 field-tower coherence: `externals.selected_F_eq` and the three instance `HEq`s identify
  `F_sel = externals.outer.selected.toInnerRealization.snd.F` with `input.realization.F` (the joint
  instantiation of Corollary 17, analogous to `selected_source_eq`), used via
  `reedMullerFunctionDomain_congr_field`.
The only external input is this field-tower coherence, a field of `Lemma95Section96Externals`.
The inner counterpart is `lemma95_r2_innerSourceDomain_eq_inputCode`. -/
theorem lemma95_r2_outerTargetDomain_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95Section96Externals family input)
    (innerData :
      Lemma95InnerInputData family input (lemma95_outerOutput family input externals))
    (compositionCore :
      Lemma95R2CompositionCoreData (lemma95_outerOutput family input externals)
        innerData.innerOutput) :
    (lemma95_composition family input (lemma95_outerOutput family input externals) innerData
        compositionCore).outer.targetDomain =
      @reedMullerFunctionDomain input.realization.F input.realization.fieldF
        input.realization.fintypeF input.realization.decEqF
        (lemma95_composition family input (lemma95_outerOutput family input externals) innerData
          compositionCore).outer.target.dimension
        (lemma95_composition family input (lemma95_outerOutput family input externals) innerData
          compositionCore).inner.source.rm.encodingDegree
        (lemma95_composition family input (lemma95_outerOutput family input externals) innerData
          compositionCore).inner.source.rm.decodingDegree
        (lemma95_composition family input (lemma95_outerOutput family input externals) innerData
          compositionCore).inner.source.rm.encodingDegree_le_decodingDegree := by
  rw [(lemma95_composition family input (lemma95_outerOutput family input externals) innerData
        compositionCore).inner_source_rm_eq, lemma95_composition_outer_eq,
    (lemma95_outerOutput family input externals).target_dimension_eq_encodingDegree]
  show (lemma93_output_ofBridge (lemma93_compositionBridge family (lemma95_outerInput family input)
        externals.outer)).algorithm.targetDomain = _
  rw [lemma93_output_ofBridge_algorithm_eq,
    (lemma93_compositionBridge family (lemma95_outerInput family input)
      externals.outer).algorithm_targetDomain_eq]
  rw [show (lemma93_compositionBridge family (lemma95_outerInput family input)
        externals.outer).composition.inner =
      section96GeometryInner family externals.outer.selected externals.outer.ldDataInner from rfl]
  rw [section96GeometryInner_targetDomain_eq_rmCode]
  -- Both sides are RM code domains with the same degrees (`outerOutput.algorithm.target` is the
  -- inner construction's `.target` by `rfl`); only the field differs (the §9.6 field-tower
  -- coherence). `reedMullerFunctionDomain_congr_field` takes the degree slots as equalities,
  -- because rewriting the degrees in place is blocked by the dependent `hdd'` argument.
  have hEnc :
      4 * Nat.clog 2 ((externals.outer.selected.toInnerRealization.fst.tupleArity + 1) *
          externals.outer.selected.toInnerRealization.fst.source.encodingDegree + 1) =
        (lemma95_outerOutput family input externals).algorithm.target.encodingDegree :=
    (section96RunInnerProducer_target_encodingDegree family externals.outer.selected
      externals.outer.ldDataInner).symm
  have hDec :
      externals.outer.selected.toInnerRealization.fst.source.decodingDegree /
          ((externals.outer.selected.toInnerRealization.fst.tupleArity + 1) *
            externals.outer.selected.toInnerRealization.fst.source.encodingDegree) =
        (lemma95_outerOutput family input externals).algorithm.target.decodingDegree :=
    (section96RunInnerProducer_target_decodingDegree family externals.outer.selected
      externals.outer.ldDataInner).symm
  exact reedMullerFunctionDomain_congr_field
    externals.outer.selected.toInnerRealization.snd.fieldF
    externals.outer.selected.toInnerRealization.snd.fintypeF
    externals.outer.selected.toInnerRealization.snd.decEqF
    input.realization.fieldF input.realization.fintypeF input.realization.decEqF
    externals.selected_F_eq externals.selected_fieldF_heq externals.selected_fintypeF_heq
    externals.selected_decEqF_heq hEnc hEnc hDec _ _

/-- **The source domain of the §9.4 inner reader is the two-degree RM ⋄ Had code domain over the
tower `input.realization` (the hypothesis `hInnerSourceDomain` of `lemma95_r2Realization`).**

For the §9.4 inner data built over this tower (`lemma95_innerData`), the source domain
`composition.inner.sourceDomain` of the inner graph of the §18 composition is
`codeInnerDomWithDegree2` over `input.realization.F`/`.L`/`.vecOf` (transported by `Fin.cast`
along `inner_extensionDegree_eq`). Proof: `composition.inner = innerData.innerOutput.algorithm`
(`lemma95_composition_inner_eq`); `innerOutput.sourceDomain_eq : algorithm.sourceDomain =
innerInput.sourceDomain`; and `lemma95_innerInput.sourceDomain` is `codeInnerDomWithDegree2` over
the tower by construction. The `τ`-index `Fin.cast` is handled by the §15 reindexing lemma
`codeInnerDomWithDegree2_cast_tau` (`(lemma95_innerSource …).extensionDegree =
input.input.source.extensionDegree` definitionally; the cast matches the right side indexed by
`composition.inner.source.extensionDegree`). -/
theorem lemma95_r2_innerSourceDomain_eq_inputCode
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        (lemma95_outerInput family input).input)
    (externals : Lemma95Section96Externals family input)
    (houterOutput :
      outerOutput =
        lemma93_output_ofBridge
          (lemma93_compositionBridge family (lemma95_outerInput family input) externals.outer))
    (compositionCore :
      Lemma95R2CompositionCoreData outerOutput
        (lemma95_innerData family input outerOutput externals houterOutput).innerOutput) :
    (lemma95_composition family input outerOutput
        (lemma95_innerData family input outerOutput externals houterOutput) compositionCore).inner.sourceDomain =
      @ConcreteInnerRMHad.codeInnerDomWithDegree2 input.realization.F input.realization.L
        input.realization.fieldF input.realization.fintypeF input.realization.decEqF
        input.realization.fieldL input.realization.fintypeL input.realization.decEqL
        (lemma95_composition family input outerOutput
          (lemma95_innerData family input outerOutput externals houterOutput) compositionCore).inner.source.extensionDegree
        (lemma95_composition family input outerOutput
          (lemma95_innerData family input outerOutput externals houterOutput) compositionCore).inner.source.rm.encodingDegree
        (lemma95_composition family input outerOutput
          (lemma95_innerData family input outerOutput externals houterOutput) compositionCore).inner.source.rm.decodingDegree
        (lemma95_composition family input outerOutput
          (lemma95_innerData family input outerOutput externals houterOutput) compositionCore).outer.target.dimension
        (lemma95_composition family input outerOutput
          (lemma95_innerData family input outerOutput externals houterOutput) compositionCore).inner.source.rm.encodingDegree_le_decodingDegree
        (fun x i =>
          input.realization.vecOf x
            (Fin.cast
              ((lemma95_composition family input outerOutput
                (lemma95_innerData family input outerOutput externals houterOutput) compositionCore).inner_extensionDegree_eq) i)) := by
  let := input.realization.fieldF
  let := input.realization.fieldL
  let := input.realization.fintypeF
  let := input.realization.fintypeL
  let := input.realization.decEqF
  let := input.realization.decEqL
  -- Rewrite only the source domain on the left to the inner-input source domain, avoiding a global
  -- `composition.inner` rewrite (which would break the `inner_extensionDegree_eq` cast on the
  -- right).
  have key :
      (lemma95_composition family input outerOutput
          (lemma95_innerData family input outerOutput externals houterOutput) compositionCore).inner.sourceDomain =
        (lemma95_innerData family input outerOutput externals houterOutput).innerInput.sourceDomain := by
    have h1 :
        (lemma95_composition family input outerOutput
            (lemma95_innerData family input outerOutput externals houterOutput) compositionCore).inner =
          (lemma95_innerData family input outerOutput externals houterOutput).innerOutput.algorithm :=
      lemma95_composition_inner_eq
        (lemma95_innerData family input outerOutput externals houterOutput) compositionCore
    rw [h1]
    exact (lemma95_innerData family input outerOutput externals houterOutput).innerOutput.sourceDomain_eq
  rw [key]
  -- Rewrite the right side's `composition.inner.source.rm.*`/`composition.outer.target.*` to
  -- `outerOutput.algorithm.target.*`, so that both sides are `codeInnerDomWithDegree2`s with the
  -- same `d`/`d'`/`w` and differ only in the `τ`-cast.
  rw [(lemma95_composition family input outerOutput
        (lemma95_innerData family input outerOutput externals houterOutput) compositionCore).inner_source_rm_eq,
    lemma95_composition_outer_eq]
  -- `innerInput.sourceDomain` is by construction the `codeInnerDomWithDegree2` over the shared tower;
  -- expose this explicit form so the cast-`τ` reindexing `codeInnerDomWithDegree2_cast_tau` applies.
  have hlhs :
      (lemma95_innerData family input outerOutput externals houterOutput).innerInput.sourceDomain =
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
  -- definitionally, so the cast identifies the two `τ` forms.
  exact codeInnerDomWithDegree2_cast_tau
    (F := input.realization.F) (L := input.realization.L)
    (g := input.realization.vecOf)
    ((lemma95_composition family input outerOutput
      (lemma95_innerData family input outerOutput externals houterOutput) compositionCore).inner_extensionDegree_eq)
    _ _ _ _

/--
**The §9.5 R2 RM-Hadamard code-domain realization.**

A `Lemma95R2RMHadCodeDomainRealization` over the §18 composition
`lemma95_composition family input outerOutput innerData compositionCore`. The carrier, `vecOf` and
cardinality fields come from the faithful §9.4 realization `input.realization`; the geometric
fields `outerTargetDomain_eq_rmCode`, `innerSourceDomain_eq_code`, the Hadamard `δ_min` setting
and the outer value transport are the hypotheses `houterTargetDomain_eq`, `hInnerSourceDomain`,
`hDeltaMin` and `houterValueEquiv` (proved for the concrete composition by
`lemma95_r2_outerTargetDomain_eq`, `lemma95_r2_innerSourceDomain_eq_inputCode` and
`lemma95_r2_outerValueEquiv`; `hDeltaMin` is a §9.6 input).

The codomain index of `vecOf` is `composition.inner.source.extensionDegree`; it equals
`input.input.source.extensionDegree` via `composition.inner_extensionDegree_eq` (a
`Section18CompositionInput` field), since `composition.outerDiamond = input.input.source` by
`rfl` for `lemma95_composition`. `input.realization.vecOf` is transported along this index
equality with `Fin.cast`.
-/
noncomputable def lemma95_r2Realization
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        (lemma95_outerInput family input).input)
    (innerData : Lemma95InnerInputData family input outerOutput)
    (compositionCore :
      Lemma95R2CompositionCoreData outerOutput innerData.innerOutput)
    -- The outer target domain. `Lemma93FinalRMRRConstructionOutput` does not record this
    -- equality, so it is a parameter here; `lemma95_r2_outerTargetDomain_eq` proves it for the
    -- concrete composition from `Lemma93CompositionBridge.algorithm_targetDomain_eq` and
    -- `lemma92_innerRMRPR_targetDomain_eq_rmCode`.
    (houterTargetDomain_eq :
      (lemma95_composition family input outerOutput innerData compositionCore).outer.targetDomain =
        @reedMullerFunctionDomain input.realization.F input.realization.fieldF
          input.realization.fintypeF input.realization.decEqF
          (lemma95_composition family input outerOutput innerData compositionCore).outer.target.dimension
          (lemma95_composition family input outerOutput innerData compositionCore).inner.source.rm.encodingDegree
          (lemma95_composition family input outerOutput innerData compositionCore).inner.source.rm.decodingDegree
          (lemma95_composition family input outerOutput innerData compositionCore).inner.source.rm.encodingDegree_le_decodingDegree)
    -- The inner source domain. The §9.4 inner reader's source domain after Lemma 8.7 is the
    -- two-degree RM ⋄ Had code domain `codeInnerDomWithDegree2` over the tower
    -- `input.realization` (`F`/`L`/`vecOf`). `lemma95_r2_innerSourceDomain_eq_inputCode` proves
    -- it when `innerData.innerRealization` is built over the same tower (so its
    -- `sourceDomain_eq` agrees with the right side over `input.realization.vecOf` transported by
    -- `Fin.cast`), from the `sourceDomain_eq` of the faithful §9.4 construction.
    (hInnerSourceDomain :
      (lemma95_composition family input outerOutput innerData compositionCore).inner.sourceDomain =
        @ConcreteInnerRMHad.codeInnerDomWithDegree2 input.realization.F input.realization.L
          input.realization.fieldF input.realization.fintypeF input.realization.decEqF
          input.realization.fieldL input.realization.fintypeL input.realization.decEqL
          (lemma95_composition family input outerOutput innerData compositionCore).inner.source.extensionDegree
          (lemma95_composition family input outerOutput innerData compositionCore).inner.source.rm.encodingDegree
          (lemma95_composition family input outerOutput innerData compositionCore).inner.source.rm.decodingDegree
          (lemma95_composition family input outerOutput innerData compositionCore).outer.target.dimension
          (lemma95_composition family input outerOutput innerData compositionCore).inner.source.rm.encodingDegree_le_decodingDegree
          (fun x i =>
            input.realization.vecOf x
              (Fin.cast
                ((lemma95_composition family input outerOutput innerData compositionCore).inner_extensionDegree_eq) i)))
    -- The Hadamard `δ_min` setting (Prop 18.4): the Hadamard Tree-Path constant
    -- `2·(1/|𝕃|)^(1/2^depth_out)` is below the §17 inner threshold at the composed `δ_min`. This is
    -- the paper's choice of large `|𝕃|`; it does not follow from the §18 smallness fields and is
    -- supplied by the §9.6 inputs (`externals.hDeltaMin`).
    (hDeltaMin :
      2 * Real.rpow (1 / ((@Fintype.card input.realization.L input.realization.fintypeL : ℕ) : ℝ))
          (1 / ((2 ^ (lemma95_composition family input outerOutput innerData compositionCore).outer.params.depth : ℕ) : ℝ))
        ≤ section18InnerThreshold' (lemma95_composition family input outerOutput innerData compositionCore)
            (section18ComposedQuality (lemma95_composition family input outerOutput innerData compositionCore)).deltaMin)
    -- The outer value transport: the outer tree reader's value transport is the `F`-transport
    -- between the target and source RM domains. `Lemma95R2CompositionCoreData` has no law relating
    -- its `outerTree.valueEquiv` to the RM transports, so this is a parameter here;
    -- `lemma95_r2_outerValueEquiv` proves it for the concrete §9.3 tree reader, whose `valueEquiv`
    -- is the identity-on-`F` RM transport.
    (houterValueEquiv :
      ∀ z : input.realization.F,
        (lemma95_composition family input outerOutput innerData compositionCore).outerTree.valueEquiv
            ((FunctionDomain.valueEquivOfEq houterTargetDomain_eq).symm z) =
          (FunctionDomain.valueEquivOfEq
            (lemma95_r2_outerSourceDomain_eq family input outerOutput innerData compositionCore)).symm z) :
    Lemma95R2RMHadCodeDomainRealization input
      (lemma95_composition family input outerOutput innerData compositionCore) where
  -- Carrier types and the six field/fintype/decEq instances, taken from
  -- the §9.4 faithful realization `input.realization`.
  F := input.realization.F
  L := input.realization.L
  fieldF := input.realization.fieldF
  fieldL := input.realization.fieldL
  fintypeF := input.realization.fintypeF
  fintypeL := input.realization.fintypeL
  decEqF := input.realization.decEqF
  decEqL := input.realization.decEqL
  -- The paper's fixed linear identification `𝔽 ↪ 𝕃^τ`, transported along the
  -- inner-extension-degree equality.
  vecOf := fun x i =>
    input.realization.vecOf x
      (Fin.cast
        ((lemma95_composition family input outerOutput innerData compositionCore).inner_extensionDegree_eq) i)
  vecOf_injective := by
    intro a b hab
    apply input.realization.vecOf_injective
    funext j
    have := congrFun hab
      (Fin.cast
        ((lemma95_composition family input outerOutput innerData compositionCore).inner_extensionDegree_eq).symm j)
    convert this using 2
    all_goals rfl
  vecOf_surjective := by
    -- `input.realization.vecOf = basisVec basis` is surjective (`rmHadBasisVec_surjective`);
    -- precomposing the index with the `Fin.cast` bijection preserves surjectivity.
    let := input.realization.fieldF
    let := input.realization.fieldL
    let := input.realization.algebraLF
    have hsurj : Function.Surjective input.realization.vecOf := by
      rw [input.realization.vecOf_eq_basis]
      exact rmHadBasisVec_surjective input.realization.basis
    intro g
    obtain ⟨x, hx⟩ :=
      hsurj
        (fun i =>
          g (Fin.cast
            ((lemma95_composition family input outerOutput innerData compositionCore).inner_extensionDegree_eq).symm i))
    refine ⟨x, ?_⟩
    funext i
    have := congrFun hx
      (Fin.cast
        ((lemma95_composition family input outerOutput innerData compositionCore).inner_extensionDegree_eq) i)
    convert this using 2
    all_goals rfl
  fieldCard_eq := input.realization.fieldCard_eq
  subfieldCard_eq := input.realization.subfieldL_card_eq
  -- `inner.source.rm = outer.target` (`inner_source_rm_eq`), `outer_same_field`, and
  -- `outer.source = outerDiamond.rm` with `outerDiamond = input.input.source` by `rfl`.
  inner_fieldCard_eq := by
    rw [input.realization.fieldCard_eq,
      (lemma95_composition family input outerOutput innerData compositionCore).inner_source_rm_eq,
      ← (lemma95_composition family input outerOutput innerData compositionCore).outer_same_field,
      ← (lemma95_composition family input outerOutput innerData compositionCore).outerDiamond_rm_eq]
    rfl
  -- `inner.source.subfieldCard = outerDiamond.subfieldCard` (`inner_subfield_eq`), with
  -- `outerDiamond = input.input.source` by `rfl`.
  inner_subfieldCard_eq := by
    rw [input.realization.subfieldL_card_eq,
      (lemma95_composition family input outerOutput innerData compositionCore).inner_subfield_eq]
    rfl
  -- The §9.3 output's source domain is the RM domain of the §9.5 input
  -- (`composition.outer = outerOutput.algorithm` and `outerOutput.sourceDomain_eq`).
  outerSourceDomain_eq_rmCode :=
    lemma95_r2_outerSourceDomain_eq family input outerOutput innerData compositionCore
  outerTargetDomain_eq_rmCode := houterTargetDomain_eq
  -- The hypothesis `hInnerSourceDomain`, proved for the concrete composition by
  -- `lemma95_r2_innerSourceDomain_eq_inputCode`: the transport over the common tower matches
  -- the two-degree code domain and its extension-degree cast.
  innerSourceDomain_eq_code := hInnerSourceDomain
  composedDomain := input.input.sourceDomain
  composedDomain_eq_input := rfl
  -- The faithful §9.4 realization identifies `input.input.sourceDomain` with a two-degree
  -- `codeInnerDomWithDegree2`; it agrees with the right side, indexed by
  -- `composition.inner.source.extensionDegree`, by `codeInnerDomWithDegree2_cast_tau` along
  -- `inner_extensionDegree_eq`.
  composedDomain_eq_code :=
    lemma95_r2_composedDomain_eq_code family input outerOutput innerData compositionCore
  -- innerPointEquiv, the canonical transport: inner.sourceDomain.Point →[hInner]
  -- (Fin w → F) × (Fin τ → L) →[houterTarget.symm × id] outer.targetDomain.Point × (Fin τ → L).
  innerPointEquiv :=
    (FunctionDomain.pointEquivOfEq hInnerSourceDomain).trans
      (Equiv.prodCongr (FunctionDomain.pointEquivOfEq houterTargetDomain_eq).symm (Equiv.refl _))
  -- composedPointEquiv, the canonical transport: composedDomain.Point →[composedDomain_eq_code]
  -- (Fin m → F) × (Fin τ → L) →[outerSource.symm × id] outer.sourceDomain.Point × (Fin τ → L).
  composedPointEquiv :=
    (FunctionDomain.pointEquivOfEq
        (lemma95_r2_composedDomain_eq_code family input outerOutput innerData compositionCore)).trans
      (Equiv.prodCongr
        (FunctionDomain.pointEquivOfEq
          (lemma95_r2_outerSourceDomain_eq family input outerOutput innerData compositionCore)).symm
        (Equiv.refl _))
  -- composedValueEquiv, the canonical transport. Both value alphabets are L:
  -- inner.sourceDomain.Value →[hInner] L →[composedDomain_eq_code.symm] composedDomain.Value.
  composedValueEquiv :=
    (FunctionDomain.valueEquivOfEq hInnerSourceDomain).trans
      (FunctionDomain.valueEquivOfEq
        (lemma95_r2_composedDomain_eq_code family input outerOutput innerData compositionCore)).symm
  -- Given by the outer value-transport hypothesis `houterValueEquiv`
  -- (proved for the concrete composition by `lemma95_r2_outerValueEquiv`).
  outerValueEquiv_code := houterValueEquiv
  -- `composedPointEquiv` ends with the inverse outer-source transport on the first coordinate,
  -- which `Equiv.apply_symm_apply` cancels; likewise for the two equalities below.
  composedPointEquiv_code := by
    intro xy
    exact Prod.ext (Equiv.apply_symm_apply _ _) rfl
  innerPointEquiv_code := by
    intro xy
    exact Prod.ext (Equiv.apply_symm_apply _ _) rfl
  composedValueEquiv_code := by
    intro z
    exact congrArg _ (Equiv.apply_symm_apply _ _)
  hadamard_treePath_deltaMin_small := hDeltaMin
  -- Prop 18.4(a), the σ-reconstruction controlling the projection, from the four outer tree-reader
  -- laws of the §18 composition.
  outerTree_reconstructProj :=
    rmrrTreeReader_reconstructProj_of_laws
      (lemma95_composition family input outerOutput innerData compositionCore).outer
      (lemma95_composition family input outerOutput innerData compositionCore).outerTree
      (lemma95_composition family input outerOutput innerData compositionCore).outerTree_graphLabelEval
      (lemma95_composition family input outerOutput innerData compositionCore).outerTree_reconstruct
      (lemma95_composition family input outerOutput innerData compositionCore).outerTree_leafProjSurj
      (lemma95_composition family input outerOutput innerData compositionCore).outerTree_omegaToLeafSurj

/-- **The outer value transport of the §9.5 composition is the canonical RM `F`-identity (the
hypothesis `houterValueEquiv` of `lemma95_r2Realization`).**
For the concrete §9.5 composition core `lemma95_compositionCore family input outerOutput externals
houterOutput innerData coreExternals` (whose `outerTree = bridge.composed.outputTree`), the map
`outerTree.valueEquiv` of the §18 composition, applied to the canonical `F`-transport of any `z`
from the RM target domain, gives the canonical `F`-transport of `z` into the RM source domain.
The proof reduces `outerTree.valueEquiv` (by `rfl` through
`compositionCore.outerTree = bridge.composed.outputTree = section16ComposedTreeReader.valueEquiv =
geom.targetValueEquiv = section96GeometryExtractionData_of … targetValueEquiv`) to the threefold §16
composite `inner.targetEvalValueEquiv ≫ innerValueEquiv ≫ outerTree₉₁.valueEquiv`, each factor a
pure `F`-transport (`section96GeometryExtractionData_of_targetValueEquiv_apply_heq`), so the whole
map is the identity up to `HEq`; with the two `valueEquivOfEq` transports this gives the equality
(`eq_of_heq` on a chain of `HEq`s between pure `F`-transports). -/
theorem lemma95_r2_outerValueEquiv
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        (lemma95_outerInput family input).input)
    (externals : Lemma95Section96Externals family input)
    (houterOutput :
      outerOutput =
        lemma93_output_ofBridge
          (lemma93_compositionBridge family (lemma95_outerInput family input) externals.outer))
    (innerData : Lemma95InnerInputData family input outerOutput)
    (coreExternals :
      Lemma95CompositionCoreExternals outerOutput innerData.innerOutput)
    (houterTargetDomain_eq :
      (lemma95_composition family input outerOutput innerData
        (lemma95_compositionCore family input outerOutput externals houterOutput innerData
          coreExternals)).outer.targetDomain =
        @reedMullerFunctionDomain input.realization.F input.realization.fieldF
          input.realization.fintypeF input.realization.decEqF
          (lemma95_composition family input outerOutput innerData
            (lemma95_compositionCore family input outerOutput externals houterOutput innerData
              coreExternals)).outer.target.dimension
          (lemma95_composition family input outerOutput innerData
            (lemma95_compositionCore family input outerOutput externals houterOutput innerData
              coreExternals)).inner.source.rm.encodingDegree
          (lemma95_composition family input outerOutput innerData
            (lemma95_compositionCore family input outerOutput externals houterOutput innerData
              coreExternals)).inner.source.rm.decodingDegree
          (lemma95_composition family input outerOutput innerData
            (lemma95_compositionCore family input outerOutput externals houterOutput innerData
              coreExternals)).inner.source.rm.encodingDegree_le_decodingDegree) :
    ∀ z : input.realization.F,
      (lemma95_composition family input outerOutput innerData
        (lemma95_compositionCore family input outerOutput externals houterOutput innerData
          coreExternals)).outerTree.valueEquiv
          ((FunctionDomain.valueEquivOfEq houterTargetDomain_eq).symm z) =
        (FunctionDomain.valueEquivOfEq
          (lemma95_r2_outerSourceDomain_eq family input outerOutput innerData
            (lemma95_compositionCore family input outerOutput externals houterOutput innerData
              coreExternals))).symm z := by
  -- Substitute the §9.3 output `lemma93_output_ofBridge (lemma93_compositionBridge …)` for
  -- `outerOutput`, so the outer graph of the §18 composition becomes
  -- definitionally `bridge.composed.algorithm` and the `outerTree.valueEquiv` domain reduces to the
  -- §16 inner target value carrier, so the `HEq` identity of the §16/§10 values applies directly.
  subst houterOutput
  intro z
  apply eq_of_heq
  -- `LHS ≍ z` (the `HEq` identity of the §16/§10 values) and `z ≍ RHS` (`valueEquivOfEq`
  -- transport).
  refine HEq.trans
    (section96GeometryExtractionData_of_targetValueEquiv_apply_heq family
      externals.outer.selected externals.outer.ldDataOuter externals.outer.ldDataInner
      ((FunctionDomain.valueEquivOfEq houterTargetDomain_eq).symm z)) ?_
  -- Both remaining sides are pure `F`-transports of `z`.
  refine (valueEquivOfEq_symm_apply_heq houterTargetDomain_eq z).trans (HEq.symm ?_)
  exact valueEquivOfEq_symm_apply_heq
    (lemma95_r2_outerSourceDomain_eq family input _ innerData
      (lemma95_compositionCore family input _ externals rfl innerData coreExternals)) z


/--
**The §9.5 R2 inputs (the §9.6 Corollary 17 and Theorem 18 inputs, as `Lemma93Section96Externals`
for §9.3).**
The three inputs of the §9.5 R2 construction:
* `section96`: the §9.3 outer inputs and the §9.4/§11 Hadamard-direction conditions
  (`Lemma95Section96Externals`, which also contains the §9.6 outer field-tower coherence
  `selected_F_eq`);
* `coreExternals`: the §9.6 Corollary 17 smallness conditions for the composed `δ_min`, the depth
  and the inner code (`Lemma95CompositionCoreExternals`), over the derived §9.3/§9.4 outputs;
* `hDeltaMin`: the Hadamard tree-path threshold `2·(1/|𝕃|)^{1/2^depth} ≤ section18InnerThreshold'`
  from the choice of large `|𝕃|` (Prop 18.4).
Each is a parameter choice of §9.6 or the Theorem 18 input, as `Lemma93Section96Externals` is for
§9.3. The realization hypotheses `houterTargetDomain_eq`/`hInnerSourceDomain`/`houterValueEquiv`
are not here: they are proved (`lemma95_r2_outerTargetDomain_eq`/
`lemma95_r2_innerSourceDomain_eq_inputCode`/`lemma95_r2_outerValueEquiv`). -/
structure Lemma95R2Externals
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ) where
  section96 : Lemma95Section96Externals family input
  coreExternals :
    Lemma95CompositionCoreExternals (lemma95_outerOutput family input section96)
      (lemma95_innerData family input (lemma95_outerOutput family input section96) section96
        rfl).innerOutput
  hDeltaMin :
    2 * Real.rpow (1 / ((@Fintype.card input.realization.L input.realization.fintypeL : ℕ) : ℝ))
        (1 / ((2 ^ (lemma95_composition family input (lemma95_outerOutput family input section96)
          (lemma95_innerData family input (lemma95_outerOutput family input section96) section96 rfl)
          (lemma95_compositionCore family input (lemma95_outerOutput family input section96)
            section96 rfl
            (lemma95_innerData family input (lemma95_outerOutput family input section96) section96 rfl)
            coreExternals)).outer.params.depth : ℕ) : ℝ))
      ≤ section18InnerThreshold'
          (lemma95_composition family input (lemma95_outerOutput family input section96)
            (lemma95_innerData family input (lemma95_outerOutput family input section96) section96 rfl)
            (lemma95_compositionCore family input (lemma95_outerOutput family input section96)
              section96 rfl
              (lemma95_innerData family input (lemma95_outerOutput family input section96) section96 rfl)
              coreExternals))
          (section18ComposedQuality
            (lemma95_composition family input (lemma95_outerOutput family input section96)
              (lemma95_innerData family input (lemma95_outerOutput family input section96) section96 rfl)
              (lemma95_compositionCore family input (lemma95_outerOutput family input section96)
                section96 rfl
                (lemma95_innerData family input (lemma95_outerOutput family input section96) section96 rfl)
                coreExternals))).deltaMin

/--
**The R2 construction data for Lemma 9.5 exist.**
The construction for the RM ⋄ Had side of Lemma 9.5. For a realized §9.5 input and the §9.6 /
Theorem 18 inputs `Lemma95R2Externals`, it builds the §9.3 outer RM-RR output
(`lemma95_outerOutput`), the §9.4 inner right-regular RM ⋄ Had-LR data (`lemma95_innerData`), the
§18 composition core (`lemma95_compositionCore`), the faithful RM-Hadamard code-domain realization
(`lemma95_r2Realization`), the `Section18Geometry` codeword maps, and the per-tuple
`Section18Section9` reading and outer-target σ-reconstruction (both via
`Lemma95R2ProducerData.ofConcreteRMHadCodewords`), and so shows that
`Lemma95R2ProducerData family input` is nonempty.
The only hypothesis beyond `family`/`input` is `externals : Lemma95R2Externals family input`
(the §9.6 Corollary 17 field-size and field-tower conditions, the composed `δ_min` conditions, and
the large-`|𝕃|` Hadamard threshold). The four hypotheses of `lemma95_r2Realization` are proved
here: `houterTargetDomain_eq` by `lemma95_r2_outerTargetDomain_eq`, `hInnerSourceDomain` by
`lemma95_r2_innerSourceDomain_eq_inputCode`, `houterValueEquiv` by `lemma95_r2_outerValueEquiv`,
and `hDeltaMin` is `externals.hDeltaMin`. -/
theorem lemma95_r2ProducerData
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals family input) :
    Nonempty (Lemma95R2ProducerData family input) := by
  -- Build the §9.3 outer output (`lemma95_outerOutput`), the
  -- §9.4 inner data (`lemma95_innerData`), the exact §18 composition core
  -- (`lemma95_compositionCore`), and the faithful RM-Hadamard code-domain realization
  -- (`lemma95_r2Realization`, whose four hypotheses are proved here: the three geometric
  -- ones by the §9.3/§9.4 lemmas, the large-`|𝕃|` `δ_min` one from `externals`), then pass the
  -- realization to the concrete §18 geometry builder `ofConcreteRMHadCodewords` (which constructs
  -- `Section18Geometry` + per-tuple `Section18Section9` from the RM-Hadamard codewords).
  let section96 := externals.section96
  let outerInput := lemma95_outerInput family input
  let outerOutput := lemma95_outerOutput family input section96
  let innerData := lemma95_innerData family input outerOutput section96 rfl
  let compositionCore :=
    lemma95_compositionCore family input outerOutput section96 rfl innerData externals.coreExternals
  -- The three geometric realization hypotheses.
  have houterTargetDomain_eq :=
    lemma95_r2_outerTargetDomain_eq family input section96 innerData compositionCore
  have hInnerSourceDomain :=
    lemma95_r2_innerSourceDomain_eq_inputCode family input outerOutput section96 rfl compositionCore
  have houterValueEquiv :=
    lemma95_r2_outerValueEquiv family input outerOutput section96 rfl innerData
      externals.coreExternals houterTargetDomain_eq
  -- The faithful RM-Hadamard code-domain realization over the exact §18 composition.
  let realization :=
    lemma95_r2Realization family input outerOutput innerData compositionCore
      houterTargetDomain_eq hInnerSourceDomain externals.hDeltaMin houterValueEquiv
  -- Assemble via the concrete §18 geometry builder. By definition `lemma95_composition` is
  -- `compositionCore.toComposition` with the same alignment equalities, so the realization sits
  -- over exactly the composition that `ofConcreteRMHadCodewords` builds.
  exact ⟨Lemma95R2ProducerData.ofConcreteRMHadCodewords family input outerInput outerOutput
    innerData.innerInput innerData.innerRealization innerData.innerOutput
    rfl rfl rfl rfl rfl rfl
    innerData.inner_source_rm_eq innerData.inner_subfield_eq innerData.inner_extensionDegree_eq
    innerData.tupleArity_eq innerData.tupleCount_eq compositionCore realization⟩

/-! ### Balanced versions of the §9.5 construction (the regime `K ⊊ F`)

As in the exact §9.5 construction, but with the outer part built from the balanced §9.3
composition data (`lemma93_compositionBridge_balanced`); the inner, composition and realization
parts are shared. The balanced R2 construction itself is `lemma95_r2ProducerData_balanced`
(in `PCP.MRTwoQuery.Statements.BalancedProducer`). -/
/-- **The §9.6 inputs of the balanced §9.5 construction.** The analogue of
`Lemma95Section96Externals` for the balanced regime: the balanced §9.3 outer inputs, the §9.4/§11
Hadamard-dimension conditions, the inner `δ_min` field-size conditions, and the coherence of the
selected field with the field of the §9.5 input realization. -/

structure Lemma95Section96Externals_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ) where
  /-- The §9.3 outer inputs, over the derived outer input `lemma95_outerInput family input`
  (the paper: "Invoke Lemma 9.3 on the domain 𝒟"). -/
  outer : Lemma93Section96Externals_balanced family (lemma95_outerInput family input)
  /-- **§9.6 dimension condition (`m > 4`): the §9.4 random-filler budget.** The inner §9.4 reader
  needs at least `k′ + 2` Hadamard coordinate directions, where `k′ = degleft_out·k + depth_out + 1`
  is the §9.6 inner arity. This is the §9.6 choice of a large RM dimension (`m > 4`); it does not
  follow from the §18 smallness fields, and is a parameter-selection condition like the §9.3
  `composed_*_budget` fields. Stated over the inner source `lemma95_innerSource` of the §9.3 output
  (the RM ⋄ Had domain `𝒟₁◇` over the outer target `𝒟₁`). -/
  inner_tupleArity_add_two_le_hadamardDimension :
    (lemma93_output_ofBridge
          (lemma93_compositionBridge_balanced family (lemma95_outerInput family input) outer)).algorithm.params.degLeft *
        (lemma93_output_ofBridge
          (lemma93_compositionBridge_balanced family (lemma95_outerInput family input) outer)).algorithm.tupleArity +
        (lemma93_output_ofBridge
          (lemma93_compositionBridge_balanced family (lemma95_outerInput family input) outer)).algorithm.params.depth +
        1 + 2 ≤
      rmHadAssociatedHadamardDimension
        (lemma95_innerSource family input
          (lemma93_output_ofBridge
            (lemma93_compositionBridge_balanced family (lemma95_outerInput family input) outer)))
  /-- **§9.6 dimension condition (`m > 4`): the §11 random-filler budget.** The §11 random-filler
  step needs at least four Hadamard coordinate directions; the RM dimension is chosen large in
  §9.6 (`m > 4`). -/
  inner_four_le_hadamardDimension :
    4 ≤
      rmHadAssociatedHadamardDimension
        (lemma95_innerSource family input
          (lemma93_output_ofBridge
            (lemma93_compositionBridge_balanced family (lemma95_outerInput family input) outer)))
  /-- **§9.6 Corollary 17 field-size condition: inner Had-LR `δ_min`.** The minimal distance
  `hadLRDeltaMin` of the inner Hadamard-LR over the inner source of the §9.3 output is `< 1`.
  This is the choice `(1/|𝕃|)^{Ω(1)} ≤ ε` (`|𝕃|` large enough that the inner Had-LR error term is
  below 1), of the same kind as the §9.3 `composed_outerDeltaMin_budget`. -/
  inner_hadLRDeltaMin_lt_one :
    hadLRDeltaMin
        { fieldCard :=
            (lemma95_innerSource family input
              (lemma93_output_ofBridge
                (lemma93_compositionBridge_balanced family (lemma95_outerInput family input) outer))).subfieldCard
          dimension :=
            rmHadAssociatedHadamardDimension
              (lemma95_innerSource family input
                (lemma93_output_ofBridge
                  (lemma93_compositionBridge_balanced family (lemma95_outerInput family input) outer)))
          one_lt_fieldCard :=
            (lemma95_innerSource family input
              (lemma93_output_ofBridge
                (lemma93_compositionBridge_balanced family (lemma95_outerInput family input) outer))).one_lt_subfieldCard
          fieldCard_prime := input.input.subfieldL_prime } < 1
  /-- **§9.6 Corollary 17 field-size condition: §8.5(2) reduced `δ_min`.** The right-degree-reduced
  (§8.5(2)) inner `δ_min` over the inner source of the §9.3 output is `< 1`. This is the combined
  choice `(1/|𝕃|)^{Ω(1)}`, `(1/Δ)^{Ω(1)} ≤ ε` of large field and `Δ`. -/
  inner_reduced_deltaMin_lt_one :
    rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile input.input.Delta
        (hadLRDeltaMin
          { fieldCard :=
              (lemma95_innerSource family input
                (lemma93_output_ofBridge
                  (lemma93_compositionBridge_balanced family (lemma95_outerInput family input) outer))).subfieldCard
            dimension :=
              rmHadAssociatedHadamardDimension
                (lemma95_innerSource family input
                  (lemma93_output_ofBridge
                    (lemma93_compositionBridge_balanced family (lemma95_outerInput family input) outer)))
            one_lt_fieldCard :=
              (lemma95_innerSource family input
                (lemma93_output_ofBridge
                  (lemma93_compositionBridge_balanced family (lemma95_outerInput family input) outer))).one_lt_subfieldCard
            fieldCard_prime := input.input.subfieldL_prime }) < 1
  /-- **§9.6 coherence of the outer field tower (the joint instantiation of Corollary 17).** The
  field `𝔽 = GaloisField p^τ` of the inner tower of the §9.6 selector
  (`outer.selected.toInnerRealization.snd.F`, over which the §9.1/§9.2 constructions run) is the
  field over which the §9.5 input realization is given (`input.realization.F`). This is the
  analogue of `Lemma93Section96Externals.selected_source_eq`: the Corollary 17 step chooses
  `𝔽 = GF(p^{g₁g₂})` and realizes the §9.5 input over it, so the two fields are the same finite
  field. It is stated as a type equality together with the `Field`/`Fintype`/`DecidableEq`
  instance coherences (the data on which the field argument of `reedMullerFunctionDomain`
  depends), and not as an equality of domains, which would be an output of the construction. -/
  selected_F_eq :
    outer.selected.toInnerRealization.snd.F = input.realization.F
  selected_fieldF_heq :
    HEq outer.selected.toInnerRealization.snd.fieldF input.realization.fieldF
  selected_fintypeF_heq :
    HEq outer.selected.toInnerRealization.snd.fintypeF input.realization.fintypeF
  selected_decEqF_heq :
    HEq outer.selected.toInnerRealization.snd.decEqF input.realization.decEqF


/--
**The balanced §9.3 outer output for a §9.5 input.** The paper: "to obtain a Reed-Muller
domain 𝒟₁ … and a (𝒟,k,N)-RM-RR construction algorithm 𝒜_out reducing 𝒟 ↦ 𝒟₁".

Builds the §9.3 final outer RM-RR output by running the balanced §9.3 construction
(`lemma93_compositionBridge_balanced` → `lemma93_output_ofBridge`) on the derived outer input
`lemma95_outerInput family input`, with the balanced `Lemma93Section96Externals_balanced` inputs.
Its `.algorithm` is `bridge.composed.algorithm` (the §16 composed algorithm for the fixed
geometry), so `composition.outer` is the concrete output needed by the geometry fields of the
realization. -/
noncomputable def lemma95_outerOutput_balanced
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95Section96Externals_balanced family input) :
    Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
      (lemma95_outerInput family input).input :=
  lemma93_output_ofBridge
    (lemma93_compositionBridge_balanced family (lemma95_outerInput family input) externals.outer)

/-- The balanced §9.3 outer output, whose definition unfolds, keeps the §16 composed `δ_min`
value: its `δ_min` is `lemma161DeltaMin 2 15` applied to the balanced §9.1 and exact §9.2
`δ_min`s and the outer target decoding degree and field size. Theorem 14 uses this to bound the
three terms of `lemma161DeltaMin` directly. -/
theorem lemma95_outerOutput_balanced_algorithm_deltaMin_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95Section96Externals_balanced family input) :
    (lemma95_outerOutput_balanced family input externals).algorithm.quality.deltaMin =
      lemma161DeltaMin (2 : ℝ) (15 : ℝ)
        (section96RunOuterProducer_balanced family externals.outer.selected
          externals.outer.balancedData).algorithm.quality.deltaMin
        (section96RunInnerProducer family externals.outer.selected
          externals.outer.ldDataInner).algorithm.quality.deltaMin
        (section96RunOuterProducer_balanced family externals.outer.selected
          externals.outer.balancedData).algorithm.target.decodingDegree
        (section96RunOuterProducer_balanced family externals.outer.selected
          externals.outer.balancedData).algorithm.target.fieldCard :=
  rfl

/-- The transparent balanced §9.5 outer output has the §16 soundness shape, bounded by the
constants of the balanced §9.1 and exact §9.2 constructions. -/
theorem lemma95_outerOutput_balanced_algorithm_soundnessConstant_le
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95Section96Externals_balanced family input) :
    let outerRealization :=
      lemma91ToLemma82Realization externals.outer.selected.toOuterRealization.snd
    let := outerRealization.fieldK
    let := outerRealization.fieldF
    let := outerRealization.algebraKF
    let := outerRealization.fintypeK
    let := outerRealization.fintypeF
    let := outerRealization.decEqF
    (lemma95_outerOutput_balanced family input externals).algorithm.soundnessConstant ≤
      (2 * (externals.outer.ldDataInner.soundnessConstant + 5) + 2) +
        2 * (section10BalancedSoundnessConstant
          externals.outer.balancedData.regime.balanceConstant + 5) := by
  change
    (lemma93_output_ofBridge
      (lemma93_compositionBridge_balanced family (lemma95_outerInput family input)
        externals.outer)).algorithm.soundnessConstant ≤ _
  rw [lemma93_output_balanced_algorithm_soundnessConstant_eq]
  have hinner :
      (section96RunInnerProducer family externals.outer.selected
        externals.outer.ldDataInner).algorithm.soundnessConstant ≤
          externals.outer.ldDataInner.soundnessConstant + 5 := by
    simpa [section96RunInnerProducer] using
      lemma92_innerRMRPR_construction_for_soundnessConstant_le family
        externals.outer.selected.toInnerRealization.fst
        externals.outer.selected.toInnerRealization.snd
        externals.outer.ldDataInner
  let outerRealization :=
    lemma91ToLemma82Realization externals.outer.selected.toOuterRealization.snd
  let := outerRealization.fieldK
  let := outerRealization.fieldF
  let := outerRealization.algebraKF
  let := outerRealization.fintypeK
  let := outerRealization.fintypeF
  let := outerRealization.decEqF
  let balanceOuter : ℝ := externals.outer.balancedData.regime.balanceConstant
  have houter :
      (section96RunOuterProducer_balanced family externals.outer.selected
        externals.outer.balancedData).algorithm.soundnessConstant ≤
          section10BalancedSoundnessConstant balanceOuter + 5 := by
    dsimp [section96RunOuterProducer_balanced, balanceOuter]
    exact lemma91_outerRMRR_construction_for_balanced_soundnessConstant_le family
      externals.outer.selected.toOuterRealization.fst
      externals.outer.selected.toOuterRealization.snd
      externals.outer.balancedData
  change
    (2 * (section96RunInnerProducer family externals.outer.selected
        externals.outer.ldDataInner).algorithm.soundnessConstant + 2) +
      2 * (section96RunOuterProducer_balanced family externals.outer.selected
        externals.outer.balancedData).algorithm.soundnessConstant ≤
      (2 * (externals.outer.ldDataInner.soundnessConstant + 5) + 2) +
        2 * (section10BalancedSoundnessConstant balanceOuter + 5)
  linarith

set_option maxHeartbeats 1000000 in
/-- **The list-size exponent of the balanced §9.5 outer output is `510`.** The §9.3 composition
data copy `listMax_polynomial` from `lemma161ListMax_polynomial_of` (which sets
`exponent := 510`, for `b₁ = 2`, `b₂ = 15` and `l_max,out(δ) = 2/δ^15`), so the exponent holds by
`rfl`. -/
theorem outer_listMax_exponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95Section96Externals_balanced family input) :
    (lemma95_outerOutput_balanced family input externals).listMax_polynomial.exponent = 510 :=
  rfl

/-- The balanced §9.5 outer output's list-size constant is `4 * 8^15`, from
`lemma161ListMax_polynomial_of` (which sets `constant := 4 * 8 ^ (15:ℕ)`). -/
theorem outer_listMax_constant_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95Section96Externals_balanced family input) :
    (lemma95_outerOutput_balanced family input externals).listMax_polynomial.constant
      = 4 * 8 ^ (15 : ℕ) :=
  rfl


end

end
end PCP.MRTwoQuery
