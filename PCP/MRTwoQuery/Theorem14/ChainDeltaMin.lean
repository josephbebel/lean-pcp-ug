import PCP.MRTwoQuery.Theorem14.DeltaBudgets

/-!
# Theorem 14: the bound `δ_min ≤ ε`

This file proves `theorem14_producer_deltaMin_le`: the edge-reading algorithm output by the
balanced Lemma 9.5 construction of Moshkovitz–Raz (MR), *Two Query PCP with Sub-Constant
Error*, run at a parameter set chosen by the §9.6 grid selector, has `δ_min ≤ ε`.
`theorem14InstanceData_of_chain` passes this bound to Corollary 17
(`edgeReadingConstruction_to_binary_with_deltaMin_and_polynomialListMax`).

`δ_min` of the composed algorithm is the §18 composed maximum `lemma181CompositionDeltaMin` of six
terms (code-small, inner-threshold, raw inner, raw outer, field-distance, alphabet).
`lemma181CompositionDeltaMin_le_of_terms_outerScaled` reduces the bound to one estimate per term,
and each term's `FinalRMHadDeltaBoundWitness` bound is shown to be at most `ε / constant` using one
of the field, subfield, prime or `Δ` budget hypotheses.

Besides `1 ≤ k` and `0 < ε`, the theorem assumes only the Lemma 9.5 external ingredients and the
budget hypotheses of its statement; it has no lower bound on `ε` and no parameter range. The
low-error regime of Theorem 5 therefore uses it unchanged: that regime affects only the size
bounds, not `δ_min`.
-/

noncomputable section
open scoped BigOperators

namespace PCP.MRTwoQuery
section

/-- The balanced Lemma 9.5 external ingredients at a §9.6-selected parameter set `sel`, built
from the balanced outer data, the inner low-degree data and the arity budget.  It is a named
definition so that `externals95.section96.outer.selected` reduces to `sel`, which the term-wise
`δ_min` bounds in `theorem14_producer_deltaMin_le` use. -/
def theorem14Externals95
    (family : BipartiteExpanderFamily) {α ε : ℝ} {n k N : ℕ}
    (sel : Section96SelectedParametersFor family.toRightDegreeReductionProfile α n k N ε)
    (hdec : sel.selected.source.encodingDegree *
        lemma93PolyQ k (Nat.clog 2 (sel.selected.source.encodingDegree + 2))
          sel.selected.Delta ≤ sel.selected.source.decodingDegree)
    (hsub : SubpowerLogProductWitness
        sel.selected.source.dimension k sel.selected.source.encodingDegree)
    (hFregF : 1048576 * sel.selected.source.dimension * sel.selected.source.decodingDegree ≤
      sel.selected.source.fieldCard)
    (hMDF : sel.selected.source.fieldCard ^ 2 <
      8 * (sel.selected.fieldPrime ^ sel.selected.subfieldDegree) *
        sel.selected.source.decodingDegree ^ 2)
    (hNsel : 0 < (lemma91ToLemma82Input sel.selected.toOuterRealization.fst).tupleCount)
    (hFregInner :
      1048576 * sel.selected.toInnerRealization.fst.source.dimension *
          sel.selected.toInnerRealization.fst.source.decodingDegree ≤
        sel.selected.source.fieldCard)
    (hp65 : 65 ≤ sel.selected.fieldPrime)
    (hdistance : 16 * sel.selected.source.decodingDegree + 1 ≤ sel.selected.source.fieldCard)
    (hadArity :
      family.toRightDegreeReductionProfile.T sel.selected.Delta ^ (4 : ℕ) * k + 5 ≤
        ((k + family.toRightDegreeReductionProfile.T sel.selected.Delta + 1) *
            section96GridInnerDim k sel.selected.source.encodingDegree + 1) ^ (4 : ℕ))
    :
    Lemma95R2Externals_balanced family (lemma95R2Input_of_selected family sel hdec hsub) :=
  lemma95R2Externals_balanced_of family sel hdec hsub
    (theorem14BalancedData family sel hFregF hMDF hNsel)
    (theorem14LdDataInner family sel hFregInner) hp65 hdistance
    (theorem14_hadArity_of_budget family sel hdec hsub hdistance
      (theorem14BalancedData family sel hFregF hMDF hNsel)
      (theorem14LdDataInner family sel hFregInner) hadArity)

set_option maxHeartbeats 2000000 in
/-- The algorithm output by the balanced Lemma 9.5 construction at a §9.6-selected parameter set
has `δ_min ≤ ε`, provided `1 ≤ k`, `0 < ε` and the stated `Δ`, subfield, field and prime
budgets hold.  This is the `δ_min` hypothesis of Corollary 17. -/
theorem theorem14_producer_deltaMin_le
    (family : BipartiteExpanderFamily) {α ε : ℝ} {n k N gridDim : ℕ}
    (sel : Section96SelectedParametersFor family.toRightDegreeReductionProfile α n k N ε)
    (hdec : sel.selected.source.encodingDegree *
        lemma93PolyQ k (Nat.clog 2 (sel.selected.source.encodingDegree + 2))
          sel.selected.Delta ≤ sel.selected.source.decodingDegree)
    (hsub : SubpowerLogProductWitness
        sel.selected.source.dimension k sel.selected.source.encodingDegree)
    (hFregF : 1048576 * sel.selected.source.dimension * sel.selected.source.decodingDegree ≤
      sel.selected.source.fieldCard)
    (hMDF : sel.selected.source.fieldCard ^ 2 <
      8 * (sel.selected.fieldPrime ^ sel.selected.subfieldDegree) *
        sel.selected.source.decodingDegree ^ 2)
    (hNsel : 0 < (lemma91ToLemma82Input sel.selected.toOuterRealization.fst).tupleCount)
    (hFregInner :
      1048576 * sel.selected.toInnerRealization.fst.source.dimension *
          sel.selected.toInnerRealization.fst.source.decodingDegree ≤
        sel.selected.source.fieldCard)
    (hp65 : 65 ≤ sel.selected.fieldPrime)
    (hdistance : 16 * sel.selected.source.decodingDegree + 1 ≤ sel.selected.source.fieldCard)
    (hadArity :
      family.toRightDegreeReductionProfile.T sel.selected.Delta ^ (4 : ℕ) * k + 5 ≤
        ((k + family.toRightDegreeReductionProfile.T sel.selected.Delta + 1) *
            section96GridInnerDim k sel.selected.source.encodingDegree + 1) ^ (4 : ℕ))
    (hk1 : 1 ≤ k) (hε0 : 0 < ε)
    (hdimEq : sel.selected.source.dimension = gridDim) (hgridDimPos : 0 < gridDim)
    (hDeltaCodeBudget :
      theorem14ReciprocalCodeBudgetMin ε ≤ sel.selected.Delta)
    (hDeltaInnerBudget :
      theorem14RealRpowBudgetMin ε (theorem14InnerConstT14 family) (theorem14InnerDeltaExponentT14 family) ≤
      sel.selected.Delta)
    (hDeltaOuterRMRRScaledBudget :
      theorem14RealRpowBudgetMin (theorem14OuterScaledErrorT14 ε) (theorem14OuterRMRRRpowConstT14 family)
      (theorem14OuterRMRRDeltaExponentT14 family) ≤
      sel.selected.Delta)
    (hDeltaOuterAbsorptionScaledBudget :
      theorem14RealRpowBudgetMin (theorem14OuterScaledAbsorptionErrorT14 ε) (theorem14OuterAbsorptionRMRRConstT14 family)
      (theorem14OuterAbsorptionDeltaExponentT14 family) ≤
      sel.selected.Delta)
    (hSubfieldCodeBudget :
      theorem14ReciprocalCodeBudgetMin ε ≤
      sel.selected.fieldPrime ^ sel.selected.subfieldDegree)
    (hSubfieldInnerBudget :
      theorem14RealRpowBudgetMin ε (theorem14InnerConstT14 family) 1 ≤
      sel.selected.fieldPrime ^ sel.selected.subfieldDegree)
    (hSubfieldOuterAbsorptionScaledBudget :
      theorem14ScaledFieldRealRpowBudgetMin (theorem14OuterScaledAbsorptionErrorT14 ε)
      (theorem14OuterAbsorptionDimensionConstT14 family) theorem14OuterAbsorptionSubfieldExponentT14
      (gridDim ^ (10 : ℕ)) ≤
      sel.selected.fieldPrime ^ sel.selected.subfieldDegree)
    (hFieldBudget :
      theorem14FieldBudgetMin ε sel.selected.source.decodingDegree ≤
      sel.selected.source.fieldCard)
    (hCodeFieldBudget :
      theorem14FieldCodeBudgetMin ε
      (sel.selected.source.decodingDegree * k * sel.selected.Delta) ≤
      sel.selected.source.fieldCard)
    (hInnerFieldBudget :
      theorem14ScaledFieldRealRpowBudgetMin ε (theorem14InnerConstT14 family) 1
      (sel.selected.source.decodingDegree * k * sel.selected.Delta) ≤
      sel.selected.source.fieldCard)
    (hOuterDistanceScaledFieldBudget :
      theorem14ScaledFieldRealRpowBudgetMin (theorem14OuterScaledErrorT14 ε) 4 theorem14OuterDistanceExponentT14
      sel.selected.source.decodingDegree ≤
      sel.selected.source.fieldCard)
    (hOuterRMRRScaledFieldBudget :
      theorem14ScaledFieldRealRpowBudgetMin (theorem14OuterScaledErrorT14 ε) (theorem14OuterRMRRRpowConstT14 family)
      theorem14OuterRMRRFieldExponentT14
      (sel.selected.source.decodingDegree *
      (k + family.toRightDegreeReductionProfile.T sel.selected.Delta)) ≤
      sel.selected.source.fieldCard)
    (hOuterRMRRDimensionSubfieldScaledBudget :
      theorem14ScaledFieldRealRpowBudgetMin (theorem14OuterScaledErrorT14 ε) (theorem14OuterRMRRDimensionConstT14 family)
      theorem14OuterRMRRDimensionSubfieldExponentT14
      ((sel.selected.source.decodingDegree /
      ((k + 1) * sel.selected.source.encodingDegree)) ^ (10 : ℕ)) ≤
      sel.selected.source.fieldCard)
    (hOuterRMRRDimensionDecodingScaledBudget :
      theorem14ScaledFieldRealRpowBudgetMin (theorem14OuterScaledErrorT14 ε) (theorem14OuterRMRRDimensionConstT14 family)
      theorem14OuterRMRRDimensionDecodingExponentT14
      ((sel.selected.source.decodingDegree /
      ((k + 1) * sel.selected.source.encodingDegree)) ^ (6 : ℕ)) ≤
      sel.selected.source.fieldCard)
    (hOuterAbsorptionScaledFieldBudget :
      theorem14ScaledFieldRealRpowBudgetMin (theorem14OuterScaledAbsorptionErrorT14 ε)
      (theorem14OuterAbsorptionRMRRConstT14 family) theorem14OuterAbsorptionFieldExponentT14
      (sel.selected.source.decodingDegree * k) ≤
      sel.selected.source.fieldCard)
    (hOuterAbsorptionDimensionDecodingScaledBudget :
      theorem14ScaledFieldRealRpowBudgetMin (theorem14OuterScaledAbsorptionErrorT14 ε)
      (theorem14OuterAbsorptionDimensionConstT14 family) theorem14OuterAbsorptionDecodingExponentT14
      (sel.selected.source.dimension ^ (5 : ℕ) *
      sel.selected.source.decodingDegree) ≤
      sel.selected.source.fieldCard)
    (hpPrimeBudget :
      theorem14PrimeBudgetMin ε ≤ sel.selected.fieldPrime)
    (hpPrimeCodeBudget :
      theorem14PrimeCodeBudgetMin ε ≤ sel.selected.fieldPrime)
    (hpPrimeInnerBudget :
      (theorem14PInnerBudgetT14 family ε) ≤ sel.selected.fieldPrime) :
    (lemma95_output_of_producerData family (lemma95R2Input_of_selected family sel hdec hsub)
        (lemma95_r2ProducerData_balanced_def family
          (lemma95R2Input_of_selected family sel hdec hsub)
          (theorem14Externals95 family sel hdec hsub hFregF hMDF hNsel hFregInner hp65
            hdistance hadArity))).algorithm.quality.deltaMin ≤ ε := by
  let input95 := lemma95R2Input_of_selected family sel hdec hsub
  let externals95 : Lemma95R2Externals_balanced family input95 :=
    theorem14Externals95 family sel hdec hsub hFregF hMDF hNsel hFregInner hp65 hdistance hadArity
  let pd := lemma95_r2ProducerData_balanced_def family input95 externals95
  let out95 := lemma95_output_of_producerData family input95 pd
  show out95.algorithm.quality.deltaMin ≤ ε
  let innerConstT14 : ℝ := theorem14InnerConstT14 family
  let innerLExponentT14 : ℝ := theorem14InnerLExponentT14
  let innerDeltaExponentT14 : ℝ := theorem14InnerDeltaExponentT14 family
  let outerDistanceExponentT14 : ℝ := theorem14OuterDistanceExponentT14
  let outerRMRRConstT14 : ℝ := theorem14OuterRMRRConstT14 family
  let outerRMRRRpowConstT14 : ℝ := theorem14OuterRMRRRpowConstT14 family
  let outerRMRRFieldExponentT14 : ℝ := theorem14OuterRMRRFieldExponentT14
  let outerRMRRDeltaExponentT14 : ℝ := theorem14OuterRMRRDeltaExponentT14 family
  let outerRMRRDimensionSubfieldExponentT14 : ℝ := theorem14OuterRMRRDimensionSubfieldExponentT14
  let outerRMRRDimensionDecodingExponentT14 : ℝ := theorem14OuterRMRRDimensionDecodingExponentT14
  let outerRMRRDimensionConstT14 : ℝ := theorem14OuterRMRRDimensionConstT14 family
  let outerAbsorptionExponentT14 : ℝ := theorem14OuterAbsorptionExponentT14
  let outerAbsorptionScaleT14 : ℝ := theorem14OuterAbsorptionScaleT14
  let outerAbsorptionErrorT14 : ℝ := theorem14OuterAbsorptionErrorT14 ε
  let outerTargetScaleT14 : ℝ := theorem14OuterTargetScaleT14
  let outerScaledErrorT14 : ℝ := theorem14OuterScaledErrorT14 ε
  let outerScaledAbsorptionErrorT14 : ℝ := theorem14OuterScaledAbsorptionErrorT14 ε
  let outerAbsorptionRMRRConstT14 : ℝ := theorem14OuterAbsorptionRMRRConstT14 family
  let outerAbsorptionDimensionConstT14 : ℝ := theorem14OuterAbsorptionDimensionConstT14 family
  let outerAbsorptionFieldExponentT14 : ℝ := theorem14OuterAbsorptionFieldExponentT14
  let outerAbsorptionSubfieldExponentT14 : ℝ := theorem14OuterAbsorptionSubfieldExponentT14
  let outerAbsorptionDecodingExponentT14 : ℝ := theorem14OuterAbsorptionDecodingExponentT14
  let outerAbsorptionDeltaExponentT14 : ℝ := theorem14OuterAbsorptionDeltaExponentT14 family
  let pInnerBudgetT14 : ℕ := theorem14PInnerBudgetT14 family ε
  -- `lemma95_output_algorithm_deltaMin_eq` rewrites the algorithm's `δ_min` as the exact §18
  -- composed maximum, and each of its six terms is bounded against `ε` separately, with its own
  -- scale.  A single uniform exponent cap on the `FinalRMHadDeltaBoundWitness` would not
  -- suffice: its fourth error term has the form `A + B·Δ^(-a)` with
  -- `a = (1-α)/(4·787)`, where `A` contains a positive power of the source dimension `m`, so no
  -- choice of the Δ floor makes it `≤ ε`.
  have hdelta :
      out95.algorithm.quality.deltaMin =
        lemma181CompositionDeltaMin pd.composition.toLemma181Input
          (lemma181ExplicitExponent pd.composition.toLemma181Input) :=
    lemma95_output_algorithm_deltaMin_eq family input95 pd
  rw [hdelta]
  have hInnerConstPos : 0 < innerConstT14 := by
    dsimp [innerConstT14, theorem14InnerConstT14]
    exact theorem14InnerAbsorptionConstant_pos _
  have hInnerLExponentPos : 0 < innerLExponentT14 := by
    dsimp [innerLExponentT14, theorem14InnerLExponentT14]
    norm_num
  have hInnerDeltaExponentPos : 0 < innerDeltaExponentT14 := by
    dsimp [innerDeltaExponentT14, theorem14InnerDeltaExponentT14, theorem14InnerDeltaExponent]
    have hαpos : 0 < 1 - family.alpha := by
      linarith [family.alpha_lt_one]
    positivity
  have hcT14 :
      lemma181ExplicitExponent pd.composition.toLemma181Input = 1 / 787 :=
    pd_c_eq family input95 externals95
  have hcT14Pos : 0 < lemma181ExplicitExponent pd.composition.toLemma181Input := by
    rw [hcT14]
    norm_num
  have hOuterTargetScaleLe :
      lemma181TargetThresholdScale pd.composition.toLemma181Input ≤
        (theorem14OuterTargetScaleConstant : ℝ) := by
    have hEq :
        lemma181TargetThresholdScale pd.composition.toLemma181Input =
          (theorem14OuterTargetScaleConstant : ℝ) := by
      simpa [pd] using pd_outerTargetScale_eq family input95 externals95
    exact hEq.le
  have hOuterSmallScaleLe :
      pd.composition.toLemma181Input.inner_list_polynomial.constant *
          Real.rpow (pd.composition.toLemma181Input.inner_list_polynomial.constant + 2)
            pd.composition.toLemma181Input.inner_list_polynomial.exponent + 2 ≤
        (theorem14OuterTargetScaleConstant : ℝ) := by
    have hEq :
        pd.composition.toLemma181Input.inner_list_polynomial.constant *
            Real.rpow (pd.composition.toLemma181Input.inner_list_polynomial.constant + 2)
              pd.composition.toLemma181Input.inner_list_polynomial.exponent + 2 =
          (theorem14OuterSmallScaleConstant : ℝ) := by
      simpa [pd] using pd_outerSmallScale_eq family input95 externals95
    rw [hEq]
    norm_num [theorem14OuterSmallScaleConstant, theorem14OuterTargetScaleConstant]
  refine lemma181CompositionDeltaMin_le_of_terms_outerScaled
    (input := pd.composition.toLemma181Input)
    (c := lemma181ExplicitExponent pd.composition.toLemma181Input)
    (ε := ε)
    (T := (theorem14OuterTargetScaleConstant : ℝ))
    hε0 hcT14Pos
    (by norm_num [theorem14OuterTargetScaleConstant])
    ?hCode ?hInnerSmall ?hInner ?hOuter ?hField ?hSubfield
  · -- Code-small (distance) term.  The concrete §18 code-small witness has constant at most
    -- `theorem14CodeAbsorptionConstant`, and the budgets make each code-small term at
    -- most `ε / theorem14CodeAbsorptionConstant`.
    let wCode := pd.innerCodeSmallFinalWitness_fromLemma93TargetBound
    have hc :
        lemma181ExplicitExponent pd.composition.toLemma181Input = 1 / 787 :=
      pd_c_eq family input95 externals95
    have hwSubL : wCode.subfieldLExponent = (1 : ℝ) / 787 := by
      simp [wCode, hc]
    have hwField : wCode.fieldExponent = (1 : ℝ) / 787 := by
      simp [wCode, hc]
    have hwK : wCode.subfieldKExponent = 1 := by
      simp [wCode]
    have hwDelta : wCode.deltaExponent = 1 := by
      simp [wCode]
    have hwDimF : wCode.dimensionExponentF = 0 := by
      simp [wCode]
    have hwDimK : wCode.dimensionExponentK = 0 := by
      simp [wCode]
    have hC : wCode.constant ≤ theorem14CodeAbsorptionConstant := by
      simpa [wCode, pd] using
        theorem14_innerCodeSmall_constant_le family input95 externals95
    have hscale :
        ε / theorem14CodeAbsorptionConstant ≤ ε / wCode.constant := by
      exact div_le_div_of_nonneg_left (le_of_lt hε0) wCode.constant_pos hC
    have hpCodeSel :
        theorem14PrimeCodeBudgetMin ε ≤ sel.selected.fieldPrime := by
      exact hpPrimeCodeBudget
    have hDeltaBudgetSel :
        theorem14ReciprocalCodeBudgetMin ε ≤ sel.selected.Delta := by
      exact hDeltaCodeBudget
    have hSubfieldBudgetSel :
        theorem14ReciprocalCodeBudgetMin ε ≤
          sel.selected.fieldPrime ^ sel.selected.subfieldDegree := by
      exact hSubfieldCodeBudget
    have hCodeFieldBudgetSel :
        theorem14FieldCodeBudgetMin ε
            (sel.selected.source.decodingDegree * k * sel.selected.Delta) ≤
          sel.selected.source.fieldCard := by
      exact hCodeFieldBudget
    have hnumCode :
        0 < sel.selected.source.decodingDegree * k * sel.selected.Delta := by
      exact Nat.mul_pos
        (Nat.mul_pos
          (lt_of_lt_of_le sel.selected.source.encodingDegree_pos
            sel.selected.source.encodingDegree_le_decodingDegree)
          (lt_of_lt_of_le Nat.zero_lt_one hk1))
        sel.selected.Delta_pos
    have hfieldCodeTerm :
        Real.rpow
            (((input95.input.source.rm.decodingDegree * input95.input.tupleArity *
              input95.input.Delta : ℕ) : ℝ) /
              (input95.input.source.rm.fieldCard : ℝ))
            ((1 : ℝ) / 787) ≤ ε / theorem14CodeAbsorptionConstant := by
      change Real.rpow
          (((sel.selected.source.decodingDegree * k * sel.selected.Delta : ℕ) : ℝ) /
            (sel.selected.source.fieldCard : ℝ))
          ((1 : ℝ) / 787) ≤ ε / theorem14CodeAbsorptionConstant
      exact theorem14_fieldCodeBudget_rpow_le hε0 hnumCode hCodeFieldBudgetSel
    have hInputK_eq :
        input95.input.subfieldKCard =
          sel.selected.fieldPrime ^ sel.selected.subfieldDegree := by
      dsimp [input95, lemma95R2Input_of_selected]
    have hKTerm :
        (1 : ℝ) / (input95.input.subfieldKCard : ℝ) ≤
          ε / theorem14CodeAbsorptionConstant := by
      rw [hInputK_eq]
      exact theorem14_reciprocalCodeBudget_le hε0 hSubfieldBudgetSel
    have hDeltaTerm :
        (1 : ℝ) / (input95.input.Delta : ℝ) ≤
          ε / theorem14CodeAbsorptionConstant := by
      change (1 : ℝ) / (sel.selected.Delta : ℝ) ≤
        ε / theorem14CodeAbsorptionConstant
      exact theorem14_reciprocalCodeBudget_le hε0 hDeltaBudgetSel
    refine finalRMHadDeltaBound_le_of_terms wCode hε0 ?_ ?_ ?_ ?_
    · rw [hwSubL]
      refine le_trans ?_ hscale
      change Real.rpow ((1 : ℝ) / (sel.selected.fieldPrime : ℝ))
        ((1 : ℝ) / 787) ≤ ε / theorem14CodeAbsorptionConstant
      exact theorem14_primeCodeBudget_rpow_le hε0 hpCodeSel
    · rw [hwDimF, hwField]
      refine le_trans ?_ hscale
      have hdim0 :
          Real.rpow (input95.input.source.rm.dimension : ℝ) (0 : ℝ) = 1 := by
        simp
      rw [hdim0, one_mul]
      exact hfieldCodeTerm
    · rw [hwDimK, hwK]
      refine le_trans ?_ hscale
      have hdim0 :
          Real.rpow (input95.input.source.rm.dimension : ℝ) (0 : ℝ) = 1 := by
        simp
      have hKone :
          Real.rpow ((1 : ℝ) / (input95.input.subfieldKCard : ℝ)) (1 : ℝ) =
            (1 : ℝ) / (input95.input.subfieldKCard : ℝ) := by
        simp
      rw [hdim0, hKone, one_mul]
      exact hKTerm
    · rw [hwDelta]
      refine le_trans ?_ hscale
      simpa [Real.rpow_one] using hDeltaTerm
  · -- Inner-threshold term: the direct §9.4 `δ_min,in` bound, with the §18 inner-list
    -- scale absorbed into the constant `theorem14InnerConstT14 family`.
    let wInner := Lemma95R2ProducerData.innerSmallFinalWitness pd
    have hc :
        lemma181ExplicitExponent pd.composition.toLemma181Input = 1 / 787 :=
      pd_c_eq family input95 externals95
    have hsub :
        pd.innerOutput.deltaMin_bound.subfieldExponent = (1 : ℝ) / 12 :=
      pd_innerOutput_deltaMin_subfieldExponent_eq family input95 externals95
    have hdeg :
        pd.innerOutput.deltaMin_bound.degreeExponent =
          1 - family.toRightDegreeReductionProfile.alpha :=
      pd_innerOutput_deltaMin_degreeExponent_eq family input95 externals95
    have hwSubL : wInner.subfieldLExponent = innerLExponentT14 := by
      change pd.innerOutput.deltaMin_bound.subfieldExponent *
          lemma181ExplicitExponent pd.composition.toLemma181Input = innerLExponentT14
      rw [hsub, hc]
      rfl
    have hwField : wInner.fieldExponent = 1 := by
      simp [wInner]
    have hwK : wInner.subfieldKExponent = 1 := by
      simp [wInner]
    have hwDelta : wInner.deltaExponent = innerDeltaExponentT14 := by
      change pd.innerOutput.deltaMin_bound.degreeExponent *
          lemma181ExplicitExponent pd.composition.toLemma181Input = innerDeltaExponentT14
      rw [hdeg, hc]
      rfl
    have hwDimF : wInner.dimensionExponentF = 0 := by
      simp [wInner]
    have hwDimK : wInner.dimensionExponentK = 0 := by
      simp [wInner]
    have hC : wInner.constant ≤ innerConstT14 := by
      dsimp [wInner, innerConstT14, theorem14InnerConstT14]
      exact theorem14_innerSmall_constant_le family input95 externals95
    have hscale : ε / innerConstT14 ≤ ε / wInner.constant := by
      exact div_le_div_of_nonneg_left (le_of_lt hε0) wInner.constant_pos hC
    have hpInnerSel :
        pInnerBudgetT14 ≤ sel.selected.fieldPrime := by
      exact hpPrimeInnerBudget
    have hDeltaInnerSel :
        theorem14RealRpowBudgetMin ε innerConstT14 innerDeltaExponentT14 ≤
          sel.selected.Delta := by
      exact hDeltaInnerBudget
    have hSubfieldInnerSel :
        theorem14RealRpowBudgetMin ε innerConstT14 1 ≤
          sel.selected.fieldPrime ^ sel.selected.subfieldDegree := by
      exact hSubfieldInnerBudget
    have hInnerFieldSel :
        theorem14ScaledFieldRealRpowBudgetMin ε innerConstT14 1
            (sel.selected.source.decodingDegree * k * sel.selected.Delta) ≤
          sel.selected.source.fieldCard := by
      exact hInnerFieldBudget
    have hnumInner :
        0 < sel.selected.source.decodingDegree * k * sel.selected.Delta := by
      exact Nat.mul_pos
        (Nat.mul_pos
          (lt_of_lt_of_le sel.selected.source.encodingDegree_pos
            sel.selected.source.encodingDegree_le_decodingDegree)
          (lt_of_lt_of_le Nat.zero_lt_one hk1))
        sel.selected.Delta_pos
    have hfieldInnerTerm :
        Real.rpow
            (((input95.input.source.rm.decodingDegree * input95.input.tupleArity *
              input95.input.Delta : ℕ) : ℝ) /
              (input95.input.source.rm.fieldCard : ℝ))
            (1 : ℝ) ≤ ε / innerConstT14 := by
      change Real.rpow
          (((sel.selected.source.decodingDegree * k * sel.selected.Delta : ℕ) : ℝ) /
            (sel.selected.source.fieldCard : ℝ))
          (1 : ℝ) ≤ ε / innerConstT14
      exact theorem14_scaledFieldRealBudget_rpow_le hε0 hInnerConstPos
        (by norm_num) hnumInner hInnerFieldSel
    have hInputK_eq :
        input95.input.subfieldKCard =
          sel.selected.fieldPrime ^ sel.selected.subfieldDegree := by
      dsimp [input95, lemma95R2Input_of_selected]
    have hKTerm :
        Real.rpow ((1 : ℝ) / (input95.input.subfieldKCard : ℝ)) (1 : ℝ) ≤
          ε / innerConstT14 := by
      rw [hInputK_eq]
      exact theorem14_realReciprocalBudget_rpow_le hε0 hInnerConstPos
        (by norm_num) hSubfieldInnerSel
    refine finalRMHadDeltaBound_le_of_terms wInner hε0 ?_ ?_ ?_ ?_
    · rw [hwSubL]
      refine le_trans ?_ hscale
      change Real.rpow ((1 : ℝ) / (sel.selected.fieldPrime : ℝ))
        innerLExponentT14 ≤ ε / innerConstT14
      exact theorem14_realReciprocalBudget_rpow_le hε0 hInnerConstPos
        hInnerLExponentPos hpInnerSel
    · rw [hwDimF, hwField]
      refine le_trans ?_ hscale
      have hdim0 :
          Real.rpow (input95.input.source.rm.dimension : ℝ) (0 : ℝ) = 1 := by
        simp
      rw [hdim0, one_mul]
      exact hfieldInnerTerm
    · rw [hwDimK, hwK]
      refine le_trans ?_ hscale
      have hdim0 :
          Real.rpow (input95.input.source.rm.dimension : ℝ) (0 : ℝ) = 1 := by
        simp
      rw [hdim0, one_mul]
      exact hKTerm
    · rw [hwDelta]
      refine le_trans ?_ hscale
      change Real.rpow ((1 : ℝ) / (sel.selected.Delta : ℝ))
        innerDeltaExponentT14 ≤ ε / innerConstT14
      exact theorem14_realReciprocalBudget_rpow_le hε0 hInnerConstPos
        hInnerDeltaExponentPos hDeltaInnerSel
  · -- Raw inner term: the same direct §9.4 `δ_min,in` bound without the inner-list
    -- threshold scale.
    let wInner := Lemma95R2ProducerData.innerDeltaMinRpowFinalWitness pd
    have hc :
        lemma181ExplicitExponent pd.composition.toLemma181Input = 1 / 787 :=
      pd_c_eq family input95 externals95
    have hsub :
        pd.innerOutput.deltaMin_bound.subfieldExponent = (1 : ℝ) / 12 :=
      pd_innerOutput_deltaMin_subfieldExponent_eq family input95 externals95
    have hdeg :
        pd.innerOutput.deltaMin_bound.degreeExponent =
          1 - family.toRightDegreeReductionProfile.alpha :=
      pd_innerOutput_deltaMin_degreeExponent_eq family input95 externals95
    have hwSubL : wInner.subfieldLExponent = innerLExponentT14 := by
      change pd.innerOutput.deltaMin_bound.subfieldExponent *
          lemma181ExplicitExponent pd.composition.toLemma181Input = innerLExponentT14
      rw [hsub, hc]
      rfl
    have hwField : wInner.fieldExponent = 1 := by
      simp [wInner]
    have hwK : wInner.subfieldKExponent = 1 := by
      simp [wInner]
    have hwDelta : wInner.deltaExponent = innerDeltaExponentT14 := by
      change pd.innerOutput.deltaMin_bound.degreeExponent *
          lemma181ExplicitExponent pd.composition.toLemma181Input = innerDeltaExponentT14
      rw [hdeg, hc]
      rfl
    have hwDimF : wInner.dimensionExponentF = 0 := by
      simp [wInner]
    have hwDimK : wInner.dimensionExponentK = 0 := by
      simp [wInner]
    have hC : wInner.constant ≤ innerConstT14 := by
      dsimp [wInner, innerConstT14, theorem14InnerConstT14]
      exact theorem14_innerDeltaMinRpow_constant_le family input95 externals95
    have hscale : ε / innerConstT14 ≤ ε / wInner.constant := by
      exact div_le_div_of_nonneg_left (le_of_lt hε0) wInner.constant_pos hC
    have hpInnerSel :
        pInnerBudgetT14 ≤ sel.selected.fieldPrime := by
      exact hpPrimeInnerBudget
    have hDeltaInnerSel :
        theorem14RealRpowBudgetMin ε innerConstT14 innerDeltaExponentT14 ≤
          sel.selected.Delta := by
      exact hDeltaInnerBudget
    have hSubfieldInnerSel :
        theorem14RealRpowBudgetMin ε innerConstT14 1 ≤
          sel.selected.fieldPrime ^ sel.selected.subfieldDegree := by
      exact hSubfieldInnerBudget
    have hInnerFieldSel :
        theorem14ScaledFieldRealRpowBudgetMin ε innerConstT14 1
            (sel.selected.source.decodingDegree * k * sel.selected.Delta) ≤
          sel.selected.source.fieldCard := by
      exact hInnerFieldBudget
    have hnumInner :
        0 < sel.selected.source.decodingDegree * k * sel.selected.Delta := by
      exact Nat.mul_pos
        (Nat.mul_pos
          (lt_of_lt_of_le sel.selected.source.encodingDegree_pos
            sel.selected.source.encodingDegree_le_decodingDegree)
          (lt_of_lt_of_le Nat.zero_lt_one hk1))
        sel.selected.Delta_pos
    have hfieldInnerTerm :
        Real.rpow
            (((input95.input.source.rm.decodingDegree * input95.input.tupleArity *
              input95.input.Delta : ℕ) : ℝ) /
              (input95.input.source.rm.fieldCard : ℝ))
            (1 : ℝ) ≤ ε / innerConstT14 := by
      change Real.rpow
          (((sel.selected.source.decodingDegree * k * sel.selected.Delta : ℕ) : ℝ) /
            (sel.selected.source.fieldCard : ℝ))
          (1 : ℝ) ≤ ε / innerConstT14
      exact theorem14_scaledFieldRealBudget_rpow_le hε0 hInnerConstPos
        (by norm_num) hnumInner hInnerFieldSel
    have hInputK_eq :
        input95.input.subfieldKCard =
          sel.selected.fieldPrime ^ sel.selected.subfieldDegree := by
      dsimp [input95, lemma95R2Input_of_selected]
    have hKTerm :
        Real.rpow ((1 : ℝ) / (input95.input.subfieldKCard : ℝ)) (1 : ℝ) ≤
          ε / innerConstT14 := by
      rw [hInputK_eq]
      exact theorem14_realReciprocalBudget_rpow_le hε0 hInnerConstPos
        (by norm_num) hSubfieldInnerSel
    refine finalRMHadDeltaBound_le_of_terms wInner hε0 ?_ ?_ ?_ ?_
    · rw [hwSubL]
      refine le_trans ?_ hscale
      change Real.rpow ((1 : ℝ) / (sel.selected.fieldPrime : ℝ))
        innerLExponentT14 ≤ ε / innerConstT14
      exact theorem14_realReciprocalBudget_rpow_le hε0 hInnerConstPos
        hInnerLExponentPos hpInnerSel
    · rw [hwDimF, hwField]
      refine le_trans ?_ hscale
      have hdim0 :
          Real.rpow (input95.input.source.rm.dimension : ℝ) (0 : ℝ) = 1 := by
        simp
      rw [hdim0, one_mul]
      exact hfieldInnerTerm
    · rw [hwDimK, hwK]
      refine le_trans ?_ hscale
      have hdim0 :
          Real.rpow (input95.input.source.rm.dimension : ℝ) (0 : ℝ) = 1 := by
        simp
      rw [hdim0, one_mul]
      exact hKTerm
    · rw [hwDelta]
      refine le_trans ?_ hscale
      change Real.rpow ((1 : ℝ) / (sel.selected.Delta : ℝ))
        innerDeltaExponentT14 ≤ ε / innerConstT14
      exact theorem14_realReciprocalBudget_rpow_le hε0 hInnerConstPos
        hInnerDeltaExponentPos hDeltaInnerSel
  · -- Raw outer term.  The balanced §9.3 output exposes the exact §16 `lemma161DeltaMin`,
    -- whose three terms (inner §9.2, outer absorption, field distance) are bounded
    -- separately by their budgets.
    have hOuterDelta_eq :
        pd.composition.toLemma181Input.outer.quality.deltaMin =
          lemma161DeltaMin (2 : ℝ) (15 : ℝ)
            (section96RunOuterProducer_balanced family
              externals95.section96.outer.selected
              externals95.section96.outer.balancedData).algorithm.quality.deltaMin
            (section96RunInnerProducer family
              externals95.section96.outer.selected
              externals95.section96.outer.ldDataInner).algorithm.quality.deltaMin
            (section96RunOuterProducer_balanced family
              externals95.section96.outer.selected
              externals95.section96.outer.balancedData).algorithm.target.decodingDegree
            (section96RunOuterProducer_balanced family
              externals95.section96.outer.selected
              externals95.section96.outer.balancedData).algorithm.target.fieldCard := by
      change pd.composition.outer.quality.deltaMin = _
      rw [pd.composition_outer_eq]
      rw [lemma95_r2ProducerData_balanced_def_outerOutput family input95 externals95]
      exact lemma95_outerOutput_balanced_algorithm_deltaMin_eq family input95
        externals95.section96
    rw [hOuterDelta_eq]
    have hc :
        lemma181ExplicitExponent pd.composition.toLemma181Input = 1 / 787 :=
      pd_c_eq family input95 externals95
    rw [hc]
    let outerP := section96RunOuterProducer_balanced family
      externals95.section96.outer.selected
      externals95.section96.outer.balancedData
    let innerP := section96RunInnerProducer family
      externals95.section96.outer.selected
      externals95.section96.outer.ldDataInner
    change Real.rpow
        (lemma161DeltaMin (2 : ℝ) (15 : ℝ)
          outerP.algorithm.quality.deltaMin
          innerP.algorithm.quality.deltaMin
          outerP.algorithm.target.decodingDegree
          outerP.algorithm.target.fieldCard)
        ((1 : ℝ) / 787) ≤ outerScaledErrorT14
    have hOuterTargetScalePos : 0 < outerTargetScaleT14 := by
      dsimp [outerTargetScaleT14, theorem14OuterTargetScaleT14, theorem14OuterTargetScale]
      exact Real.rpow_pos_of_pos
        (by norm_num [theorem14OuterTargetScaleConstant] : (0 : ℝ) <
          theorem14OuterTargetScaleConstant)
        _
    have hOuterScaledErrorPos : 0 < outerScaledErrorT14 := by
      dsimp [outerScaledErrorT14, theorem14OuterScaledErrorT14, theorem14OuterTargetScaleT14, theorem14OuterTargetScale]
      exact div_pos hε0 hOuterTargetScalePos
    refine lemma161DeltaMin_rpow_le_of_terms ?_ ?_ ?_
    · -- Inner §9.2 term of the §16 outer value.  The first and `Δ` terms of the
      -- `OuterRMRRDeltaBoundWitness` bound follow directly from the budgets; the middle term
      -- uses the dimension-sum budget.
      have hOuterRMRRConstPos : 0 < outerRMRRConstT14 := by
        dsimp [outerRMRRConstT14, theorem14OuterRMRRConstT14, theorem14OuterRMRRConst]
        exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 64) _)
          (le_max_left _ _)
      have hOuterRMRRFieldExponentPos : 0 < outerRMRRFieldExponentT14 := by
        dsimp [outerRMRRFieldExponentT14, theorem14OuterRMRRFieldExponentT14]
        norm_num
      have hOuterRMRRDeltaExponentPos : 0 < outerRMRRDeltaExponentT14 := by
        dsimp [outerRMRRDeltaExponentT14, theorem14OuterRMRRDeltaExponentT14, theorem14OuterRMRRDeltaExponent]
        have hαpos : 0 < 1 - family.alpha := by
          linarith [family.alpha_lt_one]
        positivity
      refine outerRMRRDeltaBound_rpow_le_of_terms innerP.deltaMin_bound
        innerP.algorithm.quality.deltaMin_pos.le (by norm_num) ?_ ?_ ?_
      · have hCeq :
            innerP.deltaMin_bound.constant = outerRMRRConstT14 := by
          dsimp [innerP, outerRMRRConstT14, theorem14OuterRMRRConstT14, theorem14OuterRMRRConst]
          exact lemma92_innerRMRPR_construction_for_deltaMin_constant_eq family
            externals95.section96.outer.selected.toInnerRealization.fst
            externals95.section96.outer.selected.toInnerRealization.snd
            externals95.section96.outer.ldDataInner
        have hFieldExp :
            innerP.deltaMin_bound.fieldExponent = (1 : ℝ) / 16 := by
          dsimp [innerP]
          exact lemma92_innerRMRPR_construction_for_deltaMin_fieldExponent_eq family
            externals95.section96.outer.selected.toInnerRealization.fst
            externals95.section96.outer.selected.toInnerRealization.snd
            externals95.section96.outer.ldDataInner
        have hinnerDec_le :
            externals95.section96.outer.selected.toInnerRealization.fst.source.decodingDegree ≤
              sel.selected.source.decodingDegree := by
          rw [Section96SelectedParameters.toInnerRealization_source]
          change sel.selected.source.decodingDegree /
              ((sel.selected.tupleArity + 1) * sel.selected.source.encodingDegree) ≤
            sel.selected.source.decodingDegree
          exact Nat.div_le_self _ _
        have hinnerTuple :
            externals95.section96.outer.selected.toInnerRealization.fst.tupleArity =
              k + family.toRightDegreeReductionProfile.T sel.selected.Delta := by
          rw [Section96SelectedParameters.toInnerRealization_tupleArity,
            externals95.section96.outer.selected_tupleArity_eq,
            externals95.section96.outer.selected_Delta_eq]
          dsimp [lemma95_outerInput, input95, lemma95R2Input_of_selected]
        have hinnerField :
            externals95.section96.outer.selected.toInnerRealization.fst.source.fieldCard =
              sel.selected.source.fieldCard := by
          rw [Section96SelectedParameters.toInnerRealization_source,
            section96OuterTargetProfile_fieldCard,
            externals95.section96.outer.selected_source_eq]
          dsimp [lemma95_outerInput, input95, lemma95R2Input_of_selected]
        have hnum_le :
            externals95.section96.outer.selected.toInnerRealization.fst.source.decodingDegree *
                externals95.section96.outer.selected.toInnerRealization.fst.tupleArity ≤
              sel.selected.source.decodingDegree *
                (k + family.toRightDegreeReductionProfile.T sel.selected.Delta) := by
          rw [hinnerTuple]
          exact Nat.mul_le_mul_right _ hinnerDec_le
        have hratio_le :
            (((externals95.section96.outer.selected.toInnerRealization.fst.source.decodingDegree *
                  externals95.section96.outer.selected.toInnerRealization.fst.tupleArity : ℕ) : ℝ) /
                (externals95.section96.outer.selected.toInnerRealization.fst.source.fieldCard : ℝ)) ≤
              (((sel.selected.source.decodingDegree *
                  (k + family.toRightDegreeReductionProfile.T sel.selected.Delta) : ℕ) : ℝ) /
                (sel.selected.source.fieldCard : ℝ)) := by
          rw [hinnerField]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hnum_le) (by positivity)
        have hnumBig :
            0 < sel.selected.source.decodingDegree *
              (k + family.toRightDegreeReductionProfile.T sel.selected.Delta) := by
          exact Nat.mul_pos
            (lt_of_lt_of_le sel.selected.source.encodingDegree_pos
              sel.selected.source.encodingDegree_le_decodingDegree)
            (Nat.add_pos_left (lt_of_lt_of_le Nat.zero_lt_one hk1) _)
        have hbudgetSel :
            theorem14ScaledFieldRealRpowBudgetMin outerScaledErrorT14
                outerRMRRRpowConstT14
                outerRMRRFieldExponentT14
                (sel.selected.source.decodingDegree *
                  (k + family.toRightDegreeReductionProfile.T sel.selected.Delta)) ≤
              sel.selected.source.fieldCard := by
          exact hOuterRMRRScaledFieldBudget
        have hbig :
            Real.rpow
              (outerRMRRConstT14 *
                Real.rpow
                  ((((sel.selected.source.decodingDegree *
                      (k + family.toRightDegreeReductionProfile.T sel.selected.Delta) : ℕ) : ℝ) /
                    (sel.selected.source.fieldCard : ℝ)))
                  ((1 : ℝ) / 16))
              ((1 : ℝ) / 787) ≤ outerScaledErrorT14 := by
          exact theorem14_scaledFieldMulRpowBudget_rpow_le hOuterScaledErrorPos
            hOuterRMRRConstPos (by norm_num) (by norm_num) hnumBig hbudgetSel
        have hsmall_nonneg :
            0 ≤
              (((externals95.section96.outer.selected.toInnerRealization.fst.source.decodingDegree *
                  externals95.section96.outer.selected.toInnerRealization.fst.tupleArity : ℕ) : ℝ) /
                (externals95.section96.outer.selected.toInnerRealization.fst.source.fieldCard : ℝ)) := by
          positivity
        rw [hCeq, hFieldExp]
        refine le_trans ?_ hbig
        apply Real.rpow_le_rpow
        · exact mul_nonneg (le_of_lt hOuterRMRRConstPos)
            (Real.rpow_nonneg hsmall_nonneg _)
        · exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hsmall_nonneg hratio_le (by norm_num))
            (le_of_lt hOuterRMRRConstPos)
        · norm_num
      · -- Middle §9.2 dimension-sum term: `dim ≤ d'` plus the
        -- `d'^10/F` and `d'^6/F` full-field budgets.
        have hCeq :
            innerP.deltaMin_bound.constant = outerRMRRConstT14 := by
          dsimp [innerP, outerRMRRConstT14, theorem14OuterRMRRConstT14, theorem14OuterRMRRConst]
          exact lemma92_innerRMRPR_construction_for_deltaMin_constant_eq family
            externals95.section96.outer.selected.toInnerRealization.fst
            externals95.section96.outer.selected.toInnerRealization.snd
            externals95.section96.outer.ldDataInner
        have hSubExp :
            innerP.deltaMin_bound.subfieldExponent = (1 : ℝ) / 64 := by
          dsimp [innerP]
          exact lemma92_innerRMRPR_construction_for_deltaMin_subfieldExponent_eq family
            externals95.section96.outer.selected.toInnerRealization.fst
            externals95.section96.outer.selected.toInnerRealization.snd
            externals95.section96.outer.ldDataInner
        have hDecExp :
            innerP.deltaMin_bound.decodingExponent = (1 : ℝ) / 32 := by
          dsimp [innerP]
          exact lemma92_innerRMRPR_construction_for_deltaMin_decodingExponent_eq family
            externals95.section96.outer.selected.toInnerRealization.fst
            externals95.section96.outer.selected.toInnerRealization.snd
            externals95.section96.outer.ldDataInner
        have hDimExp :
            innerP.deltaMin_bound.dimensionExponent = (5 : ℝ) / 32 := by
          dsimp [innerP]
          exact lemma92_innerRMRPR_construction_for_deltaMin_dimensionExponent_eq family
            externals95.section96.outer.selected.toInnerRealization.fst
            externals95.section96.outer.selected.toInnerRealization.snd
            externals95.section96.outer.ldDataInner
        -- The §16 inner reader's `m`/`d` are the inner target profile's dimension and decoding
        -- degree, both bounded by `innerDec = d' / ((tupleArity+1)·enc)` (polylog, degree 0
        -- in `h`).  The δ_min budgets are stated against `innerDec`, not the outer `d'`.
        have hinnerDim_le :
            externals95.section96.outer.selected.toInnerRealization.fst.source.dimension ≤
              sel.selected.source.decodingDegree /
                ((sel.selected.tupleArity + 1) * sel.selected.source.encodingDegree) := by
          rw [Section96SelectedParameters.toInnerRealization_source]
          exact (section96OuterTargetProfile sel.selected.source sel.selected.tupleArity
            sel.selected.encodingDegree_gap
            sel.selected.powerReduction_gap).encodingDegree_le_decodingDegree
        have hinnerDec_le :
            externals95.section96.outer.selected.toInnerRealization.fst.source.decodingDegree ≤
              sel.selected.source.decodingDegree /
                ((sel.selected.tupleArity + 1) * sel.selected.source.encodingDegree) := by
          rw [Section96SelectedParameters.toInnerRealization_source]
          exact le_refl _
        have hinnerField :
            externals95.section96.outer.selected.toInnerRealization.fst.source.fieldCard =
              sel.selected.source.fieldCard := by
          rw [Section96SelectedParameters.toInnerRealization_source,
            section96OuterTargetProfile_fieldCard,
            externals95.section96.outer.selected_source_eq]
          dsimp [lemma95_outerInput, input95, lemma95R2Input_of_selected]
        have hinnerDecPos :
            0 < sel.selected.source.decodingDegree /
                ((sel.selected.tupleArity + 1) * sel.selected.source.encodingDegree) :=
          Nat.div_pos sel.selected.encodingDegree_gap
            (Nat.mul_pos (Nat.succ_pos _) sel.selected.source.encodingDegree_pos)
        have hbudgetSubSel :
            theorem14ScaledFieldRealRpowBudgetMin outerScaledErrorT14
                outerRMRRDimensionConstT14
                outerRMRRDimensionSubfieldExponentT14
                ((sel.selected.source.decodingDegree /
                    ((sel.selected.tupleArity + 1) *
                      sel.selected.source.encodingDegree)) ^ (10 : ℕ)) ≤
              sel.selected.source.fieldCard := by
          rw [sel.tupleArity_eq]
          exact hOuterRMRRDimensionSubfieldScaledBudget
        have hbudgetDecSel :
            theorem14ScaledFieldRealRpowBudgetMin outerScaledErrorT14
                outerRMRRDimensionConstT14
                outerRMRRDimensionDecodingExponentT14
                ((sel.selected.source.decodingDegree /
                    ((sel.selected.tupleArity + 1) *
                      sel.selected.source.encodingDegree)) ^ (6 : ℕ)) ≤
              sel.selected.source.fieldCard := by
          rw [sel.tupleArity_eq]
          exact hOuterRMRRDimensionDecodingScaledBudget
        have hsmall :
            Real.rpow
              (outerRMRRConstT14 *
                Real.rpow
                  (externals95.section96.outer.selected.toInnerRealization.fst.source.dimension :
                    ℝ)
                  ((5 : ℝ) / 32) *
                (Real.rpow ((1 : ℝ) / (sel.selected.source.fieldCard : ℝ))
                    ((1 : ℝ) / 64) +
                  Real.rpow
                    ((externals95.section96.outer.selected.toInnerRealization.fst.source.decodingDegree :
                        ℝ) /
                      (sel.selected.source.fieldCard : ℝ))
                    ((1 : ℝ) / 32)))
              ((1 : ℝ) / 787) ≤ outerScaledErrorT14 := by
          exact theorem14_outerRMRRDimensionBranchBudget_rpow_le hOuterScaledErrorPos
            hOuterRMRRConstPos (by norm_num) hinnerDim_le hinnerDec_le hinnerDecPos
            hbudgetSubSel hbudgetDecSel
        rw [hCeq, hSubExp, hDecExp, hDimExp, hinnerField]
        exact hsmall
      · have hCeq :
            innerP.deltaMin_bound.constant = outerRMRRConstT14 := by
          dsimp [innerP, outerRMRRConstT14, theorem14OuterRMRRConstT14, theorem14OuterRMRRConst]
          exact lemma92_innerRMRPR_construction_for_deltaMin_constant_eq family
            externals95.section96.outer.selected.toInnerRealization.fst
            externals95.section96.outer.selected.toInnerRealization.snd
            externals95.section96.outer.ldDataInner
        have hDegreeExp :
            innerP.deltaMin_bound.degreeExponent =
              (1 - family.toRightDegreeReductionProfile.alpha) / 4 := by
          dsimp [innerP]
          exact lemma92_innerRMRPR_construction_for_deltaMin_degreeExponent_eq family
            externals95.section96.outer.selected.toInnerRealization.fst
            externals95.section96.outer.selected.toInnerRealization.snd
            externals95.section96.outer.ldDataInner
        have hDeltaSel :
            externals95.section96.outer.selected.toInnerRealization.fst.Delta =
              sel.selected.Delta := by
          rw [Section96SelectedParameters.toInnerRealization_Delta,
            externals95.section96.outer.selected_Delta_eq]
          dsimp [lemma95_outerInput, input95, lemma95R2Input_of_selected]
        have hbudgetSel :
            theorem14RealRpowBudgetMin outerScaledErrorT14 outerRMRRRpowConstT14
                outerRMRRDeltaExponentT14 ≤ sel.selected.Delta := by
          exact hDeltaOuterRMRRScaledBudget
        have hsmall :
            Real.rpow
              (outerRMRRConstT14 *
                Real.rpow ((1 : ℝ) / (sel.selected.Delta : ℝ))
                  ((1 - family.toRightDegreeReductionProfile.alpha) / 4))
              ((1 : ℝ) / 787) ≤ outerScaledErrorT14 := by
          have hDegreeExponentPos :
              0 < (1 - family.toRightDegreeReductionProfile.alpha) / 4 :=
            div_pos
              (sub_pos.mpr family.toRightDegreeReductionProfile.alpha_lt_one)
              (by norm_num)
          exact theorem14_reciprocalMulRpowBudget_rpow_le hOuterScaledErrorPos
            hOuterRMRRConstPos hDegreeExponentPos
            (by norm_num) hbudgetSel
        rw [hCeq, hDegreeExp, hDeltaSel]
        exact hsmall
    · -- Outer §9.1 absorption term of the §16 outer value:
      -- bound `δ_out^(1/(33*787))` directly from the §9.1 witness, then absorb
      -- the explicit §16 factor `8`.
      have hOuterRMRRConstPos : 0 < outerRMRRConstT14 := by
        dsimp [outerRMRRConstT14, theorem14OuterRMRRConstT14, theorem14OuterRMRRConst]
        exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 64) _)
          (le_max_left _ _)
      have hOuterAbsorptionExponentPos : 0 < outerAbsorptionExponentT14 := by
        dsimp [outerAbsorptionExponentT14, theorem14OuterAbsorptionExponentT14, theorem14OuterAbsorptionExponent]
        norm_num
      have hOuterAbsorptionScalePos : 0 < outerAbsorptionScaleT14 := by
        dsimp [outerAbsorptionScaleT14, theorem14OuterAbsorptionScaleT14, theorem14OuterAbsorptionScale]
        exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 8) _
      have hOuterScaledAbsorptionErrorPos : 0 < outerScaledAbsorptionErrorT14 := by
        dsimp [outerScaledAbsorptionErrorT14, theorem14OuterScaledAbsorptionErrorT14, theorem14OuterScaledErrorT14, theorem14OuterAbsorptionScale, theorem14OuterTargetScale]
        exact div_pos hOuterScaledErrorPos hOuterAbsorptionScalePos
      convert (theorem14_section16OuterAbsorptionBudget_rpow_le
        outerP.algorithm.quality.deltaMin_pos.le ?_) using 2
      all_goals try norm_num
      change Real.rpow outerP.algorithm.quality.deltaMin outerAbsorptionExponentT14 ≤
        outerScaledAbsorptionErrorT14
      refine outerRMRRDeltaBound_rpow_le_of_terms outerP.deltaMin_bound
        outerP.algorithm.quality.deltaMin_pos.le hOuterAbsorptionExponentPos ?_ ?_ ?_
      · have hCeq :
            outerP.deltaMin_bound.constant = outerRMRRConstT14 := by
          dsimp [outerP, outerRMRRConstT14, theorem14OuterRMRRConstT14, theorem14OuterRMRRConst]
          exact lemma91_outerRMRR_construction_for_balanced_deltaMin_constant_eq family
            externals95.section96.outer.selected.toOuterRealization.fst
            externals95.section96.outer.selected.toOuterRealization.snd
            externals95.section96.outer.balancedData
        have hFieldExp :
            outerP.deltaMin_bound.fieldExponent = (1 : ℝ) / 16 := by
          dsimp [outerP]
          exact lemma91_outerRMRR_construction_for_balanced_deltaMin_fieldExponent_eq family
            externals95.section96.outer.selected.toOuterRealization.fst
            externals95.section96.outer.selected.toOuterRealization.snd
            externals95.section96.outer.balancedData
        have houterTuple :
            externals95.section96.outer.selected.toOuterRealization.fst.tupleArity = k := by
          rw [Section96SelectedParameters.toOuterRealization_tupleArity,
            externals95.section96.outer.selected_tupleArity_eq]
          dsimp [lemma95_outerInput, input95, lemma95R2Input_of_selected]
        have houterSource :
            externals95.section96.outer.selected.toOuterRealization.fst.source =
              sel.selected.source := by
          rw [Section96SelectedParameters.toOuterRealization_source,
            externals95.section96.outer.selected_source_eq]
          dsimp [lemma95_outerInput, input95, lemma95R2Input_of_selected]
        have hnumPos :
            0 < sel.selected.source.decodingDegree * k := by
          exact Nat.mul_pos
            (lt_of_lt_of_le sel.selected.source.encodingDegree_pos
              sel.selected.source.encodingDegree_le_decodingDegree)
            (lt_of_lt_of_le Nat.zero_lt_one hk1)
        have hbudgetSel :
            theorem14ScaledFieldRealRpowBudgetMin outerScaledAbsorptionErrorT14
                outerAbsorptionRMRRConstT14 outerAbsorptionFieldExponentT14
                (sel.selected.source.decodingDegree * k) ≤
              sel.selected.source.fieldCard := by
          exact hOuterAbsorptionScaledFieldBudget
        have hsmall :
            Real.rpow
              (outerRMRRConstT14 *
                Real.rpow
                  ((((sel.selected.source.decodingDegree * k : ℕ) : ℝ) /
                    (sel.selected.source.fieldCard : ℝ)))
                  ((1 : ℝ) / 16))
              outerAbsorptionExponentT14 ≤ outerScaledAbsorptionErrorT14 := by
          exact theorem14_scaledFieldMulRpowBudget_rpow_le hOuterScaledAbsorptionErrorPos
            hOuterRMRRConstPos (by norm_num) hOuterAbsorptionExponentPos hnumPos
            hbudgetSel
        rw [hCeq, hFieldExp, houterTuple, houterSource]
        exact hsmall
      · have hCeq :
            outerP.deltaMin_bound.constant = outerRMRRConstT14 := by
          dsimp [outerP, outerRMRRConstT14, theorem14OuterRMRRConstT14, theorem14OuterRMRRConst]
          exact lemma91_outerRMRR_construction_for_balanced_deltaMin_constant_eq family
            externals95.section96.outer.selected.toOuterRealization.fst
            externals95.section96.outer.selected.toOuterRealization.snd
            externals95.section96.outer.balancedData
        have hSubExp :
            outerP.deltaMin_bound.subfieldExponent = (1 : ℝ) / 64 := by
          dsimp [outerP]
          exact lemma91_outerRMRR_construction_for_balanced_deltaMin_subfieldExponent_eq family
            externals95.section96.outer.selected.toOuterRealization.fst
            externals95.section96.outer.selected.toOuterRealization.snd
            externals95.section96.outer.balancedData
        have hDecExp :
            outerP.deltaMin_bound.decodingExponent = (1 : ℝ) / 32 := by
          dsimp [outerP]
          exact lemma91_outerRMRR_construction_for_balanced_deltaMin_decodingExponent_eq family
            externals95.section96.outer.selected.toOuterRealization.fst
            externals95.section96.outer.selected.toOuterRealization.snd
            externals95.section96.outer.balancedData
        have hDimExp :
            outerP.deltaMin_bound.dimensionExponent = (5 : ℝ) / 32 := by
          dsimp [outerP]
          exact lemma91_outerRMRR_construction_for_balanced_deltaMin_dimensionExponent_eq family
            externals95.section96.outer.selected.toOuterRealization.fst
            externals95.section96.outer.selected.toOuterRealization.snd
            externals95.section96.outer.balancedData
        have houterSource :
            externals95.section96.outer.selected.toOuterRealization.fst.source =
              sel.selected.source := by
          rw [Section96SelectedParameters.toOuterRealization_source,
            externals95.section96.outer.selected_source_eq]
          dsimp [lemma95_outerInput, input95, lemma95R2Input_of_selected]
        have houterSubfield :
            externals95.section96.outer.selected.toOuterRealization.fst.subfieldCard =
              sel.selected.fieldPrime ^ sel.selected.subfieldDegree := by
          change sel.selected.toOuterRealization.fst.subfieldCard =
            sel.selected.fieldPrime ^ sel.selected.subfieldDegree
          exact Section96SelectedParameters.toOuterRealization_subfieldCard sel.selected
        have hselectedDim_le_grid :
            sel.selected.source.dimension ≤ gridDim := by
          exact le_of_eq hdimEq
        have hselectedDecPos : 0 < sel.selected.source.decodingDegree :=
          lt_of_lt_of_le sel.selected.source.encodingDegree_pos
            sel.selected.source.encodingDegree_le_decodingDegree
        have hbudgetSubSel :
            theorem14ScaledFieldRealRpowBudgetMin outerScaledAbsorptionErrorT14
                outerAbsorptionDimensionConstT14 outerAbsorptionSubfieldExponentT14
                (gridDim ^ (10 : ℕ)) ≤
              sel.selected.fieldPrime ^ sel.selected.subfieldDegree := by
          exact hSubfieldOuterAbsorptionScaledBudget
        have hbudgetDecSel :
            theorem14ScaledFieldRealRpowBudgetMin outerScaledAbsorptionErrorT14
                outerAbsorptionDimensionConstT14 outerAbsorptionDecodingExponentT14
                (sel.selected.source.dimension ^ (5 : ℕ) *
                  sel.selected.source.decodingDegree) ≤
              sel.selected.source.fieldCard := by
          exact hOuterAbsorptionDimensionDecodingScaledBudget
        have hdimPos : 0 < sel.selected.source.dimension := by
          rw [hdimEq]; exact hgridDimPos
        have hsmall :
            Real.rpow
              (outerRMRRConstT14 *
                Real.rpow (sel.selected.source.dimension : ℝ) ((5 : ℝ) / 32) *
                (Real.rpow
                    ((1 : ℝ) /
                      (((sel.selected.fieldPrime ^ sel.selected.subfieldDegree : ℕ) : ℝ)))
                    ((1 : ℝ) / 64) +
                  Real.rpow
                    ((sel.selected.source.decodingDegree : ℝ) /
                      (sel.selected.source.fieldCard : ℝ))
                    ((1 : ℝ) / 32)))
              outerAbsorptionExponentT14 ≤ outerScaledAbsorptionErrorT14 := by
          exact theorem14_outerRMRRMixedDimensionMulBranchBudget_rpow_le
            (ε := outerScaledAbsorptionErrorT14) (C := outerRMRRConstT14)
            (c := outerAbsorptionExponentT14)
            (m := sel.selected.source.dimension) (d := sel.selected.source.decodingDegree)
            (M := gridDim)
            (K := sel.selected.fieldPrime ^ sel.selected.subfieldDegree)
            (F := sel.selected.source.fieldCard)
            hOuterScaledAbsorptionErrorPos hOuterRMRRConstPos hOuterAbsorptionExponentPos
            hselectedDim_le_grid hdimPos hselectedDecPos hgridDimPos
            hbudgetSubSel hbudgetDecSel
        rw [hCeq, hSubExp, hDecExp, hDimExp, houterSource, houterSubfield]
        exact hsmall
      · have hCeq :
            outerP.deltaMin_bound.constant = outerRMRRConstT14 := by
          dsimp [outerP, outerRMRRConstT14, theorem14OuterRMRRConstT14, theorem14OuterRMRRConst]
          exact lemma91_outerRMRR_construction_for_balanced_deltaMin_constant_eq family
            externals95.section96.outer.selected.toOuterRealization.fst
            externals95.section96.outer.selected.toOuterRealization.snd
            externals95.section96.outer.balancedData
        have hDegreeExp :
            outerP.deltaMin_bound.degreeExponent =
              (1 - family.toRightDegreeReductionProfile.alpha) / 4 := by
          dsimp [outerP]
          exact lemma91_outerRMRR_construction_for_balanced_deltaMin_degreeExponent_eq family
            externals95.section96.outer.selected.toOuterRealization.fst
            externals95.section96.outer.selected.toOuterRealization.snd
            externals95.section96.outer.balancedData
        have hDeltaSel :
            externals95.section96.outer.selected.toOuterRealization.fst.Delta =
              sel.selected.Delta := by
          rw [Section96SelectedParameters.toOuterRealization_Delta,
            externals95.section96.outer.selected_Delta_eq]
          dsimp [lemma95_outerInput, input95, lemma95R2Input_of_selected]
        have hbudgetSel :
            theorem14RealRpowBudgetMin outerScaledAbsorptionErrorT14
                outerAbsorptionRMRRConstT14 outerAbsorptionDeltaExponentT14 ≤
              sel.selected.Delta := by
          exact hDeltaOuterAbsorptionScaledBudget
        have hsmall :
            Real.rpow
              (outerRMRRConstT14 *
                Real.rpow ((1 : ℝ) / (sel.selected.Delta : ℝ))
                  ((1 - family.toRightDegreeReductionProfile.alpha) / 4))
              outerAbsorptionExponentT14 ≤ outerScaledAbsorptionErrorT14 := by
          have hDegreeExponentPos :
              0 < (1 - family.toRightDegreeReductionProfile.alpha) / 4 :=
            div_pos
              (sub_pos.mpr family.toRightDegreeReductionProfile.alpha_lt_one)
              (by norm_num)
          exact theorem14_reciprocalMulRpowBudget_rpow_le hOuterScaledAbsorptionErrorPos
            hOuterRMRRConstPos hDegreeExponentPos
            hOuterAbsorptionExponentPos hbudgetSel
        rw [hCeq, hDegreeExp, hDeltaSel]
        exact hsmall
    · have hdc_le :
          outerP.algorithm.target.decodingDegree ≤ sel.selected.source.decodingDegree := by
        dsimp [outerP]
        rw [(section96RunOuterProducer_balanced family
          externals95.section96.outer.selected
          externals95.section96.outer.balancedData).target_decodingDegree_eq,
          Section96SelectedParameters.toOuterRealization_source]
        exact Nat.div_le_self _ _
      have hfield :
          outerP.algorithm.target.fieldCard = sel.selected.source.fieldCard := by
        dsimp [outerP]
        rw [(section96RunOuterProducer_balanced family
          externals95.section96.outer.selected
          externals95.section96.outer.balancedData).target_fieldCard_eq]
        rfl
      have htargetDecPos : 0 < outerP.algorithm.target.decodingDegree :=
        Nat.lt_of_lt_of_le outerP.algorithm.target.encodingDegree_pos
          outerP.algorithm.target.encodingDegree_le_decodingDegree
      have hbudgetSel :
          theorem14ScaledFieldRealRpowBudgetMin outerScaledErrorT14 4 outerDistanceExponentT14
              sel.selected.source.decodingDegree ≤ sel.selected.source.fieldCard := by
        exact hOuterDistanceScaledFieldBudget
      have hbudgetTarget :
          theorem14ScaledFieldRealRpowBudgetMin outerScaledErrorT14 4
              ((1 : ℝ) / (32 * 787))
              sel.selected.source.decodingDegree ≤ outerP.algorithm.target.fieldCard := by
        rw [hfield]
        change theorem14ScaledFieldRealRpowBudgetMin outerScaledErrorT14 4
            outerDistanceExponentT14
            sel.selected.source.decodingDegree ≤ sel.selected.source.fieldCard
        exact hbudgetSel
      have hdist :=
        theorem14_section16DistanceBudget_rpow_le hOuterScaledErrorPos htargetDecPos hdc_le
          hbudgetTarget
      convert hdist using 2
      all_goals norm_num
  · -- Field-distance term `(d'/|F|)^c`: the budget makes `|F|` exceed
    -- `d' · ε^-787`, and the concrete balanced §18 exponent is `1/787`.
    have hc :
        lemma181ExplicitExponent pd.composition.toLemma181Input = 1 / 787 :=
      pd_c_eq family input95 externals95
    have hdec :
        pd.composition.toLemma181Input.outer.source.decodingDegree =
          sel.selected.source.decodingDegree := by
      change pd.composition.outer.source.decodingDegree =
        sel.selected.source.decodingDegree
      rw [Lemma95R2ProducerData.composition_outer_source_eq_input_rm pd]
      rfl
    have hfield :
        pd.composition.toLemma181Input.outer.source.fieldCard =
          sel.selected.source.fieldCard := by
      change pd.composition.outer.source.fieldCard = sel.selected.source.fieldCard
      rw [Lemma95R2ProducerData.composition_outer_source_eq_input_rm pd]
      rfl
    have hdpos : 0 < sel.selected.source.decodingDegree :=
      lt_of_lt_of_le sel.selected.source.encodingDegree_pos
        sel.selected.source.encodingDegree_le_decodingDegree
    have hbudgetSel :
        theorem14FieldBudgetMin ε sel.selected.source.decodingDegree ≤
          sel.selected.source.fieldCard := by
      exact hFieldBudget
    rw [hc, hdec, hfield]
    exact theorem14_fieldBudget_rpow_le hε0 hdpos hbudgetSel
  · -- Alphabet term `(1/|L|)^c`: the selected prime satisfies
    -- `p ≥ theorem14PrimeBudgetMin ε`, and the concrete balanced §18 exponent is `1/787`.
    have hc :
        lemma181ExplicitExponent pd.composition.toLemma181Input = 1 / 787 :=
      pd_c_eq family input95 externals95
    have hLcard :
        pd.composition.toLemma181Input.outerDiamond.subfieldCard =
          sel.selected.fieldPrime := by
      change input95.input.source.subfieldCard = sel.selected.fieldPrime
      rfl
    rw [hc, hLcard]
    exact theorem14_primeBudget_rpow_le hε0 hpPrimeBudget
end
end PCP.MRTwoQuery

end
