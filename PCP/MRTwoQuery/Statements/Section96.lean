import PCP.MRTwoQuery.Statements.Lemma93Bridge

/-!
# Lemma 9.3 at the §9.6-selected parameters: constructions, composition data, RM domains

For §9.6 of Moshkovitz–Raz (MR), "Two Query PCP with Sub-Constant Error". This file runs the
§9.1 outer and §9.2 inner constructions at the §9.6-selected parameters (including the balanced
§9.1 variant), proves the §9.3/§16 composed `δ_min`, size, block and list-size absorption
lemmas, assembles `Section96CompositionData`, and identifies the source and target domains of
the constructions with Reed-Muller code domains (including the comparison between
`rmCodeDomWithDegree` and `reedMullerFunctionDomain`).
-/

namespace PCP.MRTwoQuery
section

noncomputable section
/-! ### The balanced §9.1 outer construction at the §9.6-selected parameters

The balanced §9.1 construction `lemma91_outerRMRR_construction_for_balanced` has the same output
type `Lemma91OuterRMRRConstructionOutput` as `lemma91_outerRMRR_construction_for`, so it can
replace the exact one in §9.6. The `_balanced` variants below run it at the §9.6-selected
realization with the balanced external `Lemma82BalancedMaxDegreeMR21Data` (the MR21-regime data,
from the low-degree test of MR, for a proper field tower `𝕂 ⊊ 𝔽`) in place of `ldData`, and
expose the same `RMRROuterUniformData` bundle (via `lemma91OuterBundle_for_balanced`). -/

/-- Run the balanced §9.1 outer construction at the §9.6-selected realization.
Same output type as `section96RunOuterProducer`, driven by the balanced
`Lemma82BalancedMaxDegreeMR21Data` instead of `ldData`. -/
noncomputable def section96RunOuterProducer_balanced
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd)) :
    Lemma91OuterRMRRConstructionOutput 12 family.toRightDegreeReductionProfile
      sel.toOuterRealization.fst :=
  lemma91_outerRMRR_construction_for_balanced family sel.toOuterRealization.fst
    sel.toOuterRealization.snd balancedData

/-- The balanced §9.1 outer construction with its outer tree geometry bundle; the balanced
counterpart of `section96RunOuterProducer_withTree`. -/
noncomputable def section96RunOuterProducer_withTree_balanced
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd)) :
    Lemma91OuterRMRRConstructionWithTree 12 family.toRightDegreeReductionProfile
      sel.toOuterRealization.fst :=
  { base := section96RunOuterProducer_balanced family sel balancedData
    outputTree :=
      lemma91OuterBundle_for_balanced family sel.toOuterRealization.fst
        sel.toOuterRealization.snd balancedData
    outer_depth_eq_one := (section96RunOuterProducer_balanced family sel balancedData).depth_eq }

/-- The balanced §9.1 outer tree geometry bundle, taken from the balanced construction.  The
balanced counterpart of `section96OuterData_of`: it fills the same `RMRROuterUniformData` slot
`Section96CompositionData.outerData` over the balanced construction's algorithm. -/
noncomputable def section96OuterData_of_balanced
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd)) :
    RMRROuterUniformData (section96RunOuterProducer_balanced family sel balancedData).algorithm :=
  (section96RunOuterProducer_withTree_balanced family sel balancedData).outputTree

/--
Run the §9.2 inner construction at the §9.6-selected parameters.

The point-reader counterpart of `section96RunOuterProducer`: runs
`lemma92_innerRMRPR_construction_for` on `sel.toInnerRealization` with the MR21
list-decoding data `ldData` (`Lemma81RMLPRListDecodingData`) to obtain the concrete
§9.2 inner RM-RPR algorithm output. -/
noncomputable def section96RunInnerProducer
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd)) :
    Lemma92InnerRMRPRConstructionOutput 12 family.toRightDegreeReductionProfile
      sel.toInnerRealization.fst :=
  lemma92_innerRMRPR_construction_for family sel.toInnerRealization.fst
    sel.toInnerRealization.snd ldData

/-- The §9.2 inner geometry bundle taken from the construction.  The point-reader counterpart of
`section96OuterData_of`: the `RMRPRInnerUniformData` on the §9.6-selected inner construction
algorithm `(section96RunInnerProducer family sel ldData).algorithm`, built via
`lemma92InnerBundle_for`; no soundness law is taken as input.

`section96RunInnerProducer … = lemma92_innerRMRPR_construction_for …`, so `.algorithm` matches
`lemma92InnerBundle_for`'s return by `rfl`.  This fills `Section96CompositionData.innerData`. -/
noncomputable def section96InnerData_of
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd)) :
    RMRPRInnerUniformData (section96RunInnerProducer family sel ldData).algorithm :=
  lemma92InnerBundle_for family sel.toInnerRealization.fst sel.toInnerRealization.snd ldData

/-- The §9.1 construction output has the same source and target field cardinality. -/
theorem section96RunOuterProducer_same_field
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd)) :
    (section96RunOuterProducer family sel ldData).algorithm.source.fieldCard =
      (section96RunOuterProducer family sel ldData).algorithm.target.fieldCard := by
  rw [(section96RunOuterProducer family sel ldData).source_eq,
    (section96RunOuterProducer family sel ldData).target_fieldCard_eq]

/-- The target field cardinality of the §9.2 construction equals that of the §9.1 target. -/
theorem section96RunInnerProducer_target_same_field
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldDataOuter : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd)) :
    (section96RunInnerProducer family sel ldDataInner).algorithm.target.fieldCard =
      (section96RunOuterProducer family sel ldDataOuter).algorithm.target.fieldCard := by
  rw [(section96RunInnerProducer family sel ldDataInner).target_fieldCard_eq,
    (section96RunOuterProducer family sel ldDataOuter).target_fieldCard_eq]
  rfl

/-- The §9.1 depth-one output fits inside the outer target decoding degree. -/
theorem section96RunOuterProducer_depth_le_decoding
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd)) :
    (section96RunOuterProducer family sel ldData).algorithm.params.depth ≤
      (section96RunOuterProducer family sel ldData).algorithm.target.decodingDegree := by
  rw [(section96RunOuterProducer family sel ldData).depth_eq]
  exact (Nat.succ_le_of_lt
    (section96RunOuterProducer family sel ldData).algorithm.target.encodingDegree_pos).trans
      (section96RunOuterProducer family sel ldData).algorithm.target.encodingDegree_le_decodingDegree

/-- Retarget the §9.2 selected inner construction's displayed `δ_min` witness to the explicit
profile arguments used by the §9.3 composed-`δ_min` combiner. -/
noncomputable def section96_innerDeltaBound_selected
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd)) :
    OuterRMRRDeltaBoundWitness
      (section96RunInnerProducer family sel ldData).algorithm.quality.deltaMin
      (section96OuterTargetProfile sel.source sel.tupleArity
        sel.encodingDegree_gap sel.powerReduction_gap).decodingDegree
      (sel.tupleArity + family.toRightDegreeReductionProfile.T sel.Delta)
      sel.source.fieldCard sel.source.fieldCard
      (4 * Nat.clog 2 ((sel.tupleArity + 1) * sel.source.encodingDegree + 1))
      sel.Delta := by
  let innerP := section96RunInnerProducer family sel ldData
  refine
    { constant := innerP.deltaMin_bound.constant
      fieldExponent := innerP.deltaMin_bound.fieldExponent
      subfieldExponent := innerP.deltaMin_bound.subfieldExponent
      decodingExponent := innerP.deltaMin_bound.decodingExponent
      degreeExponent := innerP.deltaMin_bound.degreeExponent
      dimensionExponent := innerP.deltaMin_bound.dimensionExponent
      constant_pos := innerP.deltaMin_bound.constant_pos
      fieldExponent_pos := innerP.deltaMin_bound.fieldExponent_pos
      subfieldExponent_pos := innerP.deltaMin_bound.subfieldExponent_pos
      decodingExponent_pos := innerP.deltaMin_bound.decodingExponent_pos
      degreeExponent_pos := innerP.deltaMin_bound.degreeExponent_pos
      dimensionExponent_nonneg := innerP.deltaMin_bound.dimensionExponent_nonneg
      bound := ?_ }
  simpa only [innerP, Section96SelectedParameters.toInnerRealization_source,
    Section96SelectedParameters.toInnerRealization_tupleArity,
    Section96SelectedParameters.toInnerRealization_Delta,
    section96OuterTargetProfile_fieldCard,
    section96OuterTargetProfile_dimension] using innerP.deltaMin_bound.bound

/-- Retarget a §9.1 outer construction size bound from the selected subfield-card expression
`p^g` to the realized input's `subfieldCard`. -/
theorem section96_outerSizeBound_retarget_subfield
    {size tupleCount fieldCard subfieldPow subfieldCard dimension Delta : ℕ} {C c : ℝ}
    (hsub : subfieldPow = subfieldCard)
    (h :
      (size : ℝ) ≤
        C * ((tupleCount + fieldCard ^ dimension : ℕ) : ℝ) *
          Real.rpow (fieldCard : ℝ) c *
          Real.rpow (subfieldPow : ℝ) (2 * (dimension : ℝ)) *
          (Delta : ℝ) ^ (2 : ℕ)) :
      (size : ℝ) ≤
        C * ((tupleCount + fieldCard ^ dimension : ℕ) : ℝ) *
          Real.rpow (fieldCard : ℝ) c *
          Real.rpow (subfieldCard : ℝ) (2 * (dimension : ℝ)) *
          (Delta : ℝ) ^ (2 : ℕ) := by
  subst subfieldCard
  exact h

/-- Retarget a §9.2 inner construction size bound from a natural dimension to a named real
dimension abbreviation. -/
theorem section96_innerSizeBound_retarget_realDimension
    {size fieldCard Delta dim : ℕ} {C c dimR : ℝ}
    (hdim : dimR = (dim : ℝ))
    (h :
      (size : ℝ) ≤
        C * (1 : ℝ) *
          Real.rpow (fieldCard : ℝ) (c * (dim : ℝ)) *
          (Delta : ℝ) ^ (2 : ℕ)) :
      (size : ℝ) ≤
        C * (1 : ℝ) *
          Real.rpow (fieldCard : ℝ) (c * dimR) *
          (Delta : ℝ) ^ (2 : ℕ) := by
  rw [hdim]
  exact h

/-- For a fixed positive base `b`, `rpow b eSrc = rpow b (eSrc - eDst) · rpow b eDst`; the
"exponent-mismatch coefficient" `rpow b (eSrc - eDst)` is a fixed real. Used to re-express the
`δ_min` terms of the §9.1/§9.2 constructions (with their own exponents) against the §9.3 final
witness exponents. -/
theorem rpow_split_fixed_exp (b eSrc eDst : ℝ) (hb : 0 < b) :
    Real.rpow b eSrc = Real.rpow b (eSrc - eDst) * Real.rpow b eDst := by
  show b ^ eSrc = b ^ (eSrc - eDst) * b ^ eDst
  rw [← Real.rpow_add hb, sub_add_cancel]

/-- `rpow x e ≤ rpow y e` for `0 ≤ x ≤ y`, `0 ≤ e` (monotone in base). -/
theorem rpow_le_rpow_base {x y e : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (he : 0 ≤ e) :
    Real.rpow x e ≤ Real.rpow y e :=
  Real.rpow_le_rpow hx hxy he

set_option maxHeartbeats 1600000 in
/-- §9.3 composed `δ_min` absorption (Corollary 17 / Lemma 16.1).
The §16-composed `lemma161DeltaMin 2 15 δ_out δ_in d'_c |F|` is bounded by the §9.3 five-term
final RM-RR δ_min witness.  Built from the §9.1 outer (subfield `|K|`) and §9.2 inner
(subfield `|F|`) construction `OuterRMRRDeltaBoundWitness`es plus the inner-code distance
`√(d'_c/|F|)` term: the final exponents are taken from the inner witness, the outer/distance
exponents differing only by a fixed positive-base coefficient (`rpow_split_fixed_exp`), so each
of the three `max3` summands is absorbed into the final 5-term `max` (the `d'Δ/|F|` slot is a free
filler).  All bases (`d'k/|F|`, `d'/|F|`, `1/|K|`, `1/Δ`) are positive (`d' ≥ 1`, `1 < |F|`,
`1 ≤ |K|`, `Δ ≥ 1`), so the fixed coefficients are finite reals. -/
noncomputable def section96_composed_deltaMin_witness
    (δO δI : ℝ) (d' dc k fieldCard subfieldCard dimension Delta : ℕ)
    (d'Out kOut subfieldOut dimOut : ℕ) (d'In kIn dimIn : ℕ)
    (wOut : OuterRMRRDeltaBoundWitness δO d'Out kOut fieldCard subfieldOut dimOut Delta)
    (wIn : OuterRMRRDeltaBoundWitness δI d'In kIn fieldCard fieldCard dimIn Delta)
    (hδO_nonneg : 0 ≤ δO) (hδI_nonneg : 0 ≤ δI)
    (hdc_le : dc ≤ d')
    (hd'_pos : 0 < d') (hk_pos : 0 < k) (hF_gt1 : 1 < fieldCard)
    (hK_ge1 : 1 ≤ subfieldCard) (hK_le_F : subfieldCard ≤ fieldCard)
    (hm_ge1 : 1 ≤ dimension) (hΔ_pos : 0 < Delta) :
    FinalRMRRDeltaBoundWitness
      (lemma161DeltaMin 2 15 δO δI dc fieldCard)
      d' k fieldCard subfieldCard dimension Delta := by
  classical
  have hF0 : (0 : ℝ) < (fieldCard : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_of_lt hF_gt1)
  have hK0 : (0 : ℝ) < (subfieldCard : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hK_ge1
  have hΔ0 : (0 : ℝ) < (Delta : ℝ) := by exact_mod_cast hΔ_pos
  have hd'0 : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'_pos
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hm0 : (0 : ℝ) < (dimension : ℝ) := by exact_mod_cast hm_ge1
  have hbase_dk : (0 : ℝ) < ((d' * k : ℕ) : ℝ) / (fieldCard : ℝ) := by
    have : (0 : ℝ) < ((d' * k : ℕ) : ℝ) := by push_cast; positivity
    positivity
  have hbase_dF : (0 : ℝ) < (d' : ℝ) / (fieldCard : ℝ) := by positivity
  have hbase_invK : (0 : ℝ) < (1 : ℝ) / (subfieldCard : ℝ) := by positivity
  have hbase_invD : (0 : ℝ) < (1 : ℝ) / (Delta : ℝ) := by positivity
  -- 1/|F| ≤ 1/|K| (since |K| ≤ |F|).
  have hinvF_le_invK : (1 : ℝ) / (fieldCard : ℝ) ≤ (1 : ℝ) / (subfieldCard : ℝ) := by
    apply one_div_le_one_div_of_le hK0
    exact_mod_cast hK_le_F
  -- `m^{dimI} ≥ 1` (m ≥ 1, dimI ≥ 0).
  have hrpm_ge1_K : (1 : ℝ) ≤ Real.rpow (dimension : ℝ) wIn.dimensionExponent :=
    Real.one_le_rpow (by exact_mod_cast hm_ge1) wIn.dimensionExponent_nonneg
  -- Final witness exponents (taken from the inner witness; T2 is a free filler with exp 1).
  set fE := wIn.fieldExponent with hfE
  set sE := wIn.subfieldExponent with hsE
  set gE := wIn.decodingExponent with hgE
  set fdE := wIn.degreeExponent with hfdE
  set dimE := wIn.dimensionExponent with hdimE
  -- The five final-witness terms.
  set T1 := Real.rpow (((d' * k : ℕ) : ℝ) / (fieldCard : ℝ)) fE with hT1
  set T2 := Real.rpow (((d' * Delta : ℕ) : ℝ) / (fieldCard : ℝ)) 1 with hT2
  set T3 := Real.rpow (dimension : ℝ) dimE * Real.rpow ((1 : ℝ) / (subfieldCard : ℝ)) sE with hT3
  set T4 := Real.rpow (dimension : ℝ) dimE * Real.rpow ((d' : ℝ) / (fieldCard : ℝ)) gE with hT4
  set T5 := Real.rpow ((1 : ℝ) / (Delta : ℝ)) fdE with hT5
  set M := max T1 (max T2 (max T3 (max T4 T5))) with hM
  have hT1nn : 0 ≤ T1 := Real.rpow_nonneg (le_of_lt hbase_dk) _
  have hT5pos : 0 < T5 := Real.rpow_pos_of_pos hbase_invD _
  have hMpos : 0 < M := by
    rw [hM]; refine lt_of_lt_of_le hT5pos ?_
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have hMnn : 0 ≤ M := le_of_lt hMpos
  have hT1leM : T1 ≤ M := le_max_left _ _
  have hT3leM : T3 ≤ M := by
    rw [hM]; exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hT4leM : T4 ≤ M := by
    rw [hM]; exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hT5leM : T5 ≤ M := by
    rw [hM]; exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  -- (1) `δI ≤ (BIn/T5 + 1) · M`, via the §9.2 inner construction witness.
  -- `δI ≤ wIn.bound` (the inner `OuterRMRRDeltaBoundWitness`, over the dim-4b inner profile);
  -- the resulting fixed nonneg real is absorbed into `M` (`M ≥ T5 > 0`).
  set BIn :=
      max3
        (wIn.constant *
          Real.rpow (((d'In * kIn : ℕ) : ℝ) / (fieldCard : ℝ)) wIn.fieldExponent)
        (wIn.constant * Real.rpow (dimIn : ℝ) wIn.dimensionExponent *
          (Real.rpow ((1 : ℝ) / (fieldCard : ℝ)) wIn.subfieldExponent +
            Real.rpow ((d'In : ℝ) / (fieldCard : ℝ)) wIn.decodingExponent))
        (wIn.constant * Real.rpow ((1 : ℝ) / (Delta : ℝ)) wIn.degreeExponent)
    with hBIn
  have hδI_le_BIn : δI ≤ BIn := wIn.bound
  have hBIn_nn : 0 ≤ BIn := le_trans hδI_nonneg hδI_le_BIn
  have hCI_pos : 0 < BIn / T5 + 1 := by positivity
  have hδI_bound : δI ≤ (BIn / T5 + 1) * M := by
    have hBIn_le : BIn ≤ (BIn / T5 + 1) * M := by
      have : BIn / T5 * T5 = BIn := by field_simp
      nlinarith [hBIn_nn, hT5pos, hT5leM, this, mul_le_mul_of_nonneg_left hT5leM
        (by positivity : (0:ℝ) ≤ BIn / T5)]
    linarith [hδI_le_BIn]
  -- (2) `(8δO)^{1/33} ≤ CO · M`.
  -- Bound the outer summand through the §9.1 construction witness `δO ≤ wOut.bound`
  -- (`OuterRMRRDeltaBoundWitness`); the resulting fixed nonneg real is absorbed into `M`
  -- (`M ≥ T5 > 0`) with a fixed nonneg coefficient.
  set VO := Real.rpow (2 * 2 ^ (2 : ℕ) * δO) (1 / (2 * 15 + 3)) with hVO
  have hVOnn : 0 ≤ VO := Real.rpow_nonneg (by positivity) _
  -- The §9.1 construction's `OuterRMRRDeltaBoundWitness` bound on δO (the `max3` it provides).
  set BOut :=
      max3
        (wOut.constant *
          Real.rpow (((d'Out * kOut : ℕ) : ℝ) / (fieldCard : ℝ)) wOut.fieldExponent)
        (wOut.constant * Real.rpow (dimOut : ℝ) wOut.dimensionExponent *
          (Real.rpow ((1 : ℝ) / (subfieldOut : ℝ)) wOut.subfieldExponent +
            Real.rpow ((d'Out : ℝ) / (fieldCard : ℝ)) wOut.decodingExponent))
        (wOut.constant * Real.rpow ((1 : ℝ) / (Delta : ℝ)) wOut.degreeExponent)
    with hBOut
  have hδO_le_BOut : δO ≤ BOut := wOut.bound
  have hBOut_nn : 0 ≤ BOut := le_trans hδO_nonneg hδO_le_BOut
  -- The construction bound on δO yields the fixed bounding value VO'.
  set VO' := Real.rpow (2 * 2 ^ (2 : ℕ) * BOut) (1 / (2 * 15 + 3)) with hVO'
  have hVO_le_VO' : VO ≤ VO' := by
    rw [hVO, hVO']
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    nlinarith [hδO_le_BOut, hδO_nonneg, hBOut_nn]
  have hVO'nn : 0 ≤ VO' := Real.rpow_nonneg (by positivity) _
  have hCO_pos : 0 < VO' / T5 + 1 := by positivity
  have hVO_le : VO ≤ (VO' / T5 + 1) * M := by
    have hVO'_le : VO' ≤ (VO' / T5 + 1) * M := by
      have : VO' / T5 * T5 = VO' := by field_simp
      nlinarith [hVO'nn, hT5pos, hT5leM, this, mul_le_mul_of_nonneg_left hT5leM
        (by positivity : (0:ℝ) ≤ VO' / T5)]
    linarith [hVO_le_VO']
  -- (3) `(4√(dc/|F|))^{1/16} ≤ CD · M`.
  -- Bound through `dc ≤ d'` (the inner-code distance uses the composed `d'_c ≤ d'`).
  set VD := Real.rpow (2 * 2 * Real.sqrt ((dc : ℝ) / (fieldCard : ℝ))) (1 / (15 + 1)) with hVD
  have hVDnn : 0 ≤ VD := Real.rpow_nonneg (by positivity) _
  set VD' := Real.rpow (2 * 2 * Real.sqrt ((d' : ℝ) / (fieldCard : ℝ))) (1 / (15 + 1)) with hVD'
  have hdcF : (dc : ℝ) / (fieldCard : ℝ) ≤ (d' : ℝ) / (fieldCard : ℝ) := by
    have hdcd' : (dc : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hdc_le
    gcongr
  have hVD_le_VD' : VD ≤ VD' := by
    rw [hVD, hVD']
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    have hsq : Real.sqrt ((dc : ℝ) / (fieldCard : ℝ)) ≤
        Real.sqrt ((d' : ℝ) / (fieldCard : ℝ)) := Real.sqrt_le_sqrt hdcF
    nlinarith [hsq, Real.sqrt_nonneg ((dc : ℝ) / (fieldCard : ℝ))]
  have hVD'nn : 0 ≤ VD' := Real.rpow_nonneg (by positivity) _
  have hCD_pos : 0 < VD' / T5 + 1 := by positivity
  have hVD_le : VD ≤ (VD' / T5 + 1) * M := by
    have hVD'_le : VD' ≤ (VD' / T5 + 1) * M := by
      have : VD' / T5 * T5 = VD' := by field_simp
      nlinarith [hVD'nn, hT5pos, hT5leM, this, mul_le_mul_of_nonneg_left hT5leM
        (by positivity : (0:ℝ) ≤ VD' / T5)]
    linarith [hVD_le_VD']
  -- Assemble the `FinalRMRRDeltaBoundWitness`.
  refine
    { constant := (BIn / T5 + 1) + (VO' / T5 + 1) + (VD' / T5 + 1)
      fieldExponent := fE
      deltaExponent := 1
      subfieldExponent := sE
      degreeExponent := gE
      finalDeltaExponent := fdE
      dimensionExponentK := dimE
      dimensionExponentF := dimE
      constant_pos := by linarith [hCI_pos, hCO_pos, hCD_pos]
      fieldExponent_pos := wIn.fieldExponent_pos
      deltaExponent_pos := by norm_num
      subfieldExponent_pos := wIn.subfieldExponent_pos
      degreeExponent_pos := wIn.decodingExponent_pos
      finalDeltaExponent_pos := wIn.degreeExponent_pos
      dimensionExponentK_nonneg := wIn.dimensionExponent_nonneg
      dimensionExponentF_nonneg := wIn.dimensionExponent_nonneg
      bound := ?_ }
  -- The composed δ_min is `max3 δI VO VD`; bound each summand by `constant · M`.
  show lemma161DeltaMin 2 15 δO δI dc fieldCard ≤
    ((BIn / T5 + 1) + (VO' / T5 + 1) + (VD' / T5 + 1)) * M
  have hcdef : lemma161DeltaMin 2 15 δO δI dc fieldCard = max3 δI VO VD := by
    rw [hVO, hVD]; rfl
  rw [hcdef]
  unfold max3
  refine max_le ?_ (max_le ?_ ?_)
  · -- δI ≤ (BIn/T5+1)·M ≤ constant·M
    refine le_trans hδI_bound ?_
    apply mul_le_mul_of_nonneg_right _ hMnn
    linarith [le_of_lt hCO_pos, le_of_lt hCD_pos]
  · -- VO ≤ (VO'/T5+1)·M ≤ constant·M
    refine le_trans hVO_le ?_
    apply mul_le_mul_of_nonneg_right _ hMnn
    linarith [le_of_lt hCI_pos, le_of_lt hCD_pos]
  · -- VD ≤ (VD'/T5+1)·M ≤ constant·M
    refine le_trans hVD_le ?_
    apply mul_le_mul_of_nonneg_right _ hMnn
    linarith [le_of_lt hCI_pos, le_of_lt hCO_pos]

/-- **`S·x^{1/n} < 1` from the `(1/S)^n` base budget.**  If `0 ≤ x < (1/S)^n` (the absorption
budget already in the perfect-power form the §16 `rpow` terms need), `0 < S`, `0 < n`, then the
scaled `n`-th root `S·x^{1/n} < 1`.  Strict `rpow` monotonicity sends `x < (1/S)^n` to
`x^{1/n} < ((1/S)^n)^{1/n} = 1/S`, and `S·(1/S) = 1`. -/
theorem mul_rpow_one_div_lt_one (x S : ℝ) (n : ℕ)
    (hSpos : 0 < S) (hn : 0 < n) (hx : 0 ≤ x) (hbound : x < ((1 : ℝ) / S) ^ n) :
    S * Real.rpow x ((1 : ℝ) / (n : ℝ)) < 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hexp : (0 : ℝ) < (1 : ℝ) / (n : ℝ) := by positivity
  have hSinv_pos : (0 : ℝ) < (1 : ℝ) / S := by positivity
  -- `x^{1/n} < ((1/S)^n)^{1/n} = 1/S`.
  have hstep : Real.rpow x ((1 : ℝ) / (n : ℝ)) <
      Real.rpow (((1 : ℝ) / S) ^ n) ((1 : ℝ) / (n : ℝ)) :=
    Real.rpow_lt_rpow hx hbound hexp
  have heval : Real.rpow (((1 : ℝ) / S) ^ n) ((1 : ℝ) / (n : ℝ)) = (1 : ℝ) / S := by
    rw [show (1 : ℝ) / (n : ℝ) = ((n : ℝ))⁻¹ from one_div _]
    exact Real.pow_rpow_inv_natCast hSinv_pos.le (Nat.pos_iff_ne_zero.mp hn)
  rw [heval] at hstep
  calc S * Real.rpow x ((1 : ℝ) / (n : ℝ)) < S * ((1 : ℝ) / S) :=
        mul_lt_mul_of_pos_left hstep hSpos
    _ = 1 := by field_simp

/-- **§16 outer composed term `S·(2·b₁²·δO)^{1/(2b₂+3)} < 1` from a scaled δO budget.**  With
`exp = 2b₂+3` a positive nat and `c = 2·b₁² ≥ 0`, this reduces the outer `rpow` term of
`lemma161DeltaMin_scale_lt_one` to the plain product budget `(c·S^{exp})·δO < 1` (i.e.
`c·δO < (1/S)^{exp}`), which the `rdr_T(√(rdr_T(·)))` absorption chain supplies via
`rightDegreeReductionDeltaMin_chain_scale_lt_one` at scale `c·S^{exp}`. -/
theorem mul_rpow_scale_branch_lt_one (c δO S : ℝ) (n : ℕ)
    (hSpos : 0 < S) (hn : 0 < n) (hc : 0 ≤ c) (hδO : 0 ≤ δO)
    (hbudget : (c * S ^ n) * δO < 1) :
    S * Real.rpow (c * δO) ((1 : ℝ) / (n : ℝ)) < 1 := by
  refine mul_rpow_one_div_lt_one (c * δO) S n hSpos hn (mul_nonneg hc hδO) ?_
  -- `c·δO < (1/S)^n` from `(c·S^n)·δO < 1`.
  have hSn_pos : (0 : ℝ) < S ^ n := by positivity
  rw [div_pow, one_pow, lt_div_iff₀ hSn_pos]
  nlinarith [hbudget]

/-- §16 inner-code-distance term `S·(2·b₁·√(dc/|F|))^{1/(b₂+1)} < 1` from the natural-number
field budget `16·S^{2·(b₂+1)}·dc + 1 ≤ |F|`.

With `b₁ = 2` and `b₂ = 15` the §16 distance term of `lemma161DeltaMin` is
`S·(4·√(dc/|F|))^{1/16}`.  By `mul_rpow_one_div_lt_one` (exponent `1/16`, `n = b₂+1 = 16`) it
suffices to bound `4·√(dc/|F|) < (1/S)^16`.  From the integer field-size floor
`16·S^32·dc + 1 ≤ |F|` (the §9.6 Corollary 17 "choose `|F|` large enough" budget at scale
`16·S^32`) we get `dc/|F| < 1/(16·S^32)`, hence `√(dc/|F|) < 1/(4·S^16)` and
`4·√(dc/|F|) < 1/S^16 = (1/S)^16`. -/
theorem mul_rpow_distance_branch_lt_one (Snat : ℕ) (dc fieldCard : ℕ)
    (hS : 1 ≤ Snat)
    (hbudget : 16 * (Snat ^ (32 : ℕ)) * dc + 1 ≤ fieldCard) :
    (Snat : ℝ) *
        Real.rpow (2 * 2 * Real.sqrt ((dc : ℝ) / (fieldCard : ℝ))) (1 / ((15 : ℝ) + 1)) < 1 := by
  set S : ℝ := (Snat : ℝ) with hSdef
  have hSpos : 0 < S := by rw [hSdef]; exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hS
  -- Reshape the exponent `1/(15+1) = 1/16`.
  rw [show (15 : ℝ) + 1 = ((16 : ℕ) : ℝ) by norm_num,
    show (2 : ℝ) * 2 = (4 : ℝ) by norm_num]
  refine mul_rpow_one_div_lt_one (4 * Real.sqrt ((dc : ℝ) / (fieldCard : ℝ))) S 16 hSpos
    (by norm_num) (by positivity) ?_
  -- It remains to show `4·√(dc/|F|) < (1/S)^16`.
  -- Field cardinality is positive (it bounds `16·S^32·dc + 1 ≥ 1`).
  have hFpos : 0 < fieldCard := by
    have : 1 ≤ fieldCard := le_trans (Nat.le_add_left _ _) hbudget
    omega
  have hFposR : (0 : ℝ) < (fieldCard : ℝ) := by exact_mod_cast hFpos
  have hS16pos : (0 : ℝ) < S ^ (16 : ℕ) := by positivity
  -- `16·S^32·dc < |F|` over ℝ.
  have hbudgetR : (16 : ℝ) * (S ^ (32 : ℕ)) * (dc : ℝ) < (fieldCard : ℝ) := by
    have hnat : (16 : ℝ) * ((Snat : ℝ) ^ (32 : ℕ)) * (dc : ℝ) + 1 ≤ (fieldCard : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hbudget
      push_cast at this ⊢
      linarith
    rw [hSdef]; linarith [hnat]
  -- `dc/|F| < 1/(16·S^32)`.
  have hratio : (dc : ℝ) / (fieldCard : ℝ) < 1 / (16 * S ^ (32 : ℕ)) := by
    rw [div_lt_div_iff₀ hFposR (by positivity)]
    nlinarith [hbudgetR]
  -- `√(16·S^32) = 4·S^16`.
  have hsqrt16 : Real.sqrt (16 * S ^ (32 : ℕ)) = 4 * S ^ (16 : ℕ) := by
    rw [show (16 : ℝ) * S ^ (32 : ℕ) = (4 * S ^ (16 : ℕ)) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  -- `√(dc/|F|) < 1/(4·S^16)` using `√(1/(16·S^32)) = 1/(4·S^16)`.
  have hsqrtbound : Real.sqrt ((dc : ℝ) / (fieldCard : ℝ)) < 1 / (4 * S ^ (16 : ℕ)) := by
    have hratio_nn : (0 : ℝ) ≤ (dc : ℝ) / (fieldCard : ℝ) := by positivity
    have hstep : Real.sqrt ((dc : ℝ) / (fieldCard : ℝ)) <
        Real.sqrt (1 / (16 * S ^ (32 : ℕ))) := Real.sqrt_lt_sqrt hratio_nn hratio
    rw [Real.sqrt_div' 1 (by positivity), Real.sqrt_one, hsqrt16] at hstep
    exact hstep
  -- `4·√(dc/|F|) < 1/S^16 = (1/S)^16`.
  have hS16ne : S ^ (16 : ℕ) ≠ 0 := ne_of_gt hS16pos
  calc 4 * Real.sqrt ((dc : ℝ) / (fieldCard : ℝ))
      < 4 * (1 / (4 * S ^ (16 : ℕ))) := by
        apply mul_lt_mul_of_pos_left hsqrtbound (by norm_num)
    _ = (1 / S) ^ (16 : ℕ) := by
        rw [div_pow, one_pow]
        field_simp

/-- §16/Lemma 16.1 composed `δ_min · S < 1` (scaled absorption).
Generalizes `lemma161DeltaMin_lt_one_of` to the §9.6 Corollary 17 `coreExternals` shape, where
the composed `δ_min` is multiplied by a §18 list-size scale `S ≥ 1` (e.g. `2`, `32770`,
`67178501`).  Since `lemma161DeltaMin = max3(…)`, the product `S · max3 = max3(S·δI, S·…, S·…)`
(for `S ≥ 0`), so `S · δ_min < 1` follows from each term being `< 1/S`.  Each `rpow` term is
`< 1/S` exactly when its base is `< (1/S)^{1/exp}`; the hypotheses are stated in that
strengthened base form, so callers supply the absorption-strength field bounds. -/
theorem lemma161DeltaMin_scale_lt_one
    (b₁ b₂ δO δI S : ℝ) (d' fieldCard : ℕ)
    (hS : 1 ≤ S)
    (hInner : S * δI < 1)
    (hOuter :
      S * Real.rpow (2 * b₁ ^ (2 : ℕ) * δO) (1 / (2 * b₂ + 3)) < 1)
    (hDistance :
      S * Real.rpow (2 * b₁ * Real.sqrt ((d' : ℝ) / (fieldCard : ℝ))) (1 / (b₂ + 1)) < 1) :
    S * lemma161DeltaMin b₁ b₂ δO δI d' fieldCard < 1 := by
  have hSpos : 0 < S := lt_of_lt_of_le one_pos hS
  unfold lemma161DeltaMin max3
  -- `S · max(a, max(b,c)) = max(S·a, max(S·b, S·c))`.
  rw [mul_max_of_nonneg _ _ hSpos.le, mul_max_of_nonneg _ _ hSpos.le]
  exact max_lt hInner (max_lt hOuter hDistance)

/-- §16/Lemma 16.1 composed `δ_min < 1` from the three threshold facts.
`lemma161DeltaMin b₁ b₂ δO δI d' |F|` is the `max3` of `δI`, `(2·b₁²·δO)^{1/(2b₂+3)}`,
and `(2·b₁·√(d'/|F|))^{1/(b₂+1)}`.  Each `rpow` term stays `< 1` exactly when its base is
in `[0,1)` (the exponents `1/(2b₂+3)`, `1/(b₂+1)` are positive for `b₂ ≥ 1`).  The three
hypotheses are: the inner threshold `δI < 1`, the outer absorption `2·b₁²·δO < 1`
(with `0 ≤ δO`), and the inner-code distance budget `2·b₁·√(d'/|F|) < 1`. -/
theorem lemma161DeltaMin_lt_one_of
    (b₁ b₂ δO δI : ℝ) (d' fieldCard : ℕ)
    (hb₂ : 1 ≤ b₂)
    (hδI : δI < 1)
    (hδO_nonneg : 0 ≤ δO) (hδO : 2 * b₁ ^ (2 : ℕ) * δO < 1)
    (hdist_nonneg : 0 ≤ 2 * b₁ * Real.sqrt ((d' : ℝ) / (fieldCard : ℝ)))
    (hdist : 2 * b₁ * Real.sqrt ((d' : ℝ) / (fieldCard : ℝ)) < 1) :
    lemma161DeltaMin b₁ b₂ δO δI d' fieldCard < 1 := by
  unfold lemma161DeltaMin max3
  refine max_lt hδI (max_lt ?_ ?_)
  · -- term2: (2·b₁²·δO)^{1/(2b₂+3)} < 1
    apply rpow_lt_one_of_base_lt_one
    · have : (0 : ℝ) ≤ 2 * b₁ ^ (2 : ℕ) := by positivity
      exact mul_nonneg this hδO_nonneg
    · exact hδO
    · have : (0 : ℝ) < 2 * b₂ + 3 := by nlinarith
      positivity
  · -- term3: (2·b₁·√(d'/|F|))^{1/(b₂+1)} < 1
    apply rpow_lt_one_of_base_lt_one hdist_nonneg hdist
    have : (0 : ℝ) < b₂ + 1 := by linarith
    positivity

/-- §9.3 composed block linear base bound.  The §9.2 inner construction's block-bound base
`1 + (k+T) + 4·⌈log₂((k+1)d+1)⌉ + Δ` is `≤ Cb·(1 + k + ⌈log₂(d+2)⌉ + Δ)` (linear in the §9.3
target base), using the clog-of-product split (`lemma93_clog_mul_succ_add_one_le`) and the
linear `T(Δ) ≤ Ct·Δ` bound (`Δ ≥ 1`). -/
theorem section96_composed_block_base_le
    (k d Delta T : ℕ) (Ct : ℝ) (hCt : 0 < Ct)
    (hT : (T : ℝ) ≤ Ct * (Delta : ℝ)) (hDelta : 1 ≤ Delta) :
    ((1 + (k + T) + 4 * Nat.clog 2 ((k + 1) * d + 1) + Delta : ℕ) : ℝ) ≤
      (Ct + 10) * ((1 + k + Nat.clog 2 (d + 2) + Delta : ℕ) : ℝ) := by
  -- Nat split: 4·clog₂((k+1)d+1) ≤ 4·(k + clog₂(d+2) + 1).
  have hclog : Nat.clog 2 ((k + 1) * d + 1) ≤ k + Nat.clog 2 (d + 2) + 1 :=
    lemma93_clog_mul_succ_add_one_le k d
  set L : ℝ := (Nat.clog 2 (d + 2) : ℝ) with hL
  have hLnn : (0 : ℝ) ≤ L := by positivity
  have hknn : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hDnn : (0 : ℝ) ≤ (Delta : ℝ) := by positivity
  have hD1 : (1 : ℝ) ≤ (Delta : ℝ) := by exact_mod_cast hDelta
  -- Cast the LHS, absorbing the clog product via `hclog`.
  have hclogR : ((Nat.clog 2 ((k + 1) * d + 1) : ℕ) : ℝ) ≤ (k : ℝ) + L + 1 := by
    have := (Nat.cast_le (α := ℝ)).mpr hclog
    push_cast at this ⊢
    linarith
  push_cast
  -- BaseOut = 1 + k + L + Δ ≥ 1.
  have hBaseOut : (1 : ℝ) ≤ 1 + (k : ℝ) + L + (Delta : ℝ) := by linarith
  nlinarith [hT, hclogR, mul_nonneg (le_of_lt hCt) hDnn]

/-- §9.3 composed size absorption (Corollary 17).
The §16-composed size `size_out · size_in` is bounded by the §9.3 displayed
`(N + |𝔽|^m) · |𝔽|^{O(1)} · |𝕂|^{2m} · Δ^4`.  The §9.1 outer construction gives
`size_out ≤ C₁·(N+|𝔽|^m)·|𝔽|^{c₁}·|𝔽|^{2m}·Δ²` (its subfield is the full field `|𝔽|`),
and the §9.2 inner one-tuple construction (`N_in = 1`) gives
`size_in ≤ C₂·1·|𝔽|^{c₂·m_in}·Δ²`; multiplying folds all `|𝔽|` powers into a single
`|𝔽|^η` and the `Δ²·Δ² = Δ⁴`.  The §9.3-input subfield factor `|𝕂|^{2m}` is `≥ 1`
(`1 < |𝕂|`), so it is absorbed for free. -/
theorem section96_composed_size_bound
    (sizeOut sizeIn : ℕ) (N Fcard m Kcard Delta : ℕ)
    (C₁ c₁ : ℝ) (hC₁ : 0 < C₁) (hc₁ : 0 ≤ c₁)
    (hOut : (sizeOut : ℝ) ≤
      C₁ * ((N + Fcard ^ m : ℕ) : ℝ) * Real.rpow (Fcard : ℝ) c₁ *
        Real.rpow (Fcard : ℝ) (2 * (m : ℝ)) * (Delta : ℝ) ^ (2 : ℕ))
    (C₂ c₂ : ℝ) (hC₂ : 0 < C₂) (hc₂ : 0 ≤ c₂)
    (hIn : (sizeIn : ℝ) ≤
      C₂ * (1 : ℝ) * Real.rpow (Fcard : ℝ) c₂ * (Delta : ℝ) ^ (2 : ℕ))
    (hF : 0 < Fcard) (hK : 1 ≤ Kcard) :
    ∃ C η : ℝ, 0 < C ∧ 0 ≤ η ∧
      ((sizeOut * sizeIn : ℕ) : ℝ) ≤
        C * ((N + Fcard ^ m : ℕ) : ℝ) *
          Real.rpow (Fcard : ℝ) η *
          Real.rpow (Kcard : ℝ) (2 * (m : ℝ)) *
          (Delta : ℝ) ^ (4 : ℕ) := by
  have hFnn : (0 : ℝ) ≤ (Fcard : ℝ) := by positivity
  have hΔnn : (0 : ℝ) ≤ (Delta : ℝ) := by positivity
  have hNnn : (0 : ℝ) ≤ ((N + Fcard ^ m : ℕ) : ℝ) := by positivity
  have hFpos : (0 : ℝ) < (Fcard : ℝ) := by exact_mod_cast hF
  have hηnn : (0 : ℝ) ≤ c₁ + 2 * (m : ℝ) + c₂ := by
    have : (0 : ℝ) ≤ 2 * (m : ℝ) := by positivity
    linarith
  refine ⟨C₁ * C₂, c₁ + 2 * (m : ℝ) + c₂, by positivity, hηnn, ?_⟩
  rw [Nat.cast_mul]
  have hOutnn : (0 : ℝ) ≤ (sizeOut : ℝ) := by positivity
  have hInnn : (0 : ℝ) ≤ (sizeIn : ℝ) := by positivity
  -- Multiply the two construction bounds.
  have hprod : (sizeOut : ℝ) * (sizeIn : ℝ) ≤
      (C₁ * ((N + Fcard ^ m : ℕ) : ℝ) * Real.rpow (Fcard : ℝ) c₁ *
        Real.rpow (Fcard : ℝ) (2 * (m : ℝ)) * (Delta : ℝ) ^ (2 : ℕ)) *
      (C₂ * (1 : ℝ) * Real.rpow (Fcard : ℝ) c₂ * (Delta : ℝ) ^ (2 : ℕ)) := by
    apply mul_le_mul hOut hIn hInnn
    have h1 : (0 : ℝ) ≤ Real.rpow (Fcard : ℝ) c₁ := Real.rpow_nonneg hFnn _
    have h2 : (0 : ℝ) ≤ Real.rpow (Fcard : ℝ) (2 * (m : ℝ)) := Real.rpow_nonneg hFnn _
    have : (0 : ℝ) ≤ C₁ := le_of_lt hC₁
    positivity
  refine hprod.trans ?_
  -- Combine the `|𝔽|` powers and `Δ` powers; insert `|𝕂|^{2m} ≥ 1`.
  have hKpow : (1 : ℝ) ≤ Real.rpow (Kcard : ℝ) (2 * (m : ℝ)) := by
    apply Real.one_le_rpow (by exact_mod_cast hK)
    positivity
  have hadd1 : Real.rpow (Fcard : ℝ) (c₁ + 2 * (m : ℝ)) =
      Real.rpow (Fcard : ℝ) c₁ * Real.rpow (Fcard : ℝ) (2 * (m : ℝ)) :=
    Real.rpow_add hFpos c₁ (2 * (m : ℝ))
  have hadd2 : Real.rpow (Fcard : ℝ) (c₁ + 2 * (m : ℝ) + c₂) =
      Real.rpow (Fcard : ℝ) (c₁ + 2 * (m : ℝ)) * Real.rpow (Fcard : ℝ) c₂ :=
    Real.rpow_add hFpos (c₁ + 2 * (m : ℝ)) c₂
  have hFcomb : Real.rpow (Fcard : ℝ) c₁ * Real.rpow (Fcard : ℝ) (2 * (m : ℝ)) *
      Real.rpow (Fcard : ℝ) c₂ = Real.rpow (Fcard : ℝ) (c₁ + 2 * (m : ℝ) + c₂) := by
    rw [hadd2, hadd1]
  have hrhs :
      (C₁ * ((N + Fcard ^ m : ℕ) : ℝ) * Real.rpow (Fcard : ℝ) c₁ *
        Real.rpow (Fcard : ℝ) (2 * (m : ℝ)) * (Delta : ℝ) ^ (2 : ℕ)) *
      (C₂ * (1 : ℝ) * Real.rpow (Fcard : ℝ) c₂ * (Delta : ℝ) ^ (2 : ℕ)) =
      (C₁ * C₂) * ((N + Fcard ^ m : ℕ) : ℝ) *
        Real.rpow (Fcard : ℝ) (c₁ + 2 * (m : ℝ) + c₂) * (Delta : ℝ) ^ (4 : ℕ) := by
    rw [← hFcomb]; ring
  rw [hrhs]
  -- Multiply by `|𝕂|^{2m} ≥ 1`.
  have hbase_nn : (0 : ℝ) ≤
      (C₁ * C₂) * ((N + Fcard ^ m : ℕ) : ℝ) *
        Real.rpow (Fcard : ℝ) (c₁ + 2 * (m : ℝ) + c₂) * (Delta : ℝ) ^ (4 : ℕ) := by
    have : (0 : ℝ) ≤ Real.rpow (Fcard : ℝ) (c₁ + 2 * (m : ℝ) + c₂) := Real.rpow_nonneg hFnn _
    positivity
  calc
    (C₁ * C₂) * ((N + Fcard ^ m : ℕ) : ℝ) *
        Real.rpow (Fcard : ℝ) (c₁ + 2 * (m : ℝ) + c₂) * (Delta : ℝ) ^ (4 : ℕ)
        = ((C₁ * C₂) * ((N + Fcard ^ m : ℕ) : ℝ) *
            Real.rpow (Fcard : ℝ) (c₁ + 2 * (m : ℝ) + c₂) * (Delta : ℝ) ^ (4 : ℕ)) * 1 := by
          rw [mul_one]
      _ ≤ ((C₁ * C₂) * ((N + Fcard ^ m : ℕ) : ℝ) *
            Real.rpow (Fcard : ℝ) (c₁ + 2 * (m : ℝ) + c₂) * (Delta : ℝ) ^ (4 : ℕ)) *
            Real.rpow (Kcard : ℝ) (2 * (m : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hKpow hbase_nn
      _ = (C₁ * C₂) * ((N + Fcard ^ m : ℕ) : ℝ) *
            Real.rpow (Fcard : ℝ) (c₁ + 2 * (m : ℝ) + c₂) *
            Real.rpow (Kcard : ℝ) (2 * (m : ℝ)) * (Delta : ℝ) ^ (4 : ℕ) := by ring

/-- §9.3 composed size absorption preserving the subfield factor `|𝕂|^{2m}`.
This sharpens `section96_composed_size_bound` to match the paper: the base of the §9.1
balanced outer construction's `2m` exponent is the subfield cardinality `|𝕂| = p^{g₁}`
(the paper has `|𝕂| ≤ 2^{O(log log n)}`), not the full field `|𝔽|`.  Keeping the
`2m` exponent on `|𝕂|` avoids an artificial `|𝔽|^{2m}` factor.  The outer input here carries
`size_out ≤ C₁·(N+|𝔽|^m)·|𝔽|^{c₁}·|𝕂|^{2m}·Δ²` and the §9.2 inner one-tuple construction
`size_in ≤ C₂·|𝔽|^{c₂}·Δ²`; multiplying folds only the `|𝔽|` powers
(`η = c₁+c₂`, no `+2m`) and the `|𝕂|^{2m}` factor passes through unchanged. -/
theorem section96_composed_size_bound_subfield
    (sizeOut sizeIn : ℕ) (N Fcard m Kcard Delta : ℕ)
    (C₁ c₁ : ℝ) (hC₁ : 0 < C₁) (hc₁ : 0 ≤ c₁)
    (hOut : (sizeOut : ℝ) ≤
      C₁ * ((N + Fcard ^ m : ℕ) : ℝ) * Real.rpow (Fcard : ℝ) c₁ *
        Real.rpow (Kcard : ℝ) (2 * (m : ℝ)) * (Delta : ℝ) ^ (2 : ℕ))
    (C₂ c₂ : ℝ) (hC₂ : 0 < C₂) (hc₂ : 0 ≤ c₂)
    (hIn : (sizeIn : ℝ) ≤
      C₂ * (1 : ℝ) * Real.rpow (Fcard : ℝ) c₂ * (Delta : ℝ) ^ (2 : ℕ))
    (hF : 0 < Fcard) (hK : 1 ≤ Kcard) :
    ∃ C η : ℝ, 0 < C ∧ 0 ≤ η ∧
      ((sizeOut * sizeIn : ℕ) : ℝ) ≤
        C * ((N + Fcard ^ m : ℕ) : ℝ) *
          Real.rpow (Fcard : ℝ) η *
          Real.rpow (Kcard : ℝ) (2 * (m : ℝ)) *
          (Delta : ℝ) ^ (4 : ℕ) := by
  have hFnn : (0 : ℝ) ≤ (Fcard : ℝ) := by positivity
  have hKnn : (0 : ℝ) ≤ (Kcard : ℝ) := by positivity
  have hFpos : (0 : ℝ) < (Fcard : ℝ) := by exact_mod_cast hF
  refine ⟨C₁ * C₂, c₁ + c₂, by positivity, by linarith, ?_⟩
  rw [Nat.cast_mul]
  have hOutnn : (0 : ℝ) ≤ (sizeOut : ℝ) := by positivity
  have hInnn : (0 : ℝ) ≤ (sizeIn : ℝ) := by positivity
  -- Multiply the two construction bounds.
  have hprod : (sizeOut : ℝ) * (sizeIn : ℝ) ≤
      (C₁ * ((N + Fcard ^ m : ℕ) : ℝ) * Real.rpow (Fcard : ℝ) c₁ *
        Real.rpow (Kcard : ℝ) (2 * (m : ℝ)) * (Delta : ℝ) ^ (2 : ℕ)) *
      (C₂ * (1 : ℝ) * Real.rpow (Fcard : ℝ) c₂ * (Delta : ℝ) ^ (2 : ℕ)) := by
    apply mul_le_mul hOut hIn hInnn
    have h1 : (0 : ℝ) ≤ Real.rpow (Fcard : ℝ) c₁ := Real.rpow_nonneg hFnn _
    have h2 : (0 : ℝ) ≤ Real.rpow (Kcard : ℝ) (2 * (m : ℝ)) := Real.rpow_nonneg hKnn _
    have : (0 : ℝ) ≤ C₁ := le_of_lt hC₁
    positivity
  refine hprod.trans (le_of_eq ?_)
  -- Combine the two `|𝔽|` powers (`c₁ + c₂`); the `|𝕂|^{2m}` factor passes through.
  have hFcomb : Real.rpow (Fcard : ℝ) (c₁ + c₂) =
      Real.rpow (Fcard : ℝ) c₁ * Real.rpow (Fcard : ℝ) c₂ := Real.rpow_add hFpos c₁ c₂
  rw [hFcomb]; ring

/-- §9.3 composed size absorption with the composed exponent exposed.

Identical to `section96_composed_size_bound_subfield`, but returns the composed field exponent
`η = c₁ + c₂` explicitly instead of quantifying it existentially. The §9.3 realization can then
carry `η` as data, so that for the concrete balanced construction (`c₁ ≤ 6` from the §10 balanced
base, `c₂ ≤ 6` from the §9.2 Hadamard base) the numeric cap `η ≤ 12` can be proved separately.
The cap is not asserted here, since it depends on the caps `c₁, c₂` of the concrete
constructions. -/
theorem section96_composed_size_bound_subfield_exp
    (sizeOut sizeIn : ℕ) (N Fcard m Kcard Delta : ℕ)
    (C₁ c₁ : ℝ) (hC₁ : 0 < C₁)
    (hOut : (sizeOut : ℝ) ≤
      C₁ * ((N + Fcard ^ m : ℕ) : ℝ) * Real.rpow (Fcard : ℝ) c₁ *
        Real.rpow (Kcard : ℝ) (2 * (m : ℝ)) * (Delta : ℝ) ^ (2 : ℕ))
    (C₂ c₂ : ℝ) (hC₂ : 0 < C₂)
    (hIn : (sizeIn : ℝ) ≤
      C₂ * (1 : ℝ) * Real.rpow (Fcard : ℝ) c₂ * (Delta : ℝ) ^ (2 : ℕ))
    (hF : 0 < Fcard) (hK : 1 ≤ Kcard) :
    ∃ C : ℝ, 0 < C ∧
      C ≤ C₁ * C₂ ∧
      ((sizeOut * sizeIn : ℕ) : ℝ) ≤
        C * ((N + Fcard ^ m : ℕ) : ℝ) *
          Real.rpow (Fcard : ℝ) (c₁ + c₂) *
          Real.rpow (Kcard : ℝ) (2 * (m : ℝ)) *
          (Delta : ℝ) ^ (4 : ℕ) := by
  have hFnn : (0 : ℝ) ≤ (Fcard : ℝ) := by positivity
  have hKnn : (0 : ℝ) ≤ (Kcard : ℝ) := by positivity
  have hFpos : (0 : ℝ) < (Fcard : ℝ) := by exact_mod_cast hF
  refine ⟨C₁ * C₂, by positivity, le_refl _, ?_⟩
  rw [Nat.cast_mul]
  have hInnn : (0 : ℝ) ≤ (sizeIn : ℝ) := by positivity
  have hprod : (sizeOut : ℝ) * (sizeIn : ℝ) ≤
      (C₁ * ((N + Fcard ^ m : ℕ) : ℝ) * Real.rpow (Fcard : ℝ) c₁ *
        Real.rpow (Kcard : ℝ) (2 * (m : ℝ)) * (Delta : ℝ) ^ (2 : ℕ)) *
      (C₂ * (1 : ℝ) * Real.rpow (Fcard : ℝ) c₂ * (Delta : ℝ) ^ (2 : ℕ)) := by
    apply mul_le_mul hOut hIn hInnn
    have h1 : (0 : ℝ) ≤ Real.rpow (Fcard : ℝ) c₁ := Real.rpow_nonneg hFnn _
    have h2 : (0 : ℝ) ≤ Real.rpow (Kcard : ℝ) (2 * (m : ℝ)) := Real.rpow_nonneg hKnn _
    have : (0 : ℝ) ≤ C₁ := le_of_lt hC₁
    positivity
  refine hprod.trans (le_of_eq ?_)
  have hFcomb : Real.rpow (Fcard : ℝ) (c₁ + c₂) =
      Real.rpow (Fcard : ℝ) c₁ * Real.rpow (Fcard : ℝ) c₂ := Real.rpow_add hFpos c₁ c₂
  rw [hFcomb]; ring

/-- §9.3 composed block absorption (Corollary 17).
The §16-composed block `block = degleft_out · block_in` with `degleft_out = T(Δ)²` and the §9.2
inner one-tuple block bound `block_in ≤ C₂·rpow(1 + (k+T) + 4b + Δ) c₂·log|𝔽|`
(`4b = 4·⌈log₂((k+1)d+1)⌉`) is bounded by `C·rpow(1 + k + ⌈log₂(d+2)⌉ + Δ) c·log|𝔽|`.
The inner base is `≤ Cb·BaseOut` (linear, `section96_composed_block_base_le`), so
`rpow(BaseIn) c₂ ≤ rpow Cb c₂ · rpow(BaseOut) c₂`; and `T(Δ)² ≤ Ct²·Δ² ≤ Ct²·rpow(BaseOut) 2`
(`Δ ≤ BaseOut`).  Multiplying folds into `rpow(BaseOut)(2 + c₂)`. -/
theorem section96_composed_block_bound
    (degLeft block : ℕ) (k d Delta Fcard T : ℕ)
    (hdegLeft : degLeft = T ^ (2 : ℕ))
    (Ct : ℝ) (hCt : 0 < Ct) (hT : (T : ℝ) ≤ Ct * (Delta : ℝ)) (hDelta : 1 ≤ Delta)
    (C₂ c₂ : ℝ) (hC₂ : 0 < C₂) (hc₂ : 0 ≤ c₂)
    (hblock :
      (block : ℝ) ≤
        C₂ *
          Real.rpow
            ((1 + (k + T) + 4 * Nat.clog 2 ((k + 1) * d + 1) + Delta : ℕ) : ℝ) c₂ *
          PCP.logNatSize Fcard) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((degLeft * block : ℕ) : ℝ) ≤
        C *
          Real.rpow ((1 + k + Nat.clog 2 (d + 2) + Delta : ℕ) : ℝ) c *
          PCP.logNatSize Fcard := by
  classical
  set BaseOut : ℝ := ((1 + k + Nat.clog 2 (d + 2) + Delta : ℕ) : ℝ) with hBaseOutDef
  have hBaseOut1 : (1 : ℝ) ≤ BaseOut := by
    rw [hBaseOutDef]
    exact_mod_cast (by omega : (1 : ℕ) ≤ 1 + k + Nat.clog 2 (d + 2) + Delta)
  have hBaseOut0 : (0 : ℝ) ≤ BaseOut := le_trans zero_le_one hBaseOut1
  -- Linear base bound: BaseIn ≤ (Ct+10)·BaseOut.
  have hbaseLin :
      ((1 + (k + T) + 4 * Nat.clog 2 ((k + 1) * d + 1) + Delta : ℕ) : ℝ) ≤
        (Ct + 10) * BaseOut := by
    rw [hBaseOutDef]; exact section96_composed_block_base_le k d Delta T Ct hCt hT hDelta
  have hCb_pos : (0 : ℝ) < Ct + 10 := by linarith
  have hBaseIn0 : (0 : ℝ) ≤
      ((1 + (k + T) + 4 * Nat.clog 2 ((k + 1) * d + 1) + Delta : ℕ) : ℝ) := by positivity
  -- `BaseIn^{c₂} ≤ ((Ct+10)·BaseOut)^{c₂} = (Ct+10)^{c₂} · BaseOut^{c₂}`.
  have hrpow_base :
      Real.rpow
          ((1 + (k + T) + 4 * Nat.clog 2 ((k + 1) * d + 1) + Delta : ℕ) : ℝ) c₂ ≤
        Real.rpow (Ct + 10) c₂ * Real.rpow BaseOut c₂ := by
    calc
      Real.rpow
            ((1 + (k + T) + 4 * Nat.clog 2 ((k + 1) * d + 1) + Delta : ℕ) : ℝ) c₂
          ≤ Real.rpow ((Ct + 10) * BaseOut) c₂ :=
            Real.rpow_le_rpow hBaseIn0 hbaseLin hc₂
      _ = Real.rpow (Ct + 10) c₂ * Real.rpow BaseOut c₂ :=
            Real.mul_rpow (le_of_lt hCb_pos) hBaseOut0
  -- `T² ≤ Ct²·Δ² ≤ Ct²·BaseOut²`.
  have hΔ_le_BaseOut : (Delta : ℝ) ≤ BaseOut := by
    rw [hBaseOutDef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k,
      Nat.cast_nonneg (α := ℝ) (Nat.clog 2 (d + 2))]
  have hTnn : (0 : ℝ) ≤ (T : ℝ) := by positivity
  have hrpow2 : Real.rpow BaseOut 2 = BaseOut ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast BaseOut 2]; norm_num
  have hT2 : (T : ℝ) ^ (2 : ℕ) ≤ Ct ^ (2 : ℕ) * Real.rpow BaseOut 2 := by
    rw [hrpow2]
    have hTle : (T : ℝ) ≤ Ct * BaseOut :=
      le_trans hT (mul_le_mul_of_nonneg_left hΔ_le_BaseOut (le_of_lt hCt))
    calc
      (T : ℝ) ^ (2 : ℕ) ≤ (Ct * BaseOut) ^ (2 : ℕ) := by gcongr
      _ = Ct ^ (2 : ℕ) * BaseOut ^ (2 : ℕ) := by ring
  refine ⟨Ct ^ (2 : ℕ) * (C₂ * Real.rpow (Ct + 10) c₂), 2 + c₂, ?_, by positivity, ?_⟩
  · have : (0 : ℝ) < Real.rpow (Ct + 10) c₂ := Real.rpow_pos_of_pos hCb_pos _
    positivity
  rw [Nat.cast_mul, hdegLeft]
  have hblocknn : (0 : ℝ) ≤ (block : ℝ) := by positivity
  have hLnn : (0 : ℝ) ≤ PCP.logNatSize Fcard := le_of_lt (logNatSize_pos _)
  -- `BaseOut^2 · BaseOut^{c₂} = BaseOut^{2+c₂}`.
  have hsplit : Real.rpow BaseOut (2 + c₂) = Real.rpow BaseOut 2 * Real.rpow BaseOut c₂ :=
    Real.rpow_add (lt_of_lt_of_le zero_lt_one hBaseOut1) 2 c₂
  push_cast
  -- Bound `block` by its inner witness in the BaseOut form.
  have hblock' : (block : ℝ) ≤
      C₂ * (Real.rpow (Ct + 10) c₂ * Real.rpow BaseOut c₂) *
        PCP.logNatSize Fcard := by
    refine le_trans hblock ?_
    apply mul_le_mul_of_nonneg_right _ hLnn
    exact mul_le_mul_of_nonneg_left hrpow_base (le_of_lt hC₂)
  have hbB2nn : (0 : ℝ) ≤ Ct ^ (2 : ℕ) * Real.rpow BaseOut 2 := by
    have : (0 : ℝ) ≤ Real.rpow BaseOut 2 := Real.rpow_nonneg hBaseOut0 (2 : ℝ); positivity
  calc
    ((T : ℝ) ^ (2 : ℕ)) * (block : ℝ)
        ≤ (Ct ^ (2 : ℕ) * Real.rpow BaseOut 2) *
            (C₂ *
              (Real.rpow (Ct + 10) c₂ * Real.rpow BaseOut c₂) *
              PCP.logNatSize Fcard) :=
          mul_le_mul hT2 hblock' hblocknn hbB2nn
    _ = Ct ^ (2 : ℕ) * (C₂ * Real.rpow (Ct + 10) c₂) *
          Real.rpow BaseOut (2 + c₂) * PCP.logNatSize Fcard := by
          rw [hsplit]; ring

/-- The §16/Lemma 16.1 composed list bound is polynomial (`b₁=2`, `b₂=15`, outer
`l_max,out(δ) = 2/δ^15`).  Computing
`lemma161ListMax 2 15 l_max,out(δ) = (2/δ^15)·l_max,out((1/8)·δ^33)
  = (2/δ^15)·(2/((1/8)·δ^33)^15) = 4·8^15·(1/δ)^510`,
so the composed bound is `C·(1/δ)^e` with `C = 4·8^15`, `e = 510`
(the paper's `l_max(δ) ≤ 1/δ^{O(1)}`). -/
noncomputable def lemma161ListMax_polynomial_of
    (lMaxOut : ℝ → ℝ) (hlm : ∀ δ : ℝ, lMaxOut δ = 2 / δ ^ (15 : ℕ)) :
    PolynomialListBoundWitness
      (fun δ => lemma161ListMax 2 15 lMaxOut δ) where
  constant := 4 * 8 ^ (15 : ℕ)
  exponent := 510
  constant_pos := by positivity
  exponent_nonneg := by norm_num
  bound := by
    intro δ hδpos _
    -- `lemma161ListMax` evaluates to the bound exactly.
    apply le_of_eq
    show lemma161ListMax 2 15 lMaxOut δ =
      (4 * 8 ^ (15 : ℕ)) * Real.rpow (PCP.inverseErrorScale δ) 510
    rw [PCP.inverseErrorScale]
    unfold lemma161ListMax
    rw [hlm]
    -- Turn all `rpow`s with natural exponents into nat powers.
    have hexp : (2 : ℝ) * (15 : ℝ) + 3 = 33 := by norm_num
    rw [hexp]
    have hrδ15 : Real.rpow δ 15 = δ ^ (15 : ℕ) := Real.rpow_natCast δ 15
    have hrδ33 : Real.rpow δ 33 = δ ^ (33 : ℕ) := Real.rpow_natCast δ 33
    have hrinv : Real.rpow (1 / δ) 510 = (1 / δ) ^ (510 : ℕ) := Real.rpow_natCast (1 / δ) 510
    rw [hrδ15, hrδ33, hrinv]
    -- A field identity in `δ`, with `δ > 0`.
    have hδne : δ ≠ 0 := ne_of_gt hδpos
    field_simp
    ring

/-- The §9.2 construction has the paper's exact `l_max(δ) = 2 / δ^15`, in §16's `rpow` form. -/
theorem section96RunInnerProducer_listMax_eq_rpow
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd))
    (δ : ℝ) :
    (section96RunInnerProducer family sel ldData).algorithm.quality.listMax.bound δ =
      2 / Real.rpow δ (15 : ℝ) := by
  rw [(section96RunInnerProducer family sel ldData).listMax_eq δ]
  change 2 / δ ^ (15 : ℕ) = 2 / δ ^ (15 : ℝ)
  exact congrArg (fun x : ℝ => 2 / x) (Real.rpow_natCast δ 15).symm

/-- The §16 inner-list side condition for the selected §9.2 construction, with `b₁ = 2` and
`b₂ = 15`. -/
theorem section96RunInnerProducer_listMax_bound
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd)) :
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      (section96RunInnerProducer family sel ldData).algorithm.quality.listMax.bound δ ≤
        (2 : ℝ) / Real.rpow δ (15 : ℝ) := by
  intro δ _ _
  rw [section96RunInnerProducer_listMax_eq_rpow family sel ldData δ]

/--
The §9.3 §16-composition geometry data over the concrete §9.1/§9.2 outputs.

This record bundles, over a fixed concrete §9.1 outer algorithm `outer` and §9.2 inner
algorithm `inner` (the `.algorithm` fields of the `section96RunOuter/InnerProducer`
outputs), the Definition 7.5 geometry needed by `Lemma161CompositionInput`: the outer
tree-reader geometry bundle (`RMRROuterUniformData`), the inner tree-reader geometry bundle
(`RMRPRInnerUniformData`), and the §16 composition geometry bundle
(`Lemma93GeometryData`), together with `outer`'s depth-1 fact and the §16 matching
side conditions (`inner_source_eq`, the field-card matches, the tuple-arity/count
matches, the depth bound, the `b₁`/`b₂` polynomial-list parameters, the inner list
bound, and the composed `δ_min < 1`).

The abstract `RMRRConstructionAlgorithm`/`RMRPRConstructionAlgorithm` expose no tree or
codeword structure (the per-tuple graph `instanceOf tuple` is opaque), so the geometry is
carried by the three bundle fields.  `section96CompositionInput_of` builds
`Lemma161CompositionInput` from this record. -/
structure Section96CompositionData
    (outer : RMRRConstructionAlgorithm) (inner : RMRPRConstructionAlgorithm) where
  /-- `outer.params.depth = 1` (from the §9.1 construction output's `depth_eq`). -/
  outer_depth_eq_one : outer.params.depth = 1
  /-- The §9.1 outer tree-reader geometry data. -/
  outerData : RMRROuterUniformData outer
  /-- The §9.2 inner tree-reader geometry data. -/
  innerData : RMRPRInnerUniformData inner
  /-- The §16 composition geometry data, over the outer reader built from `outerData` and the
  inner algorithm. -/
  geometryData :
    Lemma93GeometryData outer (lemma91OuterTreeReader outer outer_depth_eq_one outerData) inner
  /-- §16 matching: the inner source domain is the outer target domain. -/
  inner_source_eq : inner.source = outer.target
  /-- §16 matching: the outer source/target share the field cardinality. -/
  outer_same_field : outer.source.fieldCard = outer.target.fieldCard
  /-- §16 matching: the inner target shares the outer target field cardinality. -/
  inner_target_same_field : inner.target.fieldCard = outer.target.fieldCard
  /-- §16 matching: inner arity = outer arity + the right-degree × depth queried block. -/
  inner_tupleArity_eq :
    inner.tupleArity = outer.tupleArity + outer.params.degRight * outer.params.depth
  /-- §16 matching: the inner construction handles one tuple at a time. -/
  inner_tupleCount_eq : inner.tupleCount = 1
  /-- §16 matching: the outer depth fits inside the outer target decoding degree. -/
  outer_depth_le_decoding : outer.params.depth ≤ outer.target.decodingDegree
  /-- §16 polynomial-list parameter `b₁`. -/
  b₁ : ℝ
  /-- §16 polynomial-list parameter `b₂`. -/
  b₂ : ℝ
  /-- `1 ≤ b₁`. -/
  b₁_ge_one : 1 ≤ b₁
  /-- `1 ≤ b₂`. -/
  b₂_ge_one : 1 ≤ b₂
  /-- The inner polynomial list bound `l_max(δ) ≤ b₁/δ^{b₂}` (`l_max(δ) = 2/δ^15`). -/
  inner_list_bound :
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      inner.quality.listMax.bound δ ≤ b₁ / Real.rpow δ b₂
  /-- The composed §16 `δ_min < 1` (the final RM-RR threshold). -/
  composed_deltaMin_lt_one :
    lemma161DeltaMin b₁ b₂ outer.quality.deltaMin inner.quality.deltaMin
      outer.target.decodingDegree outer.target.fieldCard < 1

/--
Assemble `Section96CompositionData` with `outerData` taken from the construction.

Over the §9.6-selected construction outputs, the outer tree-reader geometry `outerData` is
`section96OuterData_of`, and the outer depth-1 fact is `(section96RunOuterProducer …).depth_eq`.
The inner algorithm, `innerData`, `geometryData` and the §16 matching side conditions are
arguments, copied into the record unchanged. -/
noncomputable def section96CompositionData_outerFromProducer
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldDataOuter : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (inner : RMRPRConstructionAlgorithm)
    (innerData : RMRPRInnerUniformData inner)
    (geometryData :
      Lemma93GeometryData (section96RunOuterProducer family sel ldDataOuter).algorithm
        (lemma91OuterTreeReader (section96RunOuterProducer family sel ldDataOuter).algorithm
          (section96RunOuterProducer family sel ldDataOuter).depth_eq
          (section96OuterData_of family sel ldDataOuter))
        inner)
    (inner_source_eq :
      inner.source = (section96RunOuterProducer family sel ldDataOuter).algorithm.target)
    (outer_same_field :
      (section96RunOuterProducer family sel ldDataOuter).algorithm.source.fieldCard =
        (section96RunOuterProducer family sel ldDataOuter).algorithm.target.fieldCard)
    (inner_target_same_field :
      inner.target.fieldCard =
        (section96RunOuterProducer family sel ldDataOuter).algorithm.target.fieldCard)
    (inner_tupleArity_eq :
      inner.tupleArity =
        (section96RunOuterProducer family sel ldDataOuter).algorithm.tupleArity +
          (section96RunOuterProducer family sel ldDataOuter).algorithm.params.degRight *
            (section96RunOuterProducer family sel ldDataOuter).algorithm.params.depth)
    (inner_tupleCount_eq : inner.tupleCount = 1)
    (outer_depth_le_decoding :
      (section96RunOuterProducer family sel ldDataOuter).algorithm.params.depth ≤
        (section96RunOuterProducer family sel ldDataOuter).algorithm.target.decodingDegree)
    (b₁ b₂ : ℝ) (b₁_ge_one : 1 ≤ b₁) (b₂_ge_one : 1 ≤ b₂)
    (inner_list_bound :
      ∀ δ : ℝ, 0 < δ → δ < 1 → inner.quality.listMax.bound δ ≤ b₁ / Real.rpow δ b₂)
    (composed_deltaMin_lt_one :
      lemma161DeltaMin b₁ b₂
        (section96RunOuterProducer family sel ldDataOuter).algorithm.quality.deltaMin
        inner.quality.deltaMin
        (section96RunOuterProducer family sel ldDataOuter).algorithm.target.decodingDegree
        (section96RunOuterProducer family sel ldDataOuter).algorithm.target.fieldCard < 1) :
    Section96CompositionData (section96RunOuterProducer family sel ldDataOuter).algorithm inner where
  outer_depth_eq_one := (section96RunOuterProducer family sel ldDataOuter).depth_eq
  outerData := section96OuterData_of family sel ldDataOuter
  innerData := innerData
  geometryData := geometryData
  inner_source_eq := inner_source_eq
  outer_same_field := outer_same_field
  inner_target_same_field := inner_target_same_field
  inner_tupleArity_eq := inner_tupleArity_eq
  inner_tupleCount_eq := inner_tupleCount_eq
  outer_depth_le_decoding := outer_depth_le_decoding
  b₁ := b₁
  b₂ := b₂
  b₁_ge_one := b₁_ge_one
  b₂_ge_one := b₂_ge_one
  inner_list_bound := inner_list_bound
  composed_deltaMin_lt_one := composed_deltaMin_lt_one

/--
Assemble `Section96CompositionData` with both `outerData` and `innerData` taken from the
constructions.  Compared with `section96CompositionData_outerFromProducer`, the inner algorithm is
the §9.2 construction output `(section96RunInnerProducer family sel ldDataInner).algorithm`, and
`innerData` is `section96InnerData_of` (built from `lemma92InnerBundle_for`).

The remaining arguments are `geometryData` (the §16 composition geometry `Lemma93GeometryData`),
the matching facts `inner_source_eq`, `inner_tupleArity_eq`, `inner_tupleCount_eq`, and the
composed `δ_min < 1`.  The geometry fields (`innerCodeword`, `innerCodeword_reads`,
`innerCodeword_treeConsistent`, `outerCompletion`) refer to the concrete RM ⋄ Had polynomial
witnesses, which the abstract `FunctionDomain` construction outputs do not expose; `outerCompletion`
also carries the per-label versus single-message reconciliation of the §16 greedy step
(Definition 7.5(4)/(5)).  The field-card, depth, and inner-list side conditions are proved here
from the §9.1/§9.2 construction outputs, with the paper's `b₁ = 2`, `b₂ = 15`. -/
noncomputable def section96CompositionData_fromProducer
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldDataOuter : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd))
    (geometryData :
      Lemma93GeometryData (section96RunOuterProducer family sel ldDataOuter).algorithm
        (lemma91OuterTreeReader (section96RunOuterProducer family sel ldDataOuter).algorithm
          (section96RunOuterProducer family sel ldDataOuter).depth_eq
          (section96OuterData_of family sel ldDataOuter))
        (section96RunInnerProducer family sel ldDataInner).algorithm)
    (inner_source_eq :
      (section96RunInnerProducer family sel ldDataInner).algorithm.source =
        (section96RunOuterProducer family sel ldDataOuter).algorithm.target)
    (inner_tupleArity_eq :
      (section96RunInnerProducer family sel ldDataInner).algorithm.tupleArity =
        (section96RunOuterProducer family sel ldDataOuter).algorithm.tupleArity +
          (section96RunOuterProducer family sel ldDataOuter).algorithm.params.degRight *
            (section96RunOuterProducer family sel ldDataOuter).algorithm.params.depth)
    (inner_tupleCount_eq :
      (section96RunInnerProducer family sel ldDataInner).algorithm.tupleCount = 1)
    (composed_deltaMin_lt_one :
      lemma161DeltaMin (2 : ℝ) (15 : ℝ)
        (section96RunOuterProducer family sel ldDataOuter).algorithm.quality.deltaMin
        (section96RunInnerProducer family sel ldDataInner).algorithm.quality.deltaMin
        (section96RunOuterProducer family sel ldDataOuter).algorithm.target.decodingDegree
        (section96RunOuterProducer family sel ldDataOuter).algorithm.target.fieldCard < 1) :
    Section96CompositionData (section96RunOuterProducer family sel ldDataOuter).algorithm
      (section96RunInnerProducer family sel ldDataInner).algorithm where
  outer_depth_eq_one := (section96RunOuterProducer family sel ldDataOuter).depth_eq
  outerData := section96OuterData_of family sel ldDataOuter
  innerData := section96InnerData_of family sel ldDataInner
  geometryData := geometryData
  inner_source_eq := inner_source_eq
  outer_same_field := section96RunOuterProducer_same_field family sel ldDataOuter
  inner_target_same_field :=
    section96RunInnerProducer_target_same_field family sel ldDataOuter ldDataInner
  inner_tupleArity_eq := inner_tupleArity_eq
  inner_tupleCount_eq := inner_tupleCount_eq
  outer_depth_le_decoding := section96RunOuterProducer_depth_le_decoding family sel ldDataOuter
  b₁ := 2
  b₂ := 15
  b₁_ge_one := by norm_num
  b₂_ge_one := by norm_num
  inner_list_bound := section96RunInnerProducer_listMax_bound family sel ldDataInner
  composed_deltaMin_lt_one := composed_deltaMin_lt_one

/--
Field-level §9.3 geometry extraction data, before inserting the outer reader's canonical
leaf-labelling surjectivity.

This is the composition geometry needed over the selected §9.1/§9.2 construction outputs. It
omits `outerOmegaToLeaf_surjective`: for the §9.6-selected constructions that fact is not a
geometry input, because the outer reader is built from `RMRROuterUniformData.omegaToLeafEquiv`.
-/
structure Lemma93GeometryExtractionData
    (outer : RMRRConstructionAlgorithm) (outerTree : RMRRTreeReaderData outer)
    (inner : RMRPRConstructionAlgorithm) where
  innerSourceEquiv : inner.sourceDomain.Point ≃ outer.targetDomain.Point
  innerValueEquiv : inner.sourceDomain.Value ≃ outer.targetDomain.Value
  targetValueEquiv : inner.targetDomain.Value ≃ outer.sourceDomain.Value
  targetPointNonempty : Nonempty inner.targetDomain.Point
  omegaNonempty : Nonempty inner.uniform.Omega
  innerMsgToOuterTarget : inner.sourceDomain.Decoded → outer.targetDomain.Decoded
  edgeQueriedPoint :
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point) →
      (outer.instanceOf tuple).evalGraph.graph.B →
      Fin (outer.params.degRight * outer.params.depth) → inner.sourceDomain.Point
  edgePathSlot :
    (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point) →
      (e_out : (outer.instanceOf tuple).evalGraph.graph.Edge) →
      Fin outer.params.depth → Fin (outer.params.degRight * outer.params.depth)
  innerEvalAtSlot :
    (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point) →
      inner.targetDomain.Decoded → Fin inner.tupleArity → inner.sourceDomain.Value
  innerCodeword :
    (f : outer.sourceDomain.Encoded) →
      (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point) →
      (outer.instanceOf tuple).evalGraph.graph.B → inner.sourceDomain.Encoded
  innerEvalAtSlot_eq :
    ∀ (tuple : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point)
      (b : (inner.instanceOf tuple).evalGraph.base.graph.B)
      (σ : inner.targetDomain.Decoded)
      (j : Fin inner.tupleArity),
      innerEvalAtSlot tuple σ j =
        (inner.instanceOf tuple).evalGraph.base.eval b σ j
  innerMsgToOuterTarget_value :
    ∀ (fin : inner.sourceDomain.Decoded) (p : outer.targetDomain.Point),
      (innerMsgToOuterTarget fin).1 p =
        innerValueEquiv (fin.1 (innerSourceEquiv.symm p))
  edgeQueriedPoint_spec :
    ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
      (e_out : (outer.instanceOf tuple).evalGraph.graph.Edge)
      (h : Fin outer.params.depth),
      edgeQueriedPoint tuple
          ((outer.instanceOf tuple).evalGraph.graph.right e_out)
          (edgePathSlot tuple e_out h) =
        innerSourceEquiv.symm
          (outerTree.pointSpec tuple
            ((outer.instanceOf tuple).evalGraph.graph.left e_out)
            (outerTree.omegaToLeaf tuple
              ((outer.instanceOf tuple).evalGraph.graph.left e_out)
              (outerTree.readerOmega tuple
                ((outer.instanceOf tuple).evalGraph.graph.label e_out)))
            h)
  targetValueEquiv_factors :
    ∀ (tupleIn : Fin inner.tupleCount → Fin inner.tupleArity → inner.sourceDomain.Point)
      (x : inner.targetDomain.Value),
      targetValueEquiv x =
        outerTree.valueEquiv (innerValueEquiv (inner.targetEvalValueEquiv tupleIn x))
  innerCodeword_reads :
    ∀ (f : outer.sourceDomain.Encoded)
      (tupleD' : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
      (b_out : (outer.instanceOf tupleD').evalGraph.graph.B)
      (q : Fin outer.tupleArity),
      outerTree.valueEquiv
          (innerValueEquiv
            ((FunctionDomain.encodedToDecoded inner.sourceDomain
                (innerCodeword f tupleD' b_out)).1
              (innerSourceEquiv.symm
                (outerTree.targetEvalPoints tupleD' b_out q)))) =
        f.1 (tupleD' ((outer.instanceOf tupleD').evalGraph.tupleIndex b_out) q)
  innerCodeword_treeConsistent :
    ∀ (f : outer.sourceDomain.Encoded)
      (tupleD' : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
      (a_out : (outer.instanceOf tupleD').evalGraph.graph.A)
      (a_in : inner.uniform.A),
      ∃ nodeVal : (outerTree.treeShape tupleD' a_out).Node → outer.targetDomain.Value,
        (∀ (i_out : Fin outer.params.degLeft)
            (_xi_in : inner.uniform.Omega)
            (h : Fin outer.params.depth),
          let e_out := ((outerTree.outEdges tupleD' a_out) i_out).1
          let b_out := (outer.instanceOf tupleD').evalGraph.graph.right e_out
          innerValueEquiv
            ((FunctionDomain.encodedToDecoded inner.sourceDomain
                (innerCodeword f tupleD' b_out)).1
              (edgeQueriedPoint tupleD' b_out (edgePathSlot tupleD' e_out h))) =
            nodeVal ((outerTree.treeShape tupleD' a_out).nodeAt
              (outerTree.omegaToLeaf tupleD' a_out
                (outerTree.readerOmega tupleD'
                  ((outer.instanceOf tupleD').evalGraph.graph.label e_out)))
              ⟨h.1, by
                rw [outerTree.treeShape_depth_eq tupleD' a_out]
                exact Nat.lt_succ_of_lt h.2⟩)) ∧
        (∀ i_out : Fin outer.params.degLeft,
          let e_out := ((outerTree.outEdges tupleD' a_out) i_out).1
          let b_out := (outer.instanceOf tupleD').evalGraph.graph.right e_out
          innerValueEquiv
            ((FunctionDomain.encodedToDecoded inner.sourceDomain
                (innerCodeword f tupleD' b_out)).1
              (inner.uniform.pointAssoc a_in)) =
            nodeVal ((outerTree.treeShape tupleD' a_out).nodeAt
              (outerTree.omegaToLeaf tupleD' a_out
                (outerTree.readerOmega tupleD'
                  ((outer.instanceOf tupleD').evalGraph.graph.label e_out)))
              ⟨(outerTree.treeShape tupleD' a_out).depth, Nat.lt_succ_self _⟩))
  outerCompletion :
    ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
      (a_out : (outer.instanceOf tuple).evalGraph.graph.A)
      (Selected : outerTree.Omega → inner.sourceDomain.Decoded → Prop),
      (∀ xi_out f g, Selected xi_out f → Selected xi_out g → f = g) →
      ((∃ xi_out f, Selected xi_out f) →
        ∃ nodeVal : (outerTree.treeShape tuple a_out).Node → outer.targetDomain.Value,
          ∀ xi_out f, Selected xi_out f →
            ∀ h : Fin outer.params.depth,
              innerValueEquiv
                  (f.1 (innerSourceEquiv.symm
                    (outerTree.pointSpec tuple a_out
                      (outerTree.omegaToLeaf tuple a_out xi_out) h))) =
                nodeVal ((outerTree.treeShape tuple a_out).nodeAt
                  (outerTree.omegaToLeaf tuple a_out xi_out)
                  ⟨h.1, by
                    rw [outerTree.treeShape_depth_eq tuple a_out]
                    exact Nat.lt_succ_of_lt h.2⟩)) →
      ∃ σ : (outer.instanceOf tuple).SigmaA.Decoded,
        (outer.instanceOf tuple).evalGraph.graph.sat a_out σ ∧
          ∀ ξ f, Selected (outerTree.readerOmega tuple ξ) f →
            (outer.instanceOf tuple).evalGraph.graph.proj a_out σ ξ =
              innerMsgToOuterTarget f

/-- The selected §9.1 outer algorithm used in the §9.3 geometry extraction. -/
noncomputable abbrev section96GeometryOuter
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldDataOuter : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd)) :
    RMRRConstructionAlgorithm :=
  (section96RunOuterProducer family sel ldDataOuter).algorithm

/-- The selected §9.2 inner algorithm used in the §9.3 geometry extraction. -/
noncomputable abbrev section96GeometryInner
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd)) :
    RMRPRConstructionAlgorithm :=
  (section96RunInnerProducer family sel ldDataInner).algorithm

/-- The §9.2 inner RM-RPR construction's `targetEvalValueEquiv` is a pure `F`-transport.  The §8.6
switch sets `targetEvalValueEquiv tuple = (valueEquivOfEq (sigmaA_uniform tuple)).symm ≫
A.leftEvalValueEquiv tuple` (over `A = out85_3.algorithm`, the §8.5(3) right-degree-reduced
§12-lifted §10 base), preserved unchanged by the §13 RM-RPR right-degree reducer.  The §10 RM-LPR
base sets `leftEvalValueEquiv = Equiv.refl F`, propagated through the §12 lift
(`substSigmaA_rmLeftPointReader_leftEvalValueEquiv_heq`) and the §8.5(3) reduction
(`Lemma85RMLPRRightDegreeReductionOutput.leftEvalValueEquiv_heq`), so the whole
`targetEvalValueEquiv` carries every value to an `HEq`-equal one.  Inner counterpart of the outer
`lemma91Step3ValueEquiv_apply_heq`. -/
theorem lemma92_innerRMRPR_targetEvalValueEquiv_apply_heq
    (family : BipartiteExpanderFamily)
    (input : Lemma92InnerRMRPRConstructionInput 12 family.toRightDegreeReductionProfile)
    (realization : Lemma92InnerRMRPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input input)
      (lemma92ToLemma81Realization realization))
    (tuple : Fin (lemma92_innerRMRPR_construction_for family input realization ldData).algorithm.tupleCount →
        Fin (lemma92_innerRMRPR_construction_for family input realization ldData).algorithm.tupleArity →
        (lemma92_innerRMRPR_construction_for family input realization ldData).algorithm.sourceDomain.Point)
    (x : (lemma92_innerRMRPR_construction_for family input realization ldData).algorithm.targetDomain.Value) :
    HEq ((lemma92_innerRMRPR_construction_for family input realization ldData).algorithm.targetEvalValueEquiv tuple x) x := by
  classical
  let := realization.fieldF
  let := realization.fintypeF
  let := realization.decEqF
  let profile := family.toRightDegreeReductionProfile
  let out81d := lemma92Step1Out81d family input realization ldData
  let out81 := out81d.base
  let lift := lemma92Step2LiftedLPR family input realization ldData
  have hredLift : rightDegreeReductionDeltaMin profile input.Delta
      lift.quality.deltaMin < 1 :=
    lemma92Step2LiftedLPR_reduced_deltaMin_lt_one family input realization ldData
  let out85_3 := lemma92Step3Out85_3 family input realization ldData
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
    rw [hdm86, switchingSidesDeltaMin, out85_3.deltaMin_eq]
    exact rightDegreeReductionDeltaMin_lt_one_of_lt_one hredLift
  let out85_5d := lemma85RMRPROutput_withData family
    { profile := profile, Delta := input.Delta, algorithm := out86.algorithm
      Delta_pos := input.Delta_pos
      reduced_deltaMin_lt_one := hred2 } rfl
  let out85_5 := out85_5d.base
  -- The `.algorithm` of the construction is definitionally `out85_5.algorithm`; reduce through
  -- §13 and §8.6.
  show HEq (out85_5.algorithm.targetEvalValueEquiv tuple x) x
  -- `hheq`: `out85_3.algorithm.leftEvalValueEquiv tuple` is HEq the §10 base `Equiv.refl F`,
  -- via the RDR/lift `HEq` lemmas + the §10 base `leftEvalValueEquiv = Equiv.refl F`.
  have hfun : HEq (fun t => out85_3.algorithm.leftEvalValueEquiv t)
                  (fun t => out81.algorithm.leftEvalValueEquiv t) :=
    out85_3.leftEvalValueEquiv_heq.trans
      (substSigmaA_rmLeftPointReader_leftEvalValueEquiv_heq (F := realization.F) out81.algorithm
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
        (by rw [out81.target_dimension_eq]; norm_num))
  -- Structural equalities relating `out85_3.algorithm` to `out81.algorithm` (the §13 RDR + §12 lift
  -- copy `tupleCount`/`tupleArity`/`sourceDomain`).
  have hT : (Fin out85_3.algorithm.tupleCount → Fin out85_3.algorithm.tupleArity →
          out85_3.algorithm.sourceDomain.Point)
        = (Fin out81.algorithm.tupleCount → Fin out81.algorithm.tupleArity →
          out81.algorithm.sourceDomain.Point) := by
    rw [out85_3.tupleCount_eq, out85_3.tupleArity_eq, out85_3.sourceDomain_eq]
    rfl
  have hSrc : out85_3.algorithm.sourceDomain.Value = out81.algorithm.sourceDomain.Value := by
    rw [out85_3.sourceDomain_eq]
    rfl
  have hsrcDom853 : out85_3.algorithm.sourceDomain =
      reedMullerFunctionDomain realization.F input.source.dimension input.source.encodingDegree
        input.source.decodingDegree input.source.encodingDegree_le_decodingDegree := by
    rw [out85_3.sourceDomain_eq]
    show out81.algorithm.sourceDomain = _
    rw [out81.sourceDomain_eq]
    exact realization.sourceDomain_eq
  have hSrcVal853 : out85_3.algorithm.sourceDomain.Value = realization.F :=
    congrArg FunctionDomain.Value hsrcDom853
  have hsigA81_F : ∀ t, (out81.algorithm.instanceOf t).SigmaA.Value = realization.F := fun t =>
    congrArg FunctionDomain.Value
      ((out81.algorithm.output_sigmaA_eq t).trans out81d.sigmaAFixed_eq)
  have hsigA853_F : ∀ t, (out85_3.algorithm.instanceOf t).SigmaA.Value = realization.F := fun t =>
    congrArg FunctionDomain.Value
      ((out85_3.algorithm.output_sigmaA_eq t).trans
        (lemma92Step3_sigmaA_eq family input realization ldData))
  have hS : HEq (fun t => (out85_3.algorithm.instanceOf t).SigmaA.Value)
                (fun t => (out81.algorithm.instanceOf t).SigmaA.Value) := by
    refine Function.hfunext hT (fun a a' _ => ?_)
    rw [hsigA853_F a, hsigA81_F a']
  have hbase : ∀ t, HEq (out81.algorithm.leftEvalValueEquiv t) (Equiv.refl realization.F) := by
    intro t
    have hb : out81.algorithm.leftEvalValueEquiv t
        = Equiv.refl (out81.algorithm.instanceOf t).SigmaA.Value := rfl
    rw [hb]
    exact (hsigA81_F t) ▸ HEq.rfl
  have hheq : ∀ t, HEq (out85_3.algorithm.leftEvalValueEquiv t) (Equiv.refl realization.F) :=
    fun t => leftEvalValueEquiv_extract hT hS hSrc out85_3.algorithm.leftEvalValueEquiv
      out81.algorithm.leftEvalValueEquiv hfun t hbase
  -- The §13 RM-RPR reducer + §8.6 switch set `targetEvalValueEquiv tuple =
  -- (valueEquivOfEq (sigmaA_uniform tuple)).symm.trans (out85_3.algorithm.leftEvalValueEquiv tuple)`.
  show HEq
    (((FunctionDomain.valueEquivOfEq
        (out86d.switchData.sigmaA_uniform tuple)).symm.trans
        (out85_3.algorithm.leftEvalValueEquiv tuple)) x) x
  refine (heq_of_eq (Equiv.trans_apply _ _ _)).trans ?_
  -- `(valueEquivOfEq ..).symm x` is HEq `x`; `out85_3.leftEvalValueEquiv tuple` is HEq-identity.
  refine HEq.trans ?_ (valueEquivOfEq_symm_apply_heq (out86d.switchData.sigmaA_uniform tuple) x)
  -- Pin the left-eval transport to identity-on-`F`, then it carries values up to `HEq`.
  exact leftEvalValueEquiv_pin_apply (hsigA853_F tuple) hSrcVal853
    (out85_3.algorithm.leftEvalValueEquiv tuple) (hheq tuple) _

/-- The §9.6-selected inner geometry algorithm's `targetEvalValueEquiv` is a pure `F`-transport
(`HEq`-identity).  `section96GeometryInner` is definitionally the §9.2 construction algorithm, so
this is `lemma92_innerRMRPR_targetEvalValueEquiv_apply_heq` at the selected inner realization. -/
theorem section96GeometryInner_targetEvalValueEquiv_apply_heq
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd))
    (tuple : Fin (section96GeometryInner family sel ldDataInner).tupleCount →
        Fin (section96GeometryInner family sel ldDataInner).tupleArity →
        (section96GeometryInner family sel ldDataInner).sourceDomain.Point)
    (x : (section96GeometryInner family sel ldDataInner).targetDomain.Value) :
    HEq ((section96GeometryInner family sel ldDataInner).targetEvalValueEquiv tuple x) x :=
  lemma92_innerRMRPR_targetEvalValueEquiv_apply_heq family
    sel.toInnerRealization.fst sel.toInnerRealization.snd ldDataInner tuple x

/-! ### The algorithms of the §9.6 geometry carry RM code domains

`section96GeometryOuter/Inner` are definitionally `(lemma91/92_…_construction_for …).algorithm`
(via `section96RunOuter/InnerProducer`), so the §9.1 and §9.2 domain equalities apply
unchanged, exposing the Reed-Muller code structure on the target domains that the §16
geometry reads: both constructions preserve the concrete RM alphabet `Σ_A`. -/

/-- The §9.6-selected §9.1 outer construction's source domain is the §10 Reed-Muller code domain. -/
theorem section96GeometryOuter_sourceDomain_eq_rmCode
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldDataOuter : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd)) :
    letI := sel.toOuterRealization.snd.fieldF
    letI := sel.toOuterRealization.snd.fintypeF
    letI := sel.toOuterRealization.snd.decEqF
    (section96GeometryOuter family sel ldDataOuter).sourceDomain =
      reedMullerFunctionDomain sel.toOuterRealization.snd.F
        sel.toOuterRealization.fst.source.dimension
        sel.toOuterRealization.fst.source.encodingDegree
        sel.toOuterRealization.fst.source.decodingDegree
        sel.toOuterRealization.fst.source.encodingDegree_le_decodingDegree :=
  lemma91_outerRMRR_sourceDomain_eq_rmCode family sel.toOuterRealization.fst
    sel.toOuterRealization.snd ldDataOuter

/-- The §9.6-selected §9.1 outer construction's target domain is the dim-4b power-reduced `𝒟̃`
Reed-Muller code domain `RM(F, 4b, 4b, ⌊d'/((k+1)d)⌋)` (the B-vertex alphabet per
Definition 7.5). -/
theorem section96GeometryOuter_targetDomain_eq_rmCode
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldDataOuter : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd)) :
    letI := sel.toOuterRealization.snd.fieldF
    letI := sel.toOuterRealization.snd.fintypeF
    letI := sel.toOuterRealization.snd.decEqF
    (section96GeometryOuter family sel ldDataOuter).targetDomain =
      reedMullerFunctionDomain sel.toOuterRealization.snd.F
        (4 * Nat.clog 2 ((sel.toOuterRealization.fst.tupleArity + 1) *
          sel.toOuterRealization.fst.source.encodingDegree + 1))
        (4 * Nat.clog 2 ((sel.toOuterRealization.fst.tupleArity + 1) *
          sel.toOuterRealization.fst.source.encodingDegree + 1))
        (sel.toOuterRealization.fst.source.decodingDegree /
          ((sel.toOuterRealization.fst.tupleArity + 1) *
            sel.toOuterRealization.fst.source.encodingDegree))
        (by simpa using lemma91_bitBudget_le family sel.toOuterRealization.fst) :=
  lemma91_outerRMRR_targetDomain_eq_rmCode family sel.toOuterRealization.fst
    sel.toOuterRealization.snd ldDataOuter

/-- The §9.6-selected §9.2 inner construction's source domain is the §10 Reed-Muller code domain. -/
theorem section96GeometryInner_sourceDomain_eq_rmCode
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd)) :
    letI := sel.toInnerRealization.snd.fieldF
    letI := sel.toInnerRealization.snd.fintypeF
    letI := sel.toInnerRealization.snd.decEqF
    (section96GeometryInner family sel ldDataInner).sourceDomain =
      reedMullerFunctionDomain sel.toInnerRealization.snd.F
        sel.toInnerRealization.fst.source.dimension
        sel.toInnerRealization.fst.source.encodingDegree
        sel.toInnerRealization.fst.source.decodingDegree
        sel.toInnerRealization.fst.source.encodingDegree_le_decodingDegree :=
  lemma92_innerRMRPR_sourceDomain_eq_rmCode family sel.toInnerRealization.fst
    sel.toInnerRealization.snd ldDataInner

/-- The §9.6-selected §9.2 inner construction's target domain is the dim-m̃ power-reduced RM code
domain `RM(F, m̃, m̃, ⌊d'/((k+1)d)⌋)` produced by the §9.2 lift (`m̃ =
4·⌈log((k+1)d+1)⌉`). -/
theorem section96GeometryInner_targetDomain_eq_rmCode
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd)) :
    letI := sel.toInnerRealization.snd.fieldF
    letI := sel.toInnerRealization.snd.fintypeF
    letI := sel.toInnerRealization.snd.decEqF
    (section96GeometryInner family sel ldDataInner).targetDomain =
      reedMullerFunctionDomain sel.toInnerRealization.snd.F
        (4 * Nat.clog 2 ((sel.toInnerRealization.fst.tupleArity + 1) *
          sel.toInnerRealization.fst.source.encodingDegree + 1))
        (4 * Nat.clog 2 ((sel.toInnerRealization.fst.tupleArity + 1) *
          sel.toInnerRealization.fst.source.encodingDegree + 1))
        (sel.toInnerRealization.fst.source.decodingDegree /
          ((sel.toInnerRealization.fst.tupleArity + 1) *
            sel.toInnerRealization.fst.source.encodingDegree))
        (by simpa using lemma92_bitBudget_le family sel.toInnerRealization.fst) :=
  lemma92_innerRMRPR_targetDomain_eq_rmCode family sel.toInnerRealization.fst
    sel.toInnerRealization.snd ldDataInner

/-- Field-coherence congruence for `reedMullerFunctionDomain`.  Two Reed-Muller
function domains with the same field tower (type + `Field`/`Fintype`/`DecidableEq` instances,
given as a type equality plus instance `HEq`s) and the same `m`/`d`/`d'` data are equal.  This
turns the §9.6 outer field-tower coherence (`Lemma95Section96Externals.selected_F_eq` + the
three instance `HEq`s) into the RM-domain equality `RM(F_sel, …) = RM(F_input, …)`. -/
theorem reedMullerFunctionDomain_congr_field
    {F F' : Type} (instF : Field F) (instFin : Fintype F) (instDec : DecidableEq F)
    (instF' : Field F') (instFin' : Fintype F') (instDec' : DecidableEq F')
    (hF : F = F') (hfield : HEq instF instF') (hfin : HEq instFin instFin')
    (hdec : HEq instDec instDec')
    {m m' d d' e e' : ℕ} (hm : m = m') (hd : d = d') (he : e = e')
    (hdd' : d ≤ e) (hdd'' : d' ≤ e') :
    @reedMullerFunctionDomain F instF instFin instDec m d e hdd' =
      @reedMullerFunctionDomain F' instF' instFin' instDec' m' d' e' hdd'' := by
  subst hF
  cases eq_of_heq hfield
  cases eq_of_heq hfin
  cases eq_of_heq hdec
  subst hm; subst hd; subst he
  rfl

/-- The target encoding degree of the §9.2 construction at the §9.6-selected parameters. The
target encoding degree of `section96RunInnerProducer` is `encDeg_sel =
4·⌈log₂((k+1)d+1)⌉` (the dim-`4b` value). This is
`lemma92_innerRMRPR_target_encodingDegree` at `sel.toInnerRealization`. -/
theorem section96RunInnerProducer_target_encodingDegree
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd)) :
    (section96RunInnerProducer family sel ldDataInner).algorithm.target.encodingDegree =
      4 * Nat.clog 2 ((sel.toInnerRealization.fst.tupleArity + 1) *
        sel.toInnerRealization.fst.source.encodingDegree + 1) :=
  lemma92_innerRMRPR_target_encodingDegree family sel.toInnerRealization.fst
    sel.toInnerRealization.snd ldDataInner

/-- The target decoding degree of the §9.2 construction at the §9.6-selected parameters. The
target decoding degree of `section96RunInnerProducer` is `decDeg_sel = d'/((k+1)d)`. This is
the output field `target_decodingDegree_eq` at `sel.toInnerRealization`. -/
theorem section96RunInnerProducer_target_decodingDegree
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd)) :
    (section96RunInnerProducer family sel ldDataInner).algorithm.target.decodingDegree =
      sel.toInnerRealization.fst.source.decodingDegree /
        ((sel.toInnerRealization.fst.tupleArity + 1) *
          sel.toInnerRealization.fst.source.encodingDegree) :=
  (section96RunInnerProducer family sel ldDataInner).target_decodingDegree_eq

/-- `inner.sourceDomain = outer.targetDomain` at the §9.6-selected parameters.

`Section96SelectedParameters.toInnerRealization` runs the §9.2 inner construction on the dim-4b
outer-target profile `𝒟₁ = section96OuterTargetProfile sel.source sel.tupleArity …`, so the §9.2
inner construction's source Reed-Muller domain coincides with the §9.1 outer construction's target
Reed-Muller domain: both are `RM(F, 4b, 4b, ⌊d'/((k+1)d)⌋)` with `b = ⌈log₂((k+1)d+1)⌉`.

Proof: rewrite each side by its RM-code equality
(`section96GeometryInner_sourceDomain_eq_rmCode`, `section96GeometryOuter_targetDomain_eq_rmCode`)
and observe that the two `reedMullerFunctionDomain` right-hand sides are definitionally equal: the
inner source profile's `dimension`/`encodingDegree`/`decodingDegree` are by construction
(`section96OuterTargetProfile`) the dim-4b power-reduced numbers, and the field
`F = GaloisField p k` is shared.  This gives the §16
`Lemma93GeometryExtractionData.innerSourceEquiv` via `pointEquivOfEq`. -/
theorem section96GeometryInner_sourceDomain_eq_outer_targetDomain
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldDataOuter : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd)) :
    (section96GeometryInner family sel ldDataInner).sourceDomain =
      (section96GeometryOuter family sel ldDataOuter).targetDomain := by
  rw [section96GeometryInner_sourceDomain_eq_rmCode family sel ldDataInner,
    section96GeometryOuter_targetDomain_eq_rmCode family sel ldDataOuter]
  rfl

/-- Two Reed-Muller profiles with equal data fields are equal (the four Prop fields are
proof-irrelevant). -/
theorem reedMullerDomainProfile_eq_of {P Q : ReedMullerDomainProfile}
    (hf : P.fieldCard = Q.fieldCard) (hd : P.dimension = Q.dimension)
    (he : P.encodingDegree = Q.encodingDegree) (hde : P.decodingDegree = Q.decodingDegree) :
    P = Q := by
  cases P; cases Q
  cases hf; cases hd; cases he; cases hde
  rfl

/-- Profile-level form of `inner.source = outer.target`.

The §9.2 inner construction's source RM profile is the dim-`4b` outer-target profile
`section96OuterTargetProfile sel.source sel.tupleArity …` (by `toInnerRealization`); the §9.1
outer construction's target RM profile has the same four data fields, by the §9.1 output field
`target_dimension_eq_powerReduction` (§9.3 of the paper).  This is the
`ReedMullerDomainProfile` equality the §16 `inner_source_eq` matching fact needs, the profile
counterpart of `section96GeometryInner_sourceDomain_eq_outer_targetDomain`. -/
theorem section96RunInnerProducer_source_eq_outer_target
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldDataOuter : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd)) :
    (section96RunInnerProducer family sel ldDataInner).algorithm.source =
      (section96RunOuterProducer family sel ldDataOuter).algorithm.target := by
  rw [(section96RunInnerProducer family sel ldDataInner).source_eq]
  -- `inner.input.source` is the dim-4b `section96OuterTargetProfile`; match it to `outer.target`
  -- field-by-field via the §9.1 output equalities.  The §9.1 `input` source/tupleArity reduce
  -- definitionally to `sel.source`/`sel.tupleArity`, and the inner `input.source` to the dim-4b
  -- `section96OuterTargetProfile`, so the inner-side fields are the dim-4b formulas by `rfl`.
  refine reedMullerDomainProfile_eq_of ?_ ?_ ?_ ?_
  · -- fieldCard: both = sel.source.fieldCard
    rw [(section96RunOuterProducer family sel ldDataOuter).target_fieldCard_eq]; rfl
  · -- dimension: inner.source.dimension = 4b = outer.target.dimension
    rw [(section96RunOuterProducer family sel ldDataOuter).target_dimension_eq_powerReduction]; rfl
  · -- encodingDegree: inner.source.enc = 4b = outer.target.dim = outer.target.enc
    rw [← (section96RunOuterProducer family sel ldDataOuter).target_dimension_eq_encodingDegree,
      (section96RunOuterProducer family sel ldDataOuter).target_dimension_eq_powerReduction]; rfl
  · -- decodingDegree: both = d'/((k+1)d)
    rw [(section96RunOuterProducer family sel ldDataOuter).target_decodingDegree_eq]; rfl

/-- Balanced counterpart of `section96RunInnerProducer_source_eq_outer_target`, over the
balanced §9.1 outer construction; the §9.1 output target equalities are structure fields, so the
proof is the same. -/
theorem section96RunInnerProducer_source_eq_outer_target_balanced
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd)) :
    (section96RunInnerProducer family sel ldDataInner).algorithm.source =
      (section96RunOuterProducer_balanced family sel balancedData).algorithm.target := by
  rw [(section96RunInnerProducer family sel ldDataInner).source_eq]
  -- `inner.input.source` is the dim-4b `section96OuterTargetProfile`; match it to `outer.target`
  -- field-by-field via the §9.1 output equalities.  The §9.1 `input` source/tupleArity reduce
  -- definitionally to `sel.source`/`sel.tupleArity`, and the inner `input.source` to the dim-4b
  -- `section96OuterTargetProfile`, so the inner-side fields are the dim-4b formulas by `rfl`.
  refine reedMullerDomainProfile_eq_of ?_ ?_ ?_ ?_
  · -- fieldCard: both = sel.source.fieldCard
    rw [(section96RunOuterProducer_balanced family sel balancedData).target_fieldCard_eq]; rfl
  · -- dimension: inner.source.dimension = 4b = outer.target.dimension
    rw [(section96RunOuterProducer_balanced family sel balancedData).target_dimension_eq_powerReduction]; rfl
  · -- encodingDegree: inner.source.enc = 4b = outer.target.dim = outer.target.enc
    rw [← (section96RunOuterProducer_balanced family sel balancedData).target_dimension_eq_encodingDegree,
      (section96RunOuterProducer_balanced family sel balancedData).target_dimension_eq_powerReduction]; rfl
  · -- decodingDegree: both = d'/((k+1)d)
    rw [(section96RunOuterProducer_balanced family sel balancedData).target_decodingDegree_eq]; rfl


/-- The §16 `innerSourceEquiv` at the §9.6-selected parameters.

The §9.3 geometry datum's domain-point equivalence
`inner.sourceDomain.Point ≃ outer.targetDomain.Point` is `FunctionDomain.pointEquivOfEq` of
the equality `section96GeometryInner_sourceDomain_eq_outer_targetDomain`: both domains are the
dim-`4b` RM code domain. -/
noncomputable def section96GeometryInnerSourceEquiv
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldDataOuter : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd)) :
    (section96GeometryInner family sel ldDataInner).sourceDomain.Point ≃
      (section96GeometryOuter family sel ldDataOuter).targetDomain.Point :=
  FunctionDomain.pointEquivOfEq
    (section96GeometryInner_sourceDomain_eq_outer_targetDomain family sel ldDataOuter ldDataInner)

/-- The §16 `innerValueEquiv` at the §9.6-selected parameters.

The §9.3 geometry datum's value equivalence `inner.sourceDomain.Value ≃ outer.targetDomain.Value`
is `FunctionDomain.valueEquivOfEq` of the same domain equality. -/
noncomputable def section96GeometryInnerValueEquiv
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldDataOuter : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd)) :
    (section96GeometryInner family sel ldDataInner).sourceDomain.Value ≃
      (section96GeometryOuter family sel ldDataOuter).targetDomain.Value :=
  FunctionDomain.valueEquivOfEq
    (section96GeometryInner_sourceDomain_eq_outer_targetDomain family sel ldDataOuter ldDataInner)

/-! ### `rmCodeDomWithDegree` versus `reedMullerFunctionDomain`

The §16 §9.3 geometry and the §18 R2 realization fields are stated against the single-degree
code domain `ConcreteInnerRMHad.rmCodeDomWithDegree F degree w` (encoded = decoded =
`{rmEncode P | deg P ≤ degree}`), whereas the domain equalities of the §9.1/§9.2 constructions give
the two-degree Reed-Muller code domain `reedMullerFunctionDomain F m d d'` (encoded
`{eval · P | deg P ≤ d}`, decoded `{eval · P | deg P ≤ d'}`).  The point space (`Fin w → F` =
`ManifoldAmbient F w`) and the value space (`F`) coincide, and `rmEncode P = fun x => eval x P`
holds by `rfl`, so:

* at a single degree the two domains are definitionally equal
  (`rmCodeDomWithDegree_eq_reedMuller`), and
* in general the decoded sets coincide whenever the `rmCodeDomWithDegree` degree equals the
  `reedMullerFunctionDomain` decoding degree (`rmCodeDomWithDegree_decoded_eq_reedMuller`).

The encoded sets differ when `d ≠ d'` (e.g. the §9.6-selected `d = 1`, `d' = 17`), so the two
full domains are not equal there: any field that reads an `Encoded` witness has to be stated
over the construction's `reedMullerFunctionDomain F m d d'`, while fields that only transport
`Decoded` messages can use the decoded-set identification below. -/

/-- The single-degree code domain `rmCodeDomWithDegree F degree w` is the Reed-Muller function
domain `reedMullerFunctionDomain F w degree degree` (encoded = decoded = `{deg ≤ degree}`).
Holds by `rfl`: same point/value spaces and `rmEncode P = fun x => eval x P`. -/
theorem rmCodeDomWithDegree_eq_reedMuller
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (degree w : ℕ) :
    ConcreteInnerRMHad.rmCodeDomWithDegree (F := F) degree w =
      reedMullerFunctionDomain F w degree degree (le_refl degree) :=
  rfl

/-- The decoded message set of the single-degree code domain `rmCodeDomWithDegree F d' w`
coincides with the decoded set of the two-degree Reed-Muller domain
`reedMullerFunctionDomain F w d d'` (both are `{deg ≤ d'}`), for any `d ≤ d'`.  A field that
only reads `Decoded` messages can use this to pass between the §16/§18 realization domain and
the construction domain even when the encoded degrees differ. -/
theorem rmCodeDomWithDegree_decoded_eq_reedMuller
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (d d' w : ℕ) (hdd' : d ≤ d') :
    (ConcreteInnerRMHad.rmCodeDomWithDegree (F := F) d' w).decoded =
      (reedMullerFunctionDomain F w d d' hdd').decoded :=
  rfl

/-- The equivalence of decoded messages
`reedMullerFunctionDomain F w d d' → rmCodeDomWithDegree d' w`.
The construction's two-degree RM domain and the single-degree code domain have the same decoded
set (`{deg ≤ d'}`), so their decoded messages are equivalent. -/
def reedMuller_to_rmCode_decodedEquiv
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (d d' w : ℕ) (hdd' : d ≤ d') :
    (reedMullerFunctionDomain F w d d' hdd').Decoded ≃
      (ConcreteInnerRMHad.rmCodeDomWithDegree (F := F) d' w).Decoded :=
  FunctionDomain.decodedEquivOfDecodedEq (P := Fin w → F) (V := F)
    (rmCodeDomWithDegree_decoded_eq_reedMuller F d d' w hdd').symm

/-- The decoded equivalence is the identity on the underlying decoded function. -/
theorem reedMuller_to_rmCode_decodedEquiv_apply
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (d d' w : ℕ) (hdd' : d ≤ d')
    (m : (reedMullerFunctionDomain F w d d' hdd').Decoded) :
    (reedMuller_to_rmCode_decodedEquiv F d d' w hdd' m).1 = m.1 :=
  rfl

/-- The inverse decoded equivalence is the identity on the underlying decoded function. -/
theorem reedMuller_to_rmCode_decodedEquiv_symm_apply
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (d d' w : ℕ) (hdd' : d ≤ d')
    (m : (ConcreteInnerRMHad.rmCodeDomWithDegree (F := F) d' w).Decoded) :
    ((reedMuller_to_rmCode_decodedEquiv F d d' w hdd').symm m).1 = m.1 :=
  rfl

/-- The polynomial witness of an encoded Reed-Muller message on the two-degree domain
`reedMullerFunctionDomain F w d d'`.  It is a polynomial of degree `≤ d` (the encoding degree),
since the encoded set is `{deg ≤ d}` (the paper's `𝒟_enc`).  This is the encoded counterpart
of `ConcreteInnerRMHad.extractRMPolynomialWithDegree`; the §18 completeness codeword uses it to
coordinatize the outer-target message `proj ∈ 𝒟_{1,enc}`. -/
noncomputable def rmEncodedExtractPolynomial
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (d d' w : ℕ) (hdd' : d ≤ d')
    (f : (reedMullerFunctionDomain F w d d' hdd').Encoded) :
    MvPolynomial (Fin w) F :=
  Classical.choose f.2

/-- The encoded extractor returns a degree-`≤ d` (encoding-degree) polynomial. -/
theorem rmEncodedExtractPolynomial_deg
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (d d' w : ℕ) (hdd' : d ≤ d')
    (f : (reedMullerFunctionDomain F w d d' hdd').Encoded) :
    (rmEncodedExtractPolynomial F d d' w hdd' f).totalDegree ≤ d :=
  (Classical.choose_spec f.2).1

/-- Evaluating the encoded-extracted polynomial recovers the encoded message. -/
theorem rmEncodedExtractPolynomial_eval
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (d d' w : ℕ) (hdd' : d ≤ d')
    (f : (reedMullerFunctionDomain F w d d' hdd').Encoded)
    (x : Fin w → F) :
    MvPolynomial.eval x (rmEncodedExtractPolynomial F d d' w hdd' f) = f.1 x := by
  conv_rhs => rw [(Classical.choose_spec f.2).2]
  rfl

/-- The outer tree-reader produced from the selected §9.1 bundle. -/
noncomputable abbrev section96GeometryOuterTree
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldDataOuter : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd)) :
    RMRRTreeReaderData (section96GeometryOuter family sel ldDataOuter) :=
  lemma91OuterTreeReader (section96GeometryOuter family sel ldDataOuter)
    (section96RunOuterProducer family sel ldDataOuter).depth_eq
    (section96OuterData_of family sel ldDataOuter)

/-- The §9.6-selected outer tree-reader's value transport is a pure `F`-transport: it carries
every value to an `HEq`-equal one.  The reader's `valueEquiv` is (by `rfl` through the
`lemma91OuterTreeReader`/`section96OuterData_of`/`lemma91OuterBundle_for` chain) exactly the
§9.1 Step-3 transport `lemma91Step3ValueEquiv`, whose HEq-identity is
`lemma91Step3ValueEquiv_apply_heq`. -/
theorem section96GeometryOuterTree_valueEquiv_apply_heq
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldDataOuter : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (x : (section96GeometryOuter family sel ldDataOuter).targetDomain.Value) :
    HEq ((section96GeometryOuterTree family sel ldDataOuter).valueEquiv x) x :=
  lemma91Step3ValueEquiv_apply_heq family sel.toOuterRealization.fst
    sel.toOuterRealization.snd ldDataOuter x

/-- The §9.6-selected outer tree-reader carries the graph-label evaluation law proved in §9.1. -/
theorem section96GeometryOuterTree_graphLabelEvalLaw
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (ldDataOuter : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd)) :
    RMRRTreeReaderGraphLabelEvalLaw
      (section96GeometryOuter family sel ldDataOuter)
      (section96GeometryOuterTree family sel ldDataOuter) :=
  lemma91OuterTreeReader_for_graphLabelEvalLaw family
    sel.toOuterRealization.fst sel.toOuterRealization.snd ldDataOuter


end

end
end PCP.MRTwoQuery
