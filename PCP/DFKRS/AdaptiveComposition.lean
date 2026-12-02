import PCP.DFKRS.AdaptiveReaderRate
import PCP.DFKRS.SubspaceVsPoint.FixedTupleSoundness

/-!
# DFKRS composition-recursion at the adaptive reader rate

The selected soundness exponent determines the base rate and the Claim 3.4
amplification length. The same rate is used in every typed round, through
the final linearization and coefficient replacement.
-/

namespace PCP.DFKRS

open GapQSBaseline

noncomputable section

/-- The core-dependency bound with the amplification length chosen from the
reader rate. The support of one pre-amplification equation is unchanged. -/
def adaptiveReductionCoreDepBound (γ : ℝ) (N k : ℕ) : ℕ :=
  ⌈1 / claim34RateAlpha γ (N + 1)⌉₊ * ((N + 2 + k) * (2 * ((N + 1 + k) * 2 + 3)))

theorem adaptiveReductionCoreDepBound_eighth (N k : ℕ) :
    adaptiveReductionCoreDepBound (1 / 8) N k = finiteReductionCoreDepBound N k := by
  simp only [adaptiveReductionCoreDepBound, claim34RateAlpha_eighth,
    claim34AmplificationLength_eq, finiteReductionCoreDepBound]

/-- At a field size chosen uniformly from the growth and reader constants,
the adaptive CR constructor, product-check plugging, and full-coefficient
amplification give the same restricted system in the YES and NO cases.
The fixed-tuple SP soundness estimate is the external reconstruction input. -/
theorem exists_adaptiveFieldCutoff_for_asymptoticReduction
    {β A B a b C c : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hA : 0 < A) (hB : 0 < B)
    (ha : 0 ≤ a) (hab : a < b) (hC : 0 < C) (hc : 2 ≤ c) (k : ℕ) :
    ∃ q₀ : ℝ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
      (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) (baseline : GapQSBaseline F),
      let q : ℝ := Fintype.card F
      let D := prodCheckDomain F baseline.Ψ.d (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
      let N := paperCRSection47PowerRoundCount β
      q₀ ≤ q → productCheckQueryArity baseline.queryArity = k →
      A * (Real.log q) ^ ((1 - β) / β) ≤ (D.dim : ℝ) →
      (D.dim : ℝ) ≤ B * (Real.log q) ^ ((1 - β) / β) →
      (D.lowerDeg : ℝ) ≤ q ^ a → q ^ b ≤ (D.upperDeg : ℝ) →
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c →
      ∃ (Sys : RestrictedEqSystem F) (_ : Fintype Sys.EqIdx),
        (∀ e : Sys.EqIdx, Sys.activeDep e = 0 ∧
          Sys.coreDep e ≤ adaptiveReductionCoreDepBound (adaptiveReaderExponent c) N k) ∧
        ((∃ a : baseline.Sys_baseline.Assignment, a.satFrac = 1) →
          ∃ a : Sys.Assignment, a.satFrac = 1) ∧
        ((∀ a : baseline.Sys_baseline.Assignment, a.satFrac ≤ 2 / q) →
          ∀ a : Sys.Assignment, a.satFrac ≤ 2 / q) := by
  classical
  let rounds := paperCRSection47PowerRoundCount β
  let M := (rounds + 1 + k) * 2 + 2
  let γ := adaptiveReaderExponent c
  have hcpos : 0 < c := (by norm_num : (0 : ℝ) < 2).trans_le hc
  have hγ : 0 < γ := adaptiveReaderExponent_pos hcpos
  have hγ₈ : γ ≤ 1 / 8 := adaptiveReaderExponent_le_eighth c
  obtain ⟨Qarith, harith⟩ := exists_uniformFieldCutoff_for_scheduleArithmetic hβ hβ₁ hA hB ha hab k
  obtain ⟨Qbase, hbase⟩ := exists_adaptiveSPBaseCutoff (p := (1 - β) / β) hC hcpos hB
  obtain ⟨Qround, hround⟩ := exists_adaptiveInnerReaderCutoff (p := (1 - β) / β)
    hC hc hB rounds M (by dsimp [M]; omega)
  obtain ⟨Qfinal, hfinal⟩ := exists_claim34RateRecoveryCutoff
    (A₀ := C + 7) (Cp := C + 7) hγ hγ₈ (rounds + 1)
  refine ⟨max (max Qarith Qbase) (max Qround Qfinal), ?_⟩
  intro F _ _ _ hcard baseline q D N hq hk hDlo hDhi hs hr hconstants
  simp only [max_le_iff] at hq
  obtain ⟨hgap, hstop, htuple⟩ := harith F hcard baseline hq.1.1 hk hDlo hDhi hs hr
  let ρ := q ^ (-γ)
  have hqone : 1 < q := prodCheck_fieldCard_gt_one_of_card_eighth_gt_two F hcard
  have hρpos : 0 < ρ := Real.rpow_pos_of_pos (zero_lt_one.trans hqone) _
  have hρle : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hqone.le (neg_nonpos.mpr hγ.le)
  have hdim : 3 ≤ D.dim := (show 3 ≤ (N + 1 + k) * 2 + 2 by omega).trans htuple
  let base : PaperCRSection47ConstructorRoundState F hcard baseline (C + 7) (C + 7) 0 ρ :=
    { round := paperClaim34CRRound_zero_of_spBaseSound F hcard baseline hρpos
        (hbase F hcard baseline hq.1.2 hdim hDhi hconstants)
      invariant := ⟨rfl, rfl, rfl, rfl, rfl⟩ }
  have hC7 : 0 < C + 7 := by linarith
  let states := paperCRSection47ConstructorBoundedStateFrom F hcard baseline
    base hC7 hC7.le hconstants N (fun i => hgap i) (fun i state => by
      let bounds := state.invariant
      have hdim' := bounds.powerInnerDim_le_tupleBudget_mul_prodCheckDim
        (show 0 < D.dim by omega) i.isLt.le
      rw [hk] at hdim'
      have hdeg := bounds.powerOutputUpperDeg_le_prodCheckUpper
      obtain ⟨_, hrate, hthreshold, hraw, hfield, hbudget⟩ :=
        hround F hcard baseline.Ψ.d hq.2.1 hDhi i i.isLt.le _ _ hdim' hdeg
      exact ⟨hrate, hthreshold, hraw, hfield, hbudget⟩)
  let last := states N le_rfl
  let source := last.round
  have hLower : 1 ≤ source.ADom.lowerDeg :=
    last.invariant.lowerDeg_eq ▸ paperCRSection47ConstructorLowerDegSeq_ge_one F hcard baseline N
  let E := Extensions.paperLinearizationExtension source.ADom hLower
  have hE : E.dom_out.dim ≤ D.dim := by
    change (Extensions.paperLinearizationExtension source.ADom hLower).dom_out.dim ≤ D.dim
    rw [Extensions.paperLinearizationExtension_dom_out_dim]
    change Extensions.linDim last.round.ADom.lowerDeg last.round.ADom.dim ≤ D.dim
    rw [last.invariant.lowerDeg_eq, last.invariant.dim_eq]
    exact hstop
  have hE₃ : 3 ≤ E.dom_out.dim :=
    Extensions.paperLinearizationExtension_dom_out_dim_ge_three source.ADom hLower
      ((by decide : 2 ≤ 3).trans source.ADom_dim_ge_three)
  have hOne : 1 ≤ D.upperDeg :=
    (prodCheckDomain_lowerDeg_ge_one F baseline.Ψ.d hcard).trans D.lower_le_upper
  have hExpandedDim : E.dom_out.dim ≤ M * D.dim :=
    hE.trans (Nat.le_mul_of_pos_left _ (by dsimp [M]; omega))
  obtain ⟨_, hrate, hth, hraw, hfield, hbudget⟩ :=
    hround F hcard baseline.Ψ.d hq.2.1 hDhi N le_rfl E.dom_out.dim 1 hExpandedDim hOne
  let prefinal := paperClaim34SharedLinearActiveReadOutput_of_finalLinearizationThenSubSpComposition
    F hcard baseline source hC7 hC7.le hLower hconstants hE₃ hrate hth
    hraw (by simpa using hfield) hbudget
  have htests : prefinal.preLocalTestCountBound = N + 2 := by
    change 1 + last.round.localTestCountBound = N + 2
    rw [last.invariant.localTestCountBound_eq]
    omega
  have hsupport : prefinal.preSupportBound = 2 := by
    change max 2 last.round.localReadSupportBound = 2
    rw [last.invariant.localReadSupportBound_eq, max_self]
  have hfinaldim : prefinal.d = (N + 1 + k) * 2 + 2 := by
    change last.round.localTupleDimension = _
    rw [last.round.localTupleDimension_eq_of_exactSyntax
      last.invariant.localTestCountBound_eq last.invariant.localReadSupportBound_eq, hk]
  obtain ⟨hαpos, hαlt, _, hthreshold⟩ := hfinal F hq.2.2
  obtain ⟨_, hsq⟩ := readerRate_rawLoss_and_squareGap F hcard baseline.Ψ.d D.upperDeg
    le_rfl hγ₈ (ρ := ρ) le_rfl
  have hSquare : 4 * ((D.upperDeg : ℝ) / q) ≤ ρ ^ 2 := by linarith
  let _ : Fintype prefinal.Local := prefinal.localFintype
  let : Nonempty prefinal.Local := prefinal.localNonempty
  let : DecidableEq prefinal.Act := prefinal.actDecidableEq
  let : DecidableEq prefinal.Read := prefinal.readDecidableEq
  let : DecidableEq prefinal.Aux := prefinal.auxDecidableEq
  let out := paperClaim34GeneratedReaderOutput_of_soundSharedMultiLinearActiveReadFamily
    F hcard baseline prefinal.d prefinal.R prefinal.hxs
    prefinal.preLocalTestCountBound prefinal.preLocalTestCountBound_spec
    prefinal.preSupportBound prefinal.preLocalTestSupportBound prefinal.preEvaluatorSupportBound
    ρ _ (claim34RateAlpha γ (N + 1)) prefinal.readerSound hρpos hρle hSquare hthreshold hαpos hαlt
  obtain ⟨data, hTestData, hSupportData, hAlphaData⟩ :=
    exists_paperClaim34ConcreteProductCheckData_of_generatedReader F hcard baseline out
  let result := reductionOutput_paperClaim34_fullCoeff F data
  refine ⟨result.Sys₀, result.eqIdxFintype, ?_, ?_, ?_⟩
  · intro e
    refine ⟨reductionOutput_paperClaim34_fullCoeff_activeDep_eq_zero F data e, ?_⟩
    change data.localTestCountBound = prefinal.preLocalTestCountBound at hTestData
    change data.localReadSupportBound = prefinal.preSupportBound * (prefinal.d + 1) at hSupportData
    change data.α = claim34RateAlpha γ (N + 1) at hAlphaData
    simpa only [adaptiveReductionCoreDepBound, hTestData, hSupportData, hAlphaData,
      htests, hsupport, hfinaldim, hk, Nat.add_assoc] using
      reductionOutput_paperClaim34_fullCoeff_coreDep_le F data e
  · rintro ⟨a, ha⟩
    exact reductionOutput_paperClaim34_fullCoeff_complete_of_lowDegreeProductCheck F data
      (baseline.productCheck_lowDegreeTable_of_sysBaseline_complete hcard a ha)
  · intro hfar
    exact (Theorem_2_2_genuine_paperClaim34_fullCoeff F data hfar).1

/-- The field cutoff in the adaptive DFKRS reduction follows from the higher-dimensional
Raz–Safra plane-pair estimate. The fixed-tuple reader has threshold exponent four
uniformly in the field, so the reduction uses reader exponent `3 / 32`. -/
theorem exists_adaptiveFieldCutoff_for_asymptoticReduction_of_highDimPlanePairEstimate
    (hHigh : RazSafra.HighDimPlanePairEstimate.{0})
    {β A B a b : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hA : 0 < A) (hB : 0 < B)
    (ha : 0 ≤ a) (hab : a < b) (k : ℕ) :
    ∃ q₀ : ℝ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
      (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) (baseline : GapQSBaseline F),
      let q : ℝ := Fintype.card F
      let D := prodCheckDomain F baseline.Ψ.d (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
      let N := paperCRSection47PowerRoundCount β
      q₀ ≤ q → productCheckQueryArity baseline.queryArity = k →
      A * (Real.log q) ^ ((1 - β) / β) ≤ (D.dim : ℝ) →
      (D.dim : ℝ) ≤ B * (Real.log q) ^ ((1 - β) / β) →
      (D.lowerDeg : ℝ) ≤ q ^ a → q ^ b ≤ (D.upperDeg : ℝ) →
      ∃ (Sys : RestrictedEqSystem F) (_ : Fintype Sys.EqIdx),
        (∀ e : Sys.EqIdx, Sys.activeDep e = 0 ∧
          Sys.coreDep e ≤ adaptiveReductionCoreDepBound (3 / 32) N k) ∧
        ((∃ a : baseline.Sys_baseline.Assignment, a.satFrac = 1) →
          ∃ a : Sys.Assignment, a.satFrac = 1) ∧
        ((∀ a : baseline.Sys_baseline.Assignment, a.satFrac ≤ 2 / q) →
          ∀ a : Sys.Assignment, a.satFrac ≤ 2 / q) := by
  obtain ⟨C, hC, hSP⟩ :=
    SubspaceVsPoint.lemma42_allDim_thresholdPositiveAritySubSpFixedTupleSPSharedActiveSoundness_uniform
      hHigh
  obtain ⟨q₀, hcutoff⟩ :=
    exists_adaptiveFieldCutoff_for_asymptoticReduction hβ hβ₁ hA hB ha hab
      hC (show (2 : ℝ) ≤ 4 by norm_num) k
  have hrate : adaptiveReaderExponent 4 = 3 / 32 := by
    norm_num [adaptiveReaderExponent]
  refine ⟨q₀, ?_⟩
  intro F _ _ _ hcard baseline q D N hq hk hDlo hDhi hs hr
  rw [← hrate]
  exact hcutoff F hcard baseline hq hk hDlo hDhi hs hr (hSP F)

end

end PCP.DFKRS
