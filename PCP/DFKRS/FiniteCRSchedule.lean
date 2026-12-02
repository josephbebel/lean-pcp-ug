import PCP.DFKRS.MainTheorem

/-!
# The finite composition-recursion schedule

For the §4.7 degree recurrence over a fixed field, the power-substitution
gaps, stopping binomial and reader thresholds determine the entire §4.6
reader sequence and its final linearization.
-/

namespace PCP.DFKRS

open GapQSBaseline

noncomputable section

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]
variable (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
variable (baseline : GapQSBaseline F)

local notation "D" => prodCheckDomain F baseline.Ψ.d
  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
local notation "sSeq" => paperCRSection47ConstructorLowerDegSeq baseline hcard
local notation "rSeq" => paperCRSection47ConstructorUpperDegSeq baseline hcard
local notation "dSeq" => paperCRSection47ConstructorDimSeq baseline
local notation "heightAt" => (fun i : ℕ => paperCRSection47PowerDigitHeight (sSeq i) (Domain.dim D))
local notation "baseAt" => (fun i : ℕ => paperCRSection47PowerBaseForDim (sSeq i) (Domain.dim D))

/-- The threshold of the inner reader composed at CR round `i`, with the
base and composition constants fixed at `C + 7`. -/
def finiteCRInnerRho (C : ℝ) (i : ℕ) : ℝ :=
  (crErrorConst (C + 7) (C + 7) i * (claim34ReaderRho F) ^ crExponent i) ^
    ((3 : ℝ) / 4)

omit [DecidableEq F] in
/-- The slowest field-size comparison needed for dimension absorption can
use the same exponent in every inner round. -/
theorem card_rpow_neg_one_div_thirtyTwo_le_finiteCRInnerRho {C : ℝ} (hC : 0 < C)
    (i : ℕ) : (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 32) ≤ finiteCRInnerRho F C i := by
  have hq : 1 ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hq0 : 0 ≤ (Fintype.card F : ℝ) := zero_le_one.trans hq
  let ρ := claim34ReaderRho F
  have hρ : 0 ≤ ρ := (claim34ReaderRho_pos F).le
  have hpow : 0 ≤ ρ ^ crExponent i := Real.rpow_nonneg hρ _
  have hconst : 1 ≤ crErrorConst (C + 7) (C + 7) i :=
    crErrorConst_ge_one (by linarith) (by linarith) i
  have hexp : -(1 : ℝ) / 32 ≤ (-(1 : ℝ) / 8) * (crExponent i * (3 / 4)) := by
    nlinarith [crExponent_le_one_third i]
  calc
    (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 32) ≤
        (Fintype.card F : ℝ) ^ ((-(1 : ℝ) / 8) * (crExponent i * (3 / 4))) :=
      Real.rpow_le_rpow_of_exponent_le hq hexp
    _ = (ρ ^ crExponent i) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_mul hρ, Real.rpow_mul hq0]
      rfl
    _ ≤ finiteCRInnerRho F C i := by
      apply Real.rpow_le_rpow hpow _ (by norm_num)
      exact le_mul_of_one_le_left hpow hconst

/-- The reader-rate, dimension-absorption and final-error inequalities have
a common field-size cutoff depending only on the specified constants and
round count. -/
theorem exists_finiteCRFieldCutoff {C : ℝ} (hC : 0 < C) (N B : ℕ) :
    ∃ q₀ : ℝ, ∀ (F : Type) [Field F] [Fintype F], q₀ ≤ (Fintype.card F : ℝ) →
      (∀ i : ℕ, i ≤ N → (B : ℝ) * claim34ReaderRho F ≤ finiteCRInnerRho F C i ∧
        finiteCRInnerRho F C i ≤ 1) ∧
      4 * crErrorConst (C + 7) (C + 7) (N + 1) ≤
        (Fintype.card F : ℝ) ^ crClaim34Alpha (N + 1) := by
  have hC7 : 0 ≤ C + 7 := by linarith
  obtain ⟨qRate, hRate⟩ := exists_crInnerRho_le_one_threshold_upto hC7 hC7 N
  obtain ⟨qDim, hDim⟩ := exists_const_mul_rpow_le_rpow_threshold
    (B := (B : ℝ)) (c₁ := -(1 : ℝ) / 8) (c₂ := -(1 : ℝ) / 32) (by norm_num)
  obtain ⟨qFinal, hFinal⟩ :=
    exists_claim34_absorption_threshold (A₀ := C + 7) (Cp := C + 7) (N + 1)
  refine ⟨max qRate (max qDim qFinal), ?_⟩
  intro F _ _ hq
  rw [max_le_iff, max_le_iff] at hq
  have hq1 : 1 ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  refine ⟨fun i hi => ⟨?_, hRate _ hq.1 hq1 i hi⟩, hFinal _ hq.2.2⟩
  exact (hDim _ hq.2.1 hq1).trans (card_rpow_neg_one_div_thirtyTwo_le_finiteCRInnerRho F hC i)

/-- Numeric sufficient conditions for `N` power rounds and the final linearization.
These conditions refer only to the degree recurrence and field, before any reader is built. -/
structure PaperCRFiniteScheduleBounds (C c : ℝ) (N : ℕ) : Prop where
  powerGap : ∀ i : Fin N, sSeq (i.1 + 1) ≤ rSeq (i.1 + 1)
  innerRho_le_one : ∀ i : Fin (N + 1), finiteCRInnerRho F C i.1 ≤ 1
  powerThreshold : ∀ i : Fin N,
    C * RazSafra.rs97ErrorScalePlus (F := F) (dSeq i.1 * heightAt i.1)
      (rSeq (i.1 + 1)) c < finiteCRInnerRho F C i.1
  finalThreshold :
    C * RazSafra.rs97ErrorScalePlus (F := F) (Extensions.linDim (sSeq N) (dSeq N)) 1 c <
      finiteCRInnerRho F C N
  stoppingBinomial : Extensions.linDim (sSeq N) (dSeq N) ≤ (D).dim
  tupleBudget : (N + 1 + productCheckQueryArity baseline.queryArity) * 2 + 2 ≤ (D).dim

/-- The base reader's threshold controls every power round and the final
linearization once the field absorbs the common tuple-dimension factor. -/
theorem PaperCRFiniteScheduleBounds.of_fieldCutoff {C c : ℝ} {N : ℕ}
    (hbase : PaperSPThresholds baseline hcard C c) (hC : 0 < C) (hc : 2 ≤ c)
    (hgap : ∀ i : Fin N, sSeq (i.1 + 1) ≤ rSeq (i.1 + 1))
    (hstop : Extensions.linDim (sSeq N) (dSeq N) ≤ (D).dim)
    (htuple : (N + 1 + productCheckQueryArity baseline.queryArity) * 2 + 2 ≤ (D).dim)
    (hcutoff : ∀ i : ℕ, i ≤ N →
      (((N + 1 + productCheckQueryArity baseline.queryArity) * 2 + 2 : ℕ) : ℝ) *
        claim34ReaderRho F ≤ finiteCRInnerRho F C i ∧ finiteCRInnerRho F C i ≤ 1) :
    PaperCRFiniteScheduleBounds F hcard baseline C c N := by
  let B := (N + 1 + productCheckQueryArity baseline.queryArity) * 2 + 2
  have hB : 0 < B := by dsimp [B]; omega
  have hD : 0 < (D).dim := by have := hbase.spBaseDim; omega
  have hthreshold (i d r : ℕ) (hi : i ≤ N) (hd : d ≤ B * (D).dim) (hr : r ≤ (D).upperDeg) :
      C * RazSafra.rs97ErrorScalePlus (F := F) d r c < finiteCRInnerRho F C i :=
    crRoundInnerThreshold_of_spBaseThreshold_nat_mul F hC hc hB hd hr
      hbase.threshold (hcutoff i hi).1
  refine ⟨hgap, fun i => (hcutoff i.1 (Nat.le_of_lt_succ i.2)).2, ?_, ?_, hstop, htuple⟩
  · intro i
    apply hthreshold i.1 _ _ (Nat.le_of_lt i.2)
    · exact paperCRSection47ConstructorPowerInnerDim_le_tupleBudget_mul_prodCheckDim
        (baseline := baseline) (hcard := hcard) hD (Nat.le_of_lt i.2)
    · exact paperCRSection47ConstructorUpperDegSeq_le_prodCheckUpper baseline hcard (i.1 + 1)
  · apply hthreshold N _ 1 le_rfl
    · exact hstop.trans (Nat.le_mul_of_pos_left _ hB)
    · exact (prodCheckDomain_lowerDeg_ge_one F baseline.Ψ.d hcard).trans (D).lower_le_upper

/-- The §4.7 lower degree remains positive, including in the final base-two phase. -/
theorem paperCRSection47ConstructorLowerDegSeq_ge_one (i : ℕ) : 1 ≤ sSeq i := by
  cases i with
  | zero =>
    rw [paperCRSection47ConstructorLowerDegSeq_zero]
    exact prodCheckDomain_lowerDeg_ge_one F baseline.Ψ.d hcard
  | succ i =>
    rw [paperCRSection47ConstructorLowerDegSeq_succ]
    have hd := paperCRSection47ConstructorDimSeq_ge_three baseline i
    have hb := paperCRSection47PowerBaseForDim_ge_two (sSeq i) (D).dim
    have ht := paperCRSection47PowerDigitHeight_pos (sSeq i) (D).dim
    exact Nat.mul_pos (Nat.mul_pos (by omega) ht) (by omega)

/-- Raw-chart and Claim 4.13 losses for every inner reader follow from the
base raw-loss inequality at the selected constants. -/
theorem finiteCRInnerRawLossAndBudget {C c : ℝ} (hC : 0 < C)
    (hbase : PaperSPThresholds baseline hcard C c) (i : ℕ) :
    let ρ := finiteCRInnerRho F C i
    1 / (Fintype.card F : ℝ) ≤ ρ ^ ((1 : ℝ) / 3) ∧
      C * ρ ^ ((1 : ℝ) / 3) + SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        (C + 7) * ρ ^ ((1 : ℝ) / 3) := by
  intro ρ
  have hρ : claim34ReaderRho F ≤ ρ :=
    claim34ReaderRho_le_crRoundInnerRho F (A₀ := C + 7) (Cp := C + 7)
      (by linarith) (by linarith) i
  have hpow := Real.rpow_le_rpow (claim34ReaderRho_pos F).le hρ
    (show (0 : ℝ) ≤ 1 / 3 by norm_num)
  have hraw := (spBaseInputs_of_thresholds baseline hcard hbase).2.1.trans hpow
  refine ⟨hraw, ?_⟩
  have hslack : SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
      7 * ρ ^ ((1 : ℝ) / 3) :=
    (SubspaceVsPoint.Claims.claim413PlaneSlack_le_seven_inv_card (F := F)).trans
      (mul_le_mul_of_nonneg_left (by simpa only [one_div] using hraw) (by norm_num))
  linarith only [hslack]

/-- Construct all §4.6 rounds at the selected soundness constants, using the
integer recurrence in §4.7 and the finite field inequalities for its inner readers. -/
def paperClaim34CRScheduleOutput_of_finiteBounds {C c : ℝ} {N : ℕ}
    (hbase : PaperSPThresholds baseline hcard C c)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (bounds : PaperCRFiniteScheduleBounds F hcard baseline C c N) :
    PaperClaim34CRScheduleOutput F hcard baseline := by
  classical
  have hA : 1 ≤ C + 7 := by linarith [hconstants.1]
  have hApos : 0 < C + 7 := zero_lt_one.trans_le hA
  have hCp : 0 ≤ C + 7 := hApos.le
  have hfields (i r : ℕ) (hr : r ≤ (D).upperDeg) :
      (r : ℝ) / (Fintype.card F : ℝ) ≤
        (finiteCRInnerRho F C i) ^ (2 : ℕ) / 4 :=
    crRoundInnerFieldGap_of_prodCheckUpper_bound F (hcard := hcard) baseline hA hCp hr
  let states := paperCRSection47ConstructorBoundedState F hcard baseline hbase
    rfl rfl hApos hCp hconstants N
    (fun i => bounds.powerGap i)
    (fun i state => by
      have hdeg : rSeq (i.1 + 1) ≤ (D).upperDeg :=
        paperCRSection47ConstructorUpperDegSeq_le_prodCheckUpper baseline hcard (i.1 + 1)
      obtain ⟨hraw, hbudget⟩ := finiteCRInnerRawLossAndBudget F hcard baseline hconstants.1 hbase i.1
      dsimp [PaperCRSection47ConstructorLemma42InputsAt]
      rw [state.invariant.dim_eq, state.invariant.upperDeg_eq]
      exact ⟨bounds.innerRho_le_one i.castSucc, bounds.powerThreshold i, hraw,
        hfields i.1 _ hdeg, hbudget⟩)
  let stateAt (i : Fin (N + 1)) := states i.1 (Nat.le_of_lt_succ i.2)
  let rounds (i : Fin (N + 1)) := (stateAt i).round
  let last := paperClaim34CRLinearizationSourceIndex N
  let source := rounds last
  have hlast := (stateAt last).invariant
  have hs : 1 ≤ source.ADom.lowerDeg :=
    hlast.lowerDeg_eq ▸ paperCRSection47ConstructorLowerDegSeq_ge_one F hcard baseline N
  have hd : 2 ≤ source.ADom.dim := le_trans (by decide) source.ADom_dim_ge_three
  have hlinDim :
      (Extensions.paperLinearizationExtension source.ADom hs).dom_out.dim =
        Extensions.linDim (sSeq N) (dSeq N) := by
    rw [Extensions.paperLinearizationExtension_dom_out_dim]
    change Extensions.linDim (rounds last).ADom.lowerDeg (rounds last).ADom.dim = _
    rw [hlast.lowerDeg_eq, hlast.dim_eq]
    rfl
  have hlinThreshold :
      C * RazSafra.rs97ErrorScalePlus (F := F)
        (Extensions.paperLinearizationExtension source.ADom hs).dom_out.dim 1 c <
          finiteCRInnerRho F C N := by
    rw [hlinDim]
    exact bounds.finalThreshold
  have hone : 1 ≤ (D).upperDeg :=
    (prodCheckDomain_lowerDeg_ge_one F baseline.Ψ.d hcard).trans (D).lower_le_upper
  obtain ⟨hraw, hbudget⟩ := finiteCRInnerRawLossAndBudget F hcard baseline hconstants.1 hbase N
  let final := paperClaim34SharedLinearActiveReadOutput_of_finalLinearizationThenSubSpComposition
    F hcard baseline source hApos hCp hs hconstants
    (Extensions.paperLinearizationExtension_dom_out_dim_ge_three source.ADom hs hd)
    (bounds.innerRho_le_one last) hlinThreshold hraw (hfields N 1 hone) hbudget
  refine
    { powerRoundCount := N
      A₀ := C + 7
      Cp := C + 7
      C := C
      c := c
      hconstants := hconstants
      rounds := rounds
      powerBase := fun i => baseAt i.1
      powerHeight := fun i => heightAt i.1
      powerHeight_le_dim := fun i =>
        paperCRSection47ConstructorPowerHeight_le_prodCheckDim
          (baseline := baseline) (hcard := hcard) (by have := hbase.spBaseDim; omega) i.1
      powerHeight_eq := ?_
      powerBase_eq := ?_
      powerBase_ge_two := fun i => paperCRSection47PowerBaseForDim_ge_two (sSeq i.1) (D).dim
      powerHeight_pos := fun i => paperCRSection47PowerDigitHeight_pos (sSeq i.1) (D).dim
      powerDigits := fun i => (stateAt (paperClaim34CRPowerRoundIndex N i)).invariant.powerDigits
      powerGap := fun i =>
        (stateAt (paperClaim34CRPowerRoundIndex N i)).invariant.powerGap_of_constructorGap
          (bounds.powerGap i)
      finalLinearizationLower := hs
      finalLinearizationGap := source.ADom.lower_le_upper
      finalStoppingBinomial :=
        (Extensions.paperLinearizationExtension_dom_out_dim source.ADom hs).symm ▸
          (hlinDim.trans_le bounds.stoppingBinomial)
      roundLocalTupleDimBound := ?_
      final := final
      final_K_eq := rfl
      final_A₀_eq := rfl
      final_Cp_eq := rfl
      final_testCount_eq := ?_
      final_supportBound_eq := ?_
      final_dim_eq := ?_ }
  · intro i
    rw [(stateAt (paperClaim34CRPowerRoundIndex N i)).invariant.lowerDeg_eq]
    rfl
  · intro i
    rw [(stateAt (paperClaim34CRPowerRoundIndex N i)).invariant.lowerDeg_eq]
    rfl
  · intro i
    have htest : (rounds i).localTestCountBound ≤ N + 1 := by
      rw [(stateAt i).invariant.localTestCountBound_eq]
      exact Nat.succ_le_succ (Nat.le_of_lt_succ i.2)
    have hsupport : (rounds i).localReadSupportBound ≤ 2 :=
      (stateAt i).invariant.localReadSupportBound_eq.le
    exact (PaperClaim34CRRound.localTupleDimension_le_of_bounds (rounds i)
      (Btests := N + 1) (Bsupport := 2) (by omega) htest hsupport le_rfl).trans
        bounds.tupleBudget
  · change 1 + source.localTestCountBound = N + 2
    have htests : source.localTestCountBound = N + 1 := hlast.localTestCountBound_eq
    rw [htests]
    omega
  · change max 2 source.localReadSupportBound = 2
    rw [hlast.localReadSupportBound_eq, max_self]
  · change source.localTupleDimension = _
    exact source.localTupleDimension_eq_of_exactSyntax
      hlast.localTestCountBound_eq hlast.localReadSupportBound_eq

/-- After absorbing the final reader error into the field-size bound, the
finite schedule gives the aggregate Claim 3.4 product-check verifier. -/
theorem exists_paperClaim34ConcreteProductCheckData_of_finiteSchedule {C c : ℝ} {N : ℕ}
    (hbase : PaperSPThresholds baseline hcard C c)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (bounds : PaperCRFiniteScheduleBounds F hcard baseline C c N)
    (habsorb : 4 * crErrorConst (C + 7) (C + 7) (N + 1) ≤
      (Fintype.card F : ℝ) ^ crClaim34Alpha (N + 1)) :
    ∃ data : PaperClaim34ConcreteProductCheckData hcard baseline.Ψ,
      data.localTestCountBound = N + 2 ∧
      data.localReadSupportBound = 2 * ((N + 1 + productCheckQueryArity baseline.queryArity) * 2 + 3) ∧
      data.α = crClaim34Alpha (N + 1) := by
  let sched := paperClaim34CRScheduleOutput_of_finiteBounds F hcard baseline hbase hconstants bounds
  have hAbs : sched.final.IsAbsorbed := by
    rw [PaperClaim34SharedLinearActiveReadOutput.IsAbsorbed, sched.final_K_eq,
      sched.final_A₀_eq, sched.final_Cp_eq]
    exact habsorb
  obtain ⟨data, htests, hsupport, hα⟩ :=
    exists_paperClaim34ConcreteProductCheckData_of_absorbedConstructor
      F hcard baseline sched.final hAbs
  rw [sched.final_testCount_eq] at htests
  rw [sched.final_supportBound_eq, sched.final_dim_eq] at hsupport
  rw [sched.final_K_eq] at hα
  exact ⟨data, htests, hsupport, hα⟩

/-- With the constants and local arity fixed, a single field-size cutoff
suffices for all analytic steps from the base reader to Claim 3.4.
The remaining degree-gap, stopping and dimension checks involve only
the finite schedule geometry. -/
theorem exists_uniformFieldCutoff_for_paperClaim34 {C c : ℝ} (hC : 0 < C) (N k : ℕ) :
    ∃ q₀ : ℝ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
      (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) (baseline : GapQSBaseline F),
      q₀ ≤ (Fintype.card F : ℝ) →
      productCheckQueryArity baseline.queryArity = k →
      PaperSPThresholds baseline hcard C c →
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c →
      (∀ i : Fin N,
        paperCRSection47ConstructorLowerDegSeq baseline hcard (i.1 + 1) ≤
          paperCRSection47ConstructorUpperDegSeq baseline hcard (i.1 + 1)) →
      Extensions.linDim (paperCRSection47ConstructorLowerDegSeq baseline hcard N)
          (paperCRSection47ConstructorDimSeq baseline N) ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim →
      (N + 1 + k) * 2 + 2 ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim →
      ∃ data : PaperClaim34ConcreteProductCheckData hcard baseline.Ψ,
        data.localTestCountBound = N + 2 ∧
        data.localReadSupportBound = 2 * ((N + 1 + k) * 2 + 3) ∧
        data.α = crClaim34Alpha (N + 1) := by
  obtain ⟨q₀, hq₀⟩ := exists_finiteCRFieldCutoff hC N ((N + 1 + k) * 2 + 2)
  refine ⟨q₀, ?_⟩
  intro F _ _ _ hcard baseline hq hk hbase hconstants hgap hstop htuple
  obtain ⟨hcutoff, habsorb⟩ := hq₀ F hq
  rw [← hk]
  apply exists_paperClaim34ConcreteProductCheckData_of_finiteSchedule
    F hcard baseline hbase hconstants ?_ habsorb
  apply PaperCRFiniteScheduleBounds.of_fieldCutoff F hcard baseline hbase hC hconstants.2.1
    hgap hstop
  · rwa [hk]
  · rwa [hk]

end

end PCP.DFKRS
