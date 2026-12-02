import PCP.DFKRS.FiniteReduction

/-!
# Adaptive reader rates for DFKRS

Choose the reader exponent after the Raz–Safra exponent. The product-check
SP base reader works at that rate. The composition and reassignment estimates
use cutoffs uniform in the field.
-/

namespace PCP.DFKRS

open Filter GapQSBaseline

noncomputable section

/-- A positive rate exponent below the Raz–Safra error-scale exponent for
the product-check upper-degree window. -/
def adaptiveReaderExponent (c : ℝ) : ℝ :=
  min (1 / 8) (3 / (8 * c))

theorem adaptiveReaderExponent_pos {c : ℝ} (hc : 0 < c) :
    0 < adaptiveReaderExponent c :=
  lt_min (by norm_num) (by positivity)

theorem adaptiveReaderExponent_le_eighth (c : ℝ) :
    adaptiveReaderExponent c ≤ 1 / 8 :=
  min_le_left _ _

theorem adaptiveReaderExponent_lt_scale {c : ℝ} (hc : 0 < c) :
    adaptiveReaderExponent c < (3 : ℝ) / 4 * (1 / c) := by
  apply (min_le_right _ _).trans_lt
  field_simp [hc.ne']
  linarith

/-- Field-size exponent left in Claim 3.4 after absorbing the final reader error. -/
def claim34RateAlpha (γ : ℝ) (K : ℕ) : ℝ :=
  γ * crExponent K / 2

/-- The adaptive endgame exponent specializes to the existing eighth-power exponent. -/
theorem claim34RateAlpha_eighth (K : ℕ) :
    claim34RateAlpha (1 / 8) K = crClaim34Alpha K := by
  unfold claim34RateAlpha crClaim34Alpha
  ring

/-- At any power rate with positive exponent, the inner tolerance absorbs a
fixed dimension expansion for every round of a bounded schedule. -/
theorem exists_readerRateRoundCutoff {γ A₀ Cp : ℝ}
    (hγ : 0 < γ) (hA₀ : 1 ≤ A₀) (hCp : 0 ≤ Cp) (N : ℕ) (B : ℝ) :
    ∃ q₀ : ℝ, ∀ q : ℝ, q₀ ≤ q → 1 ≤ q →
      ∀ i ≤ N, let ρ := q ^ (-γ)
        let ρᵢ := (crErrorConst A₀ Cp i * ρ ^ crExponent i) ^ ((3 : ℝ) / 4)
        B * ρ ≤ ρᵢ ∧ ρᵢ ≤ 1 := by
  have hconst : ∃ Q : ℝ, ∀ q : ℝ, Q ≤ q → ∀ i ≤ N,
      crErrorConst A₀ Cp i ≤ q ^ (γ * crExponent i) := by
    induction N with
    | zero =>
      have hh : Filter.Tendsto (fun q : ℝ => q ^ (γ * crExponent 0)) atTop atTop :=
        tendsto_rpow_atTop (mul_pos hγ (crExponent_pos _))
      obtain ⟨Q, hQ⟩ := eventually_atTop.1 (hh.eventually_ge_atTop (crErrorConst A₀ Cp 0))
      exact ⟨Q, fun q hq i hi => (Nat.eq_zero_of_le_zero hi).symm ▸ hQ q hq⟩
    | succ N ih =>
      obtain ⟨Q, hQ⟩ := ih
      have hh : Filter.Tendsto (fun q : ℝ => q ^ (γ * crExponent (N + 1))) atTop atTop :=
        tendsto_rpow_atTop (mul_pos hγ (crExponent_pos _))
      obtain ⟨Q', hQ'⟩ := eventually_atTop.1
        (hh.eventually_ge_atTop (crErrorConst A₀ Cp (N + 1)))
      refine ⟨max Q Q', fun q hq i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le hi with hi | rfl
      · exact hQ q ((le_max_left _ _).trans hq) i (by omega)
      · exact hQ' q ((le_max_right _ _).trans hq)
  obtain ⟨Q, hQ⟩ := hconst
  obtain ⟨QB, hQB⟩ := exists_const_mul_rpow_le_rpow_threshold
    (B := B) (c₁ := -γ) (c₂ := -γ / 4) (by linarith)
  refine ⟨max Q QB, ?_⟩
  intro q hq hq1 i hi ρ ρᵢ
  have hqpos : 0 < q := zero_lt_one.trans_le hq1
  have hρpos : 0 < ρ := Real.rpow_pos_of_pos hqpos _
  have hρpower : ρ ^ crExponent i = q ^ (-(γ * crExponent i)) := by
    dsimp [ρ]
    rw [← Real.rpow_mul hqpos.le]
    congr 1
    ring
  have hlow : q ^ (-γ / 4) ≤ ρᵢ := by
    calc
      _ ≤ q ^ (-(γ * crExponent i) * (3 / 4)) := by
        apply Real.rpow_le_rpow_of_exponent_le hq1
        nlinarith [mul_le_mul_of_nonneg_left (crExponent_le_one_third i) hγ.le]
      _ = (ρ ^ crExponent i) ^ ((3 : ℝ) / 4) := by
        rw [hρpower, ← Real.rpow_mul hqpos.le]
      _ ≤ _ := Real.rpow_le_rpow (by positivity)
        (le_mul_of_one_le_left (by positivity) (crErrorConst_ge_one hA₀ hCp i)) (by norm_num)
  refine ⟨(hQB q ((le_max_right _ _).trans hq) hq1).trans hlow, ?_⟩
  change (crErrorConst A₀ Cp i * ρ ^ crExponent i) ^ ((3 : ℝ) / 4) ≤ 1
  refine Real.rpow_le_one (mul_nonneg (zero_le_one.trans (crErrorConst_ge_one hA₀ hCp i))
    (by positivity)) ?_ (by norm_num)
  rw [hρpower]
  calc
    _ ≤ q ^ (γ * crExponent i) * q ^ (-(γ * crExponent i)) :=
      mul_le_mul_of_nonneg_right (hQ q ((le_max_left _ _).trans hq) i hi) (by positivity)
    _ = 1 := by rw [← Real.rpow_add hqpos, add_neg_cancel, Real.rpow_zero]

/-- The standard product-check window satisfies the chart and square bounds
at every slower positive power rate. These bounds also apply to an inner
reader whose tolerance is at least the base tolerance. -/
theorem readerRate_rawLoss_and_squareGap
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) (d r : ℕ)
    (hr : r ≤ (prodCheckDomain F d (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg)
    {γ ρ : ℝ} (hγ : γ ≤ 1 / 8) (hρ : (Fintype.card F : ℝ) ^ (-γ) ≤ ρ) :
    1 / (Fintype.card F : ℝ) ≤ ρ ^ ((1 : ℝ) / 3) ∧
      (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ (2 : ℕ) / 4 := by
  have hq : 1 < (Fintype.card F : ℝ) := prodCheck_fieldCard_gt_one_of_card_eighth_gt_two F hcard
  have heighth : claim34ReaderRho F ≤ ρ :=
    (Real.rpow_le_rpow_of_exponent_le hq.le (show -(1 : ℝ) / 8 ≤ -γ by linarith)).trans hρ
  have hnonneg := (claim34ReaderRho_pos F).le
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ 2 / (Fintype.card F : ℝ) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ (claim34ReaderRho F) ^ ((1 : ℝ) / 3) := claim34ReaderRawLoss_of_degreeWindow F hcard
      _ ≤ _ := Real.rpow_le_rpow hnonneg heighth (by norm_num)
  · calc
      _ ≤ ((prodCheckDomain F d (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg : ℝ) /
          (Fintype.card F : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hr) (by positivity)
      _ ≤ (claim34ReaderRho F) ^ (2 : ℕ) / 4 := prodCheckDomain_spBaseFieldGap_eighth F d hcard
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ hnonneg heighth _) (by norm_num)

/-- Uniform reader-error absorption and the full product-check reassignment margin
for Claim 3.4 at any positive power rate no faster than the eighth-power rate. -/
theorem exists_claim34RateRecoveryCutoff {γ A₀ Cp : ℝ}
    (hγ : 0 < γ) (hγ₈ : γ ≤ 1 / 8) (K : ℕ) :
    ∃ q₀ : ℝ, ∀ (F : Type) [Field F] [Fintype F], q₀ ≤ (Fintype.card F : ℝ) →
      let q : ℝ := Fintype.card F
      let ρ := q ^ (-γ)
      let α := claim34RateAlpha γ K
      let ε := crErrorConst A₀ Cp K * ρ ^ crExponent K
      0 < α ∧ α < 5 / 8 ∧ ε ≤ (1 / 4) * q ^ (-α) ∧
        prodCheckRecoveryThreshold F ≤ (ρ / 3) * (q ^ (-α) - ε) := by
  let α := claim34RateAlpha γ K
  have hα : 0 < α := div_pos (mul_pos hγ (crExponent_pos _)) (by norm_num)
  have hγα : γ + α < 5 / 8 := by
    dsimp [α, claim34RateAlpha]
    nlinarith [mul_le_mul_of_nonneg_left (crExponent_le_one_third K) hγ.le]
  have hlim : Filter.Tendsto (fun q : ℝ => q ^ α) atTop atTop := tendsto_rpow_atTop hα
  obtain ⟨Q, hQ⟩ := eventually_atTop.1 (hlim.eventually_ge_atTop (4 * crErrorConst A₀ Cp K))
  obtain ⟨Q', hQ'⟩ := exists_const_mul_rpow_le_rpow_threshold
    (B := 8) (c₁ := -(5 : ℝ) / 8) (c₂ := -γ - α) (by linarith)
  refine ⟨max Q Q', ?_⟩
  intro F _ _ hq
  dsimp only
  let q : ℝ := Fintype.card F
  let ρ := q ^ (-γ)
  let ε := crErrorConst A₀ Cp K * ρ ^ crExponent K
  have hq1 : 1 ≤ q := by
    change (1 : ℝ) ≤ (Fintype.card F : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card F))
  have hqpos : 0 < q := zero_lt_one.trans_le hq1
  have hε : ε ≤ (1 / 4) * q ^ (-α) := by
    have hh := hQ q ((le_max_left _ _).trans hq)
    have heq : ρ ^ crExponent K = q ^ (-(α + α)) := by
      dsimp [ρ, α, claim34RateAlpha]
      rw [← Real.rpow_mul hqpos.le]
      congr 1
      ring
    calc
      ε ≤ (q ^ α / 4) * q ^ (-(α + α)) := by
        rw [show ε = crErrorConst A₀ Cp K * ρ ^ crExponent K by rfl, heq]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1 / 4) * q ^ (-α) := by
        rw [div_eq_mul_inv, mul_comm (q ^ α), mul_assoc, ← Real.rpow_add hqpos]
        norm_num only [one_div]
        congr 2
        ring
  have hmargin : q ^ (-(5 : ℝ) / 8) ≤ (ρ / 6) * (q ^ (-α) - ε) := by
    have hpow := hQ' q ((le_max_right _ _).trans hq) hq1
    rw [sub_eq_add_neg, Real.rpow_add hqpos] at hpow
    have hdiff : (3 / 4 : ℝ) * q ^ (-α) ≤ q ^ (-α) - ε := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ ρ / 6 by positivity)
    dsimp [ρ] at hmul ⊢
    linarith
  have hinv : 1 / q ≤ q ^ (-(5 : ℝ) / 8) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
  exact ⟨hα, by linarith, hε, prodCheckRecoveryThreshold_le_of_halves hmargin (hinv.trans hmargin)⟩

local instance {F : Type*} {d m : ℕ} :
    DecidableEq (SubspaceVsPoint.SubSpActiveRead F d m) := Classical.decEq _

local instance {F : Type*} {d : ℕ} :
    DecidableEq (SubspaceVsPoint.SubSpRand F d) := Classical.decEq _

/-- The concrete product-check SP base reader at a selected power rate.
The field window supplies the other two inequalities once the error-scale
threshold holds. -/
theorem spBaseCRErrorRateSound_of_readerRate
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) (baseline : GapQSBaseline F)
    {C c γ : ℝ}
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (hγ : 0 < γ) (hγ₈ : γ ≤ 1 / 8) :
    let q : ℝ := Fintype.card F
    let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
    let D := prodCheckDomain F baseline.Ψ.d hwin
    let ρ := q ^ (-γ)
    3 ≤ D.dim →
    C * RazSafra.rs97ErrorScalePlus (F := F) D.dim D.upperDeg c < ρ →
    ∀ e : (prodCheckSystem baseline.Ψ hwin).EqIdx,
      ((prodCheckSPBaseReaderFamily baseline hcard).toData e).ActiveSound ρ
        ((C + 7) * ρ ^ crExponent 0) := by
  classical
  intro q hwin D ρ hdim hthreshold
  have hq : 1 < q := prodCheck_fieldCard_gt_one_of_card_eighth_gt_two F hcard
  have hqpos := zero_lt_one.trans hq
  have hρpos : 0 < ρ := Real.rpow_pos_of_pos hqpos _
  have hρle : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq.le (neg_nonpos.mpr hγ.le)
  obtain ⟨hraw, hfield⟩ := readerRate_rawLoss_and_squareGap F hcard baseline.Ψ.d
    D.upperDeg le_rfl hγ₈ (ρ := ρ) le_rfl
  have hsound :=
    SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily_activeSound_of_dim_ge_three
      hconstants hdim (productCheckQueryArity_pos baseline.queryArity) D.lower_le_upper
      (fun e i x => prodCheckFinQueryPoint (hwin := hwin) baseline.Ψ e i x) ρ hρpos hρle
      hqpos hthreshold hraw hfield
  have hslack : SubspaceVsPoint.Claims.claim413PlaneSlack F ≤ 7 * ρ ^ ((1 : ℝ) / 3) :=
    (SubspaceVsPoint.Claims.claim413PlaneSlack_le_seven_inv_card (F := F)).trans
      (mul_le_mul_of_nonneg_left (by simpa only [one_div] using hraw) (by norm_num))
  intro e x hx
  refine (hsound e x hx).trans ?_
  rw [crExponent_zero]
  linarith only [hslack]

/-- Uniform SP base construction with the exponent chosen from the selected
Raz–Safra constants. The base error-scale inequality follows from the dimension
growth bound and the existing product-check degree window. -/
theorem exists_adaptiveSPBaseCutoff {C c A p : ℝ} (hC : 0 < C) (hc : 0 < c) (hA : 0 < A) :
    ∃ q₀ : ℝ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
      (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) (baseline : GapQSBaseline F),
      let q : ℝ := Fintype.card F
      let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
      let D := prodCheckDomain F baseline.Ψ.d hwin
      let ρ := q ^ (-adaptiveReaderExponent c)
      q₀ ≤ q → 3 ≤ D.dim → (D.dim : ℝ) ≤ A * (Real.log q) ^ p →
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c →
      ∀ e : (prodCheckSystem baseline.Ψ hwin).EqIdx,
        ((prodCheckSPBaseReaderFamily baseline hcard).toData e).ActiveSound ρ
          ((C + 7) * ρ ^ crExponent 0) := by
  obtain ⟨Q, hQ⟩ := exists_baseThresholdCutoff_of_polylogDim (s := p)
    hC hc hA (adaptiveReaderExponent_lt_scale hc)
  refine ⟨Q, ?_⟩
  intro F _ _ _ hcard baseline q hwin D ρ hq hd hdim hconstants
  apply spBaseCRErrorRateSound_of_readerRate F hcard baseline hconstants
    (adaptiveReaderExponent_pos hc) (adaptiveReaderExponent_le_eighth c) hd
  exact hQ F D.dim D.upperDeg hq hdim (prodCheckDomain_upper_deg_bound F baseline.Ψ.d hwin)

/-- At the adaptive rate, every inner reader with dimension at most the
fixed multiple of the base dimension and upper degree at most the base
upper degree meets the §4.5 threshold, chart and square inequalities.
The same cutoff gives the Claim 4.13 error budget for all these rounds. -/
theorem exists_adaptiveInnerReaderCutoff {C c A p : ℝ}
    (hC : 0 < C) (hc : 2 ≤ c) (hA : 0 < A) (N B : ℕ) (hB : 1 ≤ B) :
    ∃ q₀ : ℝ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
      (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) (d : ℕ),
      let q : ℝ := Fintype.card F
      let D := prodCheckDomain F d (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
      q₀ ≤ q → (D.dim : ℝ) ≤ A * (Real.log q) ^ p →
      ∀ i ≤ N, ∀ d' r' : ℕ, d' ≤ B * D.dim → r' ≤ D.upperDeg →
        let ρ := q ^ (-adaptiveReaderExponent c)
        let ρᵢ := (crErrorConst (C + 7) (C + 7) i * ρ ^ crExponent i) ^ ((3 : ℝ) / 4)
        0 < ρᵢ ∧ ρᵢ ≤ 1 ∧ C * RazSafra.rs97ErrorScalePlus (F := F) d' r' c < ρᵢ ∧
          1 / q ≤ ρᵢ ^ ((1 : ℝ) / 3) ∧ (r' : ℝ) / q ≤ ρᵢ ^ (2 : ℕ) / 4 ∧
          C * ρᵢ ^ ((1 : ℝ) / 3) + SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
            (C + 7) * ρᵢ ^ ((1 : ℝ) / 3) := by
  have hcpos := (by norm_num : (0 : ℝ) < 2).trans_le hc
  obtain ⟨QB, hQB⟩ := exists_baseThresholdCutoff_of_polylogDim (s := p)
    hC hcpos hA (adaptiveReaderExponent_lt_scale hcpos)
  obtain ⟨Qround, hQround⟩ := exists_readerRateRoundCutoff (adaptiveReaderExponent_pos hcpos)
    (A₀ := C + 7) (Cp := C + 7) (by linarith) (by linarith) N (B : ℝ)
  refine ⟨max QB Qround, ?_⟩
  intro F _ _ _ hcard d q D hq hD i hi d' r' hd hr ρ ρᵢ
  have hq1 : 1 ≤ q := (prodCheck_fieldCard_gt_one_of_card_eighth_gt_two F hcard).le
  have hρpos : 0 < ρ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hq1) _
  obtain ⟨habsorb, hle⟩ := hQround q ((le_max_right _ _).trans hq) hq1 i hi
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hρle : ρ ≤ ρᵢ := (le_mul_of_one_le_left hρpos.le hB').trans habsorb
  have hthreshold := hQB F D.dim D.upperDeg ((le_max_left _ _).trans hq) hD
    (prodCheckDomain_upper_deg_bound F d (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
  have hscale := rs97ErrorScalePlus_le_nat_mul_of_dim_le_nat_mul_upperDeg_le F hc hd hr
  have hinner : C * RazSafra.rs97ErrorScalePlus (F := F) d' r' c < ρᵢ := by
    calc
      _ ≤ C * ((B : ℝ) * RazSafra.rs97ErrorScalePlus (F := F) D.dim D.upperDeg c) :=
        mul_le_mul_of_nonneg_left hscale hC.le
      _ = (B : ℝ) * (C * RazSafra.rs97ErrorScalePlus (F := F) D.dim D.upperDeg c) := by ring
      _ < (B : ℝ) * ρ :=
        mul_lt_mul_of_pos_left hthreshold (zero_lt_one.trans_le hB')
      _ ≤ _ := habsorb
  obtain ⟨hraw, hfield⟩ := readerRate_rawLoss_and_squareGap F hcard d r' hr
    (adaptiveReaderExponent_le_eighth c) hρle
  have hslack : SubspaceVsPoint.Claims.claim413PlaneSlack F ≤ 7 * ρᵢ ^ ((1 : ℝ) / 3) :=
    (SubspaceVsPoint.Claims.claim413PlaneSlack_le_seven_inv_card (F := F)).trans
      (mul_le_mul_of_nonneg_left (by simpa only [one_div] using hraw) (by norm_num))
  exact ⟨hρpos.trans_le hρle, hle, hinner, hraw, hfield, by linarith only [hslack]⟩

/-- If the selected Raz–Safra exponent is below six, the fixed eighth-power
rate already suffices. In this range the asymptotic dimension and degree
bounds imply the base threshold and every schedule inequality needed by
the reduction. -/
theorem exists_uniformFieldCutoff_for_asymptoticReduction_of_exponent_lt_six
    {β A B a b C c : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hA : 0 < A) (hB : 0 < B)
    (ha : 0 ≤ a) (hab : a < b) (hC : 0 < C) (hc : 0 < c) (hc₆ : c < 6) (k : ℕ) :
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
        (∀ e : Sys.EqIdx, Sys.activeDep e = 0 ∧ Sys.coreDep e ≤ finiteReductionCoreDepBound N k) ∧
        ((∃ a : baseline.Sys_baseline.Assignment, a.satFrac = 1) →
          ∃ a : Sys.Assignment, a.satFrac = 1) ∧
        ((∀ a : baseline.Sys_baseline.Assignment, a.satFrac ≤ 2 / q) →
          ∀ a : Sys.Assignment, a.satFrac ≤ 2 / q) := by
  have hγ : (1 : ℝ) / 8 < (3 : ℝ) / 4 * (1 / c) := by
    rw [mul_one_div, lt_div_iff₀ hc]
    linarith
  obtain ⟨QB, hQB⟩ := exists_baseThresholdCutoff_of_polylogDim (s := (1 - β) / β) hC hc hB hγ
  obtain ⟨Q, hQ⟩ := exists_uniformFieldCutoff_for_asymptoticReduction
    (c := c) hβ hβ₁ hA hB ha hab hC k
  refine ⟨max QB Q, ?_⟩
  intro F _ _ _ hcard baseline q D N hq hk hDlo hDhi hs hr hreader
  apply hQ F hcard baseline ((le_max_right _ _).trans hq) hk hDlo hDhi hs hr hreader
  simpa only [claim34ReaderRho, neg_div] using
    hQB F D.dim D.upperDeg ((le_max_left _ _).trans hq) hDhi
      (prodCheckDomain_upper_deg_bound F baseline.Ψ.d (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))

end

end PCP.DFKRS
