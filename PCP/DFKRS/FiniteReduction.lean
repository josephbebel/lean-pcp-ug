import PCP.DFKRS.FiniteCRSchedule
import PCP.DFKRS.UniformDegreeGaps
import PCP.DFKRS.UniformStopping

/-!
# The DFKRS reduction for a finite composition schedule

The finite §4.7 degree and dimension checks, at selected Subspace-vs-Point
reader constants, give the same output system in the YES and NO cases.
The last two amplification and conjunction-replacement steps use the
aggregate Claim 3.4 verifier and the Section 5 completeness transport.
-/

namespace PCP.DFKRS

open GapQSBaseline

section BaseRate

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
/-- The product-check degree window already absorbs the raw chart loss. -/
theorem claim34ReaderRawLoss_of_degreeWindow
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) :
    2 / (Fintype.card F : ℝ) ≤ (claim34ReaderRho F) ^ ((1 : ℝ) / 3) := by
  let q : ℝ := Fintype.card F
  have hq₁ : 1 ≤ q := by
    change (1 : ℝ) ≤ (Fintype.card F : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card F))
  have hq : 0 < q := zero_lt_one.trans_le hq₁
  change 2 / q ≤ (q ^ (-(1 : ℝ) / 8)) ^ ((1 : ℝ) / 3)
  rw [← Real.rpow_mul hq.le]
  apply (div_le_iff₀ hq).mpr
  rw [← Real.rpow_add_one hq.ne']
  exact hcard.le.trans (Real.rpow_le_rpow_of_exponent_le hq₁ (by norm_num))

variable (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
variable (baseline : GapQSBaseline F)

local notation "D" => prodCheckDomain F baseline.Ψ.d
  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)

/-- The choice `ρ = |F|⁻¹⁄⁸` cannot meet the base threshold at exponent
parameter `c ≥ 6` when the dimension times the leading constant is at least
one. The upper-degree window forces `α₊ ≥ |F|⁻³⁄⁴`. -/
theorem not_paperSPThresholds_of_six_le {C c : ℝ} (hc : 6 ≤ c)
    (hCdim : 1 ≤ C * ((D).dim : ℝ)) : ¬ PaperSPThresholds baseline hcard C c := by
  let q : ℝ := Fintype.card F
  have hq₁ : 1 ≤ q := by
    change (1 : ℝ) ≤ (Fintype.card F : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card F))
  have hq : 0 < q := zero_lt_one.trans_le hq₁
  have hcinv : 1 / c ≤ 1 / (6 : ℝ) := one_div_le_one_div_of_le (by norm_num) hc
  have hα : q ^ (-(3 : ℝ) / 4) ≤ RazSafra.alphaPlus (F := F) (D).upperDeg := by
    have hfloor : q ^ ((1 : ℝ) / 4) ≤ ((D).upperDeg : ℝ) + 1 :=
      (Nat.lt_floor_add_one _).le
    calc
      q ^ (-(3 : ℝ) / 4) = q ^ ((1 : ℝ) / 4) / q := by
        rw [← Real.rpow_sub_one hq.ne']
        congr 1
        norm_num
      _ ≤ (((D).upperDeg : ℝ) + 1) / q := div_le_div_of_nonneg_right hfloor hq.le
      _ = RazSafra.alphaPlus (F := F) (D).upperDeg := by
        unfold RazSafra.alphaPlus
        rw [add_div]
  have hpow : claim34ReaderRho F ≤ (RazSafra.alphaPlus (F := F) (D).upperDeg) ^ (1 / c) := by
    calc
      claim34ReaderRho F ≤ q ^ ((-(3 : ℝ) / 4) * (1 / c)) :=
        Real.rpow_le_rpow_of_exponent_le hq₁ (by linarith)
      _ = (q ^ (-(3 : ℝ) / 4)) ^ (1 / c) := Real.rpow_mul hq.le _ _
      _ ≤ (RazSafra.alphaPlus (F := F) (D).upperDeg) ^ (1 / c) :=
        Real.rpow_le_rpow (by positivity) hα (by positivity)
  intro hbase
  apply (not_le_of_gt hbase.threshold)
  unfold RazSafra.rs97ErrorScalePlus
  rw [← mul_assoc]
  exact hpow.trans (le_mul_of_one_le_left
    (Real.rpow_nonneg (RazSafra.alphaPlus_nonneg _) _) hCdim)

end BaseRate

/-- A polylogarithmic dimension and an upper degree at most `|F|^(1/4)`
give a uniform field-size cutoff for any reader-rate exponent strictly below
`3 / (4 * c)`. The cutoff is chosen before the field and its parameters. -/
theorem exists_baseThresholdCutoff_of_polylogDim {C c A s γ : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hA : 0 < A) (hγ : γ < (3 : ℝ) / 4 * (1 / c)) :
    ∃ q₀ : ℝ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (d r : ℕ),
      q₀ ≤ (Fintype.card F : ℝ) →
      (d : ℝ) ≤ A * (Real.log (Fintype.card F : ℝ)) ^ s →
      (r : ℝ) ≤ (Fintype.card F : ℝ) ^ ((1 : ℝ) / 4) →
      C * RazSafra.rs97ErrorScalePlus (F := F) d r c < (Fintype.card F : ℝ) ^ (-γ) := by
  let δ := ((3 : ℝ) / 4 * (1 / c) - γ) / 2
  let M := C * A * (2 : ℝ) ^ (1 / c)
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨q₀, hq₀⟩ := Filter.eventually_atTop.1
    ((isLittleO_log_rpow_rpow_atTop s hδ).def (inv_pos.mpr hM))
  refine ⟨q₀, ?_⟩
  intro F _ _ _ d r hlarge hdim hdeg
  let q : ℝ := Fintype.card F
  have hq₁ : 1 < q := by
    change (1 : ℝ) < (Fintype.card F : ℝ)
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hq : 0 < q := zero_lt_one.trans hq₁
  have hpow : 1 ≤ q ^ ((1 : ℝ) / 4) := Real.one_le_rpow hq₁.le (by norm_num)
  have hquarter : q ^ ((1 : ℝ) / 4) / q = q ^ (-(3 : ℝ) / 4) := by
    rw [← Real.rpow_sub_one hq.ne']
    congr 1
    norm_num
  have hα : RazSafra.alphaPlus (F := F) r ≤ 2 * q ^ (-(3 : ℝ) / 4) := by
    calc
      RazSafra.alphaPlus (F := F) r = ((r : ℝ) + 1) / q := by rw [RazSafra.alphaPlus, add_div]
      _ ≤ (2 * q ^ ((1 : ℝ) / 4)) / q :=
        div_le_div_of_nonneg_right (by linarith) hq.le
      _ = 2 * q ^ (-(3 : ℝ) / 4) := by rw [mul_div_assoc, hquarter]
  have hlogNonneg : 0 ≤ (Real.log q) ^ s :=
    Real.rpow_nonneg (Real.log_nonneg hq₁.le) _
  have hlog : (Real.log q) ^ s ≤ M⁻¹ * q ^ δ := by
    simpa [Real.norm_of_nonneg hlogNonneg, Real.norm_of_nonneg (Real.rpow_nonneg hq.le δ)]
      using hq₀ q hlarge
  have hsmall : M * (Real.log q) ^ s ≤ q ^ δ := by
    have h := mul_le_mul_of_nonneg_left hlog hM.le
    rwa [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] at h
  calc
    C * RazSafra.rs97ErrorScalePlus (F := F) d r c
        ≤ C * (A * (Real.log q) ^ s *
          (2 * q ^ (-(3 : ℝ) / 4)) ^ (1 / c)) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        apply mul_le_mul hdim (Real.rpow_le_rpow (RazSafra.alphaPlus_nonneg _) hα (by positivity))
          (Real.rpow_nonneg (RazSafra.alphaPlus_nonneg _) _) (mul_nonneg hA.le hlogNonneg)
    _ = M * (Real.log q) ^ s * q ^ ((-(3 : ℝ) / 4) * (1 / c)) := by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (Real.rpow_nonneg hq.le _),
        ← Real.rpow_mul hq.le]
      dsimp [M]
      ring
    _ ≤ q ^ δ * q ^ ((-(3 : ℝ) / 4) * (1 / c)) :=
      mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hq.le _)
    _ < q ^ (-γ) := by
      rw [← Real.rpow_add hq]
      exact Real.rpow_lt_rpow_of_exponent_lt hq₁ (by dsimp [δ]; linarith)

/-- The exact amplification length for the Claim 3.4 exponent. -/
theorem claim34AmplificationLength_eq (K : ℕ) :
    ⌈1 / crClaim34Alpha K⌉₊ = 48 * 4 ^ K := by
  have h : (1 : ℝ) / crClaim34Alpha K = ((48 * 4 ^ K : ℕ) : ℝ) := by
    unfold crClaim34Alpha crExponent
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    push_cast
    have hpow : (4 : ℝ) ^ K ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hpow]
    ring
  rw [h, Nat.ceil_natCast]

/-- Core variables per final equation, bounded using the local test count
and coefficient-block support after `N` power rounds, then amplified. -/
def finiteReductionCoreDepBound (N k : ℕ) : ℕ :=
  (48 * 4 ^ (N + 1)) * ((N + 2 + k) * (2 * ((N + 1 + k) * 2 + 3)))

/-- At fixed reader constants, round count and product-check arity, one
field-size cutoff suffices for the finite DFKRS reduction. The degree gaps,
stopping binomial, tuple budget and base error-scale inequality constrain
the finite parameters. The same system has the YES completeness implication
and the NO soundness implication, with zero active dependency and a
core-dependency bound depending only on the round count and arity. -/
theorem exists_uniformFieldCutoff_for_finiteReduction {C c : ℝ} (hC : 0 < C) (N k : ℕ) :
    ∃ q₀ : ℝ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
      (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) (baseline : GapQSBaseline F),
      let D := prodCheckDomain F baseline.Ψ.d (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
      q₀ ≤ (Fintype.card F : ℝ) →
      productCheckQueryArity baseline.queryArity = k →
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c →
      C * RazSafra.rs97ErrorScalePlus (F := F) D.dim D.upperDeg c < claim34ReaderRho F →
      (∀ i : Fin N, paperCRSection47ConstructorLowerDegSeq baseline hcard (i.1 + 1) ≤
        paperCRSection47ConstructorUpperDegSeq baseline hcard (i.1 + 1)) →
      Extensions.linDim (paperCRSection47ConstructorLowerDegSeq baseline hcard N)
        (paperCRSection47ConstructorDimSeq baseline N) ≤ D.dim →
      (N + 1 + k) * 2 + 2 ≤ D.dim →
      ∃ (Sys : RestrictedEqSystem F) (_ : Fintype Sys.EqIdx),
        (∀ e : Sys.EqIdx, Sys.activeDep e = 0 ∧ Sys.coreDep e ≤ finiteReductionCoreDepBound N k) ∧
        ((∃ a : baseline.Sys_baseline.Assignment, a.satFrac = 1) →
          ∃ a : Sys.Assignment, a.satFrac = 1) ∧
        ((∀ a : baseline.Sys_baseline.Assignment, a.satFrac ≤ 2 / (Fintype.card F : ℝ)) →
          ∀ a : Sys.Assignment, a.satFrac ≤ 2 / (Fintype.card F : ℝ)) := by
  obtain ⟨q₀, hq₀⟩ := exists_uniformFieldCutoff_for_paperClaim34 (c := c) hC N k
  refine ⟨q₀, ?_⟩
  intro F _ _ _ hcard baseline D hq hk hconstants hthreshold hgap hstop htuple
  have hbase : PaperSPThresholds baseline hcard C c :=
    ⟨(show 3 ≤ (N + 1 + k) * 2 + 2 by omega).trans htuple, hthreshold,
      claim34ReaderRawLoss_of_degreeWindow F hcard⟩
  obtain ⟨data, htests, hsupport, hα⟩ := hq₀ F hcard baseline hq hk hbase hconstants hgap hstop htuple
  let out := reductionOutput_paperClaim34_fullCoeff F data
  refine ⟨out.Sys₀, out.eqIdxFintype, ?_, ?_, ?_⟩
  · intro e
    refine ⟨reductionOutput_paperClaim34_fullCoeff_activeDep_eq_zero F data e, ?_⟩
    simpa only [finiteReductionCoreDepBound, htests, hsupport, hα, hk,
      claim34AmplificationLength_eq] using
      reductionOutput_paperClaim34_fullCoeff_coreDep_le F data e
  · rintro ⟨a, ha⟩
    exact reductionOutput_paperClaim34_fullCoeff_complete_of_lowDegreeProductCheck F data
      (baseline.productCheck_lowDegreeTable_of_sysBaseline_complete hcard a ha)
  · intro hfar
    exact (Theorem_2_2_genuine_paperClaim34_fullCoeff F data hfar).1

/-- At fixed `β`, arity and growth constants, all finite §4.7 arithmetic checks follow from
the product-check dimension and initial degree exponents. In field-size coordinates
`q = |F|`, the dimension budget is of order `(log q)^((1-β)/β)`. -/
theorem exists_uniformFieldCutoff_for_scheduleArithmetic {β A B a b : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hA : 0 < A) (hB : 0 < B)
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
      (∀ i : Fin N, paperCRSection47ConstructorLowerDegSeq baseline hcard (i.1 + 1) ≤
        paperCRSection47ConstructorUpperDegSeq baseline hcard (i.1 + 1)) ∧
      Extensions.linDim (paperCRSection47ConstructorLowerDegSeq baseline hcard N)
        (paperCRSection47ConstructorDimSeq baseline N) ≤ D.dim ∧
      (N + 1 + k) * 2 + 2 ≤ D.dim := by
  let J := paperCRSection47CriticalIndex β
  let N := J + 1
  let M := (N + 1 + k) * 2 + 2
  let δ := (1 - β) / β
  have hδ : 0 < δ := div_pos (sub_pos.mpr hβ₁) hβ
  have hJ : 1 ≤ δ * (J : ℝ) := by
    have hceil : β / (1 - β) ≤ (J : ℝ) := Nat.le_ceil _
    have hh := (div_le_iff₀ (sub_pos.mpr hβ₁)).1 hceil
    rw [show δ * (J : ℝ) = (J * (1 - β)) / β by dsimp [δ]; ring]
    exact (le_div_iff₀ hβ).2 (by simpa using hh)
  obtain ⟨qGap, hgap⟩ := exists_uniformPowerSubstitutionGaps hA hB hδ ha hab M N
  obtain ⟨qStop, hstop⟩ := exists_uniformPowerSubstitutionStopping hA hδ ha M J hJ
  have hdim : Filter.Tendsto (fun q : ℝ => A * (Real.log q) ^ δ)
      Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop hδ).comp Real.tendsto_log_atTop).const_mul_atTop hA
  obtain ⟨qTuple, htuple⟩ := Filter.eventually_atTop.1 (hdim.eventually_ge_atTop (M : ℝ))
  refine ⟨max qGap (max qStop qTuple), ?_⟩
  intro F _ _ _ hcard baseline q D n hq hk hDlow hDhigh hs hr
  have hqGap : qGap ≤ q := (le_max_left _ _).trans hq
  have hqStop : qStop ≤ q := (le_max_of_le_right (le_max_left qStop qTuple)).trans hq
  have hqTuple : qTuple ≤ q := (le_max_of_le_right (le_max_right qStop qTuple)).trans hq
  let s := paperCRSection47ConstructorLowerDegSeq baseline hcard
  let r := paperCRSection47ConstructorUpperDegSeq baseline hcard
  let d := paperCRSection47ConstructorDimSeq baseline
  have hd (i : ℕ) (hi : i ≤ N) : d i ≤ M := by
    simpa [d, M, hk] using paperCRSection47ConstructorDimSeq_le_tupleBudget baseline hi
  have hsRec (i : ℕ) : s (i + 1) = d i * paperCRSection47PowerDigitHeight (s i) D.dim *
      (paperCRSection47PowerBaseForDim (s i) D.dim - 1) := rfl
  have hrRec (i : ℕ) : r (i + 1) = r i / paperCRSection47PowerBaseForDim (s i) D.dim ^
      (paperCRSection47PowerDigitHeight (s i) D.dim - 1) := rfl
  exact ⟨fun i => hgap q hqGap D.dim s r d hDlow hDhigh hs hr (fun j hj => hd j hj.le)
      (fun j _ => hsRec j) (fun j _ => hrRec j) i i.isLt,
    (hstop q hqStop D.dim s d hDlow hs hd (fun j _ => hsRec j)).2,
    by exact_mod_cast (htuple q hqTuple).trans hDlow⟩

/-- The §4.7 asymptotic parameter bounds supply the arithmetic premises of the finite
reduction. The base reader and its error-scale inequality remain explicit. -/
theorem exists_uniformFieldCutoff_for_asymptoticReduction {β A B a b C c : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hA : 0 < A) (hB : 0 < B)
    (ha : 0 ≤ a) (hab : a < b) (hC : 0 < C) (k : ℕ) :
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
      C * RazSafra.rs97ErrorScalePlus (F := F) D.dim D.upperDeg c < claim34ReaderRho F →
      ∃ (Sys : RestrictedEqSystem F) (_ : Fintype Sys.EqIdx),
        (∀ e : Sys.EqIdx, Sys.activeDep e = 0 ∧ Sys.coreDep e ≤ finiteReductionCoreDepBound N k) ∧
        ((∃ a : baseline.Sys_baseline.Assignment, a.satFrac = 1) →
          ∃ a : Sys.Assignment, a.satFrac = 1) ∧
        ((∀ a : baseline.Sys_baseline.Assignment, a.satFrac ≤ 2 / q) →
          ∀ a : Sys.Assignment, a.satFrac ≤ 2 / q) := by
  obtain ⟨qArith, harith⟩ := exists_uniformFieldCutoff_for_scheduleArithmetic hβ hβ₁ hA hB ha hab k
  obtain ⟨qReduce, hreduce⟩ := exists_uniformFieldCutoff_for_finiteReduction
    (c := c) hC (paperCRSection47PowerRoundCount β) k
  refine ⟨max qArith qReduce, ?_⟩
  intro F _ _ _ hcard baseline q D N hq hk hDlo hDhi hs hr hreader hthreshold
  obtain ⟨hgap, hstop, htuple⟩ := harith F hcard baseline
    ((le_max_left _ _).trans hq) hk hDlo hDhi hs hr
  exact hreduce F hcard baseline ((le_max_right _ _).trans hq) hk hreader hthreshold hgap hstop htuple

end PCP.DFKRS
