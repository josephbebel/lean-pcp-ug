import PCP.DFKRS.SubspaceVsPoint.ReaderSoundness
import PCP.DFKRS.SubspaceVsPoint.RestrictedActiveReader

/-!
# All-dimensional fixed-tuple reader soundness
-/

namespace PCP.DFKRS.SubspaceVsPoint

open scoped BigOperators

noncomputable section

/-- Enlarging the coefficient strengthens the threshold and relaxes the error bound. -/
theorem fixedTupleSoundness_mono_constant
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {C C' c : ℝ} (hCC : C ≤ C')
    (h :
      concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c) :
    concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
      F C' c := by
  rcases h with ⟨hC, hc, hbound⟩
  refine ⟨hC.trans_le hCC, hc, ?_⟩
  intro n hn Eq k s r hk hsr xs ρ hρ hρle hF hthreshold hrawLoss hfield e a ha
  have hsmaller :
      C * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < ρ :=
    (mul_le_mul_of_nonneg_right hCC
      (RazSafra.rs97ErrorScalePlus_nonneg (F := F) (n + 1) r c)).trans_lt hthreshold
  exact (hbound n hn hk hsr xs ρ hρ hρle hF hsmaller hrawLoss hfield e a ha).trans
    (add_le_add (mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg hρ.le _)) le_rfl)

/-- **DFKRS Lemma 4.2 for the shared subspace-indexed fixed-tuple SP
active-reader family.** -/
theorem lemma42_allDim_thresholdSubSpFixedTupleSPSharedActiveSoundness_uniform
    (hHigh : RazSafra.HighDimPlanePairEstimate.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      concreteSubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants F C 4 := by
  classical
  rcases lemma42_allDim_thresholdActiveChartCanonicalSoundness_uniform (hHigh := hHigh) with
    ⟨C, hC, hbound⟩
  refine ⟨C, hC, ?_⟩
  intro F _ _ _
  obtain ⟨_, hc, hbound⟩ := hbound F
  refine ⟨hC, hc, ?_⟩
  intro n hn Eq m s r hsr xs ρ hρ_pos hρ_le hF hthreshold hrawLoss hfield
  have hchart : ∀ e : Eq, ∀ G : SubSpRand F (n + 1) → LDF F (m + 3) r,
      ∀ a : (Fin (n + 1) → F) → F,
        Probability.eventProb (fun ω : SubSpThree F (n + 1) m =>
          spChartErr (canonicalTupleCommonFlat (xs e)) a G ρ ω) ≤
          C * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
    intro e G a
    exact hbound n hn (canonicalTupleCommonFlat (xs e)) a G ρ
      hρ_pos hρ_le hF hthreshold hrawLoss hfield
  exact concreteSubSpFixedTupleSPSharedActiveReadFamily_activeSound_of_spChartErr_bound
    hsr xs hchart

/-- Specialize the field-uniform estimate to one finite field. -/
theorem lemma42_allDim_thresholdSubSpFixedTupleSPSharedActiveSoundness
    (hHigh : RazSafra.HighDimPlanePairEstimate.{0})
    (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    concreteSubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundness F := by
  obtain ⟨C, _, hbound⟩ := lemma42_allDim_thresholdSubSpFixedTupleSPSharedActiveSoundness_uniform hHigh
  exact ⟨C, 4, hbound F⟩

/-- **DFKRS Lemma 4.2 for the shared subspace-indexed positive-arity fixed-tuple
SP active-reader family.** -/
theorem lemma42_allDim_thresholdPositiveAritySubSpFixedTupleSPSharedActiveSoundness_uniform
    (hHigh : RazSafra.HighDimPlanePairEstimate.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants F C 4 := by
  classical
  rcases lemma42_allDim_thresholdSubSpFixedTupleSPSharedActiveSoundness_uniform (hHigh := hHigh) with
    ⟨C, hC, hbound⟩
  refine ⟨C, hC, ?_⟩
  intro F _ _ _
  obtain ⟨_, hc, hbound⟩ := hbound F
  refine ⟨hC, hc, ?_⟩
  intro n hn Eq k s r hk hsr xs ρ hρ_pos hρ_le hF hthreshold hrawLoss hfield
  let hks : (k - 1) + 1 = k := Nat.succ_pred_eq_of_pos hk
  let xsPred : Eq → Fin ((k - 1) + 1) → Fin (n + 1) → F :=
    fun e j => xs e (Fin.cast hks j)
  have hsold : ∀ e : Eq,
      ((concreteSubSpFixedTupleSPSharedActiveReadFamily hsr xsPred).toData e).ActiveSound
        ρ (C * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F) :=
    hbound n hn hsr xsPred ρ hρ_pos hρ_le hF hthreshold hrawLoss hfield
  exact
    concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily_activeSound_of_predSound
      hk hsr xs hsold

/-- Specialize the field-uniform estimate to one finite field. -/
theorem lemma42_allDim_thresholdPositiveAritySubSpFixedTupleSPSharedActiveSoundness
    (hHigh : RazSafra.HighDimPlanePairEstimate.{0})
    (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundness F := by
  obtain ⟨C, _, hbound⟩ := lemma42_allDim_thresholdPositiveAritySubSpFixedTupleSPSharedActiveSoundness_uniform hHigh
  exact ⟨C, 4, hbound F⟩

end

end PCP.DFKRS.SubspaceVsPoint
