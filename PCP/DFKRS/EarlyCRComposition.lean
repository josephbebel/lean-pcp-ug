import PCP.DFKRS.MainTheorem
import PCP.DFKRS.SubspaceVsPoint.FixedTupleSoundness

/-!
# Final linearization of the concrete SP base reader
-/

namespace PCP.DFKRS

open scoped BigOperators

noncomputable section

/-- Once a valid pair of reader constants exists, the old universal
threshold requirement is impossible. Larger coefficients remain valid,
while the fixed field size bounds the allowable threshold. -/
theorem not_paperCRThresholdRegime_of_fixedTupleSoundness
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F) {C c : ℝ}
    (h :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c) :
    ¬baseline.paperCRThresholdRegime hcard := by
  intro hregime
  let D := prodCheckDomain F baseline.Ψ.d
    (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  let scale := RazSafra.rs97ErrorScalePlus (F := F) D.dim D.upperDeg c
  let ρ := GapQSBaseline.claim34ReaderRho F
  have hd : 0 < (D.dim : ℝ) := by
    exact_mod_cast (show 0 < D.dim from lt_of_lt_of_le (by decide) hregime.spBaseDim)
  have hs : 0 < scale := by
    exact mul_pos hd (Real.rpow_pos_of_pos (RazSafra.alphaPlus_pos (F := F) D.upperDeg) _)
  have hρ : 0 ≤ ρ := (GapQSBaseline.claim34ReaderRho_pos F).le
  let C' := C + ρ / scale
  have hCC : C ≤ C' := le_add_of_nonneg_right (div_nonneg hρ hs.le)
  have hlarge := SubspaceVsPoint.fixedTupleSoundness_mono_constant hCC h
  have hthreshold : C' * scale < ρ := hregime.threshold C' c hlarge
  have heq : C' * scale = C * scale + ρ := by
    dsimp only [C']
    rw [add_mul, div_mul_cancel₀ _ hs.ne']
  rw [heq] at hthreshold
  linarith [mul_pos h.1 hs]

/-- The concrete `R₀` subconstructor from §4.6: start with the SP reader of
Lemma 4.2, apply the paper final-linearization extension (Proposition 4.20)
to its active domain, and package the resulting linear active-reader family at
the exact pre-final point where the coefficient replacement applies.

The finite inequalities use the constants of the selected fixed-tuple reader
bound. -/
theorem exists_paperClaim34SharedLinearActiveReadOutput_of_spBaseFinalLinearization
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {C c : ℝ}
    (hregime : GapQSBaseline.PaperSPThresholds baseline hcard C c)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c) :
    Nonempty (PaperClaim34SharedLinearActiveReadOutput F hcard baseline) := by
  classical
  let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
  let D := prodCheckDomain F baseline.Ψ.d hwin
  let R := GapQSBaseline.prodCheckSPBaseReaderFamily baseline hcard
  let ADom :=
    SubspaceVsPoint.spDomain F ((productCheckQueryArity baseline.queryArity - 1) + 3)
      D.lowerDeg D.upperDeg D.lower_le_upper
  have hADomLower : 1 ≤ ADom.lowerDeg := by
    dsimp [ADom, D]
    have hx_one :
        (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8) := by
      linarith
    have hceil :
        (1 : ℝ) ≤
          (⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ : ℝ) :=
      hx_one.trans (Nat.le_ceil _)
    exact_mod_cast hceil
  let E := Extensions.paperLinearizationExtension ADom hADomLower
  rcases
      GapQSBaseline.spBaseCRRateSyntax_of_thresholds
        (F := F) baseline hcard hregime (Cp := 0) hconstants with
    ⟨hxs, _hdomain, hlocal, hsupport, heval, hsound⟩
  refine ⟨
    paperClaim34SharedLinearActiveReadOutput_of_extendedLinearizedActiveReadFamily
      F hcard baseline 0 (C + 7) 0 E rfl rfl R hxs
      1 hlocal 2 hsupport ?_ ?_⟩
  · intro e ω i
    exact (heval e ω i).trans (by norm_num)
  · intro e
    exact hsound e

end

end PCP.DFKRS
