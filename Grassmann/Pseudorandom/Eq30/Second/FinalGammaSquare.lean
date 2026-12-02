import Grassmann.Pseudorandom.Eq30.Second.FinalGammaBarSquare

/-!
# The `M₂` square does not depend on the final `Gamma` block

Part of the proof of equation (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). Here `Gamma` and `GammaBar` are the two parts
`u_Γ` (the `A₁₂` pivots) and `u_{Γ̄}` of the pure-left coordinates `u`, which Step 3 of §5.5
re-splits. The module `Grassmann.Pseudorandom.Eq30.Second.FinalGammaBarSquare` shows that the `M₂`
square does not depend on the final `GammaBar` batch. This file proves the same for the other half
of the Step-3 pair: the final `Gamma` block, which is part of the outer static assignment rather
than a batch of its own. It is the `u_Γ` part of the statement in Lemma 7.3 that "λ₂ does not
depend on `r(4)∖r(2), u_Γ, p_{Ω₁∪Ω₂}`".

As for `GammaBar`, the inputs are `MainTheorem.Eq30.secondRowFiber_gamma_independent` and
`MainTheorem.Eq30.secondRowFiber_gammaBar_independent` in the earlier coordinates, together with
the fact that Step 3 moves no other coordinate (`semanticOuterGammaBarEquivFinal_symm_core_base`,
`_symm_core_w`, `_symm_omegaP`, `_symm_omegaQ`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

variable {l : ℕ} {idx : Fin (l + 1)}
  {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- Two outer static assignments in the earlier (pre-Step-3) coordinates that agree off the
`Gamma` block are related by `MainTheorem.Eq30.replaceStaticGamma`. -/
theorem MainTheorem.Eq30.staticOuter_eq_replaceStaticGamma_of_agree
    (data : Basis26.NormalForm A) (V : Type v)
    (outer outer' : MainTheorem.Eq30.StaticOuter data V)
    (hcore : ∀ c,
      (∀ j : Fin (FinePartition.FourthRowRank.fourthGamma A data.hPairDis),
        c ≠ Sum.inl (Sum.inr j)) → outer.1.1 c = outer'.1.1 c)
    (homegaP : outer.1.2 = outer'.1.2) (homegaQ : outer.2 = outer'.2) :
    outer = MainTheorem.Eq30.replaceStaticGamma data V outer'
      (fun j => outer.1.1 (Sum.inl (Sum.inr j))) := by
  unfold MainTheorem.Eq30.replaceStaticGamma cleanKStaticOuterReplaceGamma
  refine Prod.ext (Prod.ext ?_ homegaP) homegaQ
  funext index
  rcases index with rest | pureRight
  · rcases rest with base | gammaValue
    · exact hcore _ (by intro j; simp)
    · rfl
  · exact hcore _ (by intro j; simp)

/-- The `M₂` fiber takes the same value at two outer assignments in the earlier coordinates that
agree off the `Gamma` block. -/
theorem MainTheorem.Eq30.secondRowFiber_gammaCore_independent
    {Target : Type*} [DecidableEq Target]
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (outer outer' : MainTheorem.Eq30.StaticOuter data V)
    (hcore : ∀ c,
      (∀ j : Fin (FinePartition.FourthRowRank.fourthGamma A data.hPairDis),
        c ≠ Sum.inl (Sum.inr j)) → outer.1.1 c = outer'.1.1 c)
    (homegaP : outer.1.2 = outer'.1.2) (homegaQ : outer.2 = outer'.2)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (sourceFrequency : (Fin idx.1 → V) → Target) (target : Target) :
    deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
            gammaBarValues psiValues deltaP deltaQ))
        sourceFrequency target =
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer'
            gammaBarValues psiValues deltaP deltaQ))
        sourceFrequency target := by
  have hreplace :=
    MainTheorem.Eq30.staticOuter_eq_replaceStaticGamma_of_agree data V outer
      outer' hcore homegaP homegaQ
  have hstep :
      deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues psiValues deltaP deltaQ))
          sourceFrequency target =
        deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
            (MainTheorem.Eq30.staticAssignmentOfBatches data V
              (MainTheorem.Eq30.replaceStaticGamma data V outer'
                (fun j => outer.1.1 (Sum.inl (Sum.inr j))))
              gammaBarValues psiValues deltaP deltaQ))
          sourceFrequency target :=
    congrArg (fun o => deltaFiberValue
      (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
        (MainTheorem.Eq30.staticAssignmentOfBatches data V o
          gammaBarValues psiValues deltaP deltaQ)) sourceFrequency target)
      hreplace
  rw [hstep]
  have hgamma :=
    MainTheorem.Eq30.secondRowFiber_gamma_independent data hnormal B F rows
      hrows outer' (fun j => outer.1.1 (Sum.inl (Sum.inr j)))
      (fun j => outer'.1.1 (Sum.inl (Sum.inr j))) gammaBarValues psiValues
      deltaP deltaQ sourceFrequency target
  rw [hgamma, MainTheorem.Eq30.replaceStaticGamma_self]

/-- The `M₂` fiber does not depend on the final `Gamma` block: two final outer static assignments
that agree off the final `Gamma` block give the same `M₂` fiber value, at any final `GammaBar`
values. -/
theorem MainTheorem.Eq30.secondRowFiber_finalGamma_independent
    {Target : Type*} [DecidableEq Target]
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (outer outer' : MainTheorem.Eq30.FinalStaticOuter data V)
    (hcore : ∀ c,
      (∀ j : Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
          A data.source.finePartition),
        c ≠ Sum.inl (Sum.inr j)) → outer.1.1 c = outer'.1.1 c)
    (homegaP : outer.1.2 = outer'.1.2) (homegaQ : outer.2 = outer'.2)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (sourceFrequency : (Fin idx.1 → V) → Target) (target : Target) :
    deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
          (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
            gammaBarValues psiValues deltaP deltaQ))
        sourceFrequency target =
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
          (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer'
            gammaBarValues psiValues deltaP deltaQ))
        sourceFrequency target := by
  classical
  rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_eq_staticAssignmentOfBatches,
    MainTheorem.Eq30.semanticStaticOfFinalBatches_eq_staticAssignmentOfBatches]
  set oldOuter :=
    ((data.semanticOuterGammaBarEquivFinal V).symm
      (outer, gammaBarValues)).1 with houter
  set oldOuter' :=
    ((data.semanticOuterGammaBarEquivFinal V).symm
      (outer', gammaBarValues)).1 with houter'
  set oldGammaBar :=
    ((data.semanticOuterGammaBarEquivFinal V).symm
      (outer, gammaBarValues)).2 with hbar
  set oldGammaBar' :=
    ((data.semanticOuterGammaBarEquivFinal V).symm
      (outer', gammaBarValues)).2 with hbar'
  -- the reconstructed outer assignments in the earlier coordinates agree off the earlier `Gamma`
  -- block
  have holdCore : ∀ c,
      (∀ j : Fin (FinePartition.FourthRowRank.fourthGamma A data.hPairDis),
        c ≠ Sum.inl (Sum.inr j)) → oldOuter.1.1 c = oldOuter'.1.1 c := by
    intro c hc
    rcases c with (b | gm) | wj
    · rw [houter, houter',
        Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_core_base,
        Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_core_base]
      exact hcore _ (by intro j; simp)
    · exact absurd rfl (hc gm)
    · rw [houter, houter',
        Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_core_w,
        Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_core_w]
      exact hcore _ (by intro j; simp)
  have holdP : oldOuter.1.2 = oldOuter'.1.2 := by
    rw [houter, houter',
      Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_omegaP,
      Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_omegaP]
    exact homegaP
  have holdQ : oldOuter.2 = oldOuter'.2 := by
    rw [houter, houter',
      Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_omegaQ,
      Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_omegaQ]
    exact homegaQ
  calc
    deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
          (MainTheorem.Eq30.staticAssignmentOfBatches data V oldOuter
            oldGammaBar psiValues deltaP deltaQ)) sourceFrequency target =
        deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
            (MainTheorem.Eq30.staticAssignmentOfBatches data V oldOuter
              0 psiValues deltaP deltaQ)) sourceFrequency target :=
      MainTheorem.Eq30.secondRowFiber_gammaBar_independent
        data hnormal B F rows hrows oldOuter oldGammaBar 0 psiValues
        deltaP deltaQ sourceFrequency target
    _ = deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
            (MainTheorem.Eq30.staticAssignmentOfBatches data V oldOuter'
              0 psiValues deltaP deltaQ)) sourceFrequency target :=
      MainTheorem.Eq30.secondRowFiber_gammaCore_independent
        data hnormal B F rows hrows oldOuter oldOuter' holdCore holdP holdQ
        0 psiValues deltaP deltaQ sourceFrequency target
    _ = _ :=
      MainTheorem.Eq30.secondRowFiber_gammaBar_independent
        data hnormal B F rows hrows oldOuter' 0 oldGammaBar' psiValues
        deltaP deltaQ sourceFrequency target

/-- The `M₂` coefficient in final coordinates takes the same value at two final outer assignments
that agree off the final `Gamma` block; the `Gamma` counterpart of
`MainTheorem.Eq30.finalPaperBatchFourierCoeff_second_gammaBar_independent`. -/
theorem MainTheorem.Eq30.finalPaperBatchFourierCoeff_second_finalGamma_independent
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (outer outer' : MainTheorem.Eq30.FinalStaticOuter data V)
    (hcore : ∀ c,
      (∀ j : Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
          A data.source.finePartition),
        c ≠ Sum.inl (Sum.inr j)) → outer.1.1 c = outer'.1.1 c)
    (homegaP : outer.1.2 = outer'.1.2) (homegaQ : outer.2 = outer'.2)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (frequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F rows outer
        gammaBarValues deltaP deltaQ 1 frequency psiValues =
      MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F rows outer'
        gammaBarValues deltaP deltaQ 1 frequency psiValues := by
  unfold MainTheorem.Eq30.finalPaperBatchFourierCoeff
  change MainTheorem.Eq30.paperSplitRowFourierCoeff data B F rows 1
      (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
        gammaBarValues psiValues deltaP deltaQ) frequency =
    MainTheorem.Eq30.paperSplitRowFourierCoeff data B F rows 1
      (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer'
        gammaBarValues psiValues deltaP deltaQ) frequency
  rw [MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
    data B hB F]
  rw [MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
    data B hB F]
  unfold MainTheorem.Eq30.paperRowSourceFiber
  exact MainTheorem.Eq30.secondRowFiber_finalGamma_independent
    data hnormal B F rows hrows outer outer' hcore homegaP homegaQ
    gammaBarValues psiValues deltaP deltaQ
    (MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 1) frequency

end Grassmann.Pseudorandom
