import Grassmann.Pseudorandom.Eq30.Second.GammaSquare
import Grassmann.Pseudorandom.Eq30.Third.VFinalBatches
import Grassmann.Pseudorandom.Eq30.Third.OmegaFinalBatches
import Grassmann.Pseudorandom.Eq30.Final.BatchCoefficients

/-!
# The `M₂` square does not depend on the final `GammaBar` values

Part of the proof of equation (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006): the `M₂` half of the "GammaBar clearing",
the step of (30) that Cauchy–Schwarzes over `u_{Γ̄}`. The pure-left coordinates `u` of form (18)
split into the pair `Gamma ⊕ GammaBar`: `u_Γ`, the pivots of the family `A₁₂`, and the remaining
`u_{Γ̄}`. Step 3 of §5.5, which moves part of `A₁₁` into `A₁₂`, re-splits this pair
(`Basis26.NormalForm.semanticPureLeftPairEquivFinal`): the enlarged final `Gamma` block absorbs
some of the earlier `GammaBar` directions. Independence of the `M₂` fiber from the earlier
`GammaBar` values alone (`MainTheorem.Eq30.secondRowFiber_gammaBar_independent`) therefore does
not give independence from the final `GammaBar` values. Independence from the whole pure-left pair
does: that lemma together with `MainTheorem.Eq30.secondRowFiber_gamma_independent`, since the
Step-3 change moves no other coordinate (`semanticOuterGammaBarEquivFinal_symm_core_base`,
`_symm_core_w`, `_symm_omegaP`, `_symm_omegaQ`).

This is component (1) of `MainTheorem.Eq30.avg_finalUniformPostDelta_le_finalClearedPostDelta`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- Replacing the `Gamma` block by the block already there is the identity. -/
theorem MainTheorem.Eq30.replaceStaticGamma_self
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    (outer : MainTheorem.Eq30.StaticOuter data V) :
    MainTheorem.Eq30.replaceStaticGamma data V outer
        (fun j => outer.1.1 (Sum.inl (Sum.inr j))) = outer := by
  unfold MainTheorem.Eq30.replaceStaticGamma cleanKStaticOuterReplaceGamma
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  funext index
  rcases index with rest | pureRight
  · rcases rest with base | gammaValue <;> rfl
  · rfl

/-- The Step-3 change of coordinates moves only the `Gamma` block of `outer`: transporting a
final `(outer, GammaBar)` pair back to the earlier coordinates at two final `GammaBar` values
gives two outer assignments that differ only in their `Gamma` block, as expressed by
`MainTheorem.Eq30.replaceStaticGamma`. -/
theorem Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_outer_eq_replaceGamma
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V]
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBar gammaBar' : MainTheorem.Eq30.FinalStaticGammaBar data V) :
    ((data.semanticOuterGammaBarEquivFinal V).symm (outer, gammaBar)).1 =
      MainTheorem.Eq30.replaceStaticGamma data V
        ((data.semanticOuterGammaBarEquivFinal V).symm (outer, gammaBar')).1
        (fun j =>
          ((data.semanticOuterGammaBarEquivFinal V).symm
            (outer, gammaBar)).1.1.1 (Sum.inl (Sum.inr j))) := by
  unfold MainTheorem.Eq30.replaceStaticGamma cleanKStaticOuterReplaceGamma
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  funext index
  rcases index with rest | pureRight
  · rcases rest with base | gammaValue
    · rcases base with base | vValue <;> rfl
    · rfl
  · rfl

/-- The `M₂` fiber does not depend on the final `GammaBar` values. The proof combines the
`GammaBar` and `Gamma` independence of the `M₂` fiber with the Step-3 transport. -/
theorem MainTheorem.Eq30.secondRowFiber_finalGammaBar_independent
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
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
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues gammaBarValues' :
      MainTheorem.Eq30.FinalStaticGammaBar data V)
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
          (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
            gammaBarValues' psiValues deltaP deltaQ))
        sourceFrequency target := by
  classical
  rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_eq_staticAssignmentOfBatches,
    MainTheorem.Eq30.semanticStaticOfFinalBatches_eq_staticAssignmentOfBatches]
  set oldOuter :=
    ((data.semanticOuterGammaBarEquivFinal V).symm
      (outer, gammaBarValues)).1 with houter
  set oldOuter' :=
    ((data.semanticOuterGammaBarEquivFinal V).symm
      (outer, gammaBarValues')).1 with houter'
  set oldGammaBar :=
    ((data.semanticOuterGammaBarEquivFinal V).symm
      (outer, gammaBarValues)).2 with hbar
  set oldGammaBar' :=
    ((data.semanticOuterGammaBarEquivFinal V).symm
      (outer, gammaBarValues')).2 with hbar'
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
            (MainTheorem.Eq30.staticAssignmentOfBatches data V
              (MainTheorem.Eq30.replaceStaticGamma data V oldOuter'
                (fun j => oldOuter.1.1 (Sum.inl (Sum.inr j))))
              0 psiValues deltaP deltaQ)) sourceFrequency target := by
      rw [← Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_outer_eq_replaceGamma
        data V outer gammaBarValues gammaBarValues']
    _ = deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
            (MainTheorem.Eq30.staticAssignmentOfBatches data V
              (MainTheorem.Eq30.replaceStaticGamma data V oldOuter'
                (fun j => oldOuter'.1.1 (Sum.inl (Sum.inr j))))
              0 psiValues deltaP deltaQ)) sourceFrequency target :=
      MainTheorem.Eq30.secondRowFiber_gamma_independent
        data hnormal B F rows hrows oldOuter'
        (fun j => oldOuter.1.1 (Sum.inl (Sum.inr j)))
        (fun j => oldOuter'.1.1 (Sum.inl (Sum.inr j)))
        0 psiValues deltaP deltaQ sourceFrequency target
    _ = deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
            (MainTheorem.Eq30.staticAssignmentOfBatches data V oldOuter'
              0 psiValues deltaP deltaQ)) sourceFrequency target := by
      rw [MainTheorem.Eq30.replaceStaticGamma_self]
    _ = _ :=
      MainTheorem.Eq30.secondRowFiber_gammaBar_independent
        data hnormal B F rows hrows oldOuter' 0 oldGammaBar' psiValues
        deltaP deltaQ sourceFrequency target

/-- The `M₂` coefficient in final coordinates does not depend on the final `GammaBar` values: the
final-coordinate version of the `M₂` half of
`MainTheorem.Eq30.paperRoleSecondSquare_gammaBar_independent`. -/
theorem MainTheorem.Eq30.finalPaperBatchFourierCoeff_second_gammaBar_independent
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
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
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues gammaBarValues' :
      MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (frequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F rows outer
        gammaBarValues deltaP deltaQ 1 frequency psiValues =
      MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F rows outer
        gammaBarValues' deltaP deltaQ 1 frequency psiValues := by
  unfold MainTheorem.Eq30.finalPaperBatchFourierCoeff
  change MainTheorem.Eq30.paperSplitRowFourierCoeff data B F rows 1
      (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
        gammaBarValues psiValues deltaP deltaQ) frequency =
    MainTheorem.Eq30.paperSplitRowFourierCoeff data B F rows 1
      (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
        gammaBarValues' psiValues deltaP deltaQ) frequency
  rw [MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
    data B hB F]
  rw [MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
    data B hB F]
  unfold MainTheorem.Eq30.paperRowSourceFiber
  exact MainTheorem.Eq30.secondRowFiber_finalGammaBar_independent
    data hnormal B F rows hrows outer gammaBarValues gammaBarValues'
    psiValues deltaP deltaQ
    (MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 1) frequency

/-- The `M₂` square of a final role block is the same for any two final `GammaBar` values. -/
theorem MainTheorem.Eq30.finalPaperRoleSecondSquare_gammaBar_independent
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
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
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues gammaBarValues' :
      MainTheorem.Eq30.FinalStaticGammaBar data V)
    (frequency : data.source.simultaneousLiveIndex → V) :
    Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
        MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F
          (MainTheorem.Eq30.paperRoleRows data hnormal rows) outer
          gammaBarValues 0 deltaQ 1 frequency psiValues ^ 2)) =
      Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
        Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
          MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F
            (MainTheorem.Eq30.paperRoleRows data hnormal rows) outer
            gammaBarValues' 0 deltaQ 1 frequency psiValues ^ 2)) := by
  have hroleRows (s : Fin 4) :
      (data.paperRows hnormal s).rowSpace =
        (MainTheorem.Eq30.paperRoleRows data hnormal rows s).rowSpace := by
    fin_cases s <;> simp [MainTheorem.Eq30.paperRoleRows, hrows]
  apply congrArg Probability.avg
  funext deltaQ
  apply congrArg Probability.avg
  funext psiValues
  apply congrArg (fun value : ℝ => value ^ 2)
  exact MainTheorem.Eq30.finalPaperBatchFourierCoeff_second_gammaBar_independent
    data hnormal B hB F (MainTheorem.Eq30.paperRoleRows data hnormal rows)
    hroleRows outer gammaBarValues gammaBarValues' psiValues 0 deltaQ frequency

end Grassmann.Pseudorandom
