import Grassmann.Pseudorandom.Basis26.SecondRowSupport.PrivatePSupport
import Grassmann.Pseudorandom.Eq30.Second.FinalGammaSquare

/-!
# The second-row square does not depend on the `P` copy of `Ω₁ ∪ Ω₂`

Part of Lemma 7.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), which says that `λ₂` does not depend on `r(4)\r(2)`, `u_Γ` and
`p_{Ω₁∪Ω₂}`. This file proves the `p_{Ω₁∪Ω₂}` part.

The geometric input is `Basis26.Source.secondRow_privateP_eq_zero`: by equation (26),
`M₂x = g, r(2), v, q, w, z`, so no vector of the second normal-form row M2 has a basis-(26)
coordinate on the `P` copy of a private block. The statement is specific to the `P` copy:
`M₂` reads `q`, so the corresponding statement for the `Q` copy is false.

Unlike `Gamma`, the two `Ω` halves of the static outer assignment are unchanged by the
pure-left basis change of Step 3 (`Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_omegaP`,
`Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_core_omega_indep`,
`Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_gammaBar_omega_indep`, all `rfl`), so
the statement passes directly to the final coordinates.

## Main results

* `MainTheorem.Eq30.secondRowFiber_omegaP_independent`: in the coordinates before Step 3.
* `MainTheorem.Eq30.secondRowFiber_finalOmegaP_independent`: in the final coordinates.
* `MainTheorem.Eq30.finalPaperBatchFourierCoeff_second_omegaP_independent`: the M2 batch Fourier
  coefficient in the final coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The static indices of the `P` copies of the two private blocks `Ω₁` and `Ω₂`, in paper
order; the `P` analogue of `Basis26.Source.qOmegaStaticIndex`. -/
def Basis26.Source.pOmegaStaticIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :
    (Fin source.omega1Count ⊕ Fin source.omega2Count) →
      source.simultaneousStaticIndex A
  | Sum.inl omega => source.privatePStaticIndex A (Sum.inl (Sum.inr omega))
  | Sum.inr omega => source.privatePStaticIndex A (Sum.inr omega)

/-- Changing the `P`-`Ω` half of the outer assignment leaves every other
reconstructed static coordinate unchanged. -/
theorem cleanKStaticBatchAssignmentEquiv_symm_nonOmegaP
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type*)
    (outer : CleanKStaticOuterAssignment V g rRows vDim omega1 omega2 gamma w)
    (pOmega pOmega' : CleanKStaticOmegaAssignment V omega1 omega2)
    (gammaBarValues : Fin gammaBar → V) (psiValues : Fin psi7b → V)
    (deltaP deltaQ : CleanKStaticDeltaAssignment V deltaTail)
    (static : CleanKAmbientStaticIndex g rRows vDim deltaTail omega1 omega2
      gamma gammaBar w psi7b)
    (h1 : ∀ i, static ≠ cleanKStaticOmega1PIndex g rRows vDim deltaTail omega1
      omega2 gamma gammaBar w psi7b i)
    (h2 : ∀ i, static ≠ cleanKStaticOmega2PIndex g rRows vDim deltaTail omega1
      omega2 gamma gammaBar w psi7b i) :
    (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b V).symm
          ((((((outer.1.1, pOmega), outer.2),
              gammaBarValues), psiValues), deltaP), deltaQ) static =
      (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
          gamma gammaBar w psi7b V).symm
            ((((((outer.1.1, pOmega'), outer.2),
                gammaBarValues), psiValues), deltaP), deltaQ) static := by
  rcases static with rest | psiValue
  · rcases rest with rest | wValue
    · rcases rest with rest | gammaBarValue
      · rcases rest with rest | gammaValue
        · rcases rest with rest | omega2Value
          · rcases rest with rest | omega1Value
            · rcases rest with rest | deltaValue
              · rcases rest with rest | vValue
                · rcases rest with gValue | rowValue <;> rfl
                · rfl
              · rcases deltaValue with deltaPValue | deltaQValue <;> rfl
            · rcases omega1Value with omegaPValue | omegaQValue
              · exact absurd rfl (h1 omegaPValue)
              · rfl
          · rcases omega2Value with omegaPValue | omegaQValue
            · exact absurd rfl (h2 omegaPValue)
            · rfl
        · rfl
      · rfl
    · rfl
  · rfl

/-- The M2 source-fiber value `deltaFiberValue` is unchanged when the `P`-`Ω` half of the outer
static assignment is changed from `pOmega` to `pOmega'`, in the batch coordinates before Step 3.
This is the `Ω` analogue of `MainTheorem.Eq30.secondRowFiber_gamma_independent` and holds for an
arbitrary source-frequency map and target. -/
theorem MainTheorem.Eq30.secondRowFiber_omegaP_independent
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
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (pOmega pOmega' : CleanKStaticOmegaAssignment V data.source.omega1Count
      data.source.omega2Count)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (sourceFrequency : (Fin idx.1 → V) → Target) (target : Target) :
    deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
          (MainTheorem.Eq30.staticAssignmentOfBatches data V
            ((outer.1.1, pOmega), outer.2)
            gammaBarValues psiValues deltaP deltaQ))
        sourceFrequency target =
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
          (MainTheorem.Eq30.staticAssignmentOfBatches data V
            ((outer.1.1, pOmega'), outer.2)
            gammaBarValues psiValues deltaP deltaQ))
        sourceFrequency target := by
  classical
  have homegaFrequency (frequency : Fin idx.1 → V)
      (omega : Fin data.source.omega1Count ⊕ Fin data.source.omega2Count) :
      MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 1 frequency
          (data.source.pOmegaStaticIndex A omega) = 0 := by
    unfold MainTheorem.Eq30.paperRowSourceStaticFrequency dualFrequencyAction
    apply Finset.sum_eq_zero
    intro k _
    rw [MainTheorem.Boundary.commonAmbientCoeffMap]
    have hx :
        ((rows 1 : (Fin idx.1 → F2) →ₗ[F2]
          (Fin data.paperDimension → F2)) (Pi.single k 1)) ∈
            (data.paperRows hnormal 1).rowSpace := by
      rw [hrows 1]
      exact LinearMap.mem_range_self
        (rows 1 : (Fin idx.1 → F2) →ₗ[F2]
          (Fin data.paperDimension → F2)) (Pi.single k 1)
    change ((rows 1 : (Fin idx.1 → F2) →ₗ[F2]
        (Fin data.paperDimension → F2)) (Pi.single k 1)) ∈
      (data.paperRow hnormal (data.HN.normalForm.C 1)).rowSpace at hx
    rw [data.paperRow_rowSpace] at hx
    rcases hx with ⟨z, hz, hzx⟩
    rw [← hzx]
    have hslot :
        data.source.pOmegaStaticIndex A omega =
          data.source.privatePStaticIndex A
            (match omega with
              | Sum.inl o => Sum.inl (Sum.inr o)
              | Sum.inr o => Sum.inr o) := by
      rcases omega with o | o <;> rfl
    have hcoordinate :
        data.paperCoordinateEquiv hnormal z
            (data.paperSplit.symm
              (Sum.inl (data.source.pOmegaStaticIndex A omega))) = 0 := by
      rw [hslot]
      exact (data.paperCoordinateEquiv_apply_static hnormal z
        (data.source.privatePStaticIndex A _)).trans
        (data.source.secondRow_privateP_eq_zero A hnormal data.hUsup
          ⟨z, data.HN.normalForm.rowSpace_eq 1 ▸ hz⟩ _)
    change data.paperCoordinateEquiv hnormal z
        (data.paperSplit.symm
          (Sum.inl (data.source.pOmegaStaticIndex A omega))) • frequency k = 0
    rw [hcoordinate]
    simp
  unfold deltaFiberValue
  apply Finset.sum_congr rfl
  intro frequency _
  by_cases hsource : sourceFrequency frequency = target
  · simp only [hsource, ite_true]
    unfold MainTheorem.Eq30.paperRowSourceAmplitude
    apply congrArg (fun character =>
      fourierCoeff B (theorem213ZoomLevelTable F idx) frequency * character)
    unfold hCharacter
    apply Finset.prod_congr rfl
    intro static _
    by_cases homega :
        ∃ omega, static = data.source.pOmegaStaticIndex A omega
    · obtain ⟨omega, rfl⟩ := homega
      rw [homegaFrequency frequency omega]
      simp [walsh]
    · have h1 : ∀ i, static ≠ cleanKStaticOmega1PIndex _ _ _ _ _ _ _ _ _ _ i := by
        intro i h
        exact homega ⟨Sum.inl i, h⟩
      have h2 : ∀ i, static ≠ cleanKStaticOmega2PIndex _ _ _ _ _ _ _ _ _ _ i := by
        intro i h
        exact homega ⟨Sum.inr i, h⟩
      congr 1
      exact cleanKStaticBatchAssignmentEquiv_symm_nonOmegaP
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        (NormalForm.BlockCounts.coreIntersectionCount A)
        data.source.deltaTailCount data.source.omega1Count
        data.source.omega2Count
        (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
        (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
        (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount V
        outer pOmega pOmega' gammaBarValues psiValues deltaP deltaQ
        static h1 h2
  · simp only [hsource, ite_false]

/-- The M2 source-fiber value `deltaFiberValue` of a final-coordinate static assignment is
unchanged when the `P`-`Ω` half of the outer assignment is changed from `pOmega` to `pOmega'`.

The two `Ω` halves are unchanged by the Step-3 pure-left basis change, so this is
`MainTheorem.Eq30.secondRowFiber_omegaP_independent` rewritten through
`MainTheorem.Eq30.semanticStaticOfFinalBatches_omegaSplit`. -/
theorem MainTheorem.Eq30.secondRowFiber_finalOmegaP_independent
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
    (pOmega pOmega' : CleanKStaticOmegaAssignment V data.source.omega1Count
      data.source.omega2Count)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (sourceFrequency : (Fin idx.1 → V) → Target) (target : Target) :
    deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
          (MainTheorem.Eq30.semanticStaticOfFinalBatches data V
            ((outer.1.1, pOmega), outer.2) gammaBarValues psiValues
            deltaP deltaQ))
        sourceFrequency target =
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
          (MainTheorem.Eq30.semanticStaticOfFinalBatches data V
            ((outer.1.1, pOmega'), outer.2) gammaBarValues psiValues
            deltaP deltaQ))
        sourceFrequency target := by
  rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_omegaSplit data V outer
      gammaBarValues psiValues deltaP deltaQ pOmega outer.2,
    MainTheorem.Eq30.semanticStaticOfFinalBatches_omegaSplit data V outer
      gammaBarValues psiValues deltaP deltaQ pOmega' outer.2]
  exact MainTheorem.Eq30.secondRowFiber_omegaP_independent data hnormal B F
    rows hrows
    ((((data.semanticOuterGammaBarEquivFinal V).symm (outer, gammaBarValues)).1.1.1,
      pOmega), outer.2)
    pOmega pOmega'
    (((data.semanticOuterGammaBarEquivFinal V).symm (outer, gammaBarValues)).2)
    psiValues deltaP deltaQ sourceFrequency target

/-- The M2 batch Fourier coefficient `finalPaperBatchFourierCoeff` in the final coordinates
takes the same value for any two choices `pOmega`, `pOmega'` of the `P`-`Ω` half of the outer
assignment. -/
theorem MainTheorem.Eq30.finalPaperBatchFourierCoeff_second_omegaP_independent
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
    (pOmega pOmega' : CleanKStaticOmegaAssignment V data.source.omega1Count
      data.source.omega2Count)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (frequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F rows
        ((outer.1.1, pOmega), outer.2)
        gammaBarValues deltaP deltaQ 1 frequency psiValues =
      MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F rows
        ((outer.1.1, pOmega'), outer.2)
        gammaBarValues deltaP deltaQ 1 frequency psiValues := by
  unfold MainTheorem.Eq30.finalPaperBatchFourierCoeff
  change MainTheorem.Eq30.paperSplitRowFourierCoeff data B F rows 1
      (MainTheorem.Eq30.semanticStaticOfFinalBatches data V
        ((outer.1.1, pOmega), outer.2) gammaBarValues psiValues deltaP deltaQ)
      frequency =
    MainTheorem.Eq30.paperSplitRowFourierCoeff data B F rows 1
      (MainTheorem.Eq30.semanticStaticOfFinalBatches data V
        ((outer.1.1, pOmega'), outer.2) gammaBarValues psiValues deltaP deltaQ)
      frequency
  rw [MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
    data B hB F]
  rw [MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
    data B hB F]
  unfold MainTheorem.Eq30.paperRowSourceFiber
  exact MainTheorem.Eq30.secondRowFiber_finalOmegaP_independent
    data hnormal B F rows hrows outer pOmega pOmega' gammaBarValues psiValues
    deltaP deltaQ (MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 1)
    frequency

end Grassmann.Pseudorandom
