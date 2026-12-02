import Grassmann.Pseudorandom.Basis26.SecondRowSupport.GammaSupport
import Grassmann.Pseudorandom.Eq30.Second.GammaBarSquare

/-!
# The second-row square does not depend on `Gamma`

The `Gamma` analogue of `MainTheorem.Eq30.secondRowFiber_gammaBar_independent`, for equation (30)
of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006). `Gamma` is the block `u_Γ` of pure-left coordinates (the pivots of the family
`A₁₂`) and `GammaBar` the remaining block `u_{Γ̄}`. The second normal-form row `M₂` has zero
coefficient on every `Gamma` static coordinate (`Basis26.Source.secondRow_gamma_eq_zero`), because
its rowspace `Span(v, q, w, z)` has no pure-left component. Together with the `GammaBar` statement
this shows that the `M₂` fibers do not depend on the whole pure-left pair `Gamma ⊕ GammaBar`. Both
halves are needed because Step 3 of §5.5, which moves part of `A₁₁` into `A₁₂`, re-splits that
pair (`Basis26.NormalForm.semanticPureLeftPairEquivFinal`).

`Gamma` is part of the outer static assignment rather than a separate batch, so the statements
use the explicit replacement `MainTheorem.Eq30.replaceStaticGamma` instead of a hypothesis that
two assignments agree off the `Gamma` block.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- Replace the `Gamma` block of a numeric outer static assignment. -/
def cleanKStaticOuterReplaceGamma
    {V : Type v} {g rRows vDim omega1 omega2 gamma w : ℕ}
    (outer : CleanKStaticOuterAssignment V g rRows vDim omega1 omega2 gamma w)
    (gammaValues : Fin gamma → V) :
    CleanKStaticOuterAssignment V g rRows vDim omega1 omega2 gamma w :=
  ((Sum.elim
      (Sum.elim (fun base => outer.1.1 (Sum.inl (Sum.inl base))) gammaValues)
      (fun pureRight => outer.1.1 (Sum.inr pureRight)),
    outer.1.2), outer.2)

/-- Reconstructing a batched assignment reads the replaced `Gamma` value. -/
@[simp] theorem cleanKStaticBatchAssignmentEquiv_symm_replaceGamma
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type*)
    (outer : CleanKStaticOuterAssignment V g rRows vDim omega1 omega2 gamma w)
    (gammaValues : Fin gamma → V)
    (gammaBarValues : Fin gammaBar → V) (psiValues : Fin psi7b → V)
    (deltaP deltaQ : CleanKStaticDeltaAssignment V deltaTail)
    (i : Fin gamma) :
    (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b V).symm
          (((((cleanKStaticOuterReplaceGamma outer gammaValues,
              gammaBarValues), psiValues), deltaP), deltaQ))
          (cleanKStaticGammaIndex g rRows vDim deltaTail omega1 omega2
            gamma gammaBar w psi7b i) = gammaValues i := by
  rfl

/-- Changing `Gamma` leaves every other reconstructed static coordinate
unchanged. -/
theorem cleanKStaticBatchAssignmentEquiv_symm_nonGamma
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type*)
    (outer : CleanKStaticOuterAssignment V g rRows vDim omega1 omega2 gamma w)
    (gammaValues gammaValues' : Fin gamma → V)
    (gammaBarValues : Fin gammaBar → V) (psiValues : Fin psi7b → V)
    (deltaP deltaQ : CleanKStaticDeltaAssignment V deltaTail)
    (static : CleanKAmbientStaticIndex g rRows vDim deltaTail omega1 omega2
      gamma gammaBar w psi7b)
    (hstatic : ∀ i,
      static ≠ cleanKStaticGammaIndex g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b i) :
    (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b V).symm
          (((((cleanKStaticOuterReplaceGamma outer gammaValues,
              gammaBarValues), psiValues), deltaP), deltaQ)) static =
      (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
          gamma gammaBar w psi7b V).symm
            (((((cleanKStaticOuterReplaceGamma outer gammaValues',
                gammaBarValues), psiValues), deltaP), deltaQ)) static := by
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
            · rcases omega1Value with omegaPValue | omegaQValue <;> rfl
          · rcases omega2Value with omegaPValue | omegaQValue <;> rfl
        · exact absurd rfl (hstatic gammaValue)
      · rfl
    · rfl
  · rfl

/-- Replace the `Gamma` block of the equation-(30) outer static assignment. -/
def MainTheorem.Eq30.replaceStaticGamma
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaValues :
      Fin (FinePartition.FourthRowRank.fourthGamma A data.hPairDis) → V) :
    MainTheorem.Eq30.StaticOuter data V :=
  cleanKStaticOuterReplaceGamma outer gammaValues

/-- The `M₂` source-fiber value `deltaFiberValue` of the static assignment takes the same value
whether the `Gamma` block of the outer assignment is replaced by `gammaValues` or by `gammaValues'`
(`MainTheorem.Eq30.replaceStaticGamma`). This
holds for an arbitrary source-frequency map and target, not only for the canonical
equation-(29) source. -/
theorem MainTheorem.Eq30.secondRowFiber_gamma_independent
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
    (gammaValues gammaValues' :
      Fin (FinePartition.FourthRowRank.fourthGamma A data.hPairDis) → V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (sourceFrequency : (Fin idx.1 → V) → Target) (target : Target) :
    deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
          (MainTheorem.Eq30.staticAssignmentOfBatches data V
            (MainTheorem.Eq30.replaceStaticGamma data V outer gammaValues)
            gammaBarValues psiValues deltaP deltaQ))
        sourceFrequency target =
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
          (MainTheorem.Eq30.staticAssignmentOfBatches data V
            (MainTheorem.Eq30.replaceStaticGamma data V outer gammaValues')
            gammaBarValues psiValues deltaP deltaQ))
        sourceFrequency target := by
  classical
  have hgammaFrequency (frequency : Fin idx.1 → V)
      (gamma :
        Fin (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)) :
      MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 1 frequency
          (data.source.gammaStaticIndex A gamma) = 0 := by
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
    have hcoordinate :
        data.paperCoordinateEquiv hnormal z
            (data.paperSplit.symm
              (Sum.inl (data.source.gammaStaticIndex A gamma))) = 0 :=
      (data.paperCoordinateEquiv_apply_static hnormal z
        (data.source.gammaStaticIndex A gamma)).trans
        (data.source.secondRow_gamma_eq_zero A hnormal data.hUsup
          ⟨z, data.HN.normalForm.rowSpace_eq 1 ▸ hz⟩ gamma)
    change data.paperCoordinateEquiv hnormal z
        (data.paperSplit.symm
          (Sum.inl (data.source.gammaStaticIndex A gamma))) • frequency k = 0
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
    by_cases hgamma :
        ∃ gamma, static = data.source.gammaStaticIndex A gamma
    · obtain ⟨gamma, rfl⟩ := hgamma
      rw [hgammaFrequency frequency gamma]
      simp [walsh]
    · have hstatic : ∀ gamma,
          static ≠ data.source.gammaStaticIndex A gamma := by
        intro gamma h
        exact hgamma ⟨gamma, h⟩
      congr 1
      exact cleanKStaticBatchAssignmentEquiv_symm_nonGamma
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        (NormalForm.BlockCounts.coreIntersectionCount A)
        data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
        (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
        (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
        (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount V
        outer gammaValues gammaValues' gammaBarValues psiValues deltaP deltaQ
        static hstatic
  · simp only [hsource, ite_false]

end Grassmann.Pseudorandom
