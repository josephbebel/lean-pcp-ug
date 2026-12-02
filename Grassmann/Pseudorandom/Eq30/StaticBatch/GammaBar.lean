import Grassmann.Pseudorandom.Eq30.StaticBatch.Fubini
import Grassmann.Pseudorandom.Eq29.FirstRow.Coordinates
import Grassmann.Pseudorandom.Fourier.FixedStaticRestriction
import Grassmann.Pseudorandom.Section7.FrequencyMaps

/-!
# GammaBar static batch coordinates

This file describes the `GammaBar` batch exposed by the equation-(30) static assignment
equivalence `cleanKStaticBatchAssignmentEquiv`: how a reconstructed assignment reads it, that
changing it leaves the other coordinates fixed, and that a character supported on `GammaBar` is
the character of the restricted frequency (`hCharacter_cleanKStaticGammaBarBatch`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- Reconstructing a batched assignment reads the exposed `GammaBar` value. -/
@[simp] theorem cleanKStaticBatchAssignmentEquiv_symm_gammaBar
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type*)
    (outer : CleanKStaticOuterAssignment V g rRows vDim omega1 omega2 gamma w)
    (gammaBarValues : Fin gammaBar → V) (psiValues : Fin psi7b → V)
    (deltaP deltaQ : CleanKStaticDeltaAssignment V deltaTail)
    (i : Fin gammaBar) :
    (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b V).symm
          (((((outer, gammaBarValues), psiValues), deltaP), deltaQ))
          (cleanKStaticGammaBarIndex g rRows vDim deltaTail omega1 omega2
            gamma gammaBar w psi7b i) = gammaBarValues i := by
  rfl

/-- Changing `GammaBar` leaves every other reconstructed static coordinate
unchanged. -/
theorem cleanKStaticBatchAssignmentEquiv_symm_nonGammaBar
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type*)
    (outer : CleanKStaticOuterAssignment V g rRows vDim omega1 omega2 gamma w)
    (gammaBarValues gammaBarValues' : Fin gammaBar → V)
    (psiValues : Fin psi7b → V)
    (deltaP deltaQ : CleanKStaticDeltaAssignment V deltaTail)
    (static : CleanKAmbientStaticIndex g rRows vDim deltaTail omega1 omega2
      gamma gammaBar w psi7b)
    (hstatic : ∀ i,
      static ≠ cleanKStaticGammaBarIndex g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b i) :
    (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b V).symm
          (((((outer, gammaBarValues), psiValues), deltaP), deltaQ)) static =
      (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
          gamma gammaBar w psi7b V).symm
            (((((outer, gammaBarValues'), psiValues), deltaP), deltaQ)) static := by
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
        · rfl
      · exact False.elim (hstatic gammaBarValue rfl)
    · rfl
  · rfl

/-- A zero assignment on the right summand contributes the trivial
character. -/
theorem hCharacter_sum_right_zero
    {S L V : Type*} [Fintype S] [Fintype L]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (frequency : S ⊕ L → V) (left : S → V) :
    hCharacter B frequency (Sum.elim left 0) =
      hCharacter B (fun i => frequency (Sum.inl i)) left := by
  rw [hCharacter_sumElim]
  simp [hCharacter, walsh]

/-- The cleaned rest assignment supported only on the exposed `GammaBar`
coordinates. -/
def cleanKStaticRestGammaBarAssignment
    (g rRows vDim gamma gammaBar w psi7b : ℕ)
    (V : Type v) [Zero V] (gammaValues : Fin gammaBar → V) :
    CleanKStaticRestIndex g rRows vDim gamma gammaBar w psi7b → V :=
  (cleanKStaticRestBatchAssignmentEquiv g rRows vDim gamma gammaBar w psi7b V).symm
    ((0, gammaValues), 0)

/-- Restriction of a cleaned rest frequency to its `GammaBar` coordinates. -/
def cleanKStaticRestGammaBarFrequency
    (g rRows vDim gamma gammaBar w psi7b : ℕ) {V : Type v}
    (frequency : CleanKStaticRestIndex g rRows vDim gamma gammaBar w psi7b → V) :
    Fin gammaBar → V :=
  fun i => frequency
    ((cleanKStaticRestBatchIndexEquiv g rRows vDim gamma gammaBar w psi7b).symm
      (Sum.inl (Sum.inr i)))

/-- On the cleaned rest index set, a character supported on `GammaBar` is the character of the
restricted frequency. -/
theorem hCharacter_cleanKStaticRestGammaBarBatch
    (g rRows vDim gamma gammaBar w psi7b : ℕ)
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V)
    (frequency : CleanKStaticRestIndex g rRows vDim gamma gammaBar w psi7b → V)
    (gammaValues : Fin gammaBar → V) :
    hCharacter B frequency
        (cleanKStaticRestGammaBarAssignment g rRows vDim gamma gammaBar w psi7b
          V gammaValues) =
      hCharacter B
        (cleanKStaticRestGammaBarFrequency g rRows vDim gamma gammaBar w psi7b
          frequency) gammaValues := by
  classical
  let batch := cleanKStaticRestBatchIndexEquiv
    g rRows vDim gamma gammaBar w psi7b
  unfold cleanKStaticRestGammaBarAssignment
  rw [hCharacter_comp_equiv B batch.symm]
  let batchedFrequency := fun i => frequency (batch.symm i)
  have hvalues :
      (fun i =>
        (cleanKStaticRestBatchAssignmentEquiv
          g rRows vDim gamma gammaBar w psi7b V).symm
            ((0, gammaValues), 0) (batch.symm i)) =
        Sum.elim
          (Sum.elim
            (0 : CleanKStaticCoreAssignment V g rRows vDim gamma w)
            gammaValues)
          (0 : Fin psi7b → V) := by
    funext i
    rcases i with (core | gammaBarIndex) | psi
    · rcases core with (((gValue | rowValue) | vValue) | gammaValue) | wValue <;>
        rfl
    · rfl
    · rfl
  change hCharacter B batchedFrequency
      (fun i =>
        (cleanKStaticRestBatchAssignmentEquiv
          g rRows vDim gamma gammaBar w psi7b V).symm
            ((0, gammaValues), 0) (batch.symm i)) = _
  rw [hvalues, hCharacter_sumElim, hCharacter_sumElim]
  have hcore :
      hCharacter B (fun i => batchedFrequency (Sum.inl (Sum.inl i))) 0 = 1 := by
    simp [hCharacter, walsh]
  have hpsi : hCharacter B (fun i => batchedFrequency (Sum.inr i)) 0 = 1 := by
    simp [hCharacter, walsh]
  rw [hcore, hpsi, one_mul, mul_one]
  rfl

/-- The simultaneous static assignment supported only on the exposed
`GammaBar` batch. -/
def cleanKStaticGammaBarAssignment
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [Zero V] (gammaValues : Fin gammaBar → V) :
    CleanKAmbientStaticIndex g rRows vDim deltaTail omega1 omega2 gamma
      gammaBar w psi7b → V :=
  (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
    gamma gammaBar w psi7b V).symm (((((0, gammaValues), 0), 0), 0))

/-- Restriction of a cleaned static frequency to the exposed `GammaBar`
coordinates. -/
def cleanKStaticGammaBarFrequency
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    {V : Type v}
    (frequency :
      CleanKAmbientStaticIndex g rRows vDim deltaTail omega1 omega2 gamma
        gammaBar w psi7b → V) :
    Fin gammaBar → V :=
  fun i => frequency (cleanKStaticGammaBarIndex g rRows vDim deltaTail
    omega1 omega2 gamma gammaBar w psi7b i)

/-- Restriction of a full cleaned static frequency to the rest index set
`CleanKStaticRestIndex`. -/
def cleanKStaticRestFrequency
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    {V : Type v}
    (frequency :
      CleanKAmbientStaticIndex g rRows vDim deltaTail omega1 omega2 gamma
        gammaBar w psi7b → V) :
    CleanKStaticRestIndex g rRows vDim gamma gammaBar w psi7b → V :=
  fun i => frequency
    ((cleanKStaticRestPQIndexEquiv g rRows vDim deltaTail omega1 omega2 gamma
      gammaBar w psi7b).symm (Sum.inl i))

/-- Under the rest/P/Q index split, a pure `GammaBar` assignment has its rest assignment on the
left and zero on both private copies. -/
theorem cleanKStaticGammaBarAssignment_comp_restPQ
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [Zero V] (gammaValues : Fin gammaBar → V) :
    (fun i =>
      cleanKStaticGammaBarAssignment g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b V gammaValues
        ((cleanKStaticRestPQIndexEquiv g rRows vDim deltaTail omega1 omega2
          gamma gammaBar w psi7b).symm i)) =
      Sum.elim
        (cleanKStaticRestGammaBarAssignment g rRows vDim gamma gammaBar w psi7b
          V gammaValues)
        (0 : (CleanKStaticPrivatePQIndex deltaTail omega1 omega2 ⊕
          CleanKStaticPrivatePQIndex deltaTail omega1 omega2) → V) := by
  funext i
  rcases i with rest | privateIndex
  · rcases rest with rest | psi
    · rcases rest with rest | wValue
      · rcases rest with rest | gammaBarValue
        · rcases rest with rest | gammaValue
          · rcases rest with rest | vValue
            · rcases rest with gValue | rowValue <;> rfl
            · rfl
          · rfl
        · rfl
      · rfl
    · rfl
  · rcases privateIndex with p | q
    · rcases p with (delta | omegaOne) | omegaTwo <;> rfl
    · rcases q with (delta | omegaOne) | omegaTwo <;> rfl

/-- Private P/Q coordinates contribute the trivial character to a static
assignment supported on `GammaBar`. -/
theorem hCharacter_cleanKStaticGammaBar_privateBlocks
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V)
    (frequency :
      CleanKAmbientStaticIndex g rRows vDim deltaTail omega1 omega2 gamma
        gammaBar w psi7b → V)
    (gammaValues : Fin gammaBar → V) :
    hCharacter B frequency
        (cleanKStaticGammaBarAssignment g rRows vDim deltaTail omega1 omega2
          gamma gammaBar w psi7b V gammaValues) =
      hCharacter B
        (cleanKStaticRestFrequency g rRows vDim deltaTail omega1 omega2 gamma
          gammaBar w psi7b frequency)
        (cleanKStaticRestGammaBarAssignment g rRows vDim gamma gammaBar w psi7b
          V gammaValues) := by
  classical
  unfold cleanKStaticRestFrequency
  rw [hCharacter_comp_equiv B
    (cleanKStaticRestPQIndexEquiv g rRows vDim deltaTail omega1 omega2 gamma
      gammaBar w psi7b).symm]
  rw [cleanKStaticGammaBarAssignment_comp_restPQ]
  exact hCharacter_sum_right_zero B _ _

/-- A static character supported on the exposed `GammaBar` batch is exactly
the character of the restricted frequency. -/
theorem hCharacter_cleanKStaticGammaBarBatch
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V)
    (frequency :
      CleanKAmbientStaticIndex g rRows vDim deltaTail omega1 omega2 gamma
        gammaBar w psi7b → V)
    (gammaValues : Fin gammaBar → V) :
    hCharacter B frequency
        (cleanKStaticGammaBarAssignment g rRows vDim deltaTail omega1 omega2
          gamma gammaBar w psi7b V gammaValues) =
      hCharacter B
        (cleanKStaticGammaBarFrequency g rRows vDim deltaTail omega1 omega2
          gamma gammaBar w psi7b frequency) gammaValues := by
  rw [hCharacter_cleanKStaticGammaBar_privateBlocks]
  rw [hCharacter_cleanKStaticRestGammaBarBatch]
  rfl

end Grassmann.Pseudorandom
