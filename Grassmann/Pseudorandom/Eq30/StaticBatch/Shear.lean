import Grassmann.Pseudorandom.Eq30.StaticBatch.Fubini

/-!
# Batch-level static P/Q shear

The change of variables in the proof of Lemma 7.2 of Khot–Minzer–Safra (ECCC TR18-006) fixes the
`GammaBar` and `Psi7b` assignments and sends each private static pair `(P, Q)` (the two `Omega`
copies and the two `Delta` copies) to `(P, P + Q)`. This file defines that map on the type
`CleanKStaticPQBatch` of the remaining static variables, shows it is an involution over `F₂` and
preserves uniform averages, and shows that reassembling a full static assignment commutes with the
shear: shearing the batch and reassembling equals reassembling and applying `cleanKStaticPQShear`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The static variables on which the Lemma 7.2 P/Q shear acts: the outer assignment (with its two
`Omega` copies) and the `P` and `Q` copies of the private `Delta` assignment. The `GammaBar` and
`Psi7b` assignments are not part of this type. -/
abbrev CleanKStaticPQBatch
    (V : Type v) (g rRows vDim deltaTail omega1 omega2 gamma w : ℕ) :=
  (CleanKStaticOuterAssignment V g rRows vDim omega1 omega2 gamma w ×
      CleanKStaticDeltaAssignment V deltaTail) ×
    CleanKStaticDeltaAssignment V deltaTail

/-- The P/Q shear on `CleanKStaticPQBatch`: `(omegaP, omegaQ) ↦ (omegaP, omegaP + omegaQ)` on the
outer `Omega` copies and `(deltaP, deltaQ) ↦ (deltaP, deltaP + deltaQ)` on the private `Delta`
copies, all other outer coordinates fixed. -/
def cleanKStaticPQBatchShearFun
    (g rRows vDim deltaTail omega1 omega2 gamma w : ℕ)
    (V : Type v) [Add V]
    (batch : CleanKStaticPQBatch V g rRows vDim deltaTail omega1 omega2 gamma w) :
    CleanKStaticPQBatch V g rRows vDim deltaTail omega1 omega2 gamma w := by
  rcases batch with ⟨⟨outer, deltaP⟩, deltaQ⟩
  rcases outer with ⟨⟨core, omegaP⟩, omegaQ⟩
  exact (((((core, omegaP), fun i => omegaP i + omegaQ i), deltaP),
    fun i => deltaP i + deltaQ i))

/-- The batch P/Q shear is an involution in characteristic two. -/
theorem cleanKStaticPQBatchShearFun_involutive
    (g rRows vDim deltaTail omega1 omega2 gamma w : ℕ)
    (V : Type v) [AddCommGroup V] [Module F2 V]
    (batch : CleanKStaticPQBatch V g rRows vDim deltaTail omega1 omega2 gamma w) :
    cleanKStaticPQBatchShearFun g rRows vDim deltaTail omega1 omega2 gamma w V
        (cleanKStaticPQBatchShearFun g rRows vDim deltaTail omega1 omega2 gamma
          w V batch) = batch := by
  rcases batch with ⟨⟨outer, deltaP⟩, deltaQ⟩
  rcases outer with ⟨⟨core, omegaP⟩, omegaQ⟩
  simp only [cleanKStaticPQBatchShearFun]
  congr 3 <;> funext i <;>
    rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]

/-- The batch-level P/Q shear as an equivalence; it is its own inverse. -/
def cleanKStaticPQBatchShear
    (g rRows vDim deltaTail omega1 omega2 gamma w : ℕ)
    (V : Type v) [AddCommGroup V] [Module F2 V] :
    CleanKStaticPQBatch V g rRows vDim deltaTail omega1 omega2 gamma w ≃
      CleanKStaticPQBatch V g rRows vDim deltaTail omega1 omega2 gamma w where
  toFun := cleanKStaticPQBatchShearFun g rRows vDim deltaTail omega1 omega2
    gamma w V
  invFun := cleanKStaticPQBatchShearFun g rRows vDim deltaTail omega1 omega2
    gamma w V
  left_inv := cleanKStaticPQBatchShearFun_involutive g rRows vDim deltaTail
    omega1 omega2 gamma w V
  right_inv := cleanKStaticPQBatchShearFun_involutive g rRows vDim deltaTail
    omega1 omega2 gamma w V

/-- Uniform averaging over `CleanKStaticPQBatch` is invariant under the P/Q shear. -/
theorem avg_comp_cleanKStaticPQBatchShear
    (g rRows vDim deltaTail omega1 omega2 gamma w : ℕ)
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (f : CleanKStaticPQBatch V g rRows vDim deltaTail omega1 omega2 gamma w → ℝ) :
    Probability.avg (fun batch =>
        f (cleanKStaticPQBatchShear g rRows vDim deltaTail omega1 omega2 gamma
          w V batch)) =
      Probability.avg f := by
  exact avg_comp_equiv
    (cleanKStaticPQBatchShear g rRows vDim deltaTail omega1 omega2 gamma w V) f

/-- The full static assignment reassembled from a `CleanKStaticPQBatch` and fixed `GammaBar` and
`Psi7b` values, via the inverse of `cleanKStaticBatchAssignmentEquiv`. -/
def cleanKStaticAssignmentOfPQBatch
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) (gammaBarValues : Fin gammaBar → V)
    (psiValues : Fin psi7b → V)
    (batch : CleanKStaticPQBatch V g rRows vDim deltaTail omega1 omega2 gamma w) :
    CleanKAmbientStaticIndex g rRows vDim deltaTail omega1 omega2 gamma gammaBar
        w psi7b → V :=
  (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2 gamma
      gammaBar w psi7b V).symm
    (((((batch.1.1, gammaBarValues), psiValues), batch.1.2), batch.2))

/-- Reassembly intertwines the batch shear `cleanKStaticPQBatchShearFun` with the ambient shear
`cleanKStaticPQShear`, for any fixed `GammaBar` and `Psi7b` values. -/
theorem cleanKStaticPQBatchShear_reconstruct
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [AddCommGroup V] [Module F2 V]
    (gammaBarValues : Fin gammaBar → V) (psiValues : Fin psi7b → V)
    (batch : CleanKStaticPQBatch V g rRows vDim deltaTail omega1 omega2 gamma w) :
    cleanKStaticAssignmentOfPQBatch g rRows vDim deltaTail omega1 omega2 gamma
        gammaBar w psi7b V gammaBarValues psiValues
        (cleanKStaticPQBatchShearFun g rRows vDim deltaTail omega1 omega2 gamma
          w V batch) =
      cleanKStaticPQShear g rRows vDim deltaTail omega1 omega2 gamma gammaBar w
        psi7b V
        (cleanKStaticAssignmentOfPQBatch g rRows vDim deltaTail omega1 omega2
          gamma gammaBar w psi7b V gammaBarValues psiValues batch) := by
  rcases batch with ⟨⟨outer, deltaP⟩, deltaQ⟩
  rcases outer with ⟨⟨core, omegaP⟩, omegaQ⟩
  funext coord
  rcases coord with coord | i
  · rcases coord with coord | i
    · rcases coord with coord | i
      · rcases coord with coord | i
        · rcases coord with coord | i
          · rcases coord with coord | i
            · rcases coord with coord | i
              · rcases coord with coord | i
                · rcases coord with i | i <;>
                    simp [cleanKStaticAssignmentOfPQBatch,
                      cleanKStaticPQBatchShearFun,
                      cleanKStaticBatchAssignmentEquiv,
                      cleanKStaticRestBatchAssignmentEquiv,
                      cleanKStaticRestBatchIndexEquiv,
                      cleanKStaticPrivateDeltaOmegaAssignmentEquiv,
                      cleanKStaticRestPThenQAssignmentEquiv,
                      cleanKStaticRestPQAssignmentEquiv,
                      cleanKStaticRestPQIndexEquiv, cleanKStaticPQShear,
                      cleanKStaticPQShearFun]
                · simp [cleanKStaticAssignmentOfPQBatch,
                    cleanKStaticPQBatchShearFun,
                    cleanKStaticBatchAssignmentEquiv,
                    cleanKStaticRestBatchAssignmentEquiv,
                    cleanKStaticRestBatchIndexEquiv,
                    cleanKStaticPrivateDeltaOmegaAssignmentEquiv,
                    cleanKStaticRestPThenQAssignmentEquiv,
                    cleanKStaticRestPQAssignmentEquiv,
                    cleanKStaticRestPQIndexEquiv, cleanKStaticPQShear,
                    cleanKStaticPQShearFun]
              · rcases i with i | i <;>
                  simp [cleanKStaticAssignmentOfPQBatch,
                    cleanKStaticPQBatchShearFun,
                    cleanKStaticBatchAssignmentEquiv,
                    cleanKStaticRestBatchAssignmentEquiv,
                    cleanKStaticRestBatchIndexEquiv,
                    cleanKStaticPrivateDeltaOmegaAssignmentEquiv,
                    cleanKStaticRestPThenQAssignmentEquiv,
                    cleanKStaticRestPQAssignmentEquiv,
                    cleanKStaticRestPQIndexEquiv, cleanKStaticPQShear,
                    cleanKStaticPQShearFun]
            · rcases i with i | i <;>
                simp [cleanKStaticAssignmentOfPQBatch,
                  cleanKStaticPQBatchShearFun,
                  cleanKStaticBatchAssignmentEquiv,
                  cleanKStaticRestBatchAssignmentEquiv,
                  cleanKStaticRestBatchIndexEquiv,
                  cleanKStaticPrivateDeltaOmegaAssignmentEquiv,
                  cleanKStaticRestPThenQAssignmentEquiv,
                  cleanKStaticRestPQAssignmentEquiv,
                  cleanKStaticRestPQIndexEquiv, cleanKStaticPQShear,
                  cleanKStaticPQShearFun]
          · rcases i with i | i <;>
              simp [cleanKStaticAssignmentOfPQBatch,
                cleanKStaticPQBatchShearFun,
                cleanKStaticBatchAssignmentEquiv,
                cleanKStaticRestBatchAssignmentEquiv,
                cleanKStaticRestBatchIndexEquiv,
                cleanKStaticPrivateDeltaOmegaAssignmentEquiv,
                cleanKStaticRestPThenQAssignmentEquiv,
                cleanKStaticRestPQAssignmentEquiv,
                cleanKStaticRestPQIndexEquiv, cleanKStaticPQShear,
                cleanKStaticPQShearFun]
        · simp [cleanKStaticAssignmentOfPQBatch,
            cleanKStaticPQBatchShearFun,
            cleanKStaticBatchAssignmentEquiv,
            cleanKStaticRestBatchAssignmentEquiv,
            cleanKStaticRestBatchIndexEquiv,
            cleanKStaticPrivateDeltaOmegaAssignmentEquiv,
            cleanKStaticRestPThenQAssignmentEquiv,
            cleanKStaticRestPQAssignmentEquiv,
            cleanKStaticRestPQIndexEquiv, cleanKStaticPQShear,
            cleanKStaticPQShearFun]
      · simp [cleanKStaticAssignmentOfPQBatch,
          cleanKStaticPQBatchShearFun,
          cleanKStaticBatchAssignmentEquiv,
          cleanKStaticRestBatchAssignmentEquiv,
          cleanKStaticRestBatchIndexEquiv,
          cleanKStaticPrivateDeltaOmegaAssignmentEquiv,
          cleanKStaticRestPThenQAssignmentEquiv,
          cleanKStaticRestPQAssignmentEquiv,
          cleanKStaticRestPQIndexEquiv, cleanKStaticPQShear,
          cleanKStaticPQShearFun]
    · simp [cleanKStaticAssignmentOfPQBatch,
        cleanKStaticPQBatchShearFun,
        cleanKStaticBatchAssignmentEquiv,
        cleanKStaticRestBatchAssignmentEquiv,
        cleanKStaticRestBatchIndexEquiv,
        cleanKStaticPrivateDeltaOmegaAssignmentEquiv,
        cleanKStaticRestPThenQAssignmentEquiv,
        cleanKStaticRestPQAssignmentEquiv,
        cleanKStaticRestPQIndexEquiv, cleanKStaticPQShear,
        cleanKStaticPQShearFun]
  · simp [cleanKStaticAssignmentOfPQBatch,
      cleanKStaticPQBatchShearFun,
      cleanKStaticBatchAssignmentEquiv, cleanKStaticRestBatchAssignmentEquiv,
      cleanKStaticRestBatchIndexEquiv,
      cleanKStaticPrivateDeltaOmegaAssignmentEquiv,
      cleanKStaticRestPThenQAssignmentEquiv,
      cleanKStaticRestPQAssignmentEquiv, cleanKStaticRestPQIndexEquiv,
      cleanKStaticPQShear, cleanKStaticPQShearFun]

end Grassmann.Pseudorandom
