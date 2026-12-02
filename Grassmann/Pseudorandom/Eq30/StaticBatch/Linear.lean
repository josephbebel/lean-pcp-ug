import Grassmann.Pseudorandom.Eq30.StaticBatch.Fubini

/-!
# Linear structure of the equation-(30) static batches

For equation (30) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006). The paper-ordered decomposition of the static coordinates into
batches, `cleanKStaticBatchAssignmentEquiv`, is a permutation of coordinates and hence linear.
This file records it as the linear equivalence `cleanKStaticBatchLinearEquiv` with the same
underlying map, and deduces that reconstructing a static assignment from its batches is additive
(`cleanKStaticBatchAssignmentEquiv_symm_add`), the fact used for character factorization.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The paper-ordered static batch decomposition as a linear equivalence. -/
def cleanKStaticBatchLinearEquiv
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [AddCommMonoid V] [Module F2 V] :
    (CleanKAmbientStaticIndex g rRows vDim deltaTail omega1 omega2 gamma
        gammaBar w psi7b → V) ≃ₗ[F2]
      CleanKStaticBatchAssignment V g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b := by
  let restIndex := cleanKStaticRestBatchIndexEquiv
    g rRows vDim gamma gammaBar w psi7b
  let rest :=
    (LinearEquiv.piCongrLeft' F2
        (fun _ : CleanKStaticRestIndex
          g rRows vDim gamma gammaBar w psi7b => V) restIndex).trans
      ((LinearEquiv.sumPiEquivProdPi F2
          (CleanKStaticCoreIndex g rRows vDim gamma w ⊕ Fin gammaBar)
          (Fin psi7b) (fun _ => V)).trans
        (LinearEquiv.prodCongr
          (LinearEquiv.sumPiEquivProdPi F2
            (CleanKStaticCoreIndex g rRows vDim gamma w) (Fin gammaBar)
            (fun _ => V))
          (LinearEquiv.refl F2 _)))
  let privateIndex := Equiv.sumAssoc
    (Fin deltaTail) (Fin omega1) (Fin omega2)
  let privateSplit :=
    (LinearEquiv.piCongrLeft' F2
        (fun _ : CleanKStaticPrivatePQIndex deltaTail omega1 omega2 => V)
        privateIndex).trans
      (LinearEquiv.sumPiEquivProdPi F2 (Fin deltaTail)
        (Fin omega1 ⊕ Fin omega2) (fun _ => V))
  let pqIndex := cleanKStaticRestPQIndexEquiv g rRows vDim deltaTail
    omega1 omega2 gamma gammaBar w psi7b
  let pq :=
    (LinearEquiv.piCongrLeft' F2
        (fun _ : CleanKAmbientStaticIndex g rRows vDim deltaTail omega1 omega2
          gamma gammaBar w psi7b => V) pqIndex).trans
      ((LinearEquiv.sumPiEquivProdPi F2
          (CleanKStaticRestIndex g rRows vDim gamma gammaBar w psi7b)
          (CleanKStaticPrivatePQIndex deltaTail omega1 omega2 ⊕
            CleanKStaticPrivatePQIndex deltaTail omega1 omega2)
          (fun _ => V)).trans
        (LinearEquiv.prodCongr (LinearEquiv.refl F2 _)
          (LinearEquiv.sumPiEquivProdPi F2
            (CleanKStaticPrivatePQIndex deltaTail omega1 omega2)
            (CleanKStaticPrivatePQIndex deltaTail omega1 omega2)
            (fun _ => V))))
  let pThenQ := pq.trans
    (LinearEquiv.prodAssoc F2
      (CleanKStaticRestAssignment V g rRows vDim gamma gammaBar w psi7b)
      (CleanKStaticPrivateAssignment V deltaTail omega1 omega2)
      (CleanKStaticPrivateAssignment V deltaTail omega1 omega2)).symm
  let split := pThenQ.trans
    (LinearEquiv.prodCongr
      (LinearEquiv.prodCongr rest privateSplit) privateSplit)
  let reorder :
      ((((CleanKStaticCoreAssignment V g rRows vDim gamma w ×
          (Fin gammaBar → V)) ×
        (Fin psi7b → V)) ×
        (CleanKStaticDeltaAssignment V deltaTail ×
          CleanKStaticOmegaAssignment V omega1 omega2)) ×
        (CleanKStaticDeltaAssignment V deltaTail ×
          CleanKStaticOmegaAssignment V omega1 omega2)) ≃ₗ[F2]
        CleanKStaticBatchAssignment V g rRows vDim deltaTail omega1 omega2
          gamma gammaBar w psi7b := {
    toFun := fun
      ⟨⟨⟨⟨core, gammaBarValues⟩, psiValues⟩, ⟨deltaP, omegaP⟩⟩,
        deltaQ, omegaQ⟩ =>
      ((((((core, omegaP), omegaQ), gammaBarValues), psiValues), deltaP),
        deltaQ)
    invFun := fun
      ⟨⟨⟨⟨⟨⟨core, omegaP⟩, omegaQ⟩, gammaBarValues⟩, psiValues⟩,
        deltaP⟩, deltaQ⟩ =>
      ((((core, gammaBarValues), psiValues), (deltaP, omegaP)),
        (deltaQ, omegaQ))
    left_inv := by
      rintro ⟨⟨⟨⟨core, gammaBarValues⟩, psiValues⟩,
        ⟨deltaP, omegaP⟩⟩, deltaQ, omegaQ⟩
      rfl
    right_inv := by
      rintro ⟨⟨⟨⟨⟨⟨core, omegaP⟩, omegaQ⟩, gammaBarValues⟩,
        psiValues⟩, deltaP⟩, deltaQ⟩
      rfl
    map_add' := by
      rintro x y
      rfl
    map_smul' := by
      rintro c x
      rfl }
  exact split.trans reorder

/-- `cleanKStaticBatchLinearEquiv` has the same underlying map as the assignment equivalence
`cleanKStaticBatchAssignmentEquiv`. -/
@[simp] theorem cleanKStaticBatchLinearEquiv_apply
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [AddCommMonoid V] [Module F2 V]
    (assignment : CleanKAmbientStaticIndex g rRows vDim deltaTail omega1 omega2
      gamma gammaBar w psi7b → V) :
    cleanKStaticBatchLinearEquiv g rRows vDim deltaTail omega1 omega2 gamma
        gammaBar w psi7b V assignment =
      cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b V assignment := by
  rfl

/-- The linear and finite batch equivalences have identical underlying maps. -/
theorem cleanKStaticBatchLinearEquiv_toEquiv
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [AddCommMonoid V] [Module F2 V] :
    (cleanKStaticBatchLinearEquiv g rRows vDim deltaTail omega1 omega2 gamma
        gammaBar w psi7b V).toEquiv =
      cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b V := by
  apply Equiv.ext
  intro assignment
  exact cleanKStaticBatchLinearEquiv_apply g rRows vDim deltaTail omega1
    omega2 gamma gammaBar w psi7b V assignment

/-- Reconstructing an assignment through the linear and finite batch maps
gives the same static tuple. -/
@[simp] theorem cleanKStaticBatchLinearEquiv_symm_apply
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [AddCommMonoid V] [Module F2 V]
    (batches : CleanKStaticBatchAssignment V g rRows vDim deltaTail omega1
      omega2 gamma gammaBar w psi7b) :
    (cleanKStaticBatchLinearEquiv g rRows vDim deltaTail omega1 omega2 gamma
        gammaBar w psi7b V).symm batches =
      (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b V).symm batches := by
  have equivalences := cleanKStaticBatchLinearEquiv_toEquiv g rRows vDim
    deltaTail omega1 omega2 gamma gammaBar w psi7b V
  change
    (cleanKStaticBatchLinearEquiv g rRows vDim deltaTail omega1 omega2 gamma
      gammaBar w psi7b V).toEquiv.symm batches = _
  rw [equivalences]

/-- Static reconstruction is additive in the paper-ordered batch values. -/
theorem cleanKStaticBatchAssignmentEquiv_symm_add
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [AddCommMonoid V] [Module F2 V]
    (first second : CleanKStaticBatchAssignment V g rRows vDim deltaTail
      omega1 omega2 gamma gammaBar w psi7b) :
    (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b V).symm (first + second) =
      (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
          gamma gammaBar w psi7b V).symm first +
        (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
          gamma gammaBar w psi7b V).symm second := by
  rw [← cleanKStaticBatchLinearEquiv_symm_apply,
    ← cleanKStaticBatchLinearEquiv_symm_apply,
    ← cleanKStaticBatchLinearEquiv_symm_apply]
  exact map_add _ first second

end Grassmann.Pseudorandom
