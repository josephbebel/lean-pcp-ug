import Grassmann.Pseudorandom.Eq30.StaticBatch.Character

/-!
# Psi7b character orthogonality

This file identifies the frequency carried by the exposed `Psi7b` assignment of a simultaneous
static frequency, and applies Walsh-character orthogonality to a pair of static frequencies:
averaging over `Psi7b` keeps only the pairs with equal `Psi7b` frequency.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- Restrict a simultaneous static frequency to the exposed `Psi7b`
coordinates. -/
def MainTheorem.Eq30.staticPsiFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    (frequency : data.source.simultaneousStaticIndex A → V) :
    MainTheorem.Eq30.StaticPsi data V :=
  fun psi => frequency (Sum.inr psi)

/-- A simultaneous static character supported on `Psi7b` is the character of
the restricted frequency. -/
theorem MainTheorem.Eq30.staticBatchCharacter_psi
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V)
    (frequency : data.source.simultaneousStaticIndex A → V)
    (psi : MainTheorem.Eq30.StaticPsi data V) :
    MainTheorem.Eq30.staticBatchCharacter data B frequency
        (((((0, 0), psi), 0), 0)) =
      hCharacter B
        (MainTheorem.Eq30.staticPsiFrequency data frequency) psi := by
  unfold MainTheorem.Eq30.staticBatchCharacter
    MainTheorem.Eq30.staticAssignmentOfBatches
    MainTheorem.Eq30.staticPsiFrequency
  let batches := cleanKStaticBatchAssignmentEquiv
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A)
    data.source.deltaTailCount data.source.omega1Count
    data.source.omega2Count
    (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
    (NormalForm.BlockCounts.pureRightCount A)
    data.source.a7KernelCount V
  let assignment := batches.symm (((((0, 0), psi), 0), 0))
  have hpsi :
      (fun psiIndex => assignment (Sum.inr psiIndex)) = psi := by
    funext psiIndex
    rfl
  have hrest :
      hCharacter B (fun rest => frequency (Sum.inl rest))
          (fun rest => assignment (Sum.inl rest)) = 1 := by
    simp only [hCharacter]
    apply Finset.prod_eq_one
    intro rest _
    have hzero : assignment (Sum.inl rest) = 0 := by
      rcases rest with rest | wValue
      · rcases rest with rest | gammaBarValue
        · rcases rest with rest | gammaValue
          · rcases rest with rest | omegaTwo
            · rcases rest with rest | omegaOne
              · rcases rest with rest | delta
                · rcases rest with rest | vValue
                  · rcases rest with gValue | rowValue <;> rfl
                  · rfl
                · rcases delta with deltaP | deltaQ <;> rfl
              · rcases omegaOne with omegaP | omegaQ <;> rfl
            · rcases omegaTwo with omegaP | omegaQ <;> rfl
          · rfl
        · rfl
      · rfl
    rw [hzero]
    simp [walsh]
  change hCharacter B frequency assignment =
    hCharacter B (fun psi => frequency (Sum.inr psi)) psi
  rw [show assignment =
      Sum.elim (fun rest => assignment (Sum.inl rest))
        (fun psiIndex => assignment (Sum.inr psiIndex)) by
    funext i
    rcases i with rest | psiIndex <;> rfl]
  rw [hCharacter_sumElim, hrest, hpsi, one_mul]

/-- Averaging two static characters over `Psi7b` retains exactly pairs with
equal restricted `Psi7b` frequency. -/
theorem MainTheorem.Eq30.avg_staticBatchCharacter_psi_mul_eq_if_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V) (hB : PairingOrthogonal B)
    (first second : data.source.simultaneousStaticIndex A → V) :
    Probability.avg (fun psi : MainTheorem.Eq30.StaticPsi data V =>
      MainTheorem.Eq30.staticBatchCharacter data B first
          (((((0, 0), psi), 0), 0)) *
        MainTheorem.Eq30.staticBatchCharacter data B second
          (((((0, 0), psi), 0), 0))) =
      if MainTheorem.Eq30.staticPsiFrequency data first =
          MainTheorem.Eq30.staticPsiFrequency data second then 1 else 0 := by
  simp_rw [MainTheorem.Eq30.staticBatchCharacter_psi]
  exact avg_hCharacter_mul_eq_if_eq B hB _ _

end Grassmann.Pseudorandom
