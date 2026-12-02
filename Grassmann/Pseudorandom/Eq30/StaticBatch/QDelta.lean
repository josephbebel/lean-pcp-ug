import Grassmann.Pseudorandom.Eq30.StaticBatch.Fubini

/-!
# Q-private Delta coordinates in the equation-(30) batch assignment

Two evaluation lemmas for the inverse of `cleanKStaticBatchAssignmentEquiv`, which reassembles a
static assignment from its outer, `GammaBar`, `Psi` and two private `Delta` parts (equation (30)
in the proof of Lemma 7.2 of Khot–Minzer–Safra, ECCC TR18-006): at a coordinate of the `Q` copy
of `Delta_[2:m]` it returns the `Q`-`Delta` value, and at every other coordinate it does not
depend on the `Q`-`Delta` part.
-/

namespace Grassmann.Pseudorandom

open Fourier.NormalForm

universe v

/-- Reassembling a static assignment from its batches returns the `Q`-`Delta` assignment on the
`Q` copy of `Delta_[2:m]`. -/
@[simp] theorem cleanKStaticBatchAssignmentEquiv_symm_qDelta
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v)
    (outer : CleanKStaticOuterAssignment V g rRows vDim omega1 omega2 gamma w)
    (gammaBarValues : Fin gammaBar → V) (psiValues : Fin psi7b → V)
    (deltaP deltaQ : CleanKStaticDeltaAssignment V deltaTail)
    (delta : Fin deltaTail) :
    (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b V).symm
          (((((outer, gammaBarValues), psiValues), deltaP), deltaQ))
          (cleanKStaticDeltaTailQIndex g rRows vDim deltaTail omega1 omega2
            gamma gammaBar w psi7b delta) = deltaQ delta := by
  rfl

/-- Changing the `Q`-`Delta` assignment leaves every coordinate outside the `Q` copy of
`Delta_[2:m]` unchanged. -/
theorem cleanKStaticBatchAssignmentEquiv_symm_nonQDelta
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v)
    (outer : CleanKStaticOuterAssignment V g rRows vDim omega1 omega2 gamma w)
    (gammaBarValues : Fin gammaBar → V) (psiValues : Fin psi7b → V)
    (deltaP deltaQ deltaQ' : CleanKStaticDeltaAssignment V deltaTail)
    (static : CleanKAmbientStaticIndex g rRows vDim deltaTail omega1 omega2
      gamma gammaBar w psi7b)
    (hstatic : ∀ delta,
      static ≠ cleanKStaticDeltaTailQIndex g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b delta) :
    (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b V).symm
          (((((outer, gammaBarValues), psiValues), deltaP), deltaQ)) static =
      (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
          gamma gammaBar w psi7b V).symm
            (((((outer, gammaBarValues), psiValues), deltaP), deltaQ')) static := by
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
              · rcases deltaValue with deltaPValue | deltaQValue
                · rfl
                · exact False.elim (hstatic deltaQValue rfl)
            · rcases omega1Value with omegaPValue | omegaQValue <;> rfl
          · rcases omega2Value with omegaPValue | omegaQValue <;> rfl
        · rfl
      · rfl
    · rfl
  · rfl

end Grassmann.Pseudorandom
