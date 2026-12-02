import Grassmann.Pseudorandom.Eq30.StaticBatch.Fubini
import Grassmann.Pseudorandom.Eq29.FirstRow.Coordinates

/-!
# The interactive-core `v` block in the equation-(30) batch assignment

Two evaluation lemmas for the inverse of `cleanKStaticBatchAssignmentEquiv` (equation (30) in the
proof of Lemma 7.2 of Khot–Minzer–Safra, ECCC TR18-006): at the static `v` coordinates it returns
the `v` slot of the outer core assignment, and at every other static coordinate it does not depend
on that slot. These are the `v` analogues of `cleanKStaticBatchAssignmentEquiv_symm_qDelta` and
`cleanKStaticBatchAssignmentEquiv_symm_nonQDelta`. They convert the fact that the `M₃` frequency
vanishes on the static `v` block into a statement about the split of a static assignment into its
outer and private parts.
-/

namespace Grassmann.Pseudorandom

open Fourier.NormalForm

universe v

/-- Reconstructing a batched static assignment reads the outer core's `v` slot
on the static `v` coordinates. -/
@[simp] theorem cleanKStaticBatchAssignmentEquiv_symm_v
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v)
    (outer : CleanKStaticOuterAssignment V g rRows vDim omega1 omega2 gamma w)
    (gammaBarValues : Fin gammaBar → V) (psiValues : Fin psi7b → V)
    (deltaP deltaQ : CleanKStaticDeltaAssignment V deltaTail)
    (j : Fin vDim) :
    (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b V).symm
          (((((outer, gammaBarValues), psiValues), deltaP), deltaQ))
          (cleanKStaticVIndex g rRows vDim deltaTail omega1 omega2
            gamma gammaBar w psi7b j) =
      outer.1.1 (Sum.inl (Sum.inl (Sum.inr j))) := by
  rfl

/-- Changing only the `v` slot of the outer core leaves every static
coordinate outside the `v` block unchanged. -/
theorem cleanKStaticBatchAssignmentEquiv_symm_nonV
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v)
    (core core' : CleanKStaticCoreAssignment V g rRows vDim gamma w)
    (hcore : ∀ c : CleanKStaticCoreIndex g rRows vDim gamma w,
      (∀ j : Fin vDim, c ≠ Sum.inl (Sum.inl (Sum.inr j))) → core c = core' c)
    (omegaP omegaQ : CleanKStaticOmegaAssignment V omega1 omega2)
    (gammaBarValues : Fin gammaBar → V) (psiValues : Fin psi7b → V)
    (deltaP deltaQ : CleanKStaticDeltaAssignment V deltaTail)
    (static : CleanKAmbientStaticIndex g rRows vDim deltaTail omega1 omega2
      gamma gammaBar w psi7b)
    (hstatic : ∀ j : Fin vDim,
      static ≠ cleanKStaticVIndex g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b j) :
    (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b V).symm
          (((((((core, omegaP), omegaQ), gammaBarValues), psiValues), deltaP),
            deltaQ)) static =
      (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
          gamma gammaBar w psi7b V).symm
            (((((((core', omegaP), omegaQ), gammaBarValues), psiValues),
              deltaP), deltaQ)) static := by
  rcases static with rest | psiValue
  · rcases rest with rest | wValue
    · rcases rest with rest | gammaBarValue
      · rcases rest with rest | gammaValue
        · rcases rest with rest | omega2Value
          · rcases rest with rest | omega1Value
            · rcases rest with rest | deltaValue
              · rcases rest with rest | vValue
                · rcases rest with gValue | rowValue
                  · exact hcore _ (by intro j; simp)
                  · exact hcore _ (by intro j; simp)
                · exact False.elim (hstatic vValue rfl)
              · rcases deltaValue with deltaPValue | deltaQValue <;> rfl
            · rcases omega1Value with omegaPValue | omegaQValue <;> rfl
          · rcases omega2Value with omegaPValue | omegaQValue <;> rfl
        · exact hcore _ (by intro j; simp)
      · rfl
    · exact hcore _ (by intro j; simp)
  · rfl

end Grassmann.Pseudorandom
