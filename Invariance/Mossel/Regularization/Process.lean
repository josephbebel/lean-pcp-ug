import Invariance.Mossel.Regularization.Step
import Invariance.Mossel.Regularization.Potential

/-!
# Regularization process potentials

This file states the termination count of the recursive regularization process in Mossel's
Proposition 1.16 (the argument after Lemma 6.10) in terms of function families: the upper and
lower potentials are the sums `familyMeanPotential` of the means of the current family, and
the number of steps is at most `2 |J| / δ`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {J Ω : Type*}

/-- Sum of the means of a finite observable family, the potential used in regularization. -/
def familyMeanPotential [Fintype J] [Fintype Ω]
    (P : FiniteProbabilityMass Ω) (F : J → Ω → ℝ) : ℝ :=
  ∑ j : J, P.avg (F j)

/--
Termination count for the recursive regularization process in Mossel's Proposition 1.16.

If every upper step raises the upper family-mean potential by at least `δ > 0`, every lower
step lowers the lower family-mean potential by at least `δ`, and the initial and final upper
and lower families are `[0,1]`-valued, then every `steps ≤ upperCount + lowerCount` satisfies
`steps ≤ 2 |J| / δ`.
-/
theorem regularization_step_count_le_two_mul_div_of_family_potentials
    [Fintype J] [Fintype Ω]
    (P : FiniteProbabilityMass Ω)
    {steps upperCount lowerCount : ℕ} {δ : ℝ}
    (hδpos : 0 < δ)
    (Upper Lower : ℕ → J → Ω → ℝ)
    (hupperStep : ∀ t : ℕ, t < upperCount →
      familyMeanPotential P (Upper t) + δ ≤
        familyMeanPotential P (Upper (t + 1)))
    (hupperStartIcc :
      ∀ j : J, ∀ ω : Ω, 0 ≤ Upper 0 j ω ∧ Upper 0 j ω ≤ 1)
    (hupperBoundIcc :
      ∀ j : J, ∀ ω : Ω,
        0 ≤ Upper upperCount j ω ∧ Upper upperCount j ω ≤ 1)
    (hlowerStep : ∀ t : ℕ, t < lowerCount →
      familyMeanPotential P (Lower (t + 1)) + δ ≤
        familyMeanPotential P (Lower t))
    (hlowerFinalIcc :
      ∀ j : J, ∀ ω : Ω,
        0 ≤ Lower lowerCount j ω ∧ Lower lowerCount j ω ≤ 1)
    (hlowerStartIcc :
      ∀ j : J, ∀ ω : Ω, 0 ≤ Lower 0 j ω ∧ Lower 0 j ω ≤ 1)
    (hsteps : steps ≤ upperCount + lowerCount) :
    (steps : ℝ) ≤ (2 * (Fintype.card J : ℝ)) / δ := by
  have hupperStart :
      0 ≤ familyMeanPotential P (Upper 0) :=
    (sum_avg_family_mem_Icc_card P (Upper 0) hupperStartIcc).1
  have hupperBound :
      familyMeanPotential P (Upper upperCount) ≤ (Fintype.card J : ℝ) :=
    (sum_avg_family_mem_Icc_card P (Upper upperCount) hupperBoundIcc).2
  have hlowerFinal :
      0 ≤ familyMeanPotential P (Lower lowerCount) :=
    (sum_avg_family_mem_Icc_card P (Lower lowerCount) hlowerFinalIcc).1
  have hlowerBound :
      familyMeanPotential P (Lower 0) ≤ (Fintype.card J : ℝ) :=
    (sum_avg_family_mem_Icc_card P (Lower 0) hlowerStartIcc).2
  exact
    regularization_step_count_le_two_mul_div_of_potentials
      hδpos
      (fun t => familyMeanPotential P (Upper t))
      (fun t => familyMeanPotential P (Lower t))
      hupperStep hupperStart hupperBound
      hlowerStep hlowerFinal hlowerBound hsteps

end FiniteProbabilityMass

end

end Invariance.Mossel
