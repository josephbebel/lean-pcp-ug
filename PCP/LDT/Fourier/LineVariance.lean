import PCP.LDT.Fourier.Variance

/-!
# Variance formula for finite character line averages

This file combines the finite Fourier line-average formula with the Parseval
identity for active character expansions.  It gives an exact second-moment
formula for random affine-line averages in terms of character coefficient
energies and survival probabilities.
-/

namespace PCP
section



open scoped BigOperators
open Probability

noncomputable section

variable {G T Y : Type*} [AddCommGroup G] [Fintype G] [AddGroup T] [Fintype T]

/-- A character survives the line direction `L y` exactly when its restriction is trivial. -/
def lineDirectionCharacterActive (L : Y → T →+ G) (ψ : AddChar G ℂ) (y : Y) : Prop :=
  ψ.compAddMonoidHom (L y) = 0

/--
Pointwise identification of the finite Fourier line-average formula with the
active-character expansion used by the Parseval variance theorem.
-/
theorem affineLineAverage_eq_activeCharacterCoeffExpansion
    (f : G → ℂ) (L : Y → T →+ G) (y : Y) (z : G) :
    affineLineAverage f (L y) z =
      activeCharacterCoeffExpansion
        (addCharFourierCoeff f) (lineDirectionCharacterActive L) y z := by
  classical
  rw [affineLineAverage_eq_sum_activeCharacters]
  unfold activeCharacterCoeffExpansion characterCoeffExpansion activeCharacterCoeff
    lineDirectionCharacterActive
  refine Finset.sum_congr rfl ?_
  intro ψ _hψ
  by_cases hψ : ψ.compAddMonoidHom (L y) = 0
  · simp [hψ]
  · simp [hψ]

/--
Exact second moment of random affine-line averages.  A frequency contributes
its Fourier energy multiplied by the probability that it is constant along the
sampled line direction.
-/
theorem ustAvg_normSq_affineLineAverage_eq_sum_survival
    [Fintype Y]
    (f : G → ℂ) (L : Y → T →+ G) :
    Probability.avg
        (fun sample : Y × G =>
          Complex.normSq (affineLineAverage f (L sample.1) sample.2)) =
      ∑ ψ : AddChar G ℂ,
        Complex.normSq (addCharFourierCoeff f ψ) *
          eventProb (fun y : Y => lineDirectionCharacterActive L ψ y) := by
  calc
    Probability.avg
        (fun sample : Y × G =>
          Complex.normSq (affineLineAverage f (L sample.1) sample.2))
        =
      Probability.avg
        (fun sample : Y × G =>
          Complex.normSq
            (activeCharacterCoeffExpansion
              (addCharFourierCoeff f) (lineDirectionCharacterActive L)
              sample.1 sample.2)) := by
        apply Probability.avg_eq_of_const
        intro sample
        rw [affineLineAverage_eq_activeCharacterCoeffExpansion]
    _ =
      ∑ ψ : AddChar G ℂ,
        Complex.normSq (addCharFourierCoeff f ψ) *
          eventProb (fun y : Y => lineDirectionCharacterActive L ψ y) :=
        ustAvg_normSq_activeCharacterCoeffExpansion
          (addCharFourierCoeff f) (lineDirectionCharacterActive L)

end

end
end PCP
