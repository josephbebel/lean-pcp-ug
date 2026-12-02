import Grassmann.Affine.Sampler.SecondMoment
import Codes.ListDecoding.LocalDecoding
import PCP.LDT.Fourier.Indicator

/-!
# Energy of centered finite character indicators

For an event `A` of density `μ`, the centered indicator `1_A - μ` has Fourier energy equal to
its Bernoulli variance `μ - μ^2`, hence at most `μ`. Together with the character-survival
estimate of `PCP.LDT.Fourier.Indicator`, this is the Parseval input to the line-sampler
variance bound of Moshkovitz–Raz (*Sub-constant error low degree test of almost-linear size*).
-/

namespace PCP
section
open DHK

open scoped BigOperators
open Codes Probability

noncomputable section

variable {G : Type*}

/-- The complex event indicator is the coercion of the real proposition indicator. -/
theorem complexEventIndicator_eq_ofReal_propIndicator
    (A : G → Prop) (z : G) :
    complexEventIndicator A z = (Agreement.propIndicator (A z) : ℂ) := by
  by_cases hz : A z
  · simp [complexEventIndicator, Agreement.propIndicator, hz]
  · simp [complexEventIndicator, Agreement.propIndicator, hz]

variable [Fintype G]

/-- The complex average of the complex indicator is the real event probability. -/
theorem complexAvg_complexEventIndicator_eq_eventProb (A : G → Prop) :
    complexAvg (complexEventIndicator A) = (eventProb A : ℂ) := by
  calc
    complexAvg (complexEventIndicator A)
        = complexAvg (fun z : G => (Agreement.propIndicator (A z) : ℂ)) := by
          apply congrArg complexAvg
          funext z
          rw [complexEventIndicator_eq_ofReal_propIndicator]
    _ = (Probability.avg (fun z : G => Agreement.propIndicator (A z)) : ℂ) :=
          complexAvg_ofReal (fun z : G => Agreement.propIndicator (A z))
    _ = (eventProb A : ℂ) := by
          rfl

/-- The centered complex indicator is the coercion of the centered real indicator. -/
theorem complexCenteredEventIndicator_eq_ofReal_centered
    (A : G → Prop) (z : G) :
    complexCenteredEventIndicator A z =
      (Agreement.propIndicator (A z) - eventProb A : ℝ) := by
  unfold complexCenteredEventIndicator
  rw [complexEventIndicator_eq_ofReal_propIndicator,
    complexAvg_complexEventIndicator_eq_eventProb]
  simp

variable [AddCommGroup G]

/--
Parseval for the centered event indicator: its character-coefficient energy is
at most the event density.
-/
theorem characterEnergy_centeredEventIndicator_le_eventProb
    (A : G → Prop) :
    (∑ ψ : AddChar G ℂ,
      Complex.normSq
        (addCharFourierCoeff (complexCenteredEventIndicator A) ψ)) ≤
      eventProb A := by
  classical
  let Z : G → ℝ := fun z => Agreement.propIndicator (A z)
  let μ : ℝ := eventProb A
  have hmean : Probability.avg Z = μ := by
    rfl
  have hsq_avg : Probability.avg (fun z : G => Z z ^ (2 : ℕ)) = μ := by
    change Probability.avg (fun z : G => Agreement.propIndicator (A z) ^ (2 : ℕ)) = eventProb A
    apply Probability.avg_eq_of_const
    intro z
    by_cases hz : A z
    · simp [Agreement.propIndicator, hz]
    · simp [Agreement.propIndicator, hz]
  have hcenter :
      Probability.avg (fun z : G => (Z z - μ) ^ (2 : ℕ)) = μ - μ ^ (2 : ℕ) := by
    rw [Grassmann.Affine.SecondMoment.avg_centered_sq_eq_avg_sq_sub_mean_sq Z hmean]
    rw [hsq_avg]
  have hparseval :
      (∑ ψ : AddChar G ℂ,
        Complex.normSq
          (addCharFourierCoeff (complexCenteredEventIndicator A) ψ)) =
        Probability.avg
          (fun z : G => Complex.normSq (complexCenteredEventIndicator A z)) := by
    rw [sum_normSq_addCharFourierCoeff_eq_ustAvg_normSq]
  rw [hparseval]
  calc
    Probability.avg (fun z : G => Complex.normSq (complexCenteredEventIndicator A z))
        =
      Probability.avg (fun z : G => (Z z - μ) ^ (2 : ℕ)) := by
        apply Probability.avg_eq_of_const
        intro z
        rw [complexCenteredEventIndicator_eq_ofReal_centered]
        change Complex.normSq (((Agreement.propIndicator (A z) - eventProb A : ℝ) : ℂ)) =
          (Agreement.propIndicator (A z) - eventProb A) ^ (2 : ℕ)
        rw [Complex.normSq_ofReal]
        ring
    _ = μ - μ ^ (2 : ℕ) := hcenter
    _ ≤ μ := by
        nlinarith [sq_nonneg μ]

end

end
end PCP
