import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Tensor.RankOneWalkInverse
import Grassmann.BilinearForms.PartitionRank.Energy
import Grassmann.BilinearForms.PartitionRank.PacketKernel
import Probability.Average.IndicatorHolder

/-! Boolean Fourier idempotence, retaining the full signed frequency sum. -/

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms
open scoped BigOperators

/-- Fourier idempotence of an actual tensor indicator. The complete signed
convolution is essential for the quartic gauge aggregate. -/
theorem tensorIndicator_fourier_convolution {p q r : ℕ}
    (S : TensorSpace p q r → Bool) (d : TensorSpace p q r) :
    (∑ A : TensorSpace p q r,
      tensorFourierCoeff (Probability.boolIndicator S) A *
        tensorFourierCoeff (Probability.boolIndicator S) (A + d)) =
      tensorFourierCoeff (Probability.boolIndicator S) d := by
  classical
  let f := Probability.boolIndicator S
  change (∑ A : TensorSpace p q r, tensorFourierCoeff f A *
    tensorFourierCoeff f (A + d)) = tensorFourierCoeff f d
  calc
    (∑ A : TensorSpace p q r, tensorFourierCoeff f A *
        tensorFourierCoeff f (A + d)) =
        ∑ A : TensorSpace p q r, Probability.avg (fun x =>
          tensorFourierCoeff f A * (f x * tensorCharacter A x * tensorCharacter d x)) := by
      apply Finset.sum_congr rfl
      intro A _
      rw [Probability.avg_mul_left]
      apply congrArg (fun v : ℝ => tensorFourierCoeff f A * v)
      rw [tensorFourierCoeff_eq_avg_mul_character]
      apply Probability.avg_eq_of_const
      intro x
      rw [tensorCharacter_add_frequency]
      ring
    _ = Probability.avg (fun x => ∑ A : TensorSpace p q r,
        tensorFourierCoeff f A * (f x * tensorCharacter A x * tensorCharacter d x)) :=
      (Probability.avg_sum_comm _).symm
    _ = Probability.avg (fun x => f x * tensorCharacter d x *
        ∑ A : TensorSpace p q r, tensorFourierCoeff f A * tensorCharacter A x) := by
      apply Probability.avg_eq_of_const
      intro x
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      ring
    _ = Probability.avg (fun x => f x * tensorCharacter d x * f x) := by
      apply Probability.avg_eq_of_const
      intro x
      rw [← tensorFourier_inversion f x]
    _ = tensorFourierCoeff f d := by
      rw [tensorFourierCoeff_eq_avg_mul_character]
      apply Probability.avg_eq_of_const
      intro x
      by_cases hx : S x <;> simp [f, Probability.boolIndicator, hx]

end Grassmann.BilinearForms
