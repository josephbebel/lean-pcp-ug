import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.TensorConvolution

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean
open scoped BigOperators

/-- Fourier multiplication retains the complete signed convolution. -/
theorem tensorFourierCoeff_mul {p q r : ℕ}
    (f g : TensorSpace p q r → ℝ) (X : TensorSpace p q r) :
    tensorFourierCoeff (fun x => f x * g x) X =
      ∑ A : TensorSpace p q r, tensorFourierCoeff f A *
        tensorFourierCoeff g (A + X) := by
  classical
  symm
  calc
    (∑ A : TensorSpace p q r, tensorFourierCoeff f A * tensorFourierCoeff g (A + X)) =
        ∑ A : TensorSpace p q r, Probability.avg (fun x : TensorSpace p q r =>
          tensorFourierCoeff f A * (g x * tensorCharacter A x * tensorCharacter X x)) := by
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
        tensorFourierCoeff f A *
          (g x * tensorCharacter A x * tensorCharacter X x)) :=
      (Probability.avg_sum_comm _).symm
    _ = Probability.avg (fun x => g x * tensorCharacter X x *
        ∑ A : TensorSpace p q r, tensorFourierCoeff f A * tensorCharacter A x) := by
      apply Probability.avg_eq_of_const
      intro x
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      ring
    _ = tensorFourierCoeff (fun x => f x * g x) X := by
      rw [tensorFourierCoeff_eq_avg_mul_character]
      apply Probability.avg_eq_of_const
      intro x
      rw [← tensorFourier_inversion f x]
      ring

/-- Parseval turns the physical product moment into its signed convolution
norm before simultaneous-translation orbits are counted. -/
theorem tensorFourier_product_moment {p q r : ℕ}
    (f g : TensorSpace p q r → ℝ) :
    Probability.avg (fun x => f x ^ 2 * g x ^ 2) =
      ∑ X : TensorSpace p q r,
        (∑ A : TensorSpace p q r, tensorFourierCoeff f A *
          tensorFourierCoeff g (A + X)) ^ 2 := by
  have h := tensorFourier_parseval (fun x => f x * g x)
  simp only [mul_pow, tensorFourierCoeff_mul] at h
  exact h

end Grassmann.BilinearForms
