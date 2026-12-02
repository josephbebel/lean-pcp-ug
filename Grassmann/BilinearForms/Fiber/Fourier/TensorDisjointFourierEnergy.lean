import Probability.Average.Basic
import Grassmann.BilinearForms.Fiber.Fourier.TensorFourierProduct

/-! Parseval for disjoint shift packets, Part I Theorem 4.1. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean Classical
open scoped BigOperators

/-- Disjoint Fourier supports make the complete physical sum orthogonal.
The fixed-cofactor consumer proves this disjointness for actual shift cosets. -/
theorem tensorDisjointFourier_energy_sum {p q r : ℕ} {I : Type*} [Fintype I]
    (g : I → TensorSpace p q r → ℝ)
    (hdisjoint : ∀ i j, i ≠ j → ∀ A,
      tensorFourierCoeff (g i) A ≠ 0 → tensorFourierCoeff (g j) A = 0) :
    (∑ i, Probability.avg (fun x => g i x ^ 2)) =
      Probability.avg (fun x => (∑ i, g i x)^2) := by
  simp_rw [tensorFourier_parseval]
  rw [Finset.sum_comm]
  simp_rw [tensorFourierCoeff_sum]
  apply Finset.sum_congr rfl
  intro A _
  rw [pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i, pow_two]
  · intro j _ hji
    by_cases hi : tensorFourierCoeff (g i) A = 0
    · simp [hi]
    · simp [hdisjoint i j hji.symm A hi]
  · simp

end Grassmann.BilinearForms
