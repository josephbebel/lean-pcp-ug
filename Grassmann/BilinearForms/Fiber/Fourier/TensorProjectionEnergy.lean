import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.TensorSubmoduleProjection

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean Classical
open scoped BigOperators

/-- Correlation with a complete projection is its actual Fourier energy pairing. -/
theorem tensorSubmoduleProjection_correlation {p q r : ℕ}
    (H : Submodule F2 (TensorSpace p q r)) (f g : TensorSpace p q r → ℝ) :
    Probability.avg (fun x => f x * tensorSubmoduleProjection H g x) =
      ∑ d : H, tensorFourierCoeff f d.1 * tensorFourierCoeff g d.1 := by
  unfold tensorSubmoduleProjection
  simp_rw [Finset.mul_sum]
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [show (fun x => f x * (tensorFourierCoeff g d.1 * tensorCharacter d.1 x)) =
      (fun x => tensorFourierCoeff g d.1 * (f x * tensorCharacter d.1 x)) by
    funext x
    ring]
  rw [Probability.avg_mul_left, ← tensorFourierCoeff_eq_avg_mul_character, mul_comm]

/-- Orthogonality restricts the actual Fourier coefficients to the chosen subspace. -/
theorem tensorFourierCoeff_tensorSubmoduleProjection {p q r : ℕ}
    (H : Submodule F2 (TensorSpace p q r)) (f : TensorSpace p q r → ℝ)
    (A : TensorSpace p q r) :
    tensorFourierCoeff (tensorSubmoduleProjection H f) A =
      if A ∈ H then tensorFourierCoeff f A else 0 := by
  have hchar (B : TensorSpace p q r) :
      tensorFourierCoeff (tensorCharacter B) A = if B = A then 1 else 0 := by
    unfold tensorFourierCoeff tensorCharacter
    simp [matrixFourierCoeff_character]
  unfold tensorSubmoduleProjection
  rw [tensorFourierCoeff_sum]
  simp_rw [tensorFourierCoeff_const_mul, hchar]
  by_cases hA : A ∈ H
  · rw [ite_eq_left hA, Finset.sum_eq_single (⟨A, hA⟩ : H)]
    · simp
    · intro d _ hd
      have hdA : d.1 ≠ A := fun h => hd (Subtype.ext h)
      simp [hdA]
    · simp
  · rw [ite_eq_right hA]
    apply Finset.sum_eq_zero
    intro d _
    have hdA : d.1 ≠ A := by
      intro h
      exact hA (h ▸ d.property)
    simp [hdA]

/-- Nested complete conditioning does not change the smaller projection. -/
theorem tensorSubmoduleProjection_nested {p q r : ℕ}
    (H D : Submodule F2 (TensorSpace p q r)) (hHD : H ≤ D)
    (f : TensorSpace p q r → ℝ) (x : TensorSpace p q r) :
    tensorSubmoduleProjection H (tensorSubmoduleProjection D f) x =
      tensorSubmoduleProjection H f x := by
  change (∑ d : H, tensorFourierCoeff (tensorSubmoduleProjection D f) d.1 *
    tensorCharacter d.1 x) = ∑ d : H, tensorFourierCoeff f d.1 * tensorCharacter d.1 x
  apply Finset.sum_congr rfl
  intro d _
  rw [tensorFourierCoeff_tensorSubmoduleProjection, ite_eq_left (hHD d.property)]

/-- Two complete projections correlate exactly on their frequency intersection. -/
theorem tensorSubmoduleProjection_inner {p q r : ℕ}
    (S T : Submodule F2 (TensorSpace p q r)) (f : TensorSpace p q r → ℝ) :
    Probability.avg (fun x => tensorSubmoduleProjection S f x *
      tensorSubmoduleProjection T f x) =
      ∑ d : ↥(S ⊓ T), tensorFourierCoeff f d.1 ^ 2 := by
  rw [tensorSubmoduleProjection_correlation]
  simp_rw [tensorFourierCoeff_tensorSubmoduleProjection, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun d hd =>
    (⟨d.1, (Finset.mem_filter.mp hd).2, d.property⟩ : ↥(S ⊓ T)))
  · intro d hd
    exact Finset.mem_univ _
  · intro d hd e he h
    exact Subtype.ext (congrArg (fun z : ↥(S ⊓ T) => z.1) h)
  · intro d _
    refine ⟨⟨d.1, d.property.2⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.property.1⟩
    · rfl
  · intro d hd
    exact (pow_two _).symm

end Grassmann.BilinearForms
