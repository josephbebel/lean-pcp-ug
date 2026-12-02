import Grassmann.BilinearForms.Fiber.Fourier.TensorFourierProduct
import Grassmann.BilinearForms.Fiber.Fourier.TensorProjectionEnergy

/-! Conditional Parseval into complete affine frequency-coset components. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean Classical
open scoped BigOperators

/-- The full affine H-packet of the original signed Fourier coefficients. -/
def tensorFrequencyCosetComponent {p q r : ℕ}
    (H : Submodule F2 (TensorSpace p q r)) (f : TensorSpace p q r → ℝ)
    (A x : TensorSpace p q r) : ℝ :=
  ∑ h : H, tensorFourierCoeff f (A + h.val) * tensorCharacter (A + h.val) x

/-- Conditional Parseval for two actual functions. Every affine coset appears
exactly card(H) times in the ambient frequency sum. -/
theorem tensorSubmoduleProjection_mul_eq_sum_cosets {p q r : ℕ}
    (H : Submodule F2 (TensorSpace p q r)) (f g : TensorSpace p q r → ℝ)
    (x : TensorSpace p q r) :
    tensorSubmoduleProjection H (fun y => f y * g y) x =
      (1 / (Fintype.card H : ℝ)) * ∑ A : TensorSpace p q r,
        tensorFrequencyCosetComponent H f A x * tensorFrequencyCosetComponent H g A x := by
  let F (A : TensorSpace p q r) := tensorFourierCoeff f A * tensorCharacter A x
  let G (A : TensorSpace p q r) := tensorFourierCoeff g A * tensorCharacter A x
  have hshift (h k : H) :
      (∑ A : TensorSpace p q r, F (A + h.val) * G (A + k.val)) =
        ∑ A : TensorSpace p q r, F A * G (A + (h + k).val) := by
    have hh : h.val + h.val = 0 := by ext i j l; exact f2_add_self _
    have he (A : TensorSpace p q r) : A + h.val + (h.val + k.val) = A + k.val := by
      rw [add_assoc A h.val, ← add_assoc h.val h.val k.val, hh, zero_add]
    have ht := Equiv.sum_comp (Equiv.addRight h.val)
      (fun A : TensorSpace p q r => F A * G (A + (h.val + k.val)))
    simp only [Equiv.coe_addRight, he] at ht
    exact ht
  have hnormalize : (∑ A : TensorSpace p q r,
      tensorFrequencyCosetComponent H f A x * tensorFrequencyCosetComponent H g A x) =
      (Fintype.card H : ℝ) * ∑ d : H, ∑ A : TensorSpace p q r, F A * G (A + d.val) := by
    change (∑ A : TensorSpace p q r, (∑ h : H, F (A + h.val)) * (∑ k : H, G (A + k.val))) = _
    simp_rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      enter [2, h]
      rw [Finset.sum_comm]
    simp_rw [hshift]
    have hcoset (h : H) :
        (∑ k : H, ∑ A : TensorSpace p q r, F A * G (A + (h + k).val)) =
          ∑ d : H, ∑ A : TensorSpace p q r, F A * G (A + d.val) := by
      exact Equiv.sum_comp (Equiv.addLeft h)
        (fun d : H => ∑ A : TensorSpace p q r, F A * G (A + d.val))
    simp_rw [hcoset]
    simp
  have hcoeff (d : H) : (∑ A : TensorSpace p q r, F A * G (A + d.val)) =
      tensorFourierCoeff (fun y => f y * g y) d.val * tensorCharacter d.val x := by
    rw [tensorFourierCoeff_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro A _
    dsimp [F, G]
    rw [tensorCharacter_add_frequency]
    have hc : tensorCharacter A x ^ 2 = 1 := by simp [tensorCharacter]
    calc
      _ = (tensorFourierCoeff f A * tensorFourierCoeff g (A + d.val) *
          tensorCharacter d.val x) * tensorCharacter A x ^ 2 := by ring
      _ = _ := by rw [hc, mul_one]
  rw [hnormalize]
  simp_rw [hcoeff]
  have hcard : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := H)
  change tensorSubmoduleProjection H (fun y => f y * g y) x =
    (1 / (Fintype.card H : ℝ)) * ((Fintype.card H : ℝ) *
      tensorSubmoduleProjection H (fun y => f y * g y) x)
  field_simp

/-- The conditional second moment is a sum of nonnegative full-coset squares. -/
theorem tensorSubmoduleProjection_sq_eq_sum_coset_sq {p q r : ℕ}
    (H : Submodule F2 (TensorSpace p q r)) (f : TensorSpace p q r → ℝ)
    (x : TensorSpace p q r) :
    tensorSubmoduleProjection H (fun y => f y ^ 2) x =
      (1 / (Fintype.card H : ℝ)) * ∑ A : TensorSpace p q r,
        tensorFrequencyCosetComponent H f A x ^ 2 := by
  simp only [pow_two]
  exact tensorSubmoduleProjection_mul_eq_sum_cosets H f f x

end Grassmann.BilinearForms
