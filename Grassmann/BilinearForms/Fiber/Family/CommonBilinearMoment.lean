import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Fourier.TensorProjectionEnergy

/-! Signed fourth-moment control for a complete common-bilinear family with
its two axes removed. The density premise concerns actual physical fibers. -/

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean
open Classical
open scoped BigOperators

/-- The genuine frequency projection onto `(U + V) \ (U union V)`. -/
def tensorMixedFamilyProjection {p q r : ℕ}
    (U V : Submodule F2 (TensorSpace p q r))
    (f : TensorSpace p q r → ℝ) (x : TensorSpace p q r) : ℝ :=
  ∑ A : TensorSpace p q r, if A ∈ U ⊔ V ∧ A ∉ U ∧ A ∉ V then
    tensorFourierCoeff f A * tensorCharacter A x else 0

/-- Signed axis removal is exact inclusion-exclusion of the four complete
frequency projections; no absolute value or fourth moment is enlarged. -/
theorem tensorMixedFamilyProjection_eq {p q r : ℕ}
    (U V : Submodule F2 (TensorSpace p q r))
    (f : TensorSpace p q r → ℝ) (x : TensorSpace p q r) :
    tensorMixedFamilyProjection U V f x =
      tensorSubmoduleProjection (U ⊔ V) f x - tensorSubmoduleProjection U f x -
        tensorSubmoduleProjection V f x + tensorSubmoduleProjection (U ⊓ V) f x := by
  have hsum (H : Submodule F2 (TensorSpace p q r)) :
      tensorSubmoduleProjection H f x = ∑ A : TensorSpace p q r,
        if A ∈ H then tensorFourierCoeff f A * tensorCharacter A x else 0 := by
    unfold tensorSubmoduleProjection
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun _ => by simp)
      (fun A => tensorFourierCoeff f A * tensorCharacter A x)).symm
  simp_rw [hsum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  unfold tensorMixedFamilyProjection
  apply Finset.sum_congr rfl
  intro A _
  by_cases hU : A ∈ U
  · have hUV : A ∈ U ⊔ V := Submodule.mem_sup_left hU
    by_cases hV : A ∈ V <;> simp [hU, hV, hUV]
  · by_cases hV : A ∈ V
    · have hUV : A ∈ U ⊔ V := Submodule.mem_sup_right hV
      simp [hU, hV, hUV]
    · by_cases hUV : A ∈ U ⊔ V <;> simp [hU, hV, hUV]

/-- Parseval retains exactly the energy of the actual removed-axis window. -/
theorem tensorMixedFamilyProjection_second_moment {p q r : ℕ}
    (U V : Submodule F2 (TensorSpace p q r)) (f : TensorSpace p q r → ℝ) :
    Probability.avg (fun x => tensorMixedFamilyProjection U V f x ^ 2) =
      ∑ A : TensorSpace p q r, if A ∈ U ⊔ V ∧ A ∉ U ∧ A ∉ V then
        tensorFourierCoeff f A ^ 2 else 0 := by
  have hc (A : TensorSpace p q r) :
      tensorFourierCoeff (tensorMixedFamilyProjection U V f) A =
        if A ∈ U ⊔ V ∧ A ∉ U ∧ A ∉ V then tensorFourierCoeff f A else 0 := by
    rw [tensorFourierCoeff_eq_avg_mul_character]
    simp_rw [tensorMixedFamilyProjection_eq, add_mul, sub_mul]
    rw [Probability.avg_add, Probability.avg_sub, Probability.avg_sub]
    simp_rw [← tensorFourierCoeff_eq_avg_mul_character,
      tensorFourierCoeff_tensorSubmoduleProjection]
    by_cases hU : A ∈ U
    · have hUV : A ∈ U ⊔ V := Submodule.mem_sup_left hU
      by_cases hV : A ∈ V <;> simp [hU, hV, hUV]
    · by_cases hV : A ∈ V
      · have hUV : A ∈ U ⊔ V := Submodule.mem_sup_right hV
        simp [hU, hV, hUV]
      · by_cases hUV : A ∈ U ⊔ V <;> simp [hU, hV, hUV]
  rw [tensorFourier_parseval]
  simp_rw [hc]
  apply Finset.sum_congr rfl
  intro A _
  split <;> simp

/-- The signed complete common-family quartic is bounded by its own energy
times the square of an actual containing-anchor fiber-density bound.
For fixed bilinear factors take `U=P tensor span(B)`, `V=Q tensor span(C)`.
No independence or restriction on the intersection is needed. -/
theorem tensorMixedFamilyProjection_fourth_moment_le {p q r : ℕ}
    (U V D : Submodule F2 (TensorSpace p q r)) (hU : U ≤ D) (hV : V ≤ D)
    (f : TensorSpace p q r → ℝ) (hf : ∀ x, 0 ≤ f x) (Delta : ℝ)
    (hdensity : ∀ x, tensorFiberDensity D f x ≤ Delta) :
    Probability.avg (fun x => tensorMixedFamilyProjection U V f x ^ 4) ≤
      4 * Delta ^ 2 *
        ∑ A : TensorSpace p q r, if A ∈ U ⊔ V ∧ A ∉ U ∧ A ∉ V then
          tensorFourierCoeff f A ^ 2 else 0 := by
  have hcap (H : Submodule F2 (TensorSpace p q r)) (hHD : H ≤ D)
      (x : TensorSpace p q r) : tensorSubmoduleProjection H f x ≤ Delta := by
    rw [← tensorSubmoduleProjection_nested H D hHD]
    apply tensorSubmoduleProjection_le_const
    intro y
    rw [tensorSubmoduleProjection_eq_fiberDensity]
    exact hdensity y
  have hpoint (x : TensorSpace p q r) :
      tensorMixedFamilyProjection U V f x ^ 4 ≤
        (4 * Delta ^ 2) * tensorMixedFamilyProjection U V f x ^ 2 := by
    have hp := tensorSubmoduleProjection_nonneg (U ⊔ V) f hf x
    have hq := tensorSubmoduleProjection_nonneg U f hf x
    have hr := tensorSubmoduleProjection_nonneg V f hf x
    have hs := tensorSubmoduleProjection_nonneg (U ⊓ V) f hf x
    have hp' := hcap (U ⊔ V) (sup_le hU hV) x
    have hq' := hcap U hU x
    have hr' := hcap V hV x
    have hs' := hcap (U ⊓ V) (inf_le_left.trans hU) x
    have habs : |tensorMixedFamilyProjection U V f x| ≤ 2 * Delta := by
      rw [tensorMixedFamilyProjection_eq]
      apply abs_le.mpr
      constructor <;> linarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    have hmul := mul_le_mul_of_nonneg_right hsq
      (sq_nonneg (tensorMixedFamilyProjection U V f x))
    nlinarith only [hmul]
  calc
    _ ≤ Probability.avg (fun x => (4 * Delta ^ 2) *
        tensorMixedFamilyProjection U V f x ^ 2) := Probability.avg_le_avg hpoint
    _ = _ := by rw [Probability.avg_mul_left, tensorMixedFamilyProjection_second_moment]

end Grassmann.BilinearForms
