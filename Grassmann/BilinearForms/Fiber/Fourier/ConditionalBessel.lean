import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Fourier.TensorFourierProduct
import Grassmann.BilinearForms.Fiber.Fourier.TensorProjectionEnergy

/-! Fiberwise conditional Bessel for actual complete Fourier projections. -/

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean Classical
open scoped BigOperators

/-- Complete projection preserves addition of actual functions. -/
theorem tensorSubmoduleProjection_add {p q r : ℕ}
    (R : Submodule F2 (TensorSpace p q r)) (f g : TensorSpace p q r → ℝ) (x) :
    tensorSubmoduleProjection R (fun y => f y + g y) x =
      tensorSubmoduleProjection R f x + tensorSubmoduleProjection R g x := by
  simp only [tensorSubmoduleProjection_eq_kernel_avg, add_mul, Probability.avg_add, mul_add]

/-- Complete projection preserves subtraction of actual functions. -/
theorem tensorSubmoduleProjection_sub {p q r : ℕ}
    (R : Submodule F2 (TensorSpace p q r)) (f g : TensorSpace p q r → ℝ) (x) :
    tensorSubmoduleProjection R (fun y => f y - g y) x =
      tensorSubmoduleProjection R f x - tensorSubmoduleProjection R g x := by
  simp only [tensorSubmoduleProjection_eq_kernel_avg, sub_mul, Probability.avg_sub, mul_sub]

/-- Conditional projection commutes with the full finite family sum. -/
theorem tensorSubmoduleProjection_sum {p q r : ℕ} {I : Type*} [Fintype I]
    (R : Submodule F2 (TensorSpace p q r)) (f : I → TensorSpace p q r → ℝ) (x) :
    tensorSubmoduleProjection R (fun y => ∑ i, f i y) x =
      ∑ i, tensorSubmoduleProjection R (f i) x := by
  simp only [tensorSubmoduleProjection_eq_kernel_avg, Finset.sum_mul,
    Probability.avg_sum_comm, Finset.mul_sum]

/-- Conditioning on two frequency subspaces restricts to their intersection. -/
theorem tensorSubmoduleProjection_inter {p q r : ℕ}
    (R S : Submodule F2 (TensorSpace p q r)) (f : TensorSpace p q r → ℝ) (x) :
    tensorSubmoduleProjection R (tensorSubmoduleProjection S f) x =
      tensorSubmoduleProjection (R ⊓ S) f x := by
  rw [tensorFourier_inversion (tensorSubmoduleProjection R _),
    tensorFourier_inversion (tensorSubmoduleProjection (R ⊓ S) _)]
  apply Finset.sum_congr rfl
  intro A _
  simp only [tensorFourierCoeff_tensorSubmoduleProjection, Submodule.mem_inf]
  by_cases hR : A ∈ R <;> by_cases hS : A ∈ S <;> simp [hR, hS]

/-- Self-adjointness survives conditioning on any smaller subspace. -/
theorem tensorSubmoduleProjection_conditional_product {p q r : ℕ}
    (R S : Submodule F2 (TensorSpace p q r)) (hRS : R ≤ S)
    (f g : TensorSpace p q r → ℝ) (x) :
    tensorSubmoduleProjection R (fun y => tensorSubmoduleProjection S f y * g y) x =
      tensorSubmoduleProjection R (fun y =>
        tensorSubmoduleProjection S f y * tensorSubmoduleProjection S g y) x := by
  change (∑ d : R, tensorFourierCoeff (fun y => tensorSubmoduleProjection S f y * g y) d.1 * tensorCharacter d.1 x) =
    ∑ d : R, tensorFourierCoeff (fun y => tensorSubmoduleProjection S f y * tensorSubmoduleProjection S g y) d.1 * tensorCharacter d.1 x
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  rw [tensorFourierCoeff_mul, tensorFourierCoeff_mul]
  apply Finset.sum_congr rfl
  intro A _
  simp only [tensorFourierCoeff_tensorSubmoduleProjection]
  by_cases hA : A ∈ S
  · have hAd : A + d.1 ∈ S := S.add_mem hA (hRS d.property)
    simp [hA, hAd]
  · simp [hA]

/-- Conditional expectation pulls out an actually projected factor. -/
theorem tensorSubmoduleProjection_pullout {p q r : ℕ}
    (R : Submodule F2 (TensorSpace p q r)) (f g : TensorSpace p q r → ℝ) (x) :
    tensorSubmoduleProjection R (fun y => tensorSubmoduleProjection R f y * g y) x =
      tensorSubmoduleProjection R f x * tensorSubmoduleProjection R g x := by
  rw [tensorSubmoduleProjection_conditional_product R R le_rfl]
  let h := fun y => tensorSubmoduleProjection R f y * tensorSubmoduleProjection R g y
  change tensorSubmoduleProjection R h x = h x
  rw [tensorFourier_inversion (tensorSubmoduleProjection R h), tensorFourier_inversion h]
  apply Finset.sum_congr rfl
  intro A _
  rw [tensorFourierCoeff_tensorSubmoduleProjection]
  by_cases hA : A ∈ R
  · simp [hA]
  · have hz : tensorFourierCoeff h A = 0 := by
      dsimp [h]
      rw [tensorFourierCoeff_mul]
      apply Finset.sum_eq_zero
      intro B _
      simp only [tensorFourierCoeff_tensorSubmoduleProjection]
      by_cases hB : B ∈ R
      · have hBA : B + A ∉ R := by
          intro hBA
          apply hA
          have h := R.sub_mem hBA hB
          rwa [add_sub_cancel_left] at h
        simp [hB, hBA]
      · simp [hB]
    simp [hA, hz]

/-- The exact conditional Bessel inequality, at each physical fiber. -/
theorem tensorSubmoduleProjection_conditional_bessel {p q r : ℕ} {I : Type*} [Fintype I]
    (R : Submodule F2 (TensorSpace p q r)) (S : I → Submodule F2 (TensorSpace p q r))
    (hRS : ∀ i, R ≤ S i) (hinter : ∀ i j, i ≠ j → S i ⊓ S j = R)
    (g : TensorSpace p q r → ℝ) (x : TensorSpace p q r) :
    ∑ i, tensorSubmoduleProjection R (fun y =>
      (tensorSubmoduleProjection (S i) g y - tensorSubmoduleProjection R g y)^2) x ≤
      tensorSubmoduleProjection R (fun y => g y^2) x - (tensorSubmoduleProjection R g x)^2 := by
  let h (i : I) (y : TensorSpace p q r) :=
    tensorSubmoduleProjection (S i) g y - tensorSubmoduleProjection R g y
  let t (y : TensorSpace p q r) := g y - tensorSubmoduleProjection R g y
  have hzero (T : Submodule F2 (TensorSpace p q r)) (y) :
      tensorSubmoduleProjection T (fun _ => 0) y = 0 := by
    simp [tensorSubmoduleProjection, tensorFourierCoeff_eq_avg_mul_character, Probability.avg]
  have hbase (i : I) (y) :
      tensorSubmoduleProjection (S i) (tensorSubmoduleProjection R g) y =
        tensorSubmoduleProjection R g y := by
    rw [tensorSubmoduleProjection_inter, inf_eq_right.mpr (hRS i)]
  have hmean (i : I) (y) : tensorSubmoduleProjection R (h i) y = 0 := by
    dsimp [h]
    rw [tensorSubmoduleProjection_sub, tensorSubmoduleProjection_nested R (S i) (hRS i),
      tensorSubmoduleProjection_nested R R le_rfl]
    exact sub_self _
  have hfixed (i : I) (y) : tensorSubmoduleProjection (S i) (h i) y = h i y := by
    dsimp [h]
    rw [tensorSubmoduleProjection_sub, tensorSubmoduleProjection_nested (S i) (S i) le_rfl,
      hbase]
  have hcross (i j : I) (hij : i ≠ j) (y) :
      tensorSubmoduleProjection (S i) (h j) y = 0 := by
    dsimp [h]
    rw [tensorSubmoduleProjection_sub, tensorSubmoduleProjection_inter, hinter i j hij,
      hbase]
    exact sub_self _
  have hbaseline (i : I) :
      tensorSubmoduleProjection R (fun y => h i y * tensorSubmoduleProjection R g y) x = 0 := by
    simp_rw [mul_comm (h i _) (tensorSubmoduleProjection R g _)]
    rw [tensorSubmoduleProjection_pullout, hmean, mul_zero]
  have hcorr (i : I) :
      tensorSubmoduleProjection R (fun y => h i y * t y) x =
        tensorSubmoduleProjection R (fun y => h i y ^ 2) x := by
    have hc := tensorSubmoduleProjection_conditional_product R (S i) (hRS i) (h i) g x
    simp_rw [hfixed] at hc
    have hdecomp (y) : tensorSubmoduleProjection (S i) g y =
        h i y + tensorSubmoduleProjection R g y := by dsimp [h]; ring
    simp_rw [hdecomp, mul_add] at hc
    rw [tensorSubmoduleProjection_add, hbaseline, add_zero] at hc
    dsimp [t]
    simp_rw [mul_sub]
    rw [tensorSubmoduleProjection_sub, hc, hbaseline, sub_zero]
    congr 1
    funext y
    ring
  have horth (i j : I) :
      tensorSubmoduleProjection R (fun y => h i y * h j y) x =
        if i = j then tensorSubmoduleProjection R (fun y => h i y ^ 2) x else 0 := by
    by_cases hij : i = j
    · subst j
      simp [pow_two]
    · rw [ite_eq_right hij]
      have hc := tensorSubmoduleProjection_conditional_product R (S i) (hRS i)
        (h i) (h j) x
      simp_rw [hfixed, hcross i j hij, mul_zero] at hc
      rw [hzero] at hc
      exact hc
  have ht : tensorSubmoduleProjection R (fun y => t y ^ 2) x =
      tensorSubmoduleProjection R (fun y => g y ^ 2) x -
        (tensorSubmoduleProjection R g x) ^ 2 := by
    have heq : (fun y => t y ^ 2) = (fun y => g y ^ 2 -
        tensorSubmoduleProjection R g y * g y -
        tensorSubmoduleProjection R g y * g y +
        tensorSubmoduleProjection R g y * tensorSubmoduleProjection R g y) := by
      funext y
      dsimp [t]
      ring
    rw [heq, tensorSubmoduleProjection_add, tensorSubmoduleProjection_sub,
      tensorSubmoduleProjection_sub]
    simp only [tensorSubmoduleProjection_pullout, tensorSubmoduleProjection_nested R R le_rfl]
    ring
  have hres := tensorSubmoduleProjection_nonneg R
    (fun y => (t y - ∑ i, h i y) ^ 2) (fun y => sq_nonneg _) x
  have heq : (fun y => (t y - ∑ i, h i y) ^ 2) =
      (fun y => t y ^ 2 - (∑ i, h i y * t y) - (∑ i, h i y * t y) +
        ∑ i, ∑ j, h i y * h j y) := by
    funext y
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [heq, tensorSubmoduleProjection_add, tensorSubmoduleProjection_sub,
    tensorSubmoduleProjection_sub] at hres
  simp only [tensorSubmoduleProjection_sum, hcorr, horth, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ht] at hres
  change (∑ i, tensorSubmoduleProjection R (fun y => h i y ^ 2) x) ≤ _
  linarith only [hres]

end Grassmann.BilinearForms
