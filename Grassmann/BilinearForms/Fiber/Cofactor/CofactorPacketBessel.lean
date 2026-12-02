import Probability.Average.IndicatorHolder
import Grassmann.BilinearForms.Fiber.Fourier.TensorConditionalCosets
import Grassmann.BilinearForms.Fiber.Filter.TensorFilterKernel

/-! HR3.22a: affine conditional Bessel and the actual soft-filter square. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean Classical
open scoped BigOperators

/-- Complete affine packets are unchanged when their representative moves
inside the same frequency coset. -/
theorem tensorFrequencyCosetComponent_add_mem {p q r : ℕ}
    (H : Submodule F2 (TensorSpace p q r)) (g : TensorSpace p q r → ℝ)
    (A x : TensorSpace p q r) (h : H) :
    tensorFrequencyCosetComponent H g (A + h.val) x =
      tensorFrequencyCosetComponent H g A x := by
  unfold tensorFrequencyCosetComponent
  have he := Equiv.sum_comp (Equiv.addLeft h) (fun k : H =>
    tensorFourierCoeff g (A + k.val) * tensorCharacter (A + k.val) x)
  simp only [Equiv.coe_addLeft, Submodule.coe_add, ← add_assoc] at he
  exact he

/-- Distinct full affine packets satisfy conditional Bessel at every point,
with no loss in the number of ambient frequencies or coset representatives. -/
theorem tensorFrequencyCosetComponent_bessel {p q r : ℕ} {I : Type*} [Fintype I]
    (H : Submodule F2 (TensorSpace p q r)) (g : TensorSpace p q r → ℝ)
    (rep : I → TensorSpace p q r)
    (hsep : ∀ i j, i ≠ j → rep i + rep j ∉ H) (x : TensorSpace p q r) :
    (∑ i : I, tensorFrequencyCosetComponent H g (rep i) x ^ 2) ≤
      tensorSubmoduleProjection H (fun y => g y ^ 2) x := by
  let encode (ih : I × H) := rep ih.1 + ih.2.val
  have hinj : Function.Injective encode := by
    rintro ⟨i,h⟩ ⟨j,k⟩ he
    have hi : i = j := by
      by_contra hn
      have hh : H.mkQ h.val = 0 := (Submodule.Quotient.mk_eq_zero H).mpr h.property
      have hk : H.mkQ k.val = 0 := (Submodule.Quotient.mk_eq_zero H).mpr k.property
      have heq := congrArg H.mkQ he
      change H.mkQ (rep i + h.val) = H.mkQ (rep j + k.val) at heq
      simp only [map_add, hh, hk, add_zero] at heq
      have hm := (Submodule.Quotient.eq H).mp heq
      have hneg : -rep j = rep j := by
        ext l m n
        exact CharTwo.neg_eq _
      rw [sub_eq_add_neg, hneg] at hm
      exact hsep i j hn hm
    subst j
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact add_left_cancel he
  have hsum : (∑ ih : I × H,
      tensorFrequencyCosetComponent H g (encode ih) x ^ 2) ≤
      ∑ A : TensorSpace p q r, tensorFrequencyCosetComponent H g A x ^ 2 := by
    apply Finset.sum_le_sum_of_injOn encode hinj.injOn (Finset.subset_univ _) _ _
    · intro ih _
      exact le_rfl
    · intro A _ _
      exact sq_nonneg _
  rw [Fintype.sum_prod_type] at hsum
  simp only [encode, tensorFrequencyCosetComponent_add_mem, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum
  rw [tensorSubmoduleProjection_sq_eq_sum_coset_sq]
  have hcard : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  rw [one_div_mul_eq_div]
  exact (le_div_iff₀ hcard).mpr (by rw [mul_comm]; exact hsum)

/-- The constructed three-flattening signed kernel controls the conditional
square of the actual softened indicator. -/
theorem softTensorProjection_conditional_sq_le {p q r : ℕ}
    (H : Submodule F2 (TensorSpace p q r)) (S : TensorSpace p q r → Bool)
    (Delta : ℝ) (hDelta : ∀ x, tensorSubmoduleProjection H (Probability.boolIndicator S) x ≤ Delta)
    (x : TensorSpace p q r) :
    tensorSubmoduleProjection H
      (fun y => softTensorProjection Finset.univ (Probability.boolIndicator S) y ^ 2) x ≤
      (4590 : ℝ)^6 * Delta := by
  have hf (y : TensorSpace p q r) : 0 ≤ Probability.boolIndicator S y ∧ Probability.boolIndicator S y ≤ 1 := by
    unfold Probability.boolIndicator
    cases S y <;> norm_num
  have h := tensorSignedTranslate_conditional_sq_le
    (tensorFilteredProjectionWeight (⊤ : Submodule F2 (TensorSpace p q r)))
    tensorFilteredProjectionShift (Probability.boolIndicator S) hf H Delta hDelta x
  simp only [tensorSignedTranslate_filteredProjection_eq_softTensorProjection,
    Submodule.mem_top, Finset.filter_true, sum_abs_tensorFilteredProjectionWeight] at h
  convert h using 1
  norm_num

end Grassmann.BilinearForms
