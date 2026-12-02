import Gaussian.Measure.Mean
import Probability.Average.Basic

/-!
# Complex-valued Gaussian expectation

`gaussianMeanC n f` is the expectation of `f : (Fin n → ℝ) → ℂ` under the standard Gaussian
`γⁿ`, the complex counterpart of the real-valued `Gaussian.gaussianMean`. The file proves its
basic linearity properties and invariance under relabelling coordinates
(`integral_gaussianPi_comp_equiv_complex`). It also defines the uniform average `avgC` of a
complex-valued function on a finite type, and shows that iterated averages are the average over
the product (`avg_avg_eq_avg_prod_complex`).
-/

namespace Gaussian

open _root_.MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

/-- The Gaussian mean `∫ f dγⁿ` of a complex-valued function `f` on `ℝⁿ`. -/
noncomputable def gaussianMeanC (n : ℕ) (f : (Fin n → ℝ) → ℂ) : ℂ :=
  ∫ x : Fin n → ℝ, f x ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1))

/-- Uniform average of a complex-valued function over a finite type. -/
noncomputable def avgC {α : Type*} [Fintype α] (f : α → ℂ) : ℂ := by
  classical
  exact (Finset.univ.sum f) / (Fintype.card α : ℂ)

lemma gaussianMeanC_eq_of_pointwise
    {n : ℕ} {f g : (Fin n → ℝ) → ℂ}
    (hfg : ∀ x, f x = g x) :
    gaussianMeanC n f = gaussianMeanC n g := by
  unfold gaussianMeanC
  simp [hfg]

lemma gaussianMeanC_ofReal
    {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    gaussianMeanC n (fun x => (f x : ℂ)) = (Gaussian.gaussianMean n f : ℂ) := by
  unfold gaussianMeanC Gaussian.gaussianMean _root_.gaussianMean
  simpa using
    (integral_complex_ofReal
      (μ := Measure.pi (fun _ : Fin n => gaussianReal 0 1))
      (f := f))

lemma gaussianMeanC_eq_of_pointwise_ae
    {n : ℕ} {f g : (Fin n → ℝ) → ℂ}
    (hfg : ∀ᵐ x ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)), f x = g x) :
    gaussianMeanC n f = gaussianMeanC n g := by
  unfold gaussianMeanC
  exact integral_congr_ae hfg

/-- The product Gaussian measure is invariant under relabelling coordinates: for a bijection
`e : ι' ≃ ι`, integrating `F` composed with the relabelling against `γ^{ι'}` gives the integral
of `F` against `γ^ι`. -/
theorem integral_gaussianPi_comp_equiv_complex
    {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι)
    (F : (ι → ℝ) → ℂ) :
    ∫ z : (ι' → ℝ), F (fun i => z (e.symm i)) ∂(Measure.pi (fun _ : ι' => gaussianReal 0 1))
      =
    ∫ y : (ι → ℝ), F y ∂(Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
  let μ' : Measure (ι' → ℝ) := Measure.pi (fun _ : ι' => gaussianReal 0 1)
  let μ : Measure (ι → ℝ) := Measure.pi (fun _ : ι => gaussianReal 0 1)
  let em : (ι' → ℝ) ≃ᵐ (ι → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e
  have hmp : MeasurePreserving em μ' μ := by
    simpa [μ', μ, em] using
      (MeasureTheory.measurePreserving_piCongrLeft
        (μ := fun _ : ι => gaussianReal 0 1) (α := fun _ : ι => ℝ) e)
  have hem :
      (fun z : ι' → ℝ => F (fun i => z (e.symm i))) = fun z => F (em z) := by
    funext z
    congr 1
    funext i
    simp [em, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  simpa [μ', μ, hem] using
    (hmp.integral_comp' (g := F))

lemma gaussianMeanC_const
    {n : ℕ} (c : ℂ) :
    gaussianMeanC n (fun _ => c) = c := by
  unfold gaussianMeanC
  simp

lemma gaussianMeanC_const_mul
    {n : ℕ} (c : ℂ) (f : (Fin n → ℝ) → ℂ) :
    gaussianMeanC n (fun x => c * f x) = c * gaussianMeanC n f := by
  unfold gaussianMeanC
  simpa using (integral_const_mul c f)

lemma gaussianMeanC_mul_const
    {n : ℕ} (c : ℂ) (f : (Fin n → ℝ) → ℂ) :
    gaussianMeanC n (fun x => f x * c) = gaussianMeanC n f * c := by
  unfold gaussianMeanC
  simpa using (integral_mul_const c f)

lemma gaussianMeanC_neg
    {n : ℕ} (f : (Fin n → ℝ) → ℂ) :
    gaussianMeanC n (fun x => -f x) = -gaussianMeanC n f := by
  unfold gaussianMeanC
  simpa using (integral_neg f)

lemma avgC_eq_of_const
    {α : Type*} [Fintype α] {f g : α → ℂ}
    (hfg : ∀ a, f a = g a) :
    avgC f = avgC g := by
  classical
  simp [avgC, hfg]

lemma avgC_eq_of_const_ae
    {α : Type*} [Fintype α] {f g : α → ℂ}
    (hfg : ∀ a, f a = g a) :
    avgC f = avgC g := by
  exact avgC_eq_of_const hfg

lemma avgC_mul_left
    {α : Type*} [Fintype α] (c : ℂ) (f : α → ℂ) :
    avgC (fun x => c * f x) = c * avgC f := by
  classical
  unfold avgC
  rw [div_eq_mul_inv, div_eq_mul_inv, ← Finset.mul_sum]
  ring

lemma avgC_neg
    {α : Type*} [Fintype α] (f : α → ℂ) :
    avgC (fun x => -f x) = -avgC f := by
  classical
  unfold avgC
  rw [div_eq_mul_inv, div_eq_mul_inv, Finset.sum_neg_distrib]
  ring

/-- Averaging over `α` and then over `β` is averaging over `α × β`. -/
lemma avg_avg_eq_avg_prod_complex
    {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℂ) :
    avgC (fun a => avgC (f a)) =
      avgC (fun p : α × β => f p.1 p.2) := by
  classical
  by_cases hα : Nonempty α
  · let := hα
    by_cases hβ : Nonempty β
    · let := hβ
      unfold avgC
      simp only [Fintype.card_prod]
      rw [Fintype.sum_prod_type]
      have hsumDiv :
          (∑ a : α, (∑ b : β, f a b) / (Fintype.card β : ℂ))
            =
          (∑ a : α, ∑ b : β, f a b) / (Fintype.card β : ℂ) := by
        simpa using
          (Finset.sum_div (s := (Finset.univ : Finset α))
            (f := fun a : α => ∑ b : β, f a b) (a := (Fintype.card β : ℂ))).symm
      rw [hsumDiv]
      simp [div_div]
      ring
    · have : IsEmpty β := not_nonempty_iff.mp hβ
      simp [avgC]
  · have : IsEmpty α := not_nonempty_iff.mp hα
    simp [avgC]

end

end Gaussian
