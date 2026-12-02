import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Finite Cauchy–Schwarz bounds for geometric means
-/

namespace ForMathlib

theorem sum_sqrt_product_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (∑ i ∈ s, Real.sqrt (f i * g i)) ≤
      Real.sqrt ((∑ i ∈ s, f i) * (∑ i ∈ s, g i)) := by
  rw [Real.sqrt_mul (Finset.sum_nonneg fun i _ => hf i)]
  simp_rw [Real.sqrt_mul (hf _)]
  exact Real.sum_sqrt_mul_sqrt_le s hf hg

/-- Cauchy–Schwarz over a family of finite sets of indices. -/
theorem sum_sum_sqrt_product_le {ι : Type*} {κ : ι → Type*}
    (s : Finset ι) (t : ∀ i, Finset (κ i))
    (f g : ∀ i, κ i → ℝ) (hf : ∀ i j, 0 ≤ f i j) (hg : ∀ i j, 0 ≤ g i j) :
    (∑ i ∈ s, ∑ j ∈ t i, Real.sqrt (f i j * g i j)) ≤
      Real.sqrt ((∑ i ∈ s, ∑ j ∈ t i, f i j) * (∑ i ∈ s, ∑ j ∈ t i, g i j)) := by
  simpa only [Finset.sum_sigma] using
    sum_sqrt_product_le (s.sigma t) (fun a => f a.1 a.2) (fun a => g a.1 a.2)
      (fun a => hf a.1 a.2) (fun a => hg a.1 a.2)

end ForMathlib
