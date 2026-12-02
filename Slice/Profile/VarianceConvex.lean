import Probability.Average.Basic
import Slice.Conditional.Mean
import Slice.Profile.Variance

/-!
# Convexity of the profile variance

The profile variance is a convex functional of the function.
-/

namespace Slice
open BigOperators Finset Probability.Finset

variable {n m : ℕ}

/--
Profile variance is a convex functional.

For any λ ∈ [0,1] and functions f, g:
  profileVariance(λ•f + (1-λ)•g) ≤ λ•profileVariance(f) + (1-λ)•profileVariance(g)

**Proof strategy:**
profileVariance is defined as ∑_{p < q} (α_p - α_q)² where α_i = conditionalExpectation f i.
Since conditionalExpectation is affine in f (it's an expectation), and x ↦ x² is convex,
profileVariance is convex.
-/
lemma profileVariance_convex (f g : Slice n m → ℝ) (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    profileVariance (fun S => lam * f S + (1 - lam) * g S) ≤
      lam * profileVariance f + (1 - lam) * profileVariance g := by
  unfold profileVariance

  -- First, show that conditionalExpectation is affine
  have h_affine : ∀ i, conditionalExpectation (fun S => lam * f S + (1 - lam) * g S) i =
                       lam * conditionalExpectation f i + (1 - lam) * conditionalExpectation g i := by
    intro i
    unfold conditionalExpectation Probability.avgOn
    split_ifs with h_empty
    · ring
    · field_simp [h_empty]
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

  -- Apply convexity of x²
  suffices ∑ p : Fin n, ∑ q : Fin n,
           (if p < q then (conditionalExpectation (fun S => lam * f S + (1 - lam) * g S) p -
                          conditionalExpectation (fun S => lam * f S + (1 - lam) * g S) q) ^ 2 else 0) ≤
           lam * ∑ p : Fin n, ∑ q : Fin n,
             (if p < q then (conditionalExpectation f p - conditionalExpectation f q) ^ 2 else 0) +
           (1 - lam) * ∑ p : Fin n, ∑ q : Fin n,
             (if p < q then (conditionalExpectation g p - conditionalExpectation g q) ^ 2 else 0) by
    exact this

  calc ∑ p : Fin n, ∑ q : Fin n,
           (if p < q then (conditionalExpectation (fun S => lam * f S + (1 - lam) * g S) p -
                          conditionalExpectation (fun S => lam * f S + (1 - lam) * g S) q) ^ 2 else 0)
      = ∑ p : Fin n, ∑ q : Fin n,
           (if p < q then (lam * conditionalExpectation f p + (1 - lam) * conditionalExpectation g p -
                          (lam * conditionalExpectation f q + (1 - lam) * conditionalExpectation g q)) ^ 2 else 0) := by
          congr 1
          ext p
          congr 1
          ext q
          by_cases hpq : p < q <;> simp [hpq, h_affine]
    _ = ∑ p : Fin n, ∑ q : Fin n,
           (if p < q then (lam * (conditionalExpectation f p - conditionalExpectation f q) +
                          (1 - lam) * (conditionalExpectation g p - conditionalExpectation g q)) ^ 2 else 0) := by
          congr 1
          ext p
          congr 1
          ext q
          by_cases hpq : p < q <;> simp [hpq]
          ring
    _ ≤ ∑ p : Fin n, ∑ q : Fin n,
           (if p < q then lam * (conditionalExpectation f p - conditionalExpectation f q) ^ 2 +
                          (1 - lam) * (conditionalExpectation g p - conditionalExpectation g q) ^ 2 else 0) := by
          apply Finset.sum_le_sum
          intro p _
          apply Finset.sum_le_sum
          intro q _
          by_cases hpq : p < q
          · simp [hpq]
            -- Apply convexity of x²
            have h_sq_convex : ∀ (x y : ℝ),
                (lam * x + (1 - lam) * y) ^ 2 ≤ lam * x ^ 2 + (1 - lam) * y ^ 2 := by
              intro x y
              have h_factor : lam * x ^ 2 + (1 - lam) * y ^ 2 -
                             (lam * x + (1 - lam) * y) ^ 2 =
                             lam * (1 - lam) * (x - y) ^ 2 := by ring
              have h_prod_nonneg : lam * (1 - lam) ≥ 0 := mul_nonneg hlam₀ (by linarith : 0 ≤ 1 - lam)
              have h_sq_nonneg : (x - y) ^ 2 ≥ 0 := sq_nonneg (x - y)
              calc (lam * x + (1 - lam) * y) ^ 2
                  = lam * x ^ 2 + (1 - lam) * y ^ 2 - lam * (1 - lam) * (x - y) ^ 2 := by linarith [h_factor]
                _ ≤ lam * x ^ 2 + (1 - lam) * y ^ 2 := by linarith [mul_nonneg h_prod_nonneg h_sq_nonneg]
            apply h_sq_convex
          · simp [hpq]
    _ = lam * ∑ p : Fin n, ∑ q : Fin n,
             (if p < q then (conditionalExpectation f p - conditionalExpectation f q) ^ 2 else 0) +
           (1 - lam) * ∑ p : Fin n, ∑ q : Fin n,
             (if p < q then (conditionalExpectation g p - conditionalExpectation g q) ^ 2 else 0) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          congr 1
          ext p
          congr 1
          ext q
          by_cases hpq : p < q
          · simp [hpq]
          · simp [hpq]
end Slice
