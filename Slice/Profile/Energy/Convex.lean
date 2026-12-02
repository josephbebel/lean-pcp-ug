import Probability.Average.Basic
import Slice.Walk

/-!
# Convexity of the energy

The Dirichlet energy `energy` of the Johnson walk on `Slice n m` is a convex function of `f`
(`energy_convex`).
-/

namespace Slice
open BigOperators Finset Probability.Finset

variable {n m : ℕ} [DecidableEq (Fin n)]


/--
The energy is convex: for `0 < m < n`, `λ ∈ [0, 1]` and functions `f, g`,
  `energy(λ f + (1-λ) g) ≤ λ energy(f) + (1-λ) energy(g)`.

The energy is a positive multiple of a sum of squared differences over transitions, and
`x ↦ x²` is convex.
-/
lemma energy_convex (hm : 0 < m) (hmn : m < n)
    (f g : Slice n m → ℝ) (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    energy (fun S => lam * f S + (1 - lam) * g S) ≤
      lam * energy f + (1 - lam) * energy g := by
  have h_denom_ne_zero : (2 : ℝ) * (Fintype.card (Slice n m) : ℝ) * (m * (n - m) : ℝ) ≠ 0 := by
    have h1 : (0 : ℝ) < 2 := by norm_num
    have h2 : (0 : ℝ) < Fintype.card (Slice n m) := by
      have : (0 : ℕ) < Fintype.card (Slice n m) := card_slice_pos (Nat.le_of_lt hmn)
      exact_mod_cast this
    have h3 : (0 : ℝ) < m * (n - m) := by
      apply mul_pos
      · exact_mod_cast hm
      · rw [sub_pos]; exact_mod_cast hmn
    linarith [mul_pos (mul_pos h1 h2) h3]

  rw [energy_eq_of_denom_ne_zero _ h_denom_ne_zero]
  rw [energy_eq_of_denom_ne_zero f h_denom_ne_zero]
  rw [energy_eq_of_denom_ne_zero g h_denom_ne_zero]

  have h_denom_pos : 0 < (2 : ℝ) * (Fintype.card (Slice n m) : ℝ) * (m * (n - m) : ℝ) := by
    have h1 : (0 : ℝ) < 2 := by norm_num
    have h2 : (0 : ℝ) < Fintype.card (Slice n m) := by
      have : (0 : ℕ) < Fintype.card (Slice n m) := card_slice_pos (Nat.le_of_lt hmn)
      exact_mod_cast this
    have h3 : (0 : ℝ) < m * (n - m) := by
      apply mul_pos
      · exact_mod_cast hm
      · rw [sub_pos]; exact_mod_cast hmn
    apply mul_pos (mul_pos h1 h2) h3

  suffices edgeSum (fun S => lam * f S + (1 - lam) * g S) ≤
           lam * edgeSum f + (1 - lam) * edgeSum g by
    calc edgeSum (fun S => lam * f S + (1 - lam) * g S) /
             ((2 : ℝ) * (Fintype.card (Slice n m) : ℝ) * (m * (n - m) : ℝ))
        ≤ (lam * edgeSum f + (1 - lam) * edgeSum g) /
             ((2 : ℝ) * (Fintype.card (Slice n m) : ℝ) * (m * (n - m) : ℝ)) := by
          apply div_le_div_of_nonneg_right this (le_of_lt h_denom_pos)
      _ = lam * (edgeSum f / ((2 : ℝ) * (Fintype.card (Slice n m) : ℝ) * (m * (n - m) : ℝ))) +
          (1 - lam) * (edgeSum g / ((2 : ℝ) * (Fintype.card (Slice n m) : ℝ) * (m * (n - m) : ℝ))) := by
          field_simp [ne_of_gt h_denom_pos]

  -- convexity of the edge sum, from convexity of `x ↦ x²`
  unfold edgeSum

  let diff_sq (h : Slice n m → ℝ) (S : Slice n m) (a b : Fin n) (hab : (a, b) ∈ transitions S) : ℝ :=
    (h S - h (step S a b hab)) ^ 2

  have h_linear : ∀ S a b (hab : (a, b) ∈ transitions S),
      diff_sq (fun S => lam * f S + (1 - lam) * g S) S a b hab =
      (lam * (f S - f (step S a b hab)) + (1 - lam) * (g S - g (step S a b hab))) ^ 2 := by
    intros S a b hab
    unfold diff_sq
    ring

  have h_sum_eq : ∑ S, ∑ ab ∈ (transitions S).attach,
        diff_sq (fun S => lam * f S + (1 - lam) * g S) S ab.1.1 ab.1.2
          (by simp [ab.2]) =
      ∑ S, ∑ ab ∈ (transitions S).attach,
        (lam * (f S - f (step S ab.1.1 ab.1.2 (by simp [ab.2]))) +
         (1 - lam) * (g S - g (step S ab.1.1 ab.1.2 (by simp [ab.2])))) ^ 2 := by
    congr 1; ext S; congr 1; ext ab
    exact h_linear S ab.1.1 ab.1.2 (by simp [ab.2])

  rw [h_sum_eq]

  -- convexity of `x ↦ x²`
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

  calc ∑ S, ∑ ab ∈ (transitions S).attach,
        (lam * (f S - f (step S ab.1.1 ab.1.2 (by simp [ab.2]))) +
         (1 - lam) * (g S - g (step S ab.1.1 ab.1.2 (by simp [ab.2])))) ^ 2
      ≤ ∑ S, ∑ ab ∈ (transitions S).attach,
          (lam * (f S - f (step S ab.1.1 ab.1.2 (by simp [ab.2]))) ^ 2 +
           (1 - lam) * (g S - g (step S ab.1.1 ab.1.2 (by simp [ab.2]))) ^ 2) := by
        apply Finset.sum_le_sum; intro S _
        apply Finset.sum_le_sum; intro ab _
        exact h_sq_convex _ _
    _ = lam * ∑ S, ∑ ab ∈ (transitions S).attach,
          (f S - f (step S ab.1.1 ab.1.2 (by simp [ab.2]))) ^ 2 +
        (1 - lam) * ∑ S, ∑ ab ∈ (transitions S).attach,
          (g S - g (step S ab.1.1 ab.1.2 (by simp [ab.2]))) ^ 2 := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    _ = lam * edgeSum f + (1 - lam) * edgeSum g := by
        rfl
end Slice
