import ForMathlib.LinearAlgebra.AffineFibers
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic

/-!
# Cauchy–Schwarz on affine fibers

The square of a sum over an affine fiber is bounded by its size times the
sum of squares. The fiber size is bounded using the dimension of the
comap, independently of the dimension of the ambient parameter space.
-/

noncomputable section

open Classical
open scoped BigOperators

namespace ForMathlib

/-- Bound an affine fiber sum by the full squared norm with a coefficient
given by the dimension of the comap. An empty fiber also satisfies the bound. -/
theorem sum_affinePreimage_sq_le {K U V : Type*} [Field K] [Finite K]
    [AddCommGroup U] [Module K U] [Fintype U] [Module.Finite K U]
    [AddCommGroup V] [Module K V]
    (W : Submodule K V) (L : U →ₗ[K] V) (a : V) (g : U → ℝ) :
    (∑ z, if a + L z ∈ W then g z else 0) ^ 2 ≤
      (Nat.card K : ℝ) ^ Module.finrank K (W.comap L) * ∑ z, g z ^ 2 := by
  let T : Finset U := Finset.univ.filter (fun z => a + L z ∈ W)
  have hc : T.card ≤ Nat.card K ^ Module.finrank K (W.comap L) := by
    by_cases h : T.Nonempty
    · obtain ⟨z₀, hz₀⟩ := h
      have hz : a + L z₀ ∈ W := (Finset.mem_filter.mp hz₀).2
      rw [← natCard_affinePreimage_eq W L a z₀ hz, Nat.card_eq_fintype_card,
        Fintype.card_subtype]
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have hcReal : (T.card : ℝ) ≤ (Nat.card K : ℝ) ^ Module.finrank K (W.comap L) := by
    exact_mod_cast hc
  rw [← Finset.sum_filter]
  exact (sq_sum_le_card_mul_sum_sq (s := T) (f := g)).trans
    (mul_le_mul hcReal (Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))

end ForMathlib
