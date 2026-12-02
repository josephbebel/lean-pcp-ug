import Probability.Average.Basic
import Slice.Conditional.Mean
import Slice.Conditional.Expectation

/-!
# Dyadic level-set approximation

Level sets `levelSet g k d = {S : g(S) ≥ k/d}`, the dyadic approximation
`dyadicApprox g d = (1/d) ∑_{k=1}^d 1_{levelSet g k d}` of a function on the slice, and the
conditional-expectation profile of each level set, with their basic properties.
-/

namespace Slice
open BigOperators Finset Probability.Finset

variable {n m : ℕ}


section EnergyUpperBound

/-!
### Dyadic decomposition

For a function g : Slice n m → ℝ with 0 ≤ g ≤ 1, we decompose it as a layer-cake integral:
  g(S) = ∫₀¹ 1{g(S) ≥ t} dt
In discrete/finite form, we use a dyadic partition: for d ∈ ℕ,
  g_d(S) := (1/d) ∑_{k=1}^d 1{g(S) ≥ k/d}
This converges pointwise to g as d → ∞.
-/

/-- The level set `{S : g(S) ≥ k/d}` of the dyadic decomposition. -/
noncomputable def levelSet (g : Slice n m → ℝ) (k d : ℕ) : Finset (Slice n m) :=
  Finset.univ.filter (fun S => g S ≥ (k : ℝ) / (d : ℝ))

/-- The dyadic approximation `g_d = (1/d) ∑_{k=1}^d 1_{levelSet g k d}`. -/
noncomputable def dyadicApprox (g : Slice n m → ℝ) (d : ℕ) : Slice n m → ℝ :=
  fun S => (1 / (d : ℝ)) * ∑ k ∈ Finset.range d,
    if k + 1 ≤ d ∧ S ∈ levelSet g (k + 1) d then (1 : ℝ) else 0

/-- The conditional expectation `α_i` of the indicator of the level set `levelSet g k d`. -/
noncomputable def levelProfile (g : Slice n m → ℝ) (k d : ℕ) (i : Fin n) : ℝ :=
  conditionalExpectation (indicator (levelSet g k d)) i

/-!
### Basic Properties of Dyadic Approximation
-/

lemma levelSet_monotone (g : Slice n m → ℝ) (d : ℕ) (hd : 0 < d) :
    ∀ k₁ k₂, k₁ ≤ k₂ → levelSet g k₂ d ⊆ levelSet g k₁ d := by
  intro k₁ k₂ hk S hS
  simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
  apply le_trans _ hS
  have h_cast : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk
  have h_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  exact div_le_div_of_nonneg_right h_cast (le_of_lt h_pos)

lemma dyadicApprox_nonneg (g : Slice n m → ℝ) (d : ℕ) (S : Slice n m) :
    0 ≤ dyadicApprox g d S := by
  unfold dyadicApprox
  apply mul_nonneg
  · apply div_nonneg; norm_num; exact_mod_cast Nat.zero_le d
  · apply Finset.sum_nonneg
    intro k _
    split_ifs <;> norm_num

lemma dyadicApprox_le_one (g : Slice n m → ℝ) (d : ℕ) (hd : 0 < d) (S : Slice n m) :
    dyadicApprox g d S ≤ 1 := by
  unfold dyadicApprox
  have h_count : (∑ k ∈ Finset.range d,
      (if k + 1 ≤ d ∧ S ∈ levelSet g (k + 1) d then (1 : ℝ) else 0)) ≤ (d : ℝ) := by
    trans (∑ k ∈ Finset.range d, (1 : ℝ))
    · apply Finset.sum_le_sum
      intro k _
      split_ifs <;> norm_num
    · simp [Finset.sum_const, Finset.card_range]
  have h_div_nonneg : 0 ≤ 1 / (d : ℝ) := by
    apply div_nonneg; norm_num; exact Nat.cast_nonneg d
  have h_d_ne_zero : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  have h_eq : (1 / (d : ℝ)) * (d : ℝ) = 1 := div_mul_cancel₀ 1 h_d_ne_zero
  calc (1 / (d : ℝ)) * ∑ k ∈ Finset.range d,
          (if k + 1 ≤ d ∧ S ∈ levelSet g (k + 1) d then (1 : ℝ) else 0)
      ≤ (1 / (d : ℝ)) * (d : ℝ) := mul_le_mul_of_nonneg_left h_count h_div_nonneg
    _ = 1 := h_eq

lemma levelProfile_eq (g : Slice n m → ℝ) (k d : ℕ) (i : Fin n) :
    levelProfile g k d i = conditionalExpectation (indicator (levelSet g k d)) i := by
  rfl

end EnergyUpperBound
end Slice
