import Probability.Average.Fubini

/-!
# Uniform averages over constant-cardinality sigma fibers

This file proves the dependent finite Fubini identity for a sigma type
whose fibers all have the same positive cardinality.
-/

noncomputable section

namespace Probability

/-- A uniform average over a sigma type with constant positive fiber size is
the iterated uniform average over the base and the dependent fiber. -/
theorem avg_sigma_eq_avg_avg_of_card_eq
    {α : Type*} [Fintype α] [Nonempty α]
    {β : α → Type*} [∀ a, Fintype (β a)]
    (fiberCard : ℕ) (hcard : ∀ a, Fintype.card (β a) = fiberCard)
    (hcardPos : 0 < fiberCard) (f : (a : α) → β a → ℝ) :
    avg (fun z : Σ a, β a => f z.1 z.2) =
      avg (fun a => avg (fun b => f a b)) := by
  classical
  have hbaseNe : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
  have hfiberNe : (fiberCard : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hcardPos
  have hsum :
      (∑ a : α, (fiberCard : ℝ)⁻¹ * ∑ b : β a, f a b) =
        (fiberCard : ℝ)⁻¹ * ∑ a : α, ∑ b : β a, f a b := by
    rw [Finset.mul_sum]
  unfold avg
  rw [Fintype.sum_sigma, Fintype.card_sigma]
  simp_rw [hcard]
  rw [Finset.sum_const, Finset.card_univ]
  simp only [nsmul_eq_mul, Nat.cast_mul]
  rw [show (fun a : α => (∑ b : β a, f a b) / (fiberCard : ℝ)) =
      fun a => (fiberCard : ℝ)⁻¹ * ∑ b : β a, f a b by
    funext a
    rw [div_eq_inv_mul]]
  rw [hsum]
  field_simp [hbaseNe, hfiberNe]
  norm_num

end Probability
