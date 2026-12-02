import Probability.FDist.MapBind

/-!
# Monad laws for finite bind

Associativity of `FDist.bind`, and binding after a pushforward as binding the composed kernel.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

variable {α β γ : Type*}
variable [Fintype α] [Fintype β] [Fintype γ]

/-- Associativity of `bind`: `(μ >>= κ) >>= κ₂ = μ >>= (fun a => κ a >>= κ₂)`. -/
@[simp]
theorem bind_bind (μ : FDist α) (κ : α → FDist β) (κ₂ : β → FDist γ) :
    (μ.bind κ).bind κ₂ = μ.bind fun a => (κ a).bind κ₂ := by
  classical
  ext c
  simp only [bind_apply]
  norm_num only [NNReal.coe_sum, NNReal.coe_mul]
  calc
    (∑ b, (∑ a, (μ.p a : ℝ) * ((κ a).p b : ℝ)) * ((κ₂ b).p c : ℝ))
        = ∑ b, ∑ a, ((μ.p a : ℝ) * ((κ a).p b : ℝ)) * ((κ₂ b).p c : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro b _hb
          rw [Finset.sum_mul]
    _ = ∑ a, ∑ b, ((μ.p a : ℝ) * ((κ a).p b : ℝ)) * ((κ₂ b).p c : ℝ) := by
          rw [Finset.sum_comm]
    _ = ∑ a, (μ.p a : ℝ) * ∑ b, ((κ a).p b : ℝ) * ((κ₂ b).p c : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro b _hb
          ring

/-- Binding after a map is the same as binding the composed kernel. -/
theorem bind_map_eq_bind_comp (μ : FDist α) (f : α → β) (κ : β → FDist γ) :
    (μ.map f).bind κ = μ.bind fun a => κ (f a) := by
  classical
  rw [← bind_pure_comp μ f, bind_bind]
  congr
  funext a
  rw [pure_bind]

end FDist

end

end Probability
