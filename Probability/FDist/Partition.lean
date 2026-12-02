import Probability.FDist.Prod

/-!
# Splitting an event along the fibres of a finite statistic

If `γ : α → Z` is any map to a finite type, the fibres of `γ` partition `α`, so the probability
of an event `E` decomposes as the sum over `z : Z` of the mass of `E` inside the fibre `γ⁻¹(z)`.

This identity is the main counting step of the fortification arguments: in the
parallel-repetition induction one takes `γ` to be the pair of *prefix answer labels* produced by
the two provers, whose fibres are exactly the rectangles on which robustness is applied.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

variable {α Z : Type*} [Fintype α] [Fintype Z] [DecidableEq Z]

@[simp]
theorem probNNReal_of_false (μ : FDist α) : μ.probNNReal (fun _ : α => False) = 0 := by
  simp [probNNReal]

@[simp]
theorem prob_of_false (μ : FDist α) : μ.prob (fun _ : α => False) = 0 := by
  simp [prob]

theorem probNNReal_split (μ : FDist α) (γ : α → Z) (E : α → Prop) [DecidablePred E] :
    μ.probNNReal E = ∑ z : Z, μ.probNNReal (fun a => γ a = z ∧ E a) := by
  classical
  unfold probNNReal
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro a _ha
  by_cases hE : E a
  · have hinner :
        (∑ z : Z, if γ a = z ∧ E a then μ.p a else 0) =
          ∑ z : Z, if γ a = z then μ.p a else 0 := by
      refine Finset.sum_congr rfl ?_
      intro z _hz
      simp [hE]
    rw [hinner, Finset.sum_ite_eq]
    simp [hE]
  · simp [hE]

theorem prob_split (μ : FDist α) (γ : α → Z) (E : α → Prop) [DecidablePred E] :
    μ.prob E = ∑ z : Z, μ.prob (fun a => γ a = z ∧ E a) := by
  classical
  unfold prob
  rw [probNNReal_split μ γ E]
  push_cast
  rfl

/-! ## Fibrewise (disintegrated) form of a product probability

These are the finite Fubini identities: the probability of an arbitrary event under `μ.prod ν`
can be computed by fixing either coordinate first.  The fortification induction uses *both*
directions — one to apply robustness in the new coordinate, the other to recognise the resulting
"the earlier coordinates were won" quantity as a value of the smaller game. -/

section Prod

variable {β : Type*} [Fintype β]

theorem probNNReal_prod_fiberwise_fst (μ : FDist α) (ν : FDist β)
    (F : α × β → Prop) [DecidablePred F] :
    (μ.prod ν).probNNReal F = ∑ a : α, μ.p a * ν.probNNReal (fun b => F (a, b)) := by
  classical
  unfold probNNReal
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro a _ha
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro b _hb
  by_cases h : F (a, b) <;> simp [h, prod_apply]

theorem probNNReal_prod_fiberwise_snd (μ : FDist α) (ν : FDist β)
    (F : α × β → Prop) [DecidablePred F] :
    (μ.prod ν).probNNReal F = ∑ b : β, ν.p b * μ.probNNReal (fun a => F (a, b)) := by
  classical
  unfold probNNReal
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl ?_
  intro b _hb
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro a _ha
  by_cases h : F (a, b) <;> simp [h, prod_apply, mul_comm]

theorem prob_prod_fiberwise_fst (μ : FDist α) (ν : FDist β)
    (F : α × β → Prop) [DecidablePred F] :
    (μ.prod ν).prob F = ∑ a : α, (μ.p a : ℝ) * ν.prob (fun b => F (a, b)) := by
  classical
  unfold prob
  rw [probNNReal_prod_fiberwise_fst μ ν F]
  push_cast
  rfl

theorem prob_prod_fiberwise_snd (μ : FDist α) (ν : FDist β)
    (F : α × β → Prop) [DecidablePred F] :
    (μ.prod ν).prob F = ∑ b : β, (ν.p b : ℝ) * μ.prob (fun a => F (a, b)) := by
  classical
  unfold prob
  rw [probNNReal_prod_fiberwise_snd μ ν F]
  push_cast
  rfl

end Prod

/-- A `μ`-average of quantities bounded by a constant is bounded by that constant. -/
theorem weighted_sum_le (μ : FDist α) (h : α → ℝ) {C : ℝ}
    (hle : ∀ a, h a ≤ C) :
    ∑ a : α, (μ.p a : ℝ) * h a ≤ C := by
  classical
  have hstep : ∀ a : α, (μ.p a : ℝ) * h a ≤ (μ.p a : ℝ) * C := by
    intro a
    exact mul_le_mul_of_nonneg_left (hle a) (by positivity)
  have hmass : ∑ a : α, (μ.p a : ℝ) = 1 := by
    have := μ.mass_one
    exact_mod_cast congrArg (fun t : NNReal => (t : ℝ)) this
  calc
    ∑ a : α, (μ.p a : ℝ) * h a ≤ ∑ a : α, (μ.p a : ℝ) * C := Finset.sum_le_sum fun a _ => hstep a
    _ = (∑ a : α, (μ.p a : ℝ)) * C := by rw [Finset.sum_mul]
    _ = C := by rw [hmass, one_mul]

end FDist

end

end Probability
