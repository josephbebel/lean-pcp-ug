import Probability.FDist.Uniform
import Probability.FDist.Conditioning
import Mathlib.Algebra.Order.Field.Basic

/-!
# The uniform distribution on a nonempty `Finset`

`Probability.FDist.uniform` is uniform on a whole `Fintype`. Label-cover games
(`Games.LabelCover.Basic`) have an edge set `Finset (A × B)` inside the ambient type `A × B` and
need the uniform distribution on a subset, which this file defines.

The `Nonempty` hypothesis is needed: `NNReal` division by `0` gives `0`, so on the empty `Finset`
the candidate point masses would all be `0` and the total mass `0`, not `1`. Label-cover games
have the matching field `edges_nonempty`.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Uniform distribution on a nonempty `Finset` of a finite type. -/
def uniformOn (s : Finset α) (hs : s.Nonempty) : FDist α := by
  classical
  refine
    { p := fun a => if a ∈ s then (s.card : NNReal)⁻¹ else 0
      mass_one := ?_ }
  have hcard : (s.card : NNReal) ≠ 0 := by
    have : s.card ≠ 0 := Finset.card_ne_zero.2 hs
    exact_mod_cast this
  calc
    (∑ a : α, if a ∈ s then (s.card : NNReal)⁻¹ else 0)
        = ∑ _a ∈ s, (s.card : NNReal)⁻¹ := by
          rw [Finset.sum_ite_mem]
          simp
    _ = (s.card : NNReal) * (s.card : NNReal)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = 1 := mul_inv_cancel₀ hcard

@[simp]
theorem uniformOn_apply_of_mem {s : Finset α} (hs : s.Nonempty) {a : α} (ha : a ∈ s) :
    (uniformOn s hs).p a = (s.card : NNReal)⁻¹ := by
  simp [uniformOn, ha]

@[simp]
theorem uniformOn_apply_of_not_mem {s : Finset α} (hs : s.Nonempty) {a : α} (ha : a ∉ s) :
    (uniformOn s hs).p a = 0 := by
  simp [uniformOn, ha]

theorem uniformOn_apply {s : Finset α} (hs : s.Nonempty) (a : α) :
    (uniformOn s hs).p a = if a ∈ s then (s.card : NNReal)⁻¹ else 0 := rfl

/-- The set of elements of the ambient type lying in `s` and satisfying `E` is `s.filter E`. -/
theorem filter_univ_mem_and (s : Finset α) (E : α → Prop) [DecidablePred E] :
    (Finset.univ.filter fun a => a ∈ s ∧ E a) = s.filter E := by
  ext a
  simp

/-- The `NNReal` probability of an event under `uniformOn` is the fraction of `s` satisfying it. -/
theorem uniformOn_probNNReal (s : Finset α) (hs : s.Nonempty)
    (E : α → Prop) [DecidablePred E] :
    (uniformOn s hs).probNNReal E = ((s.filter E).card : NNReal) / (s.card : NNReal) := by
  classical
  unfold probNNReal
  calc
    (∑ a : α, if E a then (uniformOn s hs).p a else 0)
        = ∑ a : α, if a ∈ s ∧ E a then (s.card : NNReal)⁻¹ else 0 := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          by_cases hE : E a <;> by_cases hmem : a ∈ s <;>
            simp [hE, hmem]
    _ = ∑ _a ∈ s.filter E, (s.card : NNReal)⁻¹ := by
          rw [← Finset.sum_filter, filter_univ_mem_and]
    _ = ((s.filter E).card : NNReal) / (s.card : NNReal) := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- The real-valued probability of an event under `uniformOn`. -/
theorem uniformOn_prob (s : Finset α) (hs : s.Nonempty)
    (E : α → Prop) [DecidablePred E] :
    (uniformOn s hs).prob E = ((s.filter E).card : ℝ) / (s.card : ℝ) := by
  classical
  unfold prob
  rw [uniformOn_probNNReal]
  push_cast
  rfl

/-- On the whole type, `uniformOn` is `uniform`. -/
theorem uniformOn_univ [Nonempty α] :
    uniformOn (Finset.univ : Finset α) Finset.univ_nonempty = uniform α := by
  ext a
  simp [Finset.card_univ]

end FDist

end

end Probability
