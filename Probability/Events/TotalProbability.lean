import Probability.Events.ProductConditioning
import Probability.Events.Averaging

/-!
# Total probability over a partition

This file provides a single reusable finite-probability principle: if we
partition a finite uniform sample space `Ω` by a "key" map `key : Ω → K`, and on
every key-value `k` the conditional mass of the event `E` (intersected with the
key fiber) is at most `c` times the mass of the fiber itself, then the total
probability of `E` is at most `c`.  A typical use takes `key` to be a sampled
subspace `S` and `c = 1/|F|`.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- **Total probability bound.**  Partition `Ω` by `key : Ω → K`.  If for every
key value `k` the joint probability `Pr[E ∧ key = k]` is at most `c · Pr[key = k]`, with
`0 ≤ c`, then `Pr[E] ≤ c`.

Idea: `Pr[E] = ∑_k Pr[E ∧ key = k] ≤ c · ∑_k Pr[key = k] = c`.  In
filtered-cardinality form this is `Probability.eventProb_le_of_fiber_bound`. -/
theorem _root_.Probability.SamplerGeometry.eventProb_le_of_fiberwise {Ω K : Type*} [Fintype Ω] [Fintype K]
    (key : Ω → K) (E : Ω → Prop) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k, Probability.eventProb (fun ω => E ω ∧ key ω = k) ≤
          c * Probability.eventProb (fun ω => key ω = k)) :
    Probability.eventProb E ≤ c := by
  classical
  let : DecidablePred E := Classical.decPred E
  refine Probability.eventProb_le_of_fiber_bound key E hc (fun k => ?_)
  have hk := h k
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with hcard | hcard
  · -- Empty sample space: both filtered cardinalities are `0`.
    have : IsEmpty Ω := Fintype.card_eq_zero_iff.mp hcard
    simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty,
      Nat.cast_zero, mul_zero, le_refl]
  · have hcardR : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast hcard
    -- Express both `eventProb`s as filtered-cardinality ratios.
    rw [Probability.eventProb_eq_filter_card_div, Probability.eventProb_eq_filter_card_div] at hk
    have hset1 :
        (@Finset.filter Ω (fun ω => E ω ∧ key ω = k) (Classical.decPred _) Finset.univ)
          = (Finset.univ.filter (fun ω : Ω => key ω = k ∧ E ω)) := by
      ext ω; simp [and_comm]
    have hset2 :
        (@Finset.filter Ω (fun ω => key ω = k) (Classical.decPred _) Finset.univ)
          = (Finset.univ.filter (fun ω : Ω => key ω = k)) := by
      ext ω; simp
    rw [hset1, hset2] at hk
    -- Clear denominators using `cardΩ > 0`.
    set a : ℝ := ((Finset.univ.filter (fun ω : Ω => key ω = k ∧ E ω)).card : ℝ) with ha
    set b : ℝ := ((Finset.univ.filter (fun ω : Ω => key ω = k)).card : ℝ) with hb
    have hk' : a / (Fintype.card Ω : ℝ) ≤ (c * b) / (Fintype.card Ω : ℝ) := by
      rw [mul_div_assoc]; exact hk
    have := (div_le_div_iff_of_pos_right hcardR).mp hk'
    linarith [this]

/-- Partition identity: probability of `P` is the sum over key-values of the joint probability. -/
theorem _root_.Probability.SamplerGeometry.eventProb_eq_sum_fiberwise {Ω K : Type*} [Fintype Ω] [Fintype K]
    (key : Ω → K) (P : Ω → Prop) :
    Probability.eventProb P = ∑ k : K, Probability.eventProb (fun ω => P ω ∧ key ω = k) := by
  classical
  simp only [Probability.eventProb, Probability.avg]
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases hP : P ω
  · simp only [hP, true_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · simp [hP]

/-- **Relative total probability bound.**  Partition `Ω` by `key`.  If on every key value the
joint `Pr[A ∧ key = k]` is at most `c · Pr[B ∧ key = k]`, then `Pr[A] ≤ c · Pr[B]`. -/
theorem _root_.Probability.SamplerGeometry.eventProb_le_mul_of_fiberwise {Ω K : Type*} [Fintype Ω] [Fintype K]
    (key : Ω → K) (A B : Ω → Prop) {c : ℝ}
    (h : ∀ k, Probability.eventProb (fun ω => A ω ∧ key ω = k)
            ≤ c * Probability.eventProb (fun ω => B ω ∧ key ω = k)) :
    Probability.eventProb A ≤ c * Probability.eventProb B := by
  classical
  rw [Probability.SamplerGeometry.eventProb_eq_sum_fiberwise key A, Probability.SamplerGeometry.eventProb_eq_sum_fiberwise key B, Finset.mul_sum]
  exact Finset.sum_le_sum (fun k _ => h k)

end

end
end UniqueGames
