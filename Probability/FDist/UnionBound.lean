import Probability.FDist.Basic

/-!
# Union bounds for finite distributions

The finite union bound `prob_exists_le_sum` for `FDist.prob`, a two-event version, monotonicity of
probability on the support, and finite Fubini for an average of probabilities over a shared
random seed. They are used in the random-CSP argument, stated for `FDist` so that they apply
before converting to Mathlib measures.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

/-- Union bound: `P(∃ i, E i) ≤ ∑ᵢ P(E i)`. -/
theorem prob_exists_le_sum {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (μ : FDist Ω) (E : ι → Ω → Prop)
    [∀ i, DecidablePred (E i)] [DecidablePred (fun ω => ∃ i, E i ω)] :
    μ.prob (fun ω => ∃ i, E i ω) ≤ ∑ i, μ.prob (E i) := by
  classical
  have hnn : μ.probNNReal (fun ω => ∃ i, E i ω) ≤
      ∑ i, μ.probNNReal (E i) := by
    unfold FDist.probNNReal
    calc
      ∑ ω : Ω, (if (∃ i, E i ω) then μ.p ω else 0) ≤
          ∑ ω : Ω, ∑ i : ι, (if E i ω then μ.p ω else 0) := by
        apply Finset.sum_le_sum
        intro ω hω
        by_cases hex : ∃ i, E i ω
        · obtain ⟨i, hi⟩ := hex
          have hnonneg : ∀ j ∈ (Finset.univ : Finset ι),
              0 ≤ if E j ω then μ.p ω else 0 := by
            intro j hj
            split_ifs <;> positivity
          have hsingle := Finset.single_le_sum hnonneg (Finset.mem_univ i)
          have hi' : μ.p ω ≤ if E i ω then μ.p ω else 0 := by simp [hi]
          rw [ite_eq_left ⟨i, hi⟩]
          exact hi'.trans hsingle
        · simp [hex]
      _ = ∑ i : ι, ∑ ω : Ω, (if E i ω then μ.p ω else 0) := by
        rw [Finset.sum_comm]
  change (μ.probNNReal (fun ω => ∃ i, E i ω) : ℝ) ≤
    ∑ i, (μ.probNNReal (E i) : ℝ)
  exact_mod_cast hnn

/-- Monotonicity of `FDist.prob` on the support of the distribution. -/
theorem prob_mono_of_support {α : Type*} [Fintype α] (μ : FDist α) {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ a, μ.p a ≠ 0 → P a → Q a) :
    μ.prob P ≤ μ.prob Q := by
  unfold FDist.prob FDist.probNNReal
  refine (NNReal.coe_le_coe).2 (Finset.sum_le_sum fun a _ => ?_)
  by_cases hp : μ.p a = 0
  · simp [hp]
  · by_cases hP : P a
    · simp [hP, h a hp hP]
    · simp [hP]

/-- A two-event union bound for `FDist.prob`. -/
theorem prob_or_le_add' {α : Type*} [Fintype α] (μ : FDist α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred fun a => P a ∨ Q a] :
    μ.prob (fun a => P a ∨ Q a) ≤ μ.prob P + μ.prob Q := by
  unfold FDist.prob FDist.probNNReal
  simp only [NNReal.coe_sum]
  calc (∑ a, ((if P a ∨ Q a then μ.p a else 0 : NNReal) : ℝ))
      ≤ ∑ a, (((if P a then μ.p a else 0 : NNReal) : ℝ)
          + ((if Q a then μ.p a else 0 : NNReal) : ℝ)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases hP : P a <;> by_cases hQ : Q a <;> simp [hP, hQ]
    _ = _ := by rw [Finset.sum_add_distrib]

/-- Finite Fubini for a shared-randomness average of win probabilities. -/
theorem sum_prob_comm {R Ω : Type*} [Fintype R] [Fintype Ω] (ρ : FDist R) (μ : FDist Ω)
    (W : R → Ω → Prop) [∀ w, DecidablePred (W w)] :
    (∑ w, (ρ.p w : ℝ) * μ.prob (W w))
      = ∑ z, (μ.p z : ℝ) * ρ.prob (fun w => W w z) := by
  classical
  have hL : ∀ w, (ρ.p w : ℝ) * μ.prob (W w)
      = ∑ z, (ρ.p w : ℝ) * (if W w z then (μ.p z : ℝ) else 0) := by
    intro w
    rw [FDist.prob, FDist.probNNReal, NNReal.coe_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : W w z <;> simp [h]
  have hR : ∀ z, (μ.p z : ℝ) * ρ.prob (fun w => W w z)
      = ∑ w, (μ.p z : ℝ) * (if W w z then (ρ.p w : ℝ) else 0) := by
    intro z
    rw [FDist.prob, FDist.probNNReal, NNReal.coe_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : W w z <;> simp [h]
  simp only [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
  by_cases h : W w z <;> simp [h, mul_comm]

end FDist

end

end Probability
