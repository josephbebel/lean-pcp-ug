import PCP.RobustLTC.Basic
import Probability.Average.Lemmas

/-!
# Finite soundness-error bounds

The proof of Lemma 3.2 of Ben-Sasson–Sudan (*Robust Locally Testable Codes and Products of
Codes*) first turns an average local distance into a threshold error probability. This file
proves that finite Markov step (`thresholdError_le_avg_div`, `thresholdError_le_sqrt_of_avg_eq`)
and specializes it to the local distances of a Tanner tester
(`soundnessError_le_sqrt_of_expectedRobustness`).
-/

namespace PCP.RobustLTC
section

open scoped BigOperators

noncomputable section

/-- The fraction of points `x` of a finite type, under the uniform distribution, with
`τ < f x`. -/
def thresholdError {α : Type*} [Fintype α] (f : α → ℝ) (τ : ℝ) : ℝ := by
  classical
  exact Probability.avg (fun x => if τ < f x then (1 : ℝ) else 0)

/-- The soundness error of the Tanner tester at threshold `τ`: the fraction of right vertices
`j` whose local view of `r` is at relative distance more than `τ` from `C`. -/
def soundnessError {Left Right Alphabet : Type*}
    [Fintype Right] [Fintype Alphabet] [DecidableEq Alphabet]
    (G : OrderedBipartiteGraph Left Right t)
    (C : Set (Word (Fin t) Alphabet)) (r : Word Left Alphabet) (τ : ℝ) : ℝ :=
  thresholdError
    (fun j => distanceToCode C (OrderedBipartiteGraph.view G r j)) τ

/-- Finite Markov's inequality: for nonnegative `f` and `0 < τ`, the fraction of points with
`τ < f x` is at most `avg f / τ`. -/
theorem thresholdError_le_avg_div
    {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (τ : ℝ) (hf : ∀ x, 0 ≤ f x) (hτ : 0 < τ) :
    thresholdError f τ ≤ Probability.avg f / τ := by
  unfold thresholdError
  calc
    Probability.avg (fun x => if τ < f x then (1 : ℝ) else 0) ≤
        Probability.avg (fun x => f x / τ) := by
      apply Probability.avg_le_avg
      intro x
      by_cases hx : τ < f x
      · simp [hx]
        exact (le_div_iff₀ hτ).2 (by simpa using le_of_lt hx)
      · simp [hx]
        exact div_nonneg (hf x) hτ.le
    _ = Probability.avg (fun x => τ⁻¹ * f x) := by
      apply Probability.avg_eq_of_const
      intro x
      rw [div_eq_mul_inv, mul_comm]
    _ = τ⁻¹ * Probability.avg f := by
      exact Probability.avg_mul_left τ⁻¹ f
    _ = Probability.avg f / τ := by
      rw [div_eq_mul_inv]
      ring

/-- If `f ≥ 0` has average `ρ ≥ 0`, the fraction of points with `√ρ < f x` is at most `√ρ`. -/
theorem thresholdError_le_sqrt_of_avg_eq
    {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (havg : Probability.avg f = ρ) (hf : ∀ x, 0 ≤ f x) :
    thresholdError f (Real.sqrt ρ) ≤ Real.sqrt ρ := by
  by_cases hzero : ρ = 0
  · have havg0 : Probability.avg f = 0 := havg.trans hzero
    have hsum : (∑ x : α, f x) = 0 := by
      have hdiv : (∑ x : α, f x) / (Fintype.card α : ℝ) = 0 := by
        simpa [Probability.avg] using havg0
      exact (div_eq_zero_iff.mp hdiv).resolve_right (by
        exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0))
    have hfzero : ∀ x, f x = 0 := by
      intro x
      have hsum' := (Finset.sum_eq_zero_iff_of_nonneg
        (fun y _hy => hf y)).mp hsum
      exact hsum' x (Finset.mem_univ x)
    rw [hzero]
    simp only [Real.sqrt_zero]
    unfold thresholdError
    have hzero_avg :
        Probability.avg (fun x : α => if 0 < f x then (1 : ℝ) else 0) =
          Probability.avg (fun _ : α => (0 : ℝ)) := by
      apply Probability.avg_eq_of_const
      intro x
      simp [hfzero x]
    rw [hzero_avg, Probability.avg_const]
  · have hpos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hzero)
    have hsqrt : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hpos
    calc
      thresholdError f (Real.sqrt ρ) ≤ Probability.avg f / Real.sqrt ρ :=
        thresholdError_le_avg_div f (Real.sqrt ρ) hf hsqrt
      _ = ρ / Real.sqrt ρ := by rw [havg]
      _ = Real.sqrt ρ := by
        field_simp [ne_of_gt hsqrt]
        nlinarith [Real.sq_sqrt hρ]

/-- Local Tanner distances are nonnegative, so their expected robustness is
nonnegative on a nonempty right-vertex type. -/
theorem expectedRobustness_nonneg {Left Right Alphabet : Type*}
    [Fintype Right] [Nonempty Right] [Fintype Alphabet] [DecidableEq Alphabet]
    (G : OrderedBipartiteGraph Left Right t)
    (C : Set (Word (Fin t) Alphabet)) (r : Word Left Alphabet) :
    0 ≤ expectedRobustness G C r := by
  apply Probability.avg_nonneg
  intro j
  exact distanceToCode_nonneg C _

/-- For a Tanner tester with expected robustness `ρ`, the soundness error at threshold `√ρ` is at
most `√ρ`, as used in the proof of Lemma 3.2. -/
theorem soundnessError_le_sqrt_of_expectedRobustness
    {Left Right Alphabet : Type*}
    [Fintype Right] [Nonempty Right] [Fintype Alphabet] [DecidableEq Alphabet]
    (G : OrderedBipartiteGraph Left Right t)
    (C : Set (Word (Fin t) Alphabet)) (r : Word Left Alphabet) :
    soundnessError G C r (Real.sqrt (expectedRobustness G C r)) ≤
      Real.sqrt (expectedRobustness G C r) := by
  apply thresholdError_le_sqrt_of_avg_eq
  · exact expectedRobustness_nonneg G C r
  · rfl
  · intro j
    exact distanceToCode_nonneg C _

end
end
end PCP.RobustLTC
