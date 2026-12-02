import Probability.Events.Basic
import Probability.Average.Lemmas

/-!
# Bounds and constant shifts for finite uniform averages

Monotonicity of finite averages, the bound `eventProb E ≤ 1`, and the effect of adding a
constant on a nonempty sample space. The bound `eventProb E ≤ 1` treats the empty sample space
separately, since the average of a constant equals that constant only on a nonempty sample
space.
-/

namespace Probability

noncomputable section

/-- Monotonicity of finite uniform averages. -/
theorem _root_.Probability.avg_le_avg' {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ}
    (h : ∀ ω, f ω ≤ g ω) :
    Probability.avg f ≤ Probability.avg g := by
  exact Probability.avg_le_avg h

/-- Every finite event has probability at most one. -/
theorem eventProb_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    eventProb E ≤ 1 := by
  classical
  change Probability.avg (fun ω : Ω => propIndicator (E ω)) ≤ 1
  by_cases hΩ : Fintype.card Ω = 0
  · have : IsEmpty Ω := Fintype.card_eq_zero_iff.mp hΩ
    simp [Probability.avg]
  · have : Nonempty Ω := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hΩ)
    calc
      Probability.avg (fun ω : Ω => propIndicator (E ω)) ≤ Probability.avg (fun _ : Ω => (1 : ℝ)) := by
        apply Probability.avg_le_avg
        intro ω
        by_cases hE : E ω <;> simp [propIndicator, hE]
      _ = 1 := Probability.avg_const 1

/-- Adding a constant commutes with a finite uniform average over a nonempty type. -/
theorem avg_add_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) (c : ℝ) :
    Probability.avg (fun ω => f ω + c) = Probability.avg f + c := by
  rw [Probability.avg_add, Probability.avg_const]

end

end Probability
