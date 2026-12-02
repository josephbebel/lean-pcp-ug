import Probability.Events.Basic
import Probability.Average.Lemmas

/-!
# Logical operations on finite events

The complement rule `Pr[¬E] = 1 − Pr[E]` on a nonempty finite sample space and the two-event
union bound, for uniform event probabilities.
-/

noncomputable section

namespace Probability

/-- Complement rule for finite nonempty uniform probabilities. -/
theorem eventProb_not_eq_one_sub {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (E : Ω → Prop) :
    eventProb (fun ω : Ω => ¬ E ω) = 1 - eventProb E := by
  classical
  have hpoint :
      (fun ω : Ω => propIndicator (¬ E ω) + propIndicator (E ω)) =
        fun _ : Ω => (1 : ℝ) := by
    funext ω
    by_cases h : E ω <;> simp [propIndicator, h]
  have hsum : eventProb (fun ω : Ω => ¬ E ω) + eventProb E = 1 := by
    change Probability.avg (fun ω : Ω => propIndicator (¬ E ω)) +
      Probability.avg (fun ω : Ω => propIndicator (E ω)) = 1
    rw [← Probability.avg_add, hpoint, Probability.avg_const]
  exact eq_sub_iff_add_eq.mpr hsum

/-- Two-event finite union bound. -/
theorem eventProb_or_le {Ω : Type*} [Fintype Ω] (A B : Ω → Prop) :
    eventProb (fun ω : Ω => A ω ∨ B ω) ≤ eventProb A + eventProb B := by
  have h := eventProb_union3_le
    (Ω := Ω)
    (Bad := fun ω : Ω => A ω ∨ B ω)
    (A := A) (B := B) (C := fun _ω : Ω => False)
    (by
      intro ω hω
      rcases hω with hA | hB
      · exact Or.inl hA
      · exact Or.inr (Or.inl hB))
  simpa using h

end Probability
