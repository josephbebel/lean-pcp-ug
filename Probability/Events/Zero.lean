import Probability.Events.Basic
import Probability.Average.Lemmas

/-!
# Zero-probability finite events

Under the uniform distribution on a nonempty finite type, an event has probability zero exactly
when it never occurs. This specializes the zero-average criterion for nonnegative functions
`Probability.avg_eq_zero_iff_of_nonneg`.
-/

namespace Probability

noncomputable section

/-- A finite event has probability zero iff it never occurs. -/
theorem eventProb_eq_zero_iff_forall_not
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) :
    eventProb E = 0 ↔ ∀ ω : Ω, ¬ E ω := by
  classical
  change Probability.avg (fun ω : Ω => if E ω then (1 : ℝ) else 0) = 0 ↔ _
  rw [Probability.avg_eq_zero_iff_of_nonneg _ (fun ω => by
    by_cases h : E ω <;> simp [h])]
  simp

end

end Probability
