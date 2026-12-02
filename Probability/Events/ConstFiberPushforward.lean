import Probability.Events.TotalProbability

/-!
# Constant-fiber event pushforward

If every fiber of a finite map `φ : Ω → E` has the same positive size, then uniform event
probabilities on `E` agree with those of their pullbacks to `Ω`.  Consequently an additive bound
`Pr[AΩ] ≤ Pr[X] + ε` on the sample space `Ω`, for an event `AΩ` pulled back from an event `AE`
on `E`, pushes down to `Pr[AE] ≤ Pr[φ(X)] + ε` on `E`, where `φ(X)` is the image event
`pushedEvent φ X`.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

variable {Ω E : Type*}

/-- The fiber of a finite map over an output point. -/
abbrev _root_.Probability.SamplerGeometry.Fiber (φ : Ω → E) (e : E) := {ω : Ω // φ ω = e}
open Probability.SamplerGeometry

/-- The image of an event under `φ`: `e` belongs to it when some `ω` with `φ ω = e`
satisfies `X`. -/
def _root_.Probability.SamplerGeometry.pushedEvent (φ : Ω → E) (X : Ω → Prop) : E → Prop :=
  fun e => ∃ ω : Ω, φ ω = e ∧ X ω

/-- A finite map with positive constant fibers preserves uniform event
probabilities under pullback. -/
theorem _root_.Probability.SamplerGeometry.eventProb_pullback_eq_of_const_fiber
    [Fintype Ω] [Fintype E] [DecidableEq E] [Nonempty E]
    (φ : Ω → E) (P : E → Prop) {fiberCard : ℕ}
    (hfiber_pos : 0 < fiberCard)
    (hfiber : ∀ e : E, Fintype.card (Fiber φ e) = fiberCard) :
    Probability.eventProb (fun ω : Ω => P (φ ω)) = Probability.eventProb P := by
  classical
  let e0 : E := Classical.choice inferInstance
  have hΩ_nonempty : Nonempty Ω := by
    have hcard : Fintype.card (Fiber φ e0) = fiberCard := hfiber e0
    have hcard_pos : 0 < Fintype.card (Fiber φ e0) := by
      rw [hcard]
      exact hfiber_pos
    rcases Fintype.card_pos_iff.mp hcard_pos with ⟨ω⟩
    exact ⟨ω.1⟩
  let : Nonempty Ω := hΩ_nonempty
  have hle :
      Probability.eventProb (fun ω : Ω => P (φ ω)) ≤ Probability.eventProb P :=
    Probability.eventProb_comp_le_of_fiber_card_const φ P hfiber
  have hle_not :
      Probability.eventProb (fun ω : Ω => ¬ P (φ ω)) ≤
        Probability.eventProb (fun e : E => ¬ P e) :=
    Probability.eventProb_comp_le_of_fiber_card_const φ (fun e : E => ¬ P e) hfiber
  have hnotΩ :
      Probability.eventProb (fun ω : Ω => ¬ P (φ ω)) =
        1 - Probability.eventProb (fun ω : Ω => P (φ ω)) :=
    Probability.eventProb_not_eq_one_sub (fun ω : Ω => P (φ ω))
  have hnotE :
      Probability.eventProb (fun e : E => ¬ P e) = 1 - Probability.eventProb P :=
    Probability.eventProb_not_eq_one_sub P
  rw [hnotΩ, hnotE] at hle_not
  linarith

/-- **Constant-fiber event pushforward.**  If `AΩ` is the pullback of an event `AE` along a map
`φ` with positive constant fibers, then a bound `Pr[AΩ] ≤ Pr[X] + ε` on the sample space gives
`Pr[AE] ≤ Pr[pushedEvent φ X] + ε`. -/
theorem _root_.Probability.SamplerGeometry.eventProb_pushforward_accept_le
    [Fintype Ω] [Fintype E] [DecidableEq E] [Nonempty E]
    (φ : Ω → E) {fiberCard : ℕ}
    (hfiber_pos : 0 < fiberCard)
    (hfiber : ∀ e : E, Fintype.card (Fiber φ e) = fiberCard)
    (AΩ : Ω → Prop) (AE : E → Prop) (X : Ω → Prop) {ε : ℝ}
    (hA : ∀ ω : Ω, AΩ ω ↔ AE (φ ω))
    (hDec : Probability.eventProb AΩ ≤ Probability.eventProb X + ε) :
    Probability.eventProb AE ≤ Probability.eventProb (pushedEvent φ X) + ε := by
  classical
  have hAeq :
      Probability.eventProb AΩ = Probability.eventProb (fun ω : Ω => AE (φ ω)) :=
    congrArg Probability.eventProb (funext fun ω => propext (hA ω))
  have hpreAE :
      Probability.eventProb (fun ω : Ω => AE (φ ω)) = Probability.eventProb AE :=
    eventProb_pullback_eq_of_const_fiber φ AE hfiber_pos hfiber
  have hXmono :
      Probability.eventProb X ≤
        Probability.eventProb (fun ω : Ω => pushedEvent φ X (φ ω)) :=
    Probability.eventProb_mono fun ω hX => ⟨ω, rfl, hX⟩
  have hpreX :
      Probability.eventProb (fun ω : Ω => pushedEvent φ X (φ ω)) =
        Probability.eventProb (pushedEvent φ X) :=
    eventProb_pullback_eq_of_const_fiber φ (pushedEvent φ X) hfiber_pos hfiber
  calc
    Probability.eventProb AE = Probability.eventProb (fun ω : Ω => AE (φ ω)) := hpreAE.symm
    _ = Probability.eventProb AΩ := hAeq.symm
    _ ≤ Probability.eventProb X + ε := hDec
    _ ≤ Probability.eventProb (fun ω : Ω => pushedEvent φ X (φ ω)) + ε :=
      by linarith
    _ = Probability.eventProb (pushedEvent φ X) + ε := by rw [hpreX]

end

end
end UniqueGames
