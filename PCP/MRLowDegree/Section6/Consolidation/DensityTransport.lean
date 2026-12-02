import Probability.Events.Bounds
import Probability.Events.Product

/-!
# Conditional-density transport (cover step of Lemma 6.3)

This file proves the abstract probabilistic step behind the decomposition
`Pr[C ∧ E] ≤ Pr[B] + Pr[C | E ∧ ¬B]` in the proof of Lemma 6.3 of Moshkovitz–Raz,
*Sub-constant error low degree test of almost-linear size* (§6.2, and its §8.2 instance):
if every base point in the (base-only) explained event `E` carries a *witness*
candidate whose pointwise agreement covers the fiber event `X`, then the joint
mass of `X ∧ E` on the product `Base × Fib` is covered by the threshold event
`B = {∃ i ∈ Good, level ≤ density i ·}` on the base, up to the conditional
level loss `level` itself.

The proof is finite Fubini plus a per-base trichotomy:

* `¬E b` ⇒ the fiber mass is `0`;
* `B b` ⇒ the fiber mass is `≤ 1`;
* `E b ∧ ¬B b` ⇒ the fiber mass is `≤ Pr_f[agree i b f] < level` for the
  witness `i ∈ Good` (the threshold event fails at `i`).

No map from the pair space into the sampler is needed: the Lemma 6.3 sampler is
the base of the fibration itself.
-/

namespace PCP.MRLowDegree
section

open Probability

noncomputable section

/-- Exact finite Fubini for a product event: the uniform probability over
`Base × Fib` is the base-average of the per-base fiber probabilities. -/
theorem eventProb_prod_eq_avg_fiber {Base Fib : Type*} [Fintype Base] [Nonempty Base]
    [Fintype Fib] [Nonempty Fib] (P : Base → Fib → Prop) :
    eventProb (fun p : Base × Fib => P p.1 p.2) =
      Probability.avg (fun b : Base => eventProb (fun f : Fib => P b f)) := by
  exact eventProb_prod_eq_avg_right (fun p : Base × Fib => P p.1 p.2)

/-- **Conditional-density transport over a product fibration** (§6.2, proof of Lemma 6.3;
also used in §8.2). If every explained base point `b ∈ E`
carries a witness `i ∈ Good` whose agreement event covers the fiber event
`X b ·`, then

`Pr_{(b,f)}[X ∧ E] ≤ Pr_b[∃ i ∈ Good, level ≤ Pr_f[agree i b f]] + level`.

The witness depends only on the base point and need not be heavy: the
per-base conditional mass is `≤ 1` on the threshold event and `< level`
off it. -/
theorem coverPair_transport_of_product
    {Base Fib ι : Type*} [Fintype Base] [Nonempty Base] [Fintype Fib] [Nonempty Fib]
    (Good : Finset ι) (agree : ι → Base → Fib → Prop)
    (E : Base → Prop) (X : Base → Fib → Prop)
    {level : ℝ} (hlevel : 0 ≤ level)
    (hwit : ∀ b : Base, E b → ∃ i ∈ Good, ∀ f : Fib, X b f → agree i b f) :
    eventProb (fun p : Base × Fib => X p.1 p.2 ∧ E p.1) ≤
      eventProb (fun b : Base =>
        ∃ i ∈ Good, level ≤ eventProb (fun f : Fib => agree i b f)) + level := by
  classical
  set Bev : Base → Prop :=
    fun b => ∃ i ∈ Good, level ≤ eventProb (fun f : Fib => agree i b f) with hBev
  -- per-base trichotomy: fiber mass ≤ indicator(B) + level.
  have hfiber : ∀ b : Base,
      eventProb (fun f : Fib => X b f ∧ E b) ≤ propIndicator (Bev b) + level := by
    intro b
    by_cases hB : Bev b
    · have hind : propIndicator (Bev b) = 1 := by simp [propIndicator, hB]
      rw [hind]
      have h1 := eventProb_le_one (fun f : Fib => X b f ∧ E b)
      linarith
    · have hind : propIndicator (Bev b) = 0 := by simp [propIndicator, hB]
      rw [hind, zero_add]
      by_cases hE : E b
      · obtain ⟨i, hiGood, himp⟩ := hwit b hE
        have hle : eventProb (fun f : Fib => X b f ∧ E b) ≤
            eventProb (fun f : Fib => agree i b f) :=
          eventProb_mono (fun f hf => himp f hf.1)
        have hlt : eventProb (fun f : Fib => agree i b f) < level := by
          by_contra hge
          push Not at hge
          exact hB ⟨i, hiGood, hge⟩
        exact hle.trans hlt.le
      · simpa [eventProb, Probability.avg, hE] using hlevel
  calc eventProb (fun p : Base × Fib => X p.1 p.2 ∧ E p.1)
      = Probability.avg (fun b : Base => eventProb (fun f : Fib => X b f ∧ E b)) :=
        eventProb_prod_eq_avg_fiber (fun b f => X b f ∧ E b)
    _ ≤ Probability.avg (fun b : Base => propIndicator (Bev b) + level) :=
        Probability.avg_le_avg' hfiber
    _ = Probability.avg (fun b : Base => propIndicator (Bev b)) + level :=
        avg_add_const _ _
    _ = eventProb Bev + level := rfl

end

end
end PCP.MRLowDegree
