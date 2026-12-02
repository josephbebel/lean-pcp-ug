import PCP.Repetition.Sequential
import PCP.Composition.Soundness

/-!
# Independent sequential repetition sampler

This file builds the simplest `HitterSampler` (from `PCP.Repetition.Sequential`): draw `t`
independent uniform base random strings. The main computation is the product law

`Pr[∀ j, A (ω j)] = Pr[A]^t`,

so a base soundness `s` becomes `s^t` after repetition.
-/

namespace PCP
section

open scoped BigOperators

noncomputable section

namespace HitterSampler
open Probability

variable {Rand : Type*}

/-- Split a tuple indexed by `Fin (t + 1)` into its first coordinate and tail. -/
def piFinSuccEquiv (t : ℕ) : (Fin (t + 1) → Rand) ≃ Rand × (Fin t → Rand) where
  toFun ω := (ω 0, fun j => ω j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv ω := by
    ext j
    exact Fin.cases rfl (fun _ => rfl) j
  right_inv p := by
    cases p
    rfl

/-- Finite uniform event probability is invariant under equivalence of sample spaces. -/
theorem eventProb_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (e : Ω ≃ Ω') (E : Ω → Prop) (F : Ω' → Prop)
    (h : ∀ ω, E ω ↔ F (e ω)) :
    eventProb E = eventProb F := by
  classical
  unfold eventProb Probability.avg
  have hcard : Fintype.card Ω = Fintype.card Ω' := Fintype.card_congr e
  rw [hcard]
  congr 1
  exact Fintype.sum_equiv e
    (fun ω : Ω => if E ω then (1 : ℝ) else 0)
    (fun ω' : Ω' => if F ω' then (1 : ℝ) else 0)
    (fun ω => by
      by_cases hE : E ω
      · have hF : F (e ω) := (h ω).1 hE
        simp [hE, hF]
      · have hF : ¬ F (e ω) := by
          intro hF
          exact hE ((h ω).2 hF)
        simp [hE, hF])

variable [Fintype Rand]

/--
Product law for independent repetition: for a uniform tuple `ω : Fin t → Rand`, the probability
that every coordinate lies in `A` is `(eventProb A) ^ t`.
-/
theorem independent_all_eventProb_eq_pow (A : Rand → Prop) (t : ℕ) :
    eventProb (fun ω : Fin t → Rand => ∀ j : Fin t, A (ω j)) = (eventProb A) ^ t := by
  classical
  induction t with
  | zero =>
      simp [eventProb, Probability.avg]
  | succ t ih =>
      let E : Rand × (Fin t → Rand) → Prop :=
        fun p => A p.1 ∧ ∀ j : Fin t, A (p.2 j)
      let tailProb : ℝ :=
        eventProb (fun ω : Fin t → Rand => ∀ j : Fin t, A (ω j))
      have hchange :
          eventProb (fun ω : Fin (t + 1) → Rand => ∀ j : Fin (t + 1), A (ω j)) =
            eventProb E := by
        refine eventProb_equiv (piFinSuccEquiv (Rand := Rand) t) _ E ?_
        intro ω
        constructor
        · intro h
          exact ⟨h 0, fun j => h j.succ⟩
        · intro h j
          exact Fin.cases h.1 (fun i => h.2 i) j
      have hprod : eventProb E = eventProb A * tailProb := by
        rw [eventProb_prod_eq_avg_right]
        unfold Probability.avg
        have hfiber :
            ∀ x : Rand,
              eventProb (fun ω : Fin t → Rand => E (x, ω)) =
                if A x then tailProb else 0 := by
          intro x
          by_cases hx : A x
          · simp [E, tailProb, hx]
          · have hfalse :
                (fun ω : Fin t → Rand => E (x, ω)) = fun _ => False := by
              funext ω
              simp [E, hx]
            rw [hfalse, eventProb_false]
            simp [hx]
        calc
          (∑ x : Rand, eventProb (fun b : Fin t → Rand => E (x, b))) /
              (Fintype.card Rand : ℝ)
              = (∑ x : Rand, if A x then tailProb else 0) /
                  (Fintype.card Rand : ℝ) := by
                congr 1
                apply Finset.sum_congr rfl
                intro x _hx
                exact hfiber x
          _ = ((∑ x : Rand, if A x then (1 : ℝ) else 0) * tailProb) /
                (Fintype.card Rand : ℝ) := by
                congr 1
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro x _hx
                by_cases hx : A x <;> simp [hx]
          _ = eventProb A * tailProb := by
                simp [eventProb, Probability.avg]
                ring
      rw [hchange, hprod]
      dsimp [tailProb]
      rw [ih]
      rw [pow_succ]
      ring

/--
The independent tuple sampler as a `HitterSampler`: the sample is a uniform `t`-tuple and its
`j`-th query is its `j`-th coordinate.

If a base event has probability at most `s`, all `t` independent draws lie in it with
probability at most `s^t`, hence at most any `ε ≥ s^t`.
-/
def independent (t : ℕ) {s ε : ℝ} (hpow : s ^ t ≤ ε) :
    HitterSampler Rand (Fin t → Rand) t s ε where
  queries := fun ω j => ω j
  sound := by
    intro A hA
    rw [independent_all_eventProb_eq_pow]
    exact (pow_le_pow_left₀ (eventProb_nonneg A) hA t).trans hpow

end HitterSampler

end

end
end PCP
