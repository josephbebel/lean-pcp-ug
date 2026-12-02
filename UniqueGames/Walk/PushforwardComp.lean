import UniqueGames.Walk.Mixed

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Pushforward composition for finite weight functions

This file proves

`pushforward (pushforward μ f) g = pushforward μ (g ∘ f)`.

It is used to relate `distRankOne` on a cons-list of dimensions to a head-lift of `distRankOne`
on the tail.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

section

variable {A B C : Type*} [Fintype A] [Fintype B]
variable [DecidableEq B] [DecidableEq C]
variable (μ : A → NNReal) (f : A → B) (g : B → C)

/-- Pushing a weight function forward along `f` and then `g` is the same as pushing it forward
along `g ∘ f`. -/
theorem pushforward_pushforward :
    pushforward (μ := pushforward (μ := μ) f) g
      =
    pushforward (μ := μ) (fun a : A => g (f a)) := by
  classical
  funext c
  unfold pushforward
  -- Swap the `b`- and `a`-sums, then collapse the `b`-sum to the term `b = f a`.
  calc
    (∑ b : B, if g b = c then (∑ a : A, if f a = b then μ a else 0) else 0)
        =
      ∑ a : A, ∑ b : B, if g b = c then (if f a = b then μ a else 0) else 0 := by
        simpa using
          (Finset.sum_comm (s := (Finset.univ : Finset B)) (t := (Finset.univ : Finset A))
            (f := fun b a => if g b = c then (if f a = b then μ a else 0) else 0))
    _ =
      ∑ a : A, if g (f a) = c then μ a else 0 := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        -- Only the `b = f a` term can contribute.
        have hinner :
            (∑ b : B, if g b = c then (if f a = b then μ a else 0) else 0)
              =
            if g (f a) = c then μ a else 0 := by
          by_cases hgc : g (f a) = c
          · -- only `b = f a` contributes, with `μ a`
            have : ∀ b : B, (if g b = c then (if f a = b then μ a else 0) else 0) =
                if b = f a then μ a else 0 := by
              intro b
              by_cases hbf : b = f a
              · subst hbf
                simp [hgc]
              · have hfa : f a ≠ b := by
                  intro h
                  exact hbf h.symm
                simp [hfa, hbf]
            simp [hgc, this]
          · -- if `g (f a) ≠ c`, every term is `0`
            have : ∀ b : B, (if g b = c then (if f a = b then μ a else 0) else 0) = 0 := by
              intro b
              by_cases hgb : g b = c
              · -- if `g b = c`, then `b ≠ f a`
                have hbf : b ≠ f a := by
                  intro hb
                  subst hb
                  exact hgc hgb
                have hfa : f a ≠ b := by
                  intro h
                  exact hbf h.symm
                simp [hgb, hfa]
              · simp [hgb]
            simp [hgc, this]
        simp [hinner]

end

end

end
end UniqueGames
