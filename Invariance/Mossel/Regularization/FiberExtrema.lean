import Invariance.Mossel.Regularization.ProductFiber

/-!
# Fiber maxima and minima in the regularization step

Lemma 6.10 of Mossel, "Gaussian bounds for noise correlation of functions", uses the upper and
lower replacements `f̄` and `f̲` of a function `f` on `Base × Fiber`, obtained by replacing `f`
on each fiber `{b} × Fiber` by its maximum or its minimum on that fiber. This file shows that
maximizing and minimizing points exist on every fiber, and deduces Lemma 6.10 in existential
form: if the influence of the fiber coordinate is at least `τ` and every atom of the fiber mass
has weight at least `α`, the upper replacement raises the mean by at least `ατ` and the lower
replacement lowers it by at least `ατ`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Base Fiber : Type*}

/-- On a finite nonempty fiber type, there is a choice `upper b` of a point maximizing
`f (b, ·)` for every `b`. -/
theorem exists_fiberUpperSelector
    [Fintype Base] [Fintype Fiber] [Nonempty Fiber]
    (f : Base × Fiber → ℝ) :
    ∃ upper : Base → Fiber,
      ∀ b : Base, ∀ a : Fiber, f (b, a) ≤ f (b, upper b) := by
  classical
  have hmax :
      ∀ b : Base, ∃ a ∈ (Finset.univ : Finset Fiber),
        ∀ a' ∈ (Finset.univ : Finset Fiber), f (b, a') ≤ f (b, a) := by
    intro b
    exact Finset.exists_max_image
      (s := (Finset.univ : Finset Fiber))
      (f := fun a : Fiber => f (b, a))
      Finset.univ_nonempty
  choose upper _hupper_mem hupper using hmax
  refine ⟨upper, ?_⟩
  intro b a
  exact hupper b a (Finset.mem_univ a)

/-- On a finite nonempty fiber type, there is a choice `lower b` of a point minimizing
`f (b, ·)` for every `b`. -/
theorem exists_fiberLowerSelector
    [Fintype Base] [Fintype Fiber] [Nonempty Fiber]
    (f : Base × Fiber → ℝ) :
    ∃ lower : Base → Fiber,
      ∀ b : Base, ∀ a : Fiber, f (b, lower b) ≤ f (b, a) := by
  classical
  have hmin :
      ∀ b : Base, ∃ a ∈ (Finset.univ : Finset Fiber),
        ∀ a' ∈ (Finset.univ : Finset Fiber), f (b, a) ≤ f (b, a') := by
    intro b
    exact Finset.exists_min_image
      (s := (Finset.univ : Finset Fiber))
      (f := fun a : Fiber => f (b, a))
      Finset.univ_nonempty
  choose lower _hlower_mem hlower using hmin
  refine ⟨lower, ?_⟩
  intro b a
  exact hlower b a (Finset.mem_univ a)

/--
Lemma 6.10 for the upper replacement, in existential form: if `f` is `[0,1]`-valued, every atom
of `Pfiber` has weight at least `α ≥ 0`, and the fiber coordinate has influence at least `τ`,
then there is a choice `upper` of fiber maximizers such that replacing `f (b, ·)` by its maximum
`f (b, upper b)` raises the mean of `f` by at least `ατ`.
-/
theorem exists_upperReplacement_avg_ge_avg_add
    [Fintype Base] [Fintype Fiber] [Nonempty Fiber]
    {Pbase : FiniteProbabilityMass Base}
    {Pfiber : FiniteProbabilityMass Fiber} {α τ : ℝ}
    (hα_nonneg : 0 ≤ α) (hα : atomMassAtLeast Pfiber α)
    (f : Base × Fiber → ℝ)
    (hf0 : ∀ z : Base × Fiber, 0 ≤ f z)
    (hf1 : ∀ z : Base × Fiber, f z ≤ 1)
    (hτ : τ ≤ coordinateInfluence Pbase Pfiber f) :
    ∃ upper : Base → Fiber,
      (∀ b : Base, ∀ a : Fiber, f (b, a) ≤ f (b, upper b)) ∧
      (productMass Pbase Pfiber).avg (fiberUpperReplacement f upper)
        ≥ (productMass Pbase Pfiber).avg f + α * τ := by
  rcases exists_fiberUpperSelector (Base := Base) (Fiber := Fiber) f with
    ⟨upper, hupper⟩
  refine ⟨upper, hupper, ?_⟩
  exact upperReplacement_avg_ge_avg_add
    hα_nonneg hα f upper hf0 hf1 hupper hτ

/--
Lemma 6.10 for the lower replacement, in existential form: under the same hypotheses there is a
choice `lower` of fiber minimizers such that replacing `f (b, ·)` by its minimum
`f (b, lower b)` lowers the mean of `f` by at least `ατ`.
-/
theorem exists_lowerReplacement_avg_le_avg_sub
    [Fintype Base] [Fintype Fiber] [Nonempty Fiber]
    {Pbase : FiniteProbabilityMass Base}
    {Pfiber : FiniteProbabilityMass Fiber} {α τ : ℝ}
    (hα_nonneg : 0 ≤ α) (hα : atomMassAtLeast Pfiber α)
    (f : Base × Fiber → ℝ)
    (hf0 : ∀ z : Base × Fiber, 0 ≤ f z)
    (hf1 : ∀ z : Base × Fiber, f z ≤ 1)
    (hτ : τ ≤ coordinateInfluence Pbase Pfiber f) :
    ∃ lower : Base → Fiber,
      (∀ b : Base, ∀ a : Fiber, f (b, lower b) ≤ f (b, a)) ∧
      (productMass Pbase Pfiber).avg (fiberLowerReplacement f lower)
        ≤ (productMass Pbase Pfiber).avg f - α * τ := by
  rcases exists_fiberLowerSelector (Base := Base) (Fiber := Fiber) f with
    ⟨lower, hlower⟩
  refine ⟨lower, hlower, ?_⟩
  exact lowerReplacement_avg_le_avg_sub
    hα_nonneg hα f lower hf0 hf1 hlower hτ

end FiniteProbabilityMass

end

end Invariance.Mossel
