import Probability.Events.Product

/-!
# Uniform random-function marginals

If a finite table `choice : X → Y` (or a dependent table `(x : X) → Y x`) is sampled uniformly,
its value at a fixed index is uniform, and so is its value at an index `index z` computed from an
independent sample `z`, conditionally on `z`.

The dependent fixed-index marginal is proved first, by splitting the table into its value at the
index and the rest; the two sampled-index marginals apply it in each fiber of `z` (with a
constant family `Y` for ordinary tables). These are used for random plane assignments such as
Claim 4.16 of Dinur–Fischer–Kindler–Raz–Safra, *PCP characterizations of NP: towards a
polynomially-small error-probability* (Computational Complexity 2011).
-/

namespace Probability

noncomputable section

/-- Split a finite function into its value at one coordinate and its values away from
that coordinate. -/
def functionEvalSplitEquiv {X Y : Type*} [DecidableEq X] (x₀ : X) :
    (X → Y) ≃ Y × ({x : X // x ≠ x₀} → Y) where
  toFun choice := (choice x₀, fun x => choice x.1)
  invFun sample := fun x =>
    if hx : x = x₀ then sample.1 else sample.2 ⟨x, hx⟩
  left_inv choice := by
    funext x
    by_cases hx : x = x₀
    · simp [hx]
    · simp [hx]
  right_inv sample := by
    ext x
    · simp
    · simp [x.2]

/-- Dependent version of `functionEvalSplitEquiv`: split a dependent finite table into
its value at one coordinate and the remaining coordinates. -/
def dependentFunctionEvalSplitEquiv {X : Type*} {Y : X → Type*} [DecidableEq X]
    (x₀ : X) :
    ((x : X) → Y x) ≃ Y x₀ × ((x : {x : X // x ≠ x₀}) → Y x.1) where
  toFun choice := (choice x₀, fun x => choice x.1)
  invFun sample := fun x => by
    by_cases hx : x = x₀
    · subst x
      exact sample.1
    · exact sample.2 ⟨x, hx⟩
  left_inv choice := by
    funext x
    by_cases hx : x = x₀
    · subst x
      simp
    · simp [hx]
  right_inv sample := by
    ext x
    · simp
    · simp [x.2]

/--
Fixed-index marginal of a uniform dependent function.

If a full dependent table `choice : (x : X) → Y x` is sampled uniformly, then
its value at one fixed index `x₀` is uniformly distributed over the fiber
`Y x₀`.
-/
theorem eventProb_dependentRandomFunction_fixedIndex_event_eq
    {X : Type*} {Y : X → Type*} [Fintype X] [DecidableEq X]
    [∀ x : X, Fintype (Y x)] [∀ x : X, Nonempty (Y x)]
    (x₀ : X) (E : Y x₀ → Prop) :
    eventProb (fun choice : (x : X) → Y x => E (choice x₀)) =
      eventProb E := by
  classical
  have : Nonempty ((x : {x : X // x ≠ x₀}) → Y x.1) := inferInstance
  refine (eventProb_equiv
    (dependentFunctionEvalSplitEquiv (Y := Y) x₀)
    (fun choice : (x : X) → Y x => E (choice x₀))
    (fun sample : Y x₀ × ((x : {x : X // x ≠ x₀}) → Y x.1) => E sample.1)
    ?_).trans ?_
  · intro choice
    rfl
  · rw [eventProb_prod_eq_avg_right]
    have hconst :
        Probability.avg (fun y : Y x₀ =>
          eventProb (fun _rest : (x : {x : X // x ≠ x₀}) → Y x.1 => E y)) =
          Probability.avg (fun y : Y x₀ => propIndicator (E y)) := by
      apply congrArg Probability.avg
      funext y
      exact eventProb_const
        (Ω := (x : {x : X // x ≠ x₀}) → Y x.1) (P := E y)
    rw [hconst]
    rfl

/--
Finite random-function marginal with an arbitrary sampled index map.

If a table `choice : X → Y` is sampled uniformly and independently from `z : Z`,
then `choice (index z)` is uniform over `Y` after conditioning on the sampled
`z`.  The map `index` need not be injective or uniform.  This is the finite
probability step behind random plane assignments such as Claim 4.16 of
Dinur–Fischer–Kindler–Raz–Safra, *PCP characterizations of NP: towards a polynomially-small
error-probability*.
-/
theorem eventProb_randomFunction_evalAt_event_eq_product
    {X Y Z : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z]
    (index : Z → X) (E : Z → Y → Prop) :
    eventProb (fun sample : (X → Y) × Z =>
      E sample.2 (sample.1 (index sample.2))) =
        eventProb (fun sample : Z × Y => E sample.1 sample.2) := by
  classical
  have hfiber :
      ∀ z : Z,
        eventProb (fun choice : X → Y => E z (choice (index z))) =
          eventProb (fun y : Y => E z y) := by
    intro z
    exact eventProb_dependentRandomFunction_fixedIndex_event_eq
      (Y := fun _ : X => Y) (index z) (E z)
  calc
    eventProb (fun sample : (X → Y) × Z =>
        E sample.2 (sample.1 (index sample.2)))
        = Probability.avg (fun z : Z =>
            eventProb (fun choice : X → Y => E z (choice (index z)))) := by
          rw [eventProb_prod_eq_avg_left]
    _ = Probability.avg (fun z : Z => eventProb (fun y : Y => E z y)) := by
          apply congrArg Probability.avg
          funext z
          exact hfiber z
    _ = eventProb (fun sample : Z × Y => E sample.1 sample.2) := by
          rw [eventProb_prod_eq_avg_right]


/--
Dependent random-function marginal with an arbitrary sampled index map.

If a dependent table `choice : (x : X) → Y x` is sampled uniformly and
independently from `z : Z`, then `choice (index z)` is uniform over the fiber
`Y (index z)` after conditioning on `z`.  This is the finite probability
step for arguments that choose a plane-dependent object, such as the choice of a
containing chart for each sampled plane in Claim 4.16 of Dinur–Fischer–Kindler–Raz–Safra.
-/
theorem eventProb_dependentRandomFunction_evalAt_event_eq_avg
    {X Z : Type*} {Y : X → Type*} [Fintype X] [DecidableEq X]
    [∀ x : X, Fintype (Y x)] [∀ x : X, Nonempty (Y x)] [Fintype Z] [Nonempty Z]
    (index : Z → X) (E : (z : Z) → Y (index z) → Prop) :
    eventProb (fun sample : ((x : X) → Y x) × Z =>
      E sample.2 (sample.1 (index sample.2))) =
        Probability.avg (fun z : Z => eventProb (fun y : Y (index z) => E z y)) := by
  classical
  have hfiber :
      ∀ z : Z,
        eventProb (fun choice : (x : X) → Y x => E z (choice (index z))) =
          eventProb (fun y : Y (index z) => E z y) := by
    intro z
    exact eventProb_dependentRandomFunction_fixedIndex_event_eq (index z) (E z)
  calc
    eventProb (fun sample : ((x : X) → Y x) × Z =>
        E sample.2 (sample.1 (index sample.2)))
        = Probability.avg (fun z : Z =>
            eventProb (fun choice : (x : X) → Y x => E z (choice (index z)))) := by
          rw [eventProb_prod_eq_avg_left]
    _ = Probability.avg (fun z : Z => eventProb (fun y : Y (index z) => E z y)) := by
          apply congrArg Probability.avg
          funext z
          exact hfiber z


end

end Probability
