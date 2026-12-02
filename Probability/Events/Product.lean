import Probability.Events.Basic
import Probability.Average.Fubini

/-!
# Probability identities and bounds for finite products

Uniform event probabilities over a product `A × B` are the average of either coordinate's fiber
probabilities (Fubini). Consequently a uniform bound on the fiber probabilities bounds the
probability of the event on the whole product; this is also stated for the three fibers of a
triple product `A × (B × C)`.
-/

noncomputable section

namespace Probability

/--
Uniform probability over a finite product equals the average of the right
fiber probabilities.
-/
theorem eventProb_prod_eq_avg_right {A B : Type*} [Fintype A] [Fintype B]
    (E : A × B → Prop) :
    eventProb E = Probability.avg (fun a : A => eventProb (fun b : B => E (a, b))) := by
  classical
  exact Probability.avg_prod_eq_avg_right (fun p : A × B => if E p then (1 : ℝ) else 0)

/--
Fiber-to-product probability lift: if every right fiber has bad-event
probability at most `δ`, then the product event has
probability at most `δ`.
-/
theorem eventProb_prod_le_of_right_fiber_bound {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty A]
    (E : A × B → Prop) {δ : ℝ}
    (h : ∀ a : A, eventProb (fun b : B => E (a, b)) ≤ δ) :
    eventProb E ≤ δ := by
  rw [eventProb_prod_eq_avg_right]
  calc
    Probability.avg (fun a : A => eventProb (fun b : B => E (a, b)))
        ≤ Probability.avg (fun _ : A => δ) := Probability.avg_le_avg h
    _ = δ := Probability.avg_const δ

/--
Uniform probability over a finite product also equals the average of the
left fiber probabilities.
-/
theorem eventProb_prod_eq_avg_left {A B : Type*} [Fintype A] [Fintype B]
    (E : A × B → Prop) :
    eventProb E = Probability.avg (fun b : B => eventProb (fun a : A => E (a, b))) := by
  classical
  exact Probability.avg_prod_eq_avg_left (fun p : A × B => if E p then (1 : ℝ) else 0)

/--
Fiber-to-product probability lift for the left coordinate: if every left
fiber has bad-event probability at most `δ`, then the product event has
probability at most `δ`.
-/
theorem eventProb_prod_le_of_left_fiber_bound {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty B]
    (E : A × B → Prop) {δ : ℝ}
    (h : ∀ b : B, eventProb (fun a : A => E (a, b)) ≤ δ) :
    eventProb E ≤ δ := by
  rw [eventProb_prod_eq_avg_left]
  calc
    Probability.avg (fun b : B => eventProb (fun a : A => E (a, b)))
        ≤ Probability.avg (fun _ : B => δ) := Probability.avg_le_avg h
    _ = δ := Probability.avg_const δ

/--
For a finite product `A × (B × C)`,
a uniform bound on the probabilities of the `C`-fibers bounds the probability on the product.
-/
theorem eventProb_prod_rightAssoc_le_of_last_fiber_bound
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty A] [Nonempty B]
    (E : A × (B × C) → Prop) {δ : ℝ}
    (h : ∀ (a : A) (b : B), eventProb (fun c : C => E (a, (b, c))) ≤ δ) :
    eventProb E ≤ δ := by
  apply eventProb_prod_le_of_right_fiber_bound (A := A) (B := B × C) E
  intro a
  exact eventProb_prod_le_of_right_fiber_bound (A := B) (B := C)
    (fun bc : B × C => E (a, bc)) (h a)

/--
For a finite product `A × (B × C)`,
a uniform bound on the probabilities of the `B`-fibers bounds the probability on the product.
-/
theorem eventProb_prod_rightAssoc_le_of_middle_fiber_bound
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty A] [Nonempty C]
    (E : A × (B × C) → Prop) {δ : ℝ}
    (h : ∀ (a : A) (c : C), eventProb (fun b : B => E (a, (b, c))) ≤ δ) :
    eventProb E ≤ δ := by
  apply eventProb_prod_le_of_right_fiber_bound (A := A) (B := B × C) E
  intro a
  exact eventProb_prod_le_of_left_fiber_bound (A := B) (B := C)
    (fun bc : B × C => E (a, bc)) (h a)

/--
For a finite product `A × (B × C)`,
a uniform bound on the probabilities of the `A`-fibers bounds the probability on the product.
-/
theorem eventProb_prod_rightAssoc_le_of_first_fiber_bound
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty B] [Nonempty C]
    (E : A × (B × C) → Prop) {δ : ℝ}
    (h : ∀ (b : B) (c : C), eventProb (fun a : A => E (a, (b, c))) ≤ δ) :
    eventProb E ≤ δ := by
  exact eventProb_prod_le_of_left_fiber_bound (A := A) (B := B × C)
    E (fun bc => h bc.1 bc.2)

end Probability
