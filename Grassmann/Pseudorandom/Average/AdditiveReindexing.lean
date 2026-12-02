import Probability.Average.Lemmas
import Mathlib.Tactic

/-!
# Finite additive reindexing

Sections 6 and 7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), repeatedly clear additive shifts such as `D + σ(B,Z)` or `W + σ(B)`
while summing or averaging over the shifted variable.  This file proves the corresponding facts:
a sum or uniform average over a finite additive group is invariant under translation of the
variable, also coordinatewise for tuples and for two variables at once.
-/

noncomputable section

open scoped BigOperators

namespace Grassmann.Pseudorandom

/-- Translating a finite additive-group variable on the right preserves a full sum. -/
theorem sum_add_right_eq_sum {A M : Type*} [AddGroup A] [Fintype A] [AddCommMonoid M]
    (c : A) (f : A → M) :
    (∑ x : A, f (x + c)) = ∑ x : A, f x := by
  exact Equiv.sum_comp (Equiv.addRight c) f

/--
Translating a finite commutative additive-group variable on the left preserves
a full sum.
-/
theorem sum_add_left_eq_sum {A M : Type*} [AddCommGroup A] [Fintype A] [AddCommMonoid M]
    (c : A) (f : A → M) :
    (∑ x : A, f (c + x)) = ∑ x : A, f x := by
  simpa only [add_comm c] using (sum_add_right_eq_sum (A := A) (M := M) c f)

/-- Translating a finite additive-group variable on the right preserves a uniform average. -/
theorem avg_add_right_eq_avg {A : Type*} [AddGroup A] [Fintype A]
    (c : A) (f : A → ℝ) :
    Probability.avg (fun x : A => f (x + c)) = Probability.avg f := by
  unfold Probability.avg
  rw [sum_add_right_eq_sum]

/--
Translating a finite commutative additive-group variable on the left preserves
a uniform average.
-/
theorem avg_add_left_eq_avg {A : Type*} [AddCommGroup A] [Fintype A]
    (c : A) (f : A → ℝ) :
    Probability.avg (fun x : A => f (c + x)) = Probability.avg f := by
  unfold Probability.avg
  rw [sum_add_left_eq_sum]

/--
Coordinatewise translation of a finite tuple variable preserves a full sum.
This is the form used when a `σ` term is added to one of the paper's tuple
variables and then cleared by reindexing over all tuple values.
-/
theorem sum_coordinatewise_add_right_eq_sum {ι A M : Type*} [Fintype ι]
    [DecidableEq ι] [AddCommGroup A] [Fintype A] [AddCommMonoid M]
    (c : ι → A) (f : (ι → A) → M) :
    (∑ x : ι → A, f (fun i => x i + c i)) = ∑ x : ι → A, f x := by
  change (∑ x : ι → A, f (x + c)) = ∑ x : ι → A, f x
  exact sum_add_right_eq_sum (A := ι → A) (M := M) c f

/--
Coordinatewise translation of a finite tuple variable preserves a uniform
average.
-/
theorem avg_coordinatewise_add_right_eq_avg {ι A : Type*} [Fintype ι]
    [DecidableEq ι] [AddCommGroup A] [Fintype A]
    (c : ι → A) (f : (ι → A) → ℝ) :
    Probability.avg (fun x : ι → A => f (fun i => x i + c i)) = Probability.avg f := by
  change Probability.avg (fun x : ι → A => f (x + c)) = Probability.avg f
  exact avg_add_right_eq_avg (A := ι → A) c f

/--
Right translations in two independently summed finite additive variables can
be cleared one variable at a time.
-/
theorem sum_two_add_right_eq_sum {A B M : Type*} [AddGroup A] [Fintype A]
    [AddGroup B] [Fintype B] [AddCommMonoid M] (ca : A) (cb : B)
    (f : A → B → M) :
    (∑ x : A, ∑ y : B, f (x + ca) (y + cb)) =
      ∑ x : A, ∑ y : B, f x y := by
  rw [sum_add_right_eq_sum (A := A) (M := M) ca
    (fun x => ∑ y : B, f x (y + cb))]
  apply Finset.sum_congr rfl
  intro x _
  rw [sum_add_right_eq_sum (A := B) (M := M) cb (f x)]

/--
Right translations in two independently averaged finite additive variables can
be cleared one variable at a time.
-/
theorem avg_two_add_right_eq_avg {A B : Type*} [AddGroup A] [Fintype A]
    [AddGroup B] [Fintype B] (ca : A) (cb : B) (f : A → B → ℝ) :
    Probability.avg (fun x : A => Probability.avg (fun y : B => f (x + ca) (y + cb))) =
      Probability.avg (fun x : A => Probability.avg (fun y : B => f x y)) := by
  rw [avg_add_right_eq_avg (A := A) ca
    (fun x => Probability.avg (fun y : B => f x (y + cb)))]
  apply congrArg Probability.avg
  funext x
  rw [avg_add_right_eq_avg (A := B) cb (f x)]

end Grassmann.Pseudorandom
