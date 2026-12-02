import Probability.Average.Lemmas

/-!
# Conditional mean-zero finite-average lemmas

Lemmas 4.1, 4.5 and 5.1 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), repeatedly use the same probability step: after a
change of variables, one factor has zero average over a fresh independent coordinate, while the
other factors do not depend on that coordinate, so the whole average vanishes. This file proves
these finite-average facts for two-, three- and four-fold products.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open scoped BigOperators

/--
If the conditional average of `h` over the fresh coordinate is zero, multiplying
by a factor that depends only on the base coordinate still has zero nested
average.
-/
theorem avg_avg_mul_of_left_conditional_avg_zero {A B : Type*}
    [Fintype A] [Fintype B] {h : A → B → ℝ} {g : B → ℝ}
    (hzero : ∀ b, Probability.avg (fun a : A => h a b) = 0) :
    Probability.avg (fun b : B => Probability.avg (fun a : A => h a b * g b)) = 0 := by
  calc
    Probability.avg (fun b : B => Probability.avg (fun a : A => h a b * g b))
        = Probability.avg (fun b : B => g b * Probability.avg (fun a : A => h a b)) := by
          apply Probability.avg_eq_of_const
          intro b
          calc
            Probability.avg (fun a : A => h a b * g b)
                = Probability.avg (fun a : A => g b * h a b) := by
                  apply Probability.avg_eq_of_const
                  intro a
                  ring
            _ = g b * Probability.avg (fun a : A => h a b) := by
                  rw [Probability.avg_mul_left]
    _ = Probability.avg (fun _ : B => 0) := by
          apply Probability.avg_eq_of_const
          intro b
          rw [hzero b]
          ring
    _ = 0 := by
          simp [Probability.avg]

/--
Same as `avg_avg_mul_of_left_conditional_avg_zero`, with the fixed factor written
on the left.
-/
theorem avg_avg_mul_left_of_conditional_avg_zero {A B : Type*}
    [Fintype A] [Fintype B] {h : A → B → ℝ} {g : B → ℝ}
    (hzero : ∀ b, Probability.avg (fun a : A => h a b) = 0) :
    Probability.avg (fun b : B => Probability.avg (fun a : A => g b * h a b)) = 0 := by
  calc
    Probability.avg (fun b : B => Probability.avg (fun a : A => g b * h a b))
        = Probability.avg (fun b : B => Probability.avg (fun a : A => h a b * g b)) := by
          apply Probability.avg_eq_of_const
          intro b
          apply Probability.avg_eq_of_const
          intro a
          ring
    _ = 0 := avg_avg_mul_of_left_conditional_avg_zero hzero

/--
Pair-correlation vanishing in the shape of TR18-006 Lemma 4.1 after the row-space
change of variables: the first factor has zero average over its fresh coordinate.
-/
theorem pair_correlation_eq_zero_of_left_conditional_avg_zero {Shared Fresh₁ Fresh₂ : Type*}
    [Fintype Shared] [Fintype Fresh₁] [Fintype Fresh₂]
    {f : Shared → Fresh₁ → ℝ} {g : Shared → Fresh₂ → ℝ}
    (hzero : ∀ s, Probability.avg (fun u : Fresh₁ => f s u) = 0) :
    Probability.avg (fun s : Shared =>
      Probability.avg (fun w : Fresh₂ =>
        Probability.avg (fun u : Fresh₁ => f s u * g s w))) = 0 := by
  calc
    Probability.avg (fun s : Shared =>
      Probability.avg (fun w : Fresh₂ =>
        Probability.avg (fun u : Fresh₁ => f s u * g s w)))
        = Probability.avg (fun _ : Shared => 0) := by
          apply Probability.avg_eq_of_const
          intro s
          exact avg_avg_mul_of_left_conditional_avg_zero (B := Fresh₂)
            (h := fun u w => f s u) (g := fun w => g s w) (fun _ => hzero s)
    _ = 0 := by
          simp [Probability.avg]

/--
Triple-correlation vanishing in the shape of TR18-006 Lemma 4.5: two factors
depend only on the base variables, and the third factor has zero average over a
fresh coordinate.
-/
theorem triple_correlation_eq_zero_of_fresh_conditional_avg_zero {Base Fresh : Type*}
    [Fintype Base] [Fintype Fresh]
    {f₁ f₂ : Base → ℝ} {h : Fresh → Base → ℝ}
    (hzero : ∀ b, Probability.avg (fun w : Fresh => h w b) = 0) :
    Probability.avg (fun b : Base =>
      Probability.avg (fun w : Fresh => f₁ b * f₂ b * h w b)) = 0 := by
  calc
    Probability.avg (fun b : Base =>
      Probability.avg (fun w : Fresh => f₁ b * f₂ b * h w b))
        = Probability.avg (fun b : Base =>
            Probability.avg (fun w : Fresh => (f₁ b * f₂ b) * h w b)) := by
          apply Probability.avg_eq_of_const
          intro b
          apply Probability.avg_eq_of_const
          intro w
          ring
    _ = 0 := avg_avg_mul_left_of_conditional_avg_zero
          (A := Fresh) (B := Base) (h := h) (g := fun b => f₁ b * f₂ b) hzero

/--
Four-correlation vanishing in the shape of TR18-006 Lemma 5.1: three factors
depend only on the base variables, and the fourth factor has zero average over a
fresh coordinate.
-/
theorem four_correlation_eq_zero_of_fresh_conditional_avg_zero {Base Fresh : Type*}
    [Fintype Base] [Fintype Fresh]
    {f₁ f₂ f₃ : Base → ℝ} {h : Fresh → Base → ℝ}
    (hzero : ∀ b, Probability.avg (fun w : Fresh => h w b) = 0) :
    Probability.avg (fun b : Base =>
      Probability.avg (fun w : Fresh => f₁ b * f₂ b * f₃ b * h w b)) = 0 := by
  calc
    Probability.avg (fun b : Base =>
      Probability.avg (fun w : Fresh => f₁ b * f₂ b * f₃ b * h w b))
        = Probability.avg (fun b : Base =>
            Probability.avg (fun w : Fresh => ((f₁ b * f₂ b) * f₃ b) * h w b)) := by
          apply Probability.avg_eq_of_const
          intro b
          apply Probability.avg_eq_of_const
          intro w
          ring
    _ = 0 := avg_avg_mul_left_of_conditional_avg_zero
          (A := Fresh) (B := Base) (h := h) (g := fun b => (f₁ b * f₂ b) * f₃ b) hzero

end Grassmann.Pseudorandom
