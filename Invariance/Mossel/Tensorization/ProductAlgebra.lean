import Invariance.Mossel.Tensorization.Markov
import Invariance.Mossel.CorrelatedSpaces.CondExp

/-!
# Product correlation algebra

This file develops the finite two-coordinate product estimates behind
Mossel's Propositions 2.12 and 2.13.

The first results are the product-marginal and separable-function
second-moment identities used for the Efron-Stein tensor pieces. For factor laws with full
left support and maximal-correlation bounds `ρ` and `σ`, the product Markov operator then shrinks
the second moment of a right-centered observable of the first (second) coordinate by `ρ²`
(`σ²`), and of a pure tensor `g₁ ⊗ g₂` with both factors centered by `(ρσ)²`
(`pairTensorMass_markovSecondMoment_mul_le`).
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {X₁ Y₁ X₂ Y₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]

theorem prod_avg_mul
    (P : FiniteProbabilityMass X₁) (Q : FiniteProbabilityMass X₂)
    (f : X₁ → ℝ) (g : X₂ → ℝ) :
    (P.prod Q).avg (fun x : X₁ × X₂ => f x.1 * g x.2)
      = P.avg f * Q.avg g := by
  calc
    (P.prod Q).avg (fun x : X₁ × X₂ => f x.1 * g x.2)
        =
      P.avg (fun x : X₁ => Q.avg (fun y : X₂ => f x * g y)) := by
        exact Probability.FiniteProbabilityMass.prod_avg P Q
          (fun x : X₁ => fun y : X₂ => f x * g y)
    _ 
        = P.avg (fun x : X₁ => f x * Q.avg g) := by
        refine congrArg P.avg ?_
        funext x
        unfold Probability.FiniteProbabilityMass.avg
        calc
          (∑ y : X₂, Q.weight y * (f x * g y))
              = ∑ y : X₂, f x * (Q.weight y * g y) := by
              refine Finset.sum_congr rfl ?_
              intro y _hy
              ring
          _ = f x * ∑ y : X₂, Q.weight y * g y := by
              rw [Finset.mul_sum]
    _ = P.avg f * Q.avg g := by
        unfold Probability.FiniteProbabilityMass.avg
        calc
          (∑ x : X₁, P.weight x * (f x * ∑ y : X₂, Q.weight y * g y))
              = ∑ x : X₁, (P.weight x * f x) *
                  ∑ y : X₂, Q.weight y * g y := by
              refine Finset.sum_congr rfl ?_
              intro x _hx
              ring
          _ =
              (∑ x : X₁, P.weight x * f x) *
                ∑ y : X₂, Q.weight y * g y := by
              rw [Finset.sum_mul]

theorem prod_secondMoment_mul
    (P : FiniteProbabilityMass X₁) (Q : FiniteProbabilityMass X₂)
    (f : X₁ → ℝ) (g : X₂ → ℝ) :
    (P.prod Q).secondMoment (fun x : X₁ × X₂ => f x.1 * g x.2)
      = P.secondMoment f * Q.secondMoment g := by
  unfold Probability.FiniteProbabilityMass.secondMoment
  calc
    (P.prod Q).avg
        (fun x : X₁ × X₂ => (f x.1 * g x.2) ^ (2 : ℕ))
        =
      (P.prod Q).avg
        (fun x : X₁ × X₂ => f x.1 ^ (2 : ℕ) * g x.2 ^ (2 : ℕ)) := by
        refine congrArg (Probability.FiniteProbabilityMass.avg (P.prod Q)) ?_
        funext x
        ring
    _ = P.avg (fun x : X₁ => f x ^ (2 : ℕ)) *
        Q.avg (fun x : X₂ => g x ^ (2 : ℕ)) :=
        prod_avg_mul P Q
          (fun x : X₁ => f x ^ (2 : ℕ))
          (fun x : X₂ => g x ^ (2 : ℕ))

theorem secondMoment_const_one (P : FiniteProbabilityMass X₁) :
    P.secondMoment (fun _ : X₁ => (1 : ℝ)) = 1 := by
  unfold Probability.FiniteProbabilityMass.secondMoment
  simp
  exact Probability.FiniteProbabilityMass.avg_const P 1

theorem pairTensorMass_marginalLeft_avg
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (F : X₁ × X₂ → ℝ) :
    (marginalLeft (pairTensorMass P Q)).avg F =
      ((marginalLeft P).prod (marginalLeft Q)).avg F := by
  unfold Probability.FiniteProbabilityMass.avg
  refine Finset.sum_congr rfl ?_
  intro x _hx
  rw [pairTensorMass_marginalLeft_weight]
  rfl

theorem pairTensorMass_marginalRight_avg
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (F : Y₁ × Y₂ → ℝ) :
    (marginalRight (pairTensorMass P Q)).avg F =
      ((marginalRight P).prod (marginalRight Q)).avg F := by
  unfold Probability.FiniteProbabilityMass.avg
  refine Finset.sum_congr rfl ?_
  intro y _hy
  rw [pairTensorMass_marginalRight_weight]
  rfl

theorem pairTensorMass_marginalLeft_secondMoment_mul
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (f : X₁ → ℝ) (g : X₂ → ℝ) :
    (marginalLeft (pairTensorMass P Q)).secondMoment
        (fun x : X₁ × X₂ => f x.1 * g x.2)
      =
    (marginalLeft P).secondMoment f *
      (marginalLeft Q).secondMoment g := by
  unfold Probability.FiniteProbabilityMass.secondMoment
  rw [pairTensorMass_marginalLeft_avg]
  calc
    ((marginalLeft P).prod (marginalLeft Q)).avg
        (fun x : X₁ × X₂ => (f x.1 * g x.2) ^ (2 : ℕ))
        =
      ((marginalLeft P).prod (marginalLeft Q)).avg
        (fun x : X₁ × X₂ => f x.1 ^ (2 : ℕ) * g x.2 ^ (2 : ℕ)) := by
        refine congrArg
          (Probability.FiniteProbabilityMass.avg
            ((marginalLeft P).prod (marginalLeft Q))) ?_
        funext x
        ring
    _ =
      (marginalLeft P).avg (fun x : X₁ => f x ^ (2 : ℕ)) *
        (marginalLeft Q).avg (fun x : X₂ => g x ^ (2 : ℕ)) :=
        prod_avg_mul (marginalLeft P) (marginalLeft Q)
          (fun x : X₁ => f x ^ (2 : ℕ)) (fun x : X₂ => g x ^ (2 : ℕ))

theorem pairTensorMass_marginalRight_secondMoment_mul
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (f : Y₁ → ℝ) (g : Y₂ → ℝ) :
    (marginalRight (pairTensorMass P Q)).secondMoment
        (fun y : Y₁ × Y₂ => f y.1 * g y.2)
      =
    (marginalRight P).secondMoment f *
      (marginalRight Q).secondMoment g := by
  unfold Probability.FiniteProbabilityMass.secondMoment
  rw [pairTensorMass_marginalRight_avg]
  calc
    ((marginalRight P).prod (marginalRight Q)).avg
        (fun y : Y₁ × Y₂ => (f y.1 * g y.2) ^ (2 : ℕ))
        =
      ((marginalRight P).prod (marginalRight Q)).avg
        (fun y : Y₁ × Y₂ => f y.1 ^ (2 : ℕ) * g y.2 ^ (2 : ℕ)) := by
        refine congrArg
          (Probability.FiniteProbabilityMass.avg
            ((marginalRight P).prod (marginalRight Q))) ?_
        funext y
        ring
    _ =
      (marginalRight P).avg (fun y : Y₁ => f y ^ (2 : ℕ)) *
        (marginalRight Q).avg (fun y : Y₂ => g y ^ (2 : ℕ)) :=
        prod_avg_mul (marginalRight P) (marginalRight Q)
          (fun y : Y₁ => f y ^ (2 : ℕ)) (fun y : Y₂ => g y ^ (2 : ℕ))

theorem pairTensorMass_markovRightToLeft_fst
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (hPleft : ∀ x : X₁, (marginalLeft P).weight x ≠ 0)
    (hQleft : ∀ x : X₂, (marginalLeft Q).weight x ≠ 0)
    (g : Y₁ → ℝ) (x : X₁ × X₂) :
    markovRightToLeft (pairTensorMass P Q) (fun y : Y₁ × Y₂ => g y.1) x =
      markovRightToLeft P g x.1 := by
  have hmul :=
    pairTensorMass_markovRightToLeft_mul
      P Q hPleft hQleft g (fun _ : Y₂ => (1 : ℝ)) x
  have hone :
      markovRightToLeft Q (fun _ : Y₂ => (1 : ℝ)) x.2 = 1 :=
    markovRightToLeft_const Q hQleft x.2
  simpa [hone] using hmul

theorem pairTensorMass_markovRightToLeft_snd
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (hPleft : ∀ x : X₁, (marginalLeft P).weight x ≠ 0)
    (hQleft : ∀ x : X₂, (marginalLeft Q).weight x ≠ 0)
    (g : Y₂ → ℝ) (x : X₁ × X₂) :
    markovRightToLeft (pairTensorMass P Q) (fun y : Y₁ × Y₂ => g y.2) x =
      markovRightToLeft Q g x.2 := by
  have hmul :=
    pairTensorMass_markovRightToLeft_mul
      P Q hPleft hQleft (fun _ : Y₁ => (1 : ℝ)) g x
  have hone :
      markovRightToLeft P (fun _ : Y₁ => (1 : ℝ)) x.1 = 1 :=
    markovRightToLeft_const P hPleft x.1
  simpa [hone] using hmul

theorem pairTensorMass_marginalRight_secondMoment_fst
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (g : Y₁ → ℝ) :
    (marginalRight (pairTensorMass P Q)).secondMoment
        (fun y : Y₁ × Y₂ => g y.1)
      =
    (marginalRight P).secondMoment g := by
  calc
    (marginalRight (pairTensorMass P Q)).secondMoment
        (fun y : Y₁ × Y₂ => g y.1)
        =
      (marginalRight (pairTensorMass P Q)).secondMoment
        (fun y : Y₁ × Y₂ => g y.1 * (1 : ℝ)) := by
        refine congrArg
          (Probability.FiniteProbabilityMass.secondMoment
            (marginalRight (pairTensorMass P Q))) ?_
        funext y
        ring
    _ =
      (marginalRight P).secondMoment g *
        (marginalRight Q).secondMoment (fun _ : Y₂ => (1 : ℝ)) := by
        exact pairTensorMass_marginalRight_secondMoment_mul
          P Q g (fun _ : Y₂ => (1 : ℝ))
    _ = (marginalRight P).secondMoment g := by
        rw [secondMoment_const_one]
        ring

theorem pairTensorMass_marginalRight_secondMoment_snd
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (g : Y₂ → ℝ) :
    (marginalRight (pairTensorMass P Q)).secondMoment
        (fun y : Y₁ × Y₂ => g y.2)
      =
    (marginalRight Q).secondMoment g := by
  calc
    (marginalRight (pairTensorMass P Q)).secondMoment
        (fun y : Y₁ × Y₂ => g y.2)
        =
      (marginalRight (pairTensorMass P Q)).secondMoment
        (fun y : Y₁ × Y₂ => (1 : ℝ) * g y.2) := by
        refine congrArg
          (Probability.FiniteProbabilityMass.secondMoment
            (marginalRight (pairTensorMass P Q))) ?_
        funext y
        ring
    _ =
      (marginalRight P).secondMoment (fun _ : Y₁ => (1 : ℝ)) *
        (marginalRight Q).secondMoment g := by
        exact pairTensorMass_marginalRight_secondMoment_mul
          P Q (fun _ : Y₁ => (1 : ℝ)) g
    _ = (marginalRight Q).secondMoment g := by
        rw [secondMoment_const_one]
        ring

/--
If both factor laws have full left support and `P` has maximal-correlation bound `ρ`, the product
Markov operator shrinks the second moment of a right-centered observable `g(y₁)` of the first
right coordinate by the factor `ρ²`.
-/
theorem pairTensorMass_markovSecondMoment_fst_le
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (hPleft : ∀ x : X₁, (marginalLeft P).weight x ≠ 0)
    (hQleft : ∀ x : X₂, (marginalLeft Q).weight x ≠ 0)
    {ρ : ℝ} (hP : P.PairMaximalCorrelationAtMost ρ)
    {g : Y₁ → ℝ} (hg : (marginalRight P).avg g = 0) :
    (marginalLeft (pairTensorMass P Q)).secondMoment
        (markovRightToLeft (pairTensorMass P Q)
          (fun y : Y₁ × Y₂ => g y.1))
      ≤
    ρ ^ (2 : ℕ) *
      (marginalRight (pairTensorMass P Q)).secondMoment
        (fun y : Y₁ × Y₂ => g y.1) := by
  have hmarkov :
      markovRightToLeft (pairTensorMass P Q) (fun y : Y₁ × Y₂ => g y.1)
        =
      fun x : X₁ × X₂ => markovRightToLeft P g x.1 := by
    funext x
    exact pairTensorMass_markovRightToLeft_fst P Q hPleft hQleft g x
  rw [hmarkov]
  calc
    (marginalLeft (pairTensorMass P Q)).secondMoment
        (fun x : X₁ × X₂ => markovRightToLeft P g x.1)
        =
      (marginalLeft (pairTensorMass P Q)).secondMoment
        (fun x : X₁ × X₂ => markovRightToLeft P g x.1 * (1 : ℝ)) := by
        refine congrArg
          (Probability.FiniteProbabilityMass.secondMoment
            (marginalLeft (pairTensorMass P Q))) ?_
        funext x
        ring
    _ =
      (marginalLeft P).secondMoment (markovRightToLeft P g) *
        (marginalLeft Q).secondMoment (fun _ : X₂ => (1 : ℝ)) := by
        exact pairTensorMass_marginalLeft_secondMoment_mul
          P Q (markovRightToLeft P g) (fun _ : X₂ => (1 : ℝ))
    _ =
      (marginalLeft P).secondMoment (markovRightToLeft P g) := by
        rw [secondMoment_const_one]
        ring
    _ ≤ ρ ^ (2 : ℕ) * (marginalRight P).secondMoment g :=
        marginalLeft_secondMoment_markovRightToLeft_le_rho_sq
          P hPleft hP g hg
    _ =
      ρ ^ (2 : ℕ) *
        (marginalRight (pairTensorMass P Q)).secondMoment
          (fun y : Y₁ × Y₂ => g y.1) := by
        rw [pairTensorMass_marginalRight_secondMoment_fst]

/--
If both factor laws have full left support and `Q` has maximal-correlation bound `σ`, the product
Markov operator shrinks the second moment of a right-centered observable `g(y₂)` of the second
right coordinate by the factor `σ²`.
-/
theorem pairTensorMass_markovSecondMoment_snd_le
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (hPleft : ∀ x : X₁, (marginalLeft P).weight x ≠ 0)
    (hQleft : ∀ x : X₂, (marginalLeft Q).weight x ≠ 0)
    {σ : ℝ} (hQ : Q.PairMaximalCorrelationAtMost σ)
    {g : Y₂ → ℝ} (hg : (marginalRight Q).avg g = 0) :
    (marginalLeft (pairTensorMass P Q)).secondMoment
        (markovRightToLeft (pairTensorMass P Q)
          (fun y : Y₁ × Y₂ => g y.2))
      ≤
    σ ^ (2 : ℕ) *
      (marginalRight (pairTensorMass P Q)).secondMoment
        (fun y : Y₁ × Y₂ => g y.2) := by
  have hmarkov :
      markovRightToLeft (pairTensorMass P Q) (fun y : Y₁ × Y₂ => g y.2)
        =
      fun x : X₁ × X₂ => markovRightToLeft Q g x.2 := by
    funext x
    exact pairTensorMass_markovRightToLeft_snd P Q hPleft hQleft g x
  rw [hmarkov]
  calc
    (marginalLeft (pairTensorMass P Q)).secondMoment
        (fun x : X₁ × X₂ => markovRightToLeft Q g x.2)
        =
      (marginalLeft (pairTensorMass P Q)).secondMoment
        (fun x : X₁ × X₂ => (1 : ℝ) * markovRightToLeft Q g x.2) := by
        refine congrArg
          (Probability.FiniteProbabilityMass.secondMoment
            (marginalLeft (pairTensorMass P Q))) ?_
        funext x
        ring
    _ =
      (marginalLeft P).secondMoment (fun _ : X₁ => (1 : ℝ)) *
        (marginalLeft Q).secondMoment (markovRightToLeft Q g) := by
        exact pairTensorMass_marginalLeft_secondMoment_mul
          P Q (fun _ : X₁ => (1 : ℝ)) (markovRightToLeft Q g)
    _ =
      (marginalLeft Q).secondMoment (markovRightToLeft Q g) := by
        rw [secondMoment_const_one]
        ring
    _ ≤ σ ^ (2 : ℕ) * (marginalRight Q).secondMoment g :=
        marginalLeft_secondMoment_markovRightToLeft_le_rho_sq
          Q hQleft hQ g hg
    _ =
      σ ^ (2 : ℕ) *
        (marginalRight (pairTensorMass P Q)).secondMoment
          (fun y : Y₁ × Y₂ => g y.2) := by
        rw [pairTensorMass_marginalRight_secondMoment_snd]

theorem mul_sq_mul_le_mul_sq_mul_of_nonneg
    {a b c d : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    {ρ σ : ℝ}
    (ha_le : a ≤ ρ ^ (2 : ℕ) * c)
    (hb_le : b ≤ σ ^ (2 : ℕ) * d) :
    a * b ≤ (ρ * σ) ^ (2 : ℕ) * (c * d) := by
  calc
    a * b
        ≤ (ρ ^ (2 : ℕ) * c) * (σ ^ (2 : ℕ) * d) := by
        exact mul_le_mul ha_le hb_le hb
          (mul_nonneg (sq_nonneg ρ) hc)
    _ = (ρ * σ) ^ (2 : ℕ) * (c * d) := by ring

/--
If both factor laws have full left support and maximal-correlation bounds `ρ` and `σ`, the product
Markov operator shrinks the second moment of a pure tensor `g₁(y₁) g₂(y₂)`, with each factor
centered on its right marginal, by the factor `(ρσ)²`.

This is the two-coordinate tensor piece used in Mossel's proof of
Proposition 2.12.
-/
theorem pairTensorMass_markovSecondMoment_mul_le
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (hPleft : ∀ x : X₁, (marginalLeft P).weight x ≠ 0)
    (hQleft : ∀ x : X₂, (marginalLeft Q).weight x ≠ 0)
    {ρ σ : ℝ}
    (hP : P.PairMaximalCorrelationAtMost ρ)
    (hQ : Q.PairMaximalCorrelationAtMost σ)
    {g₁ : Y₁ → ℝ} {g₂ : Y₂ → ℝ}
    (hg₁ : (marginalRight P).avg g₁ = 0)
    (hg₂ : (marginalRight Q).avg g₂ = 0) :
    (marginalLeft (pairTensorMass P Q)).secondMoment
        (markovRightToLeft (pairTensorMass P Q)
          (fun y : Y₁ × Y₂ => g₁ y.1 * g₂ y.2))
      ≤
    (ρ * σ) ^ (2 : ℕ) *
      (marginalRight (pairTensorMass P Q)).secondMoment
        (fun y : Y₁ × Y₂ => g₁ y.1 * g₂ y.2) := by
  have hmarkov :
      markovRightToLeft (pairTensorMass P Q)
          (fun y : Y₁ × Y₂ => g₁ y.1 * g₂ y.2)
        =
      fun x : X₁ × X₂ =>
        markovRightToLeft P g₁ x.1 * markovRightToLeft Q g₂ x.2 := by
    funext x
    exact pairTensorMass_markovRightToLeft_mul
      P Q hPleft hQleft g₁ g₂ x
  rw [hmarkov]
  rw [pairTensorMass_marginalLeft_secondMoment_mul]
  rw [pairTensorMass_marginalRight_secondMoment_mul]
  exact mul_sq_mul_le_mul_sq_mul_of_nonneg
    ((marginalLeft Q).secondMoment_nonneg (markovRightToLeft Q g₂))
    ((marginalRight P).secondMoment_nonneg g₁)
    (marginalLeft_secondMoment_markovRightToLeft_le_rho_sq
      P hPleft hP g₁ hg₁)
    (marginalLeft_secondMoment_markovRightToLeft_le_rho_sq
      Q hQleft hQ g₂ hg₂)

end FiniteProbabilityMass

end

end Invariance.Mossel
