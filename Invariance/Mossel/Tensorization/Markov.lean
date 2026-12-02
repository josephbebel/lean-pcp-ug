import Probability.FiniteMass.Product
import Invariance.Mossel.CorrelatedSpaces.MarkovOperator

/-!
# Tensor products of finite Markov operators

This file formalizes the finite two-coordinate case of Mossel's
Proposition 2.4: the correlated product law has product marginals, and
the Markov operator on a separable observable is the tensor product of the
one-coordinate Markov operators.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {X₁ Y₁ X₂ Y₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]

/-- Reindexing between the product of correlated pairs and the correlated pair of products. -/
def pairTensorEquiv :
    ((X₁ × X₂) × (Y₁ × Y₂)) ≃ ((X₁ × Y₁) × (X₂ × Y₂)) where
  toFun z := ((z.1.1, z.2.1), (z.1.2, z.2.2))
  invFun z := ((z.1.1, z.2.1), (z.1.2, z.2.2))
  left_inv z := by
    rcases z with ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
    rfl
  right_inv z := by
    rcases z with ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
    rfl

/--
Product of two correlated finite pair laws, reindexed as a correlated law
between product left coordinates and product right coordinates.
-/
def pairTensorMass
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂)) :
    FiniteProbabilityMass ((X₁ × X₂) × (Y₁ × Y₂)) where
  weight z := (P.prod Q).weight (pairTensorEquiv z)
  nonneg z := (P.prod Q).nonneg (pairTensorEquiv z)
  total := by
    calc
      (∑ z : (X₁ × X₂) × (Y₁ × Y₂),
          (P.prod Q).weight (pairTensorEquiv z))
          = ∑ z : (X₁ × Y₁) × (X₂ × Y₂), (P.prod Q).weight z := by
          exact pairTensorEquiv.sum_comp (fun z => (P.prod Q).weight z)
      _ = 1 := (P.prod Q).total

theorem pairTensorMass_weight
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (x : X₁ × X₂) (y : Y₁ × Y₂) :
    (pairTensorMass P Q).weight (x, y) =
      P.weight (x.1, y.1) * Q.weight (x.2, y.2) := by
  rfl

theorem pairTensorMass_marginalLeft_weight
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (x : X₁ × X₂) :
    (marginalLeft (pairTensorMass P Q)).weight x =
      (marginalLeft P).weight x.1 * (marginalLeft Q).weight x.2 := by
  unfold marginalLeft
  change (∑ y : Y₁ × Y₂, (pairTensorMass P Q).weight (x, y)) =
    (∑ y : Y₁, P.weight (x.1, y)) *
      (∑ y : Y₂, Q.weight (x.2, y))
  rw [Fintype.sum_prod_type]
  calc
    (∑ y₁ : Y₁, ∑ y₂ : Y₂,
        (pairTensorMass P Q).weight (x, (y₁, y₂)))
        =
      ∑ y₁ : Y₁, ∑ y₂ : Y₂,
        P.weight (x.1, y₁) * Q.weight (x.2, y₂) := by
        rfl
    _ =
      ∑ y₁ : Y₁,
        P.weight (x.1, y₁) * ∑ y₂ : Y₂, Q.weight (x.2, y₂) := by
        refine Finset.sum_congr rfl ?_
        intro y₁ _hy₁
        rw [Finset.mul_sum]
    _ =
      (∑ y₁ : Y₁, P.weight (x.1, y₁)) *
        (∑ y₂ : Y₂, Q.weight (x.2, y₂)) := by
        rw [Finset.sum_mul]

theorem pairTensorMass_marginalRight_weight
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (y : Y₁ × Y₂) :
    (marginalRight (pairTensorMass P Q)).weight y =
      (marginalRight P).weight y.1 * (marginalRight Q).weight y.2 := by
  unfold marginalRight
  change (∑ x : X₁ × X₂, (pairTensorMass P Q).weight (x, y)) =
    (∑ x : X₁, P.weight (x, y.1)) *
      (∑ x : X₂, Q.weight (x, y.2))
  rw [Fintype.sum_prod_type]
  calc
    (∑ x₁ : X₁, ∑ x₂ : X₂,
        (pairTensorMass P Q).weight ((x₁, x₂), y))
        =
      ∑ x₁ : X₁, ∑ x₂ : X₂,
        P.weight (x₁, y.1) * Q.weight (x₂, y.2) := by
        rfl
    _ =
      ∑ x₁ : X₁,
        P.weight (x₁, y.1) * ∑ x₂ : X₂, Q.weight (x₂, y.2) := by
        refine Finset.sum_congr rfl ?_
        intro x₁ _hx₁
        rw [Finset.mul_sum]
    _ =
      (∑ x₁ : X₁, P.weight (x₁, y.1)) *
        (∑ x₂ : X₂, Q.weight (x₂, y.2)) := by
        rw [Finset.sum_mul]

theorem pairTensorMass_left_weight_ne
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (hP : ∀ x₁ : X₁, (marginalLeft P).weight x₁ ≠ 0)
    (hQ : ∀ x₂ : X₂, (marginalLeft Q).weight x₂ ≠ 0)
    (x : X₁ × X₂) :
    (marginalLeft (pairTensorMass P Q)).weight x ≠ 0 := by
  rw [pairTensorMass_marginalLeft_weight]
  exact mul_ne_zero (hP x.1) (hQ x.2)

/-- With full left support in both factors, the right-to-left Markov operator of the product law
maps a product observable `g₁ ⊗ g₂` to the product of the factor operators applied to `g₁` and
`g₂`. -/
theorem pairTensorMass_markovRightToLeft_mul
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (hP : ∀ x₁ : X₁, (marginalLeft P).weight x₁ ≠ 0)
    (hQ : ∀ x₂ : X₂, (marginalLeft Q).weight x₂ ≠ 0)
    (g₁ : Y₁ → ℝ) (g₂ : Y₂ → ℝ) (x : X₁ × X₂) :
    markovRightToLeft (pairTensorMass P Q)
        (fun y : Y₁ × Y₂ => g₁ y.1 * g₂ y.2) x =
      markovRightToLeft P g₁ x.1 * markovRightToLeft Q g₂ x.2 := by
  have hnum :
      (∑ y : Y₁ × Y₂,
          (pairTensorMass P Q).weight (x, y) * (g₁ y.1 * g₂ y.2))
        =
      (∑ y₁ : Y₁, P.weight (x.1, y₁) * g₁ y₁) *
        (∑ y₂ : Y₂, Q.weight (x.2, y₂) * g₂ y₂) := by
    rw [Fintype.sum_prod_type]
    calc
      (∑ y₁ : Y₁, ∑ y₂ : Y₂,
          (pairTensorMass P Q).weight (x, (y₁, y₂)) * (g₁ y₁ * g₂ y₂))
          =
        ∑ y₁ : Y₁, ∑ y₂ : Y₂,
          (P.weight (x.1, y₁) * g₁ y₁) *
            (Q.weight (x.2, y₂) * g₂ y₂) := by
          refine Finset.sum_congr rfl ?_
          intro y₁ _hy₁
          refine Finset.sum_congr rfl ?_
          intro y₂ _hy₂
          rw [pairTensorMass_weight]
          ring
      _ =
        ∑ y₁ : Y₁,
          (P.weight (x.1, y₁) * g₁ y₁) *
            ∑ y₂ : Y₂, Q.weight (x.2, y₂) * g₂ y₂ := by
          refine Finset.sum_congr rfl ?_
          intro y₁ _hy₁
          rw [Finset.mul_sum]
      _ =
        (∑ y₁ : Y₁, P.weight (x.1, y₁) * g₁ y₁) *
          (∑ y₂ : Y₂, Q.weight (x.2, y₂) * g₂ y₂) := by
          rw [Finset.sum_mul]
  have hden :
      (marginalLeft (pairTensorMass P Q)).weight x =
        (marginalLeft P).weight x.1 * (marginalLeft Q).weight x.2 :=
    pairTensorMass_marginalLeft_weight P Q x
  unfold markovRightToLeft
  rw [hnum, hden]
  field_simp [hP x.1, hQ x.2]

end FiniteProbabilityMass

end

end Invariance.Mossel
