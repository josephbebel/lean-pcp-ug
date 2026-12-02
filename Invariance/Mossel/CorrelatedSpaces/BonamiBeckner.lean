import Mathlib.Tactic
import Probability.FiniteMass.Product
import Invariance.Mossel.CorrelatedSpaces.MarkovOperator

/-!
# Finite Bonami-Beckner correlated spaces

This file formalizes the Bonami-Beckner example of Mossel, "Gaussian bounds for noise
correlation of functions" (Examples 2.2 and 2.5). For a finite base probability mass
`P` and `0 ≤ ρ ≤ 1`, the joint law on `Ω × Ω` is

`ν(x,y) = (1-ρ) P(x)P(y) + ρ 1_{x=y} P(x)`.

The induced Markov operator is the usual noise operator
`Tρ f(x) = ρ f(x) + (1-ρ) E[f]` (`bonamiBecknerJoint_markovRightToLeft`), and centered
correlations are contracted by `ρ` (`bonamiBecknerJoint_pairMaximalCorrelationAtMost`).
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The finite Bonami-Beckner joint law associated to a base mass `P`. -/
def bonamiBecknerJoint
    (P : FiniteProbabilityMass Ω) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    FiniteProbabilityMass (Ω × Ω) where
  weight xy :=
    (1 - ρ) * P.weight xy.1 * P.weight xy.2 +
      if xy.1 = xy.2 then ρ * P.weight xy.1 else 0
  nonneg xy := by
    have hnoise : 0 ≤ 1 - ρ := by linarith
    have hprod :
        0 ≤ (1 - ρ) * P.weight xy.1 * P.weight xy.2 := by
      exact mul_nonneg (mul_nonneg hnoise (P.nonneg xy.1)) (P.nonneg xy.2)
    have hdiag :
        0 ≤ if xy.1 = xy.2 then ρ * P.weight xy.1 else 0 := by
      split
      · exact mul_nonneg hρ0 (P.nonneg xy.1)
      · norm_num
    exact add_nonneg hprod hdiag
  total := by
    classical
    rw [Fintype.sum_prod_type]
    have hdiag :
        (∑ x : Ω, ∑ y : Ω,
            (if x = y then ρ * P.weight x else 0))
          = ρ := by
      calc
        (∑ x : Ω, ∑ y : Ω,
            (if x = y then ρ * P.weight x else 0))
            = ∑ x : Ω, ρ * P.weight x := by
            refine Finset.sum_congr rfl ?_
            intro x _hx
            simp
        _ = ρ * ∑ x : Ω, P.weight x := by
            rw [Finset.mul_sum]
        _ = ρ := by
            rw [P.total]
            ring
    calc
      (∑ x : Ω, ∑ y : Ω,
          ((1 - ρ) * P.weight x * P.weight y +
            if x = y then ρ * P.weight x else 0))
          =
        (∑ x : Ω, ∑ y : Ω, (1 - ρ) * P.weight x * P.weight y) +
          ∑ x : Ω, ∑ y : Ω, (if x = y then ρ * P.weight x else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro x _hx
          rw [← Finset.sum_add_distrib]
      _ =
        (1 - ρ) * (∑ x : Ω, P.weight x) *
            (∑ y : Ω, P.weight y) + ρ := by
          rw [hdiag]
          congr 1
          calc
            (∑ x : Ω, ∑ y : Ω, (1 - ρ) * P.weight x * P.weight y)
                = ∑ x : Ω, ((1 - ρ) * P.weight x) *
                    ∑ y : Ω, P.weight y := by
                refine Finset.sum_congr rfl ?_
                intro x _hx
                rw [Finset.mul_sum]
            _ = (∑ x : Ω, (1 - ρ) * P.weight x) *
                  ∑ y : Ω, P.weight y := by
                rw [Finset.sum_mul]
            _ = (∑ x : Ω, (1 - ρ) * P.weight x) *
                  (∑ y : Ω, P.weight y) := by
                rfl
            _ = ((1 - ρ) * ∑ x : Ω, P.weight x) *
                  ∑ y : Ω, P.weight y := by
                have hinner :
                    (∑ x : Ω, (1 - ρ) * P.weight x)
                      = (1 - ρ) * ∑ x : Ω, P.weight x := by
                  rw [Finset.mul_sum]
                rw [hinner]
            _ = (1 - ρ) * (∑ x : Ω, P.weight x) *
                  (∑ y : Ω, P.weight y) := by
                ring
      _ = 1 := by
          rw [P.total]
          ring

theorem bonamiBecknerJoint_weight
    (P : FiniteProbabilityMass Ω) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x y : Ω) :
    (bonamiBecknerJoint P ρ hρ0 hρ1).weight (x, y) =
      (1 - ρ) * P.weight x * P.weight y +
        if x = y then ρ * P.weight x else 0 := by
  rfl

theorem bonamiBecknerJoint_marginalLeft_weight
    (P : FiniteProbabilityMass Ω) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x : Ω) :
    (marginalLeft (bonamiBecknerJoint P ρ hρ0 hρ1)).weight x =
      P.weight x := by
  classical
  unfold marginalLeft bonamiBecknerJoint
  have hdiag :
      (∑ y : Ω, (if x = y then ρ * P.weight x else 0))
        = ρ * P.weight x := by
    simp
  calc
    (∑ y : Ω,
        ((1 - ρ) * P.weight x * P.weight y +
          if x = y then ρ * P.weight x else 0))
        =
      ∑ y : Ω, (1 - ρ) * P.weight x * P.weight y +
        ∑ y : Ω, (if x = y then ρ * P.weight x else 0) := by
        rw [Finset.sum_add_distrib]
    _ = ((1 - ρ) * P.weight x) * (∑ y : Ω, P.weight y) +
          ρ * P.weight x := by
        rw [hdiag]
        congr 1
        rw [Finset.mul_sum]
    _ = P.weight x := by
        rw [P.total]
        ring

theorem bonamiBecknerJoint_marginalRight_weight
    (P : FiniteProbabilityMass Ω) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (y : Ω) :
    (marginalRight (bonamiBecknerJoint P ρ hρ0 hρ1)).weight y =
      P.weight y := by
  classical
  unfold marginalRight bonamiBecknerJoint
  have hdiag :
      (∑ x : Ω, (if x = y then ρ * P.weight x else 0))
        = ρ * P.weight y := by
    simp
  calc
    (∑ x : Ω,
        ((1 - ρ) * P.weight x * P.weight y +
          if x = y then ρ * P.weight x else 0))
        =
      ∑ x : Ω, (1 - ρ) * P.weight x * P.weight y +
        ∑ x : Ω, (if x = y then ρ * P.weight x else 0) := by
        rw [Finset.sum_add_distrib]
    _ = ((1 - ρ) * (∑ x : Ω, P.weight x)) * P.weight y +
          ρ * P.weight y := by
        rw [hdiag]
        congr 1
        calc
          (∑ x : Ω, (1 - ρ) * P.weight x * P.weight y)
              = (∑ x : Ω, (1 - ρ) * P.weight x) * P.weight y := by
              rw [Finset.sum_mul]
          _ = ((1 - ρ) * (∑ x : Ω, P.weight x)) * P.weight y := by
              rw [Finset.mul_sum]
    _ = P.weight y := by
        rw [P.total]
        ring

theorem bonamiBecknerJoint_leftAvg
    (P : FiniteProbabilityMass Ω) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : Ω → ℝ) :
    (bonamiBecknerJoint P ρ hρ0 hρ1).leftAvg f = P.avg f := by
  classical
  unfold Probability.FiniteProbabilityMass.leftAvg
    Probability.FiniteProbabilityMass.avg
  rw [Fintype.sum_prod_type]
  calc
    (∑ x : Ω, ∑ y : Ω,
        (bonamiBecknerJoint P ρ hρ0 hρ1).weight (x, y) * f x)
        =
      ∑ x : Ω,
        (∑ y : Ω, (bonamiBecknerJoint P ρ hρ0 hρ1).weight (x, y)) * f x := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        rw [Finset.sum_mul]
    _ = ∑ x : Ω, P.weight x * f x := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        rw [← bonamiBecknerJoint_marginalLeft_weight P hρ0 hρ1 x]
        rfl

theorem bonamiBecknerJoint_rightAvg
    (P : FiniteProbabilityMass Ω) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : Ω → ℝ) :
    (bonamiBecknerJoint P ρ hρ0 hρ1).rightAvg f = P.avg f := by
  classical
  unfold Probability.FiniteProbabilityMass.rightAvg
    Probability.FiniteProbabilityMass.avg
  rw [Fintype.sum_prod_type]
  calc
    (∑ x : Ω, ∑ y : Ω,
        (bonamiBecknerJoint P ρ hρ0 hρ1).weight (x, y) * f y)
        =
      ∑ y : Ω,
        (∑ x : Ω, (bonamiBecknerJoint P ρ hρ0 hρ1).weight (x, y)) * f y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro y _hy
        rw [Finset.sum_mul]
    _ = ∑ y : Ω, P.weight y * f y := by
        refine Finset.sum_congr rfl ?_
        intro y _hy
        rw [← bonamiBecknerJoint_marginalRight_weight P hρ0 hρ1 y]
        rfl

theorem bonamiBecknerJoint_leftSecondMoment
    (P : FiniteProbabilityMass Ω) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : Ω → ℝ) :
    (bonamiBecknerJoint P ρ hρ0 hρ1).leftSecondMoment f =
      P.secondMoment f := by
  unfold Probability.FiniteProbabilityMass.leftSecondMoment
    Probability.FiniteProbabilityMass.secondMoment
  exact bonamiBecknerJoint_leftAvg P hρ0 hρ1 (fun x : Ω => f x ^ (2 : ℕ))

theorem bonamiBecknerJoint_rightSecondMoment
    (P : FiniteProbabilityMass Ω) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : Ω → ℝ) :
    (bonamiBecknerJoint P ρ hρ0 hρ1).rightSecondMoment f =
      P.secondMoment f := by
  unfold Probability.FiniteProbabilityMass.rightSecondMoment
    Probability.FiniteProbabilityMass.secondMoment
  exact bonamiBecknerJoint_rightAvg P hρ0 hρ1 (fun x : Ω => f x ^ (2 : ℕ))

theorem bonamiBecknerJoint_pairProductAvg
    (P : FiniteProbabilityMass Ω) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f g : Ω → ℝ) :
    (bonamiBecknerJoint P ρ hρ0 hρ1).pairProductAvg f g =
      (1 - ρ) * P.avg f * P.avg g +
        ρ * P.avg (fun x : Ω => f x * g x) := by
  classical
  unfold Probability.FiniteProbabilityMass.pairProductAvg
    Probability.FiniteProbabilityMass.avg bonamiBecknerJoint
  rw [Fintype.sum_prod_type]
  have hdiag :
      (∑ x : Ω, ∑ y : Ω,
          (if x = y then ρ * P.weight x else 0) * (f x * g y))
        = ρ * ∑ x : Ω, P.weight x * (f x * g x) := by
    calc
      (∑ x : Ω, ∑ y : Ω,
          (if x = y then ρ * P.weight x else 0) * (f x * g y))
          = ∑ x : Ω, ρ * P.weight x * (f x * g x) := by
          refine Finset.sum_congr rfl ?_
          intro x _hx
          have hsingle :
              (∑ y : Ω,
                  (if x = y then ρ * P.weight x else 0) * (f x * g y))
                =
              (ρ * P.weight x) * (f x * g x) := by
            simp
          exact hsingle
      _ = ρ * ∑ x : Ω, P.weight x * (f x * g x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro x _hx
          ring
  calc
    (∑ x : Ω, ∑ y : Ω,
        (((1 - ρ) * P.weight x * P.weight y +
          if x = y then ρ * P.weight x else 0) * (f x * g y)))
        =
      (∑ x : Ω, ∑ y : Ω,
          ((1 - ρ) * P.weight x * P.weight y) * (f x * g y)) +
        ∑ x : Ω, ∑ y : Ω,
          (if x = y then ρ * P.weight x else 0) * (f x * g y) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro x _hx
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro y _hy
        ring
    _ =
      (1 - ρ) * (∑ x : Ω, P.weight x * f x) *
          (∑ y : Ω, P.weight y * g y) +
        ρ * ∑ x : Ω, P.weight x * (f x * g x) := by
        rw [hdiag]
        congr 1
        calc
          (∑ x : Ω, ∑ y : Ω,
              ((1 - ρ) * P.weight x * P.weight y) * (f x * g y))
              = ∑ x : Ω,
                  ((1 - ρ) * P.weight x * f x) *
                    ∑ y : Ω, P.weight y * g y := by
              refine Finset.sum_congr rfl ?_
              intro x _hx
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro y _hy
              ring
          _ = (∑ x : Ω, (1 - ρ) * P.weight x * f x) *
                ∑ y : Ω, P.weight y * g y := by
              rw [Finset.sum_mul]
          _ = ((1 - ρ) * ∑ x : Ω, P.weight x * f x) *
                ∑ y : Ω, P.weight y * g y := by
              congr 1
              calc
                (∑ x : Ω, (1 - ρ) * P.weight x * f x)
                    = ∑ x : Ω, (1 - ρ) * (P.weight x * f x) := by
                    refine Finset.sum_congr rfl ?_
                    intro x _hx
                    ring
                _ = (1 - ρ) * ∑ x : Ω, P.weight x * f x := by
                    rw [Finset.mul_sum]
          _ = (1 - ρ) * (∑ x : Ω, P.weight x * f x) *
                (∑ y : Ω, P.weight y * g y) := by
              ring
    _ =
      (1 - ρ) * (∑ x : Ω, P.weight x * f x) *
          (∑ y : Ω, P.weight y * g y) +
        ρ * ∑ x : Ω, P.weight x * (f x * g x) := by
      rfl

theorem bonamiBecknerJoint_pairProductAvg_centered
    (P : FiniteProbabilityMass Ω) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f g : Ω → ℝ} (hf : P.avg f = 0) (hg : P.avg g = 0) :
    (bonamiBecknerJoint P ρ hρ0 hρ1).pairProductAvg f g =
      ρ * P.avg (fun x : Ω => f x * g x) := by
  rw [bonamiBecknerJoint_pairProductAvg P hρ0 hρ1 f g, hf, hg]
  ring

theorem bonamiBecknerJoint_conditionalNumerator
    (P : FiniteProbabilityMass Ω) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : Ω → ℝ) (x : Ω) :
    (∑ y : Ω, (bonamiBecknerJoint P ρ hρ0 hρ1).weight (x, y) * f y)
      = P.weight x * (ρ * f x + (1 - ρ) * P.avg f) := by
  classical
  unfold bonamiBecknerJoint Probability.FiniteProbabilityMass.avg
  have hdiag :
      (∑ y : Ω, (if x = y then ρ * P.weight x else 0) * f y)
        = ρ * P.weight x * f x := by
    simp
  calc
    (∑ y : Ω,
        (((1 - ρ) * P.weight x * P.weight y +
          if x = y then ρ * P.weight x else 0) * f y))
        =
      (∑ y : Ω, ((1 - ρ) * P.weight x * P.weight y) * f y) +
        ∑ y : Ω, (if x = y then ρ * P.weight x else 0) * f y := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro y _hy
        ring
    _ = ((1 - ρ) * P.weight x) * (∑ y : Ω, P.weight y * f y) +
          ρ * P.weight x * f x := by
        rw [hdiag]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro y _hy
        ring
    _ = P.weight x * (ρ * f x + (1 - ρ) *
          ∑ y : Ω, P.weight y * f y) := by
        ring

theorem bonamiBecknerJoint_markovRightToLeft
    (P : FiniteProbabilityMass Ω) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : Ω → ℝ) {x : Ω} (hx : P.weight x ≠ 0) :
    markovRightToLeft (bonamiBecknerJoint P ρ hρ0 hρ1) f x =
      ρ * f x + (1 - ρ) * P.avg f := by
  unfold markovRightToLeft
  rw [bonamiBecknerJoint_conditionalNumerator P hρ0 hρ1 f x]
  rw [bonamiBecknerJoint_marginalLeft_weight P hρ0 hρ1 x]
  field_simp [hx]

/-- The Bonami-Beckner correlated space with parameter `ρ` has maximal correlation at most `ρ`. -/
theorem bonamiBecknerJoint_pairMaximalCorrelationAtMost
    (P : FiniteProbabilityMass Ω) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    Probability.FiniteProbabilityMass.PairMaximalCorrelationAtMost
      (bonamiBecknerJoint P ρ hρ0 hρ1) ρ := by
  intro f g hf hg
  have hfP : P.avg f = 0 := by
    rw [← bonamiBecknerJoint_leftAvg P hρ0 hρ1 f]
    exact hf
  have hgP : P.avg g = 0 := by
    rw [← bonamiBecknerJoint_rightAvg P hρ0 hρ1 g]
    exact hg
  have hpair :=
    bonamiBecknerJoint_pairProductAvg_centered
      (P := P) hρ0 hρ1 hfP hgP
  have hcs :=
    P.abs_avg_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment f g
  rw [hpair]
  rw [bonamiBecknerJoint_leftSecondMoment P hρ0 hρ1 f]
  rw [bonamiBecknerJoint_rightSecondMoment P hρ0 hρ1 g]
  calc
    |ρ * P.avg (fun x : Ω => f x * g x)|
        = ρ * |P.avg (fun x : Ω => f x * g x)| := by
        rw [abs_mul, abs_of_nonneg hρ0]
    _ ≤ ρ * (Real.sqrt (P.secondMoment f) *
          Real.sqrt (P.secondMoment g)) :=
        mul_le_mul_of_nonneg_left hcs hρ0

end FiniteProbabilityMass

end

end Invariance.Mossel
