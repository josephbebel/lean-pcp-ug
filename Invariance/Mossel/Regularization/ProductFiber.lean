import Invariance.Mossel.Regularization.Finite

/-!
# Product-fiber regularization estimates

This file lifts the scalar finite regularization estimate to the one-coordinate
product/fiber form used in Mossel's Lemma 6.10.  A function on
`Base × Fiber` has coordinate influence given by the base average of the
fiber variance.  Replacing each fiber by a chosen maximum raises the mean by
at least `α` times that influence, and replacing each fiber by a chosen minimum
lowers it by the same amount.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Base Fiber : Type*}

/-- Product of two finite probability masses. -/
def productMass [Fintype Base] [Fintype Fiber]
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass Fiber) :
    FiniteProbabilityMass (Base × Fiber) where
  weight z := Pbase.weight z.1 * Pfiber.weight z.2
  nonneg z := mul_nonneg (Pbase.nonneg z.1) (Pfiber.nonneg z.2)
  total := by
    classical
    calc
      ∑ z : Base × Fiber, Pbase.weight z.1 * Pfiber.weight z.2
          =
        ∑ b : Base, ∑ a : Fiber, Pbase.weight b * Pfiber.weight a := by
          rw [Fintype.sum_prod_type]
      _ = ∑ b : Base, Pbase.weight b * ∑ a : Fiber, Pfiber.weight a := by
          refine Finset.sum_congr rfl ?_
          intro b _hb
          rw [Finset.mul_sum]
      _ = ∑ b : Base, Pbase.weight b * 1 := by
          rw [Pfiber.total]
      _ = 1 := by
          rw [show (∑ b : Base, Pbase.weight b * 1) =
            ∑ b : Base, Pbase.weight b by
              refine Finset.sum_congr rfl ?_
              intro b _hb
              ring]
          exact Pbase.total

/-- Fubini identity for the product finite probability mass. -/
theorem productMass_avg [Fintype Base] [Fintype Fiber]
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass Fiber)
    (F : Base × Fiber → ℝ) :
    (productMass Pbase Pfiber).avg F =
      Pbase.avg (fun b : Base => Pfiber.avg (fun a : Fiber => F (b, a))) := by
  classical
  unfold productMass Probability.FiniteProbabilityMass.avg
  calc
    (∑ z : Base × Fiber, Pbase.weight z.1 * Pfiber.weight z.2 * F z)
        =
      ∑ b : Base, ∑ a : Fiber, Pbase.weight b * Pfiber.weight a * F (b, a) := by
        rw [Fintype.sum_prod_type]
    _ =
      ∑ b : Base, Pbase.weight b *
        (∑ a : Fiber, Pfiber.weight a * F (b, a)) := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        calc
          (∑ a : Fiber, Pbase.weight b * Pfiber.weight a * F (b, a))
              =
            ∑ a : Fiber, Pbase.weight b * (Pfiber.weight a * F (b, a)) := by
              refine Finset.sum_congr rfl ?_
              intro a _ha
              ring
          _ = Pbase.weight b *
              (∑ a : Fiber, Pfiber.weight a * F (b, a)) := by
              rw [Finset.mul_sum]

/-- Linearity of finite weighted expectation for subtraction. -/
theorem avg_sub [Fintype Base] (P : FiniteProbabilityMass Base)
    (f g : Base → ℝ) :
    P.avg (fun b : Base => f b - g b) = P.avg f - P.avg g := by
  unfold Probability.FiniteProbabilityMass.avg
  calc
    (∑ b : Base, P.weight b * (f b - g b))
        =
      ∑ b : Base, (P.weight b * f b - P.weight b * g b) := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        ring
    _ = ∑ b : Base, P.weight b * f b -
        ∑ b : Base, P.weight b * g b := by
        rw [Finset.sum_sub_distrib]

/-- Fiber variance at a base point. -/
def fiberVariance [Fintype Fiber]
    (Pfiber : FiniteProbabilityMass Fiber) (f : Base × Fiber → ℝ)
    (b : Base) : ℝ :=
  variance Pfiber (fun a : Fiber => f (b, a))

/-- One-coordinate influence: base average of the fiber variance. -/
def coordinateInfluence [Fintype Base] [Fintype Fiber]
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass Fiber)
    (f : Base × Fiber → ℝ) : ℝ :=
  Pbase.avg (fiberVariance Pfiber f)

/-- The value obtained by replacing each fiber by a chosen upper extremizer. -/
def fiberUpperReplacement (f : Base × Fiber → ℝ) (upper : Base → Fiber) :
    Base × Fiber → ℝ :=
  fun z => f (z.1, upper z.1)

/-- The value obtained by replacing each fiber by a chosen lower extremizer. -/
def fiberLowerReplacement (f : Base × Fiber → ℝ) (lower : Base → Fiber) :
    Base × Fiber → ℝ :=
  fun z => f (z.1, lower z.1)

/-- Gap between the fiber upper replacement and the original value. -/
def fiberUpperGap (f : Base × Fiber → ℝ) (upper : Base → Fiber) :
    Base × Fiber → ℝ :=
  fun z => fiberUpperReplacement f upper z - f z

/-- Gap between the original value and the fiber lower replacement. -/
def fiberLowerGap (f : Base × Fiber → ℝ) (lower : Base → Fiber) :
    Base × Fiber → ℝ :=
  fun z => f z - fiberLowerReplacement f lower z

/--
One-coordinate upper-fiber regularization estimate.

This is the product-space form of the maximum half of Mossel's Lemma 6.10: if `f` is
`[0,1]`-valued, each fiber atom has mass at least `α ≥ 0`, and `upper b` maximizes `f (b, ·)`,
then replacing every fiber by its maximum raises the product expectation by at least `α`
times the coordinate influence.
-/
theorem alpha_mul_coordinateInfluence_le_upperGap
    [Fintype Base] [Fintype Fiber]
    {Pbase : FiniteProbabilityMass Base}
    {Pfiber : FiniteProbabilityMass Fiber} {α : ℝ}
    (hα_nonneg : 0 ≤ α) (hα : atomMassAtLeast Pfiber α)
    (f : Base × Fiber → ℝ) (upper : Base → Fiber)
    (hf0 : ∀ z : Base × Fiber, 0 ≤ f z)
    (hf1 : ∀ z : Base × Fiber, f z ≤ 1)
    (hupper : ∀ b : Base, ∀ a : Fiber, f (b, a) ≤ f (b, upper b)) :
    α * coordinateInfluence Pbase Pfiber f
      ≤ (productMass Pbase Pfiber).avg (fiberUpperGap f upper) := by
  have hpoint :
      ∀ b : Base,
        α * fiberVariance Pfiber f b
          ≤ Pfiber.avg (fun a : Fiber => f (b, upper b) - f (b, a)) := by
    intro b
    exact alpha_mul_variance_le_avg_max_sub
      hα_nonneg hα (fun a : Fiber => f (b, a)) (upper b)
      (fun a => hf0 (b, a))
      (fun a => hf1 (b, a))
      (hupper b)
  have havg :
      Pbase.avg (fun b : Base => α * fiberVariance Pfiber f b)
        ≤ Pbase.avg
          (fun b : Base => Pfiber.avg
            (fun a : Fiber => f (b, upper b) - f (b, a))) :=
    Probability.FiniteProbabilityMass.avg_le_of_pointwise Pbase hpoint
  have hscale :
      Pbase.avg (fun b : Base => α * fiberVariance Pfiber f b)
        = α * coordinateInfluence Pbase Pfiber f := by
    simpa [coordinateInfluence] using
      avg_const_mul Pbase α (fiberVariance Pfiber f)
  rw [hscale] at havg
  rw [productMass_avg]
  simpa [fiberUpperGap, fiberUpperReplacement] using havg

/--
One-coordinate lower-fiber regularization estimate, the minimum half of Mossel's Lemma 6.10:
under the hypotheses of `alpha_mul_coordinateInfluence_le_upperGap`, with `lower b` minimizing
`f (b, ·)`, replacing every fiber by its minimum lowers the product expectation by at least
`α` times the coordinate influence.
-/
theorem alpha_mul_coordinateInfluence_le_lowerGap
    [Fintype Base] [Fintype Fiber]
    {Pbase : FiniteProbabilityMass Base}
    {Pfiber : FiniteProbabilityMass Fiber} {α : ℝ}
    (hα_nonneg : 0 ≤ α) (hα : atomMassAtLeast Pfiber α)
    (f : Base × Fiber → ℝ) (lower : Base → Fiber)
    (hf0 : ∀ z : Base × Fiber, 0 ≤ f z)
    (hf1 : ∀ z : Base × Fiber, f z ≤ 1)
    (hlower : ∀ b : Base, ∀ a : Fiber, f (b, lower b) ≤ f (b, a)) :
    α * coordinateInfluence Pbase Pfiber f
      ≤ (productMass Pbase Pfiber).avg (fiberLowerGap f lower) := by
  have hpoint :
      ∀ b : Base,
        α * fiberVariance Pfiber f b
          ≤ Pfiber.avg (fun a : Fiber => f (b, a) - f (b, lower b)) := by
    intro b
    exact alpha_mul_variance_le_avg_sub_min
      hα_nonneg hα (fun a : Fiber => f (b, a)) (lower b)
      (fun a => hf0 (b, a))
      (fun a => hf1 (b, a))
      (hlower b)
  have havg :
      Pbase.avg (fun b : Base => α * fiberVariance Pfiber f b)
        ≤ Pbase.avg
          (fun b : Base => Pfiber.avg
            (fun a : Fiber => f (b, a) - f (b, lower b))) :=
    Probability.FiniteProbabilityMass.avg_le_of_pointwise Pbase hpoint
  have hscale :
      Pbase.avg (fun b : Base => α * fiberVariance Pfiber f b)
        = α * coordinateInfluence Pbase Pfiber f := by
    simpa [coordinateInfluence] using
      avg_const_mul Pbase α (fiberVariance Pfiber f)
  rw [hscale] at havg
  rw [productMass_avg]
  simpa [fiberLowerGap, fiberLowerReplacement] using havg

/-- Upper replacement inequality of Mossel's Lemma 6.10: if the coordinate influence of the
`[0,1]`-valued `f` is at least `τ`, then `E[fiberUpperReplacement f upper] ≥ E[f] + ατ`. -/
theorem upperReplacement_avg_ge_avg_add
    [Fintype Base] [Fintype Fiber]
    {Pbase : FiniteProbabilityMass Base}
    {Pfiber : FiniteProbabilityMass Fiber} {α τ : ℝ}
    (hα_nonneg : 0 ≤ α) (hα : atomMassAtLeast Pfiber α)
    (f : Base × Fiber → ℝ) (upper : Base → Fiber)
    (hf0 : ∀ z : Base × Fiber, 0 ≤ f z)
    (hf1 : ∀ z : Base × Fiber, f z ≤ 1)
    (hupper : ∀ b : Base, ∀ a : Fiber, f (b, a) ≤ f (b, upper b))
    (hτ : τ ≤ coordinateInfluence Pbase Pfiber f) :
    (productMass Pbase Pfiber).avg (fiberUpperReplacement f upper)
      ≥ (productMass Pbase Pfiber).avg f + α * τ := by
  have hgap :=
    (mul_le_mul_of_nonneg_left hτ hα_nonneg).trans
      (alpha_mul_coordinateInfluence_le_upperGap
        hα_nonneg hα f upper hf0 hf1 hupper)
  have hgap_eq :
      (productMass Pbase Pfiber).avg (fiberUpperGap f upper)
        =
      (productMass Pbase Pfiber).avg (fiberUpperReplacement f upper) -
        (productMass Pbase Pfiber).avg f := by
    exact avg_sub (productMass Pbase Pfiber) (fiberUpperReplacement f upper) f
  rw [hgap_eq] at hgap
  linarith

/-- Lower replacement inequality of Mossel's Lemma 6.10: if the coordinate influence of the
`[0,1]`-valued `f` is at least `τ`, then `E[fiberLowerReplacement f lower] ≤ E[f] - ατ`. -/
theorem lowerReplacement_avg_le_avg_sub
    [Fintype Base] [Fintype Fiber]
    {Pbase : FiniteProbabilityMass Base}
    {Pfiber : FiniteProbabilityMass Fiber} {α τ : ℝ}
    (hα_nonneg : 0 ≤ α) (hα : atomMassAtLeast Pfiber α)
    (f : Base × Fiber → ℝ) (lower : Base → Fiber)
    (hf0 : ∀ z : Base × Fiber, 0 ≤ f z)
    (hf1 : ∀ z : Base × Fiber, f z ≤ 1)
    (hlower : ∀ b : Base, ∀ a : Fiber, f (b, lower b) ≤ f (b, a))
    (hτ : τ ≤ coordinateInfluence Pbase Pfiber f) :
    (productMass Pbase Pfiber).avg (fiberLowerReplacement f lower)
      ≤ (productMass Pbase Pfiber).avg f - α * τ := by
  have hgap :=
    (mul_le_mul_of_nonneg_left hτ hα_nonneg).trans
      (alpha_mul_coordinateInfluence_le_lowerGap
        hα_nonneg hα f lower hf0 hf1 hlower)
  have hgap_eq :
      (productMass Pbase Pfiber).avg (fiberLowerGap f lower)
        =
      (productMass Pbase Pfiber).avg f -
        (productMass Pbase Pfiber).avg (fiberLowerReplacement f lower) := by
    exact avg_sub (productMass Pbase Pfiber) f (fiberLowerReplacement f lower)
  rw [hgap_eq] at hgap
  linarith

end FiniteProbabilityMass

end

end Invariance.Mossel
