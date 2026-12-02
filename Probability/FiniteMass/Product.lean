import Probability.FiniteMass.Basic

/-!
# Product finite probability masses

The product of two finite probability masses (`FiniteProbabilityMass`), with the Fubini
identities expressing an average over the product as an iterated average in either order.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FiniteProbabilityMass

variable {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]

/-- Product of two finite probability masses: `(ω, ξ)` has weight `P(ω) Q(ξ)`. -/
def prod (P : FiniteProbabilityMass Ω) (Q : FiniteProbabilityMass Ξ) :
    FiniteProbabilityMass (Ω × Ξ) where
  weight p := P.weight p.1 * Q.weight p.2
  nonneg p := mul_nonneg (P.nonneg p.1) (Q.nonneg p.2)
  total := by
    rw [Fintype.sum_prod_type]
    calc
      (∑ x : Ω, ∑ y : Ξ, P.weight x * Q.weight y)
          =
        ∑ x : Ω, P.weight x * ∑ y : Ξ, Q.weight y := by
          refine Finset.sum_congr rfl ?_
          intro x _hx
          rw [Finset.mul_sum]
      _ = (∑ x : Ω, P.weight x) * (∑ y : Ξ, Q.weight y) := by
          rw [Finset.sum_mul]
      _ = 1 := by
          rw [P.total, Q.total]
          ring

/-- Fubini identity for the product finite probability mass. -/
theorem prod_avg
    (P : FiniteProbabilityMass Ω) (Q : FiniteProbabilityMass Ξ)
    (f : Ω → Ξ → ℝ) :
    (P.prod Q).avg (fun p : Ω × Ξ => f p.1 p.2)
      = P.avg (fun x : Ω => Q.avg (fun y : Ξ => f x y)) := by
  unfold prod avg
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro x _hx
  calc
    (∑ y : Ξ, (P.weight x * Q.weight y) * f x y)
        =
      ∑ y : Ξ, P.weight x * (Q.weight y * f x y) := by
        refine Finset.sum_congr rfl ?_
        intro y _hy
        ring
    _ = P.weight x * ∑ y : Ξ, Q.weight y * f x y := by
        rw [Finset.mul_sum]

/-- Reversed Fubini identity for the product finite probability mass. -/
theorem prod_avg_swap
    (P : FiniteProbabilityMass Ω) (Q : FiniteProbabilityMass Ξ)
    (f : Ω → Ξ → ℝ) :
    (P.prod Q).avg (fun p : Ω × Ξ => f p.1 p.2)
      = Q.avg (fun y : Ξ => P.avg (fun x : Ω => f x y)) := by
  unfold prod avg
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro y _hy
  calc
    (∑ x : Ω, (P.weight x * Q.weight y) * f x y)
        =
      ∑ x : Ω, Q.weight y * (P.weight x * f x y) := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        ring
    _ = Q.weight y * ∑ x : Ω, P.weight x * f x y := by
        rw [Finset.mul_sum]

end FiniteProbabilityMass

end

end Probability
