import Invariance.Mossel.Tensorization.TwoFactor

/-!
# Exact two-factor tensor maximal correlation

This file records the two-coordinate case of Mossel's Proposition 2.13 in exact form.
The upper bound is `pairTensorMass_pairMaximalCorrelationAtMost_max` in
`Invariance.Mossel.Tensorization.TwoFactor`: the maximal-correlation bound for the tensor product
is the maximum of the two factor bounds. Combined with the restriction of a product bound to each
factor, it gives, for `τ ∈ [0, 1]` and factors with full left support, that the product has
bound `τ` if and only if both factors do.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {X₁ Y₁ X₂ Y₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]

/--
Two-coordinate exact form of Mossel's Proposition 2.13: if both factor laws have full left
support and `0 ≤ τ ≤ 1`, the tensor product law has maximal-correlation bound `τ` exactly when
both coordinate laws have maximal-correlation bound `τ`.
-/
theorem pairTensorMass_pairMaximalCorrelationAtMost_iff
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (hPleft : ∀ x : X₁, (marginalLeft P).weight x ≠ 0)
    (hQleft : ∀ x : X₂, (marginalLeft Q).weight x ≠ 0)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    (pairTensorMass P Q).PairMaximalCorrelationAtMost τ ↔
      P.PairMaximalCorrelationAtMost τ ∧ Q.PairMaximalCorrelationAtMost τ := by
  constructor
  · intro htensor
    exact ⟨
      pairTensorMass_pairMaximalCorrelationAtMost_left_of_product P Q htensor,
      pairTensorMass_pairMaximalCorrelationAtMost_right_of_product P Q htensor⟩
  · intro hfactor
    have hmax :=
      pairTensorMass_pairMaximalCorrelationAtMost_max
        P Q hPleft hQleft hτ0 hτ1 hτ0 hτ1 hfactor.1 hfactor.2
    simpa using hmax

/--
If the first factor `P` does not have maximal-correlation bound `τ`, neither does the tensor
product.
-/
theorem not_pairTensorMass_pairMaximalCorrelationAtMost_of_left
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    {τ : ℝ}
    (hleft : ¬ P.PairMaximalCorrelationAtMost τ) :
    ¬ (pairTensorMass P Q).PairMaximalCorrelationAtMost τ := by
  intro htensor
  exact hleft (pairTensorMass_pairMaximalCorrelationAtMost_left_of_product P Q htensor)

/--
If the second factor `Q` does not have maximal-correlation bound `τ`, neither does the tensor
product.
-/
theorem not_pairTensorMass_pairMaximalCorrelationAtMost_of_right
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    {τ : ℝ}
    (hright : ¬ Q.PairMaximalCorrelationAtMost τ) :
    ¬ (pairTensorMass P Q).PairMaximalCorrelationAtMost τ := by
  intro htensor
  exact hright (pairTensorMass_pairMaximalCorrelationAtMost_right_of_product P Q htensor)

end FiniteProbabilityMass

end

end Invariance.Mossel
