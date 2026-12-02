import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Data.Finset.Image
import Mathlib.Basic.SetLike.Basic
import Mathlib.Data.Fintype.Powerset

import Probability.Average.Basic
import Slice.Basic
import Slice.Walk

import Slice.Compression.Step
import Slice.Compression.FiberBasePartner
import Slice.Card
import Slice.Compression.PartnerBase

/-!
# Sum-of-squares and concavity lemmas for compression

Elementary identities for pairs of counts (sum of squares, 0-1 indicator identities, equality
of two-element multisets with the same sum) and the concavity estimate `fiber_concave_ineq` for
`s ↦ s(N-s)` used to compare fiber contributions before and after compression.
-/

noncomputable section

namespace Slice

variable {n m : ℕ} [DecidableEq (Fin n)]

/-- Swapping two natural numbers preserves the sum of squares. -/
lemma swap_preserves_sumsq (a b : ℕ) : a^2 + b^2 = b^2 + a^2 := by ring

/-- `a² + b² = (a + b)² - 2ab` in `ℕ`. -/
lemma sumsq_identity (a b : ℕ) : a^2 + b^2 = (a + b)^2 - 2 * a * b := by
  -- Expand (a + b)² = a² + 2ab + b²
  have expand : (a + b)^2 = a^2 + 2 * a * b + b^2 := by ring
  -- Then (a + b)² - 2ab = a² + b² follows
  have bound : 2 * a * b ≤ (a + b)^2 := by
    rw [expand]; omega
  omega

/-- For `0`/`1` values, `[p ∧ q] * [p ∨ q] = [p] * [q]`. -/
lemma bool_prod_id : ∀ (p q : Prop) [Decidable p] [Decidable q],
    (if p ∧ q then (1 : ℕ) else 0) * (if p ∨ q then 1 else 0) =
    (if p then 1 else 0) * (if q then 1 else 0) := by
  intros p q _ _
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- If `a' + b' = a + b` and `a' ∈ {a, b}`, then the multisets `{a', b'}` and `{a, b}` are
equal. -/
lemma two_elem_multiset_eq_of_sum_and_mem (a b a' b' : ℕ)
    (hsum : a' + b' = a + b)
    (ha' : a' = a ∨ a' = b) :
    ({a', b'} : Multiset ℕ) = ({a, b} : Multiset ℕ) := by
  cases ha' with
  | inl heq =>
      -- a' = a, so from sum we get b' = b
      have hb'_eq_b : b' = b := by omega
      rw [heq, hb'_eq_b]
  | inr heq =>
      -- a' = b, so from sum we get b' = a
      have hb'_eq_a : b' = a := by omega
      rw [heq, hb'_eq_a]
      -- {b, a} = {a, b} by multiset equality from list permutation
      show ({b, a} : Multiset ℕ) = {a, b}
      exact Quotient.sound (List.Perm.swap b a []).symm

/-- Concavity inequality for the quadratic `s ↦ s(N-s)`.

When mass `m ≤ a` moves from a count `a` to a count `b`, with `a ≤ N`, `b + m ≤ N` and
`a ≤ b + m`, the contribution `a'(N-a') + b'(N-b')` of `a' = a-m`, `b' = b+m` is at most
`a(N-a) + b(N-b)`. -/
lemma fiber_concave_ineq (N a b m : ℕ) (hm : m ≤ a)
    (ha : a ≤ N) (hb : b + m ≤ N) (horder : a ≤ b + m) :
    let a' := a - m; let b' := b + m
    (a' : ℝ) * (N - a') + b' * (N - b') ≤ a * (N - a) + b * (N - b) := by
  intro a' b'

  have ha' : a' ≤ N := by omega
  have hb' : b ≤ N := by omega

  -- Rewrite natural subtractions as real subtractions
  have sub1 : ((N - a') : ℝ) = N - (a - m) := by
    simp only [a']
    norm_cast
  have sub2 : ((N - b') : ℝ) = N - (b + m) := by
    simp only [b']
    norm_cast

  rw [sub1, sub2]
  simp only [a', b']
  push_cast

  -- In `ℝ` the difference of the two sides is `2m(a-b-m) ≤ 0`.
  have key : (a : ℝ) - b - m ≤ 0 := by
    have : (a : ℝ) ≤ (b + m : ℕ) := by exact_mod_cast horder
    linarith
  nlinarith [sq_nonneg ((m : ℝ))]

end Slice
