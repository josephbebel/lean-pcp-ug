import Slice.Conditional.Mean
import Slice.Conditional.Expectation

/-!
# Profile variance

The profile variance `∑_{p<q} (α_p - α_q)²` of a function on the slice, where `α_i` are its
conditional expectations.
-/

namespace Slice
open BigOperators Finset Probability.Finset

variable {n m : ℕ} [DecidableEq (Fin n)]


/--
Profile variance: sum of squared differences of conditional expectations.

For a function f on the slice, this computes:
  ∑_{p < q} (α_p - α_q)²
where α_i = E[f | i ∈ S] are the conditional expectations (the "profile").
It is the quantity bounded by the energy in the profile inequality (`profileInequality`).
-/
noncomputable def profileVariance (f : Slice n m → ℝ) : ℝ :=
  ∑ p : Fin n, ∑ q : Fin n,
    if p < q then (conditionalExpectation f p - conditionalExpectation f q) ^ 2 else 0
end Slice
