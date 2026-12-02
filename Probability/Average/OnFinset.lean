import Probability.Average.Basic

/-!
# Averages over a finite set

Unfolds `avgOn s f` to the sum of `f` over `s` divided by `|s|`, for nonempty `s`.
-/

namespace Probability
/-- For `|s| ≠ 0`, `avgOn s f = (∑ x ∈ s, f x) / |s|`. -/
lemma avgOn_eq_sum_div {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℝ}
    (hs : s.card ≠ 0) :
    Probability.avgOn s f = (s.sum f) / (s.card : ℝ) := by
  classical
  simp [Probability.avgOn, hs]
end Probability
