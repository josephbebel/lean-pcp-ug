import Probability.Average.Fubini
import Probability.Events.Basic

/-!
# Finite moment bounds on upper tails

Markov's inequality applied to a power gives a bound on the probability of reaching
a positive threshold in terms of the corresponding uniform moment.
-/

namespace Probability

/-- A positive threshold is exceeded or attained with probability at most the
`k`-th moment divided by the `k`-th power of the threshold. -/
theorem eventProb_ge_le_avg_pow_div {Ω : Type*} [Fintype Ω]
    (f : Ω → ℝ) {B : ℝ} (hB : 0 < B) (k : ℕ) :
    eventProb (fun ω => B ≤ f ω) ≤ avg (fun ω => |f ω| ^ k) / B ^ k := by
  refine (eventProb_mono (fun ω h => pow_le_pow_left₀ hB.le
    (h.trans (le_abs_self (f ω))) k)).trans ?_
  exact avg_indicator_ge_le_div_avg (fun ω => |f ω| ^ k) (fun ω => by positivity)
    (B ^ k) (pow_pos hB k)

end Probability
