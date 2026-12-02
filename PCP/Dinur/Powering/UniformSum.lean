import PCP.Dinur.Powering.Soundness
import PCP.Dinur.Amplification.MomentBounds
import PCP.Dinur.Powering.WalkFactorization
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# The moments of the hit count as uniform sums (Dinur Lemma 6.1)

This module writes `expectNcount` and `expectNcountSq` as sums over `P.walkSpace t` with uniform
weight `1 / (P.walkSpace t).card`:

* `expectNcount_eq_uniform_sum`: `E[N] = ∑ x, (1/|walkSpace|)·N(x)`,
* `expectNcountSq_eq_uniform_sum`: `E[N²] = ∑ x, (1/|walkSpace|)·N(x)²`.

These are the sums appearing in the hypotheses `hEN`, `hEN2pos` and `hEN2` of
`PoweringData.UNSAT_power_ge_amplified_of_moments` (`PCP.Dinur.Powering.Soundness`), a step in
the proof of the powering lemma (Lemma 6.1 of I. Dinur, *The PCP theorem by gap amplification*).
-/

namespace PCP.Dinur
section

open ConstraintGraph
open scoped BigOperators

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## `expectNcount` and `expectNcountSq` as uniform sums -/

/-- `E[N] = ∑_x (1/|walkSpace|)·N(x)`: the average `expectNcount` as the uniform-weighted sum in
the hypotheses of `UNSAT_power_ge_amplified_of_moments`. -/
theorem expectNcount_eq_uniform_sum [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    P.expectNcount t sigmaTilde =
      ∑ x ∈ P.walkSpace t,
        (1 / ((P.walkSpace t).card : ℝ)) * ((P.Ncount t sigmaTilde x : ℝ)) := by
  unfold expectNcount
  rw [walkAvg_eq_weighted]
  apply Finset.sum_congr rfl
  intro x _
  unfold walkWeight
  ring

/-- `E[N²] = ∑_x (1/|walkSpace|)·N(x)²`: the average `expectNcountSq` as a uniform-weighted
sum. -/
theorem expectNcountSq_eq_uniform_sum [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    P.expectNcountSq t sigmaTilde =
      ∑ x ∈ P.walkSpace t,
        (1 / ((P.walkSpace t).card : ℝ)) *
          ((P.Ncount t sigmaTilde x : ℝ)) ^ 2 := by
  unfold expectNcountSq
  rw [walkAvg_eq_weighted]
  apply Finset.sum_congr rfl
  intro x _
  unfold walkWeight
  ring

end PoweringData

end
end PCP.Dinur
