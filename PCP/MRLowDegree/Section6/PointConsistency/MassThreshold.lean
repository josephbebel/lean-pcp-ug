import Probability.Events.Basic
import Probability.Average.Lemmas

/-!
# Reverse Markov bound for threshold mass

For `r : Ω → ℝ` with `r ω ≤ 1` everywhere,

  `E[r] ≤ level + (1 − level) · Pr[level ≤ r]`,

so `Pr[level ≤ r] ≥ (E[r] − level) / (1 − level)` when `level < 1`. The proof averages the
pointwise bound `r ω ≤ level + (1 − level) · 1[level ≤ r ω]`.

In the point-consistency argument for Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*, the expected per-subspace consistency rate equals the single-point agreement
mass (`eventProb_prod_eq_avg_pointSetAgreementRate`), and this bound turns it into the threshold
mass `Pr[level ≤ r]` that `subspaceLDT_pointConsistency_consolidation` takes as `hConsMass`.
-/

namespace PCP.MRLowDegree
section

open Probability

variable {Ω : Type*} [Fintype Ω]

omit [Fintype Ω] in
/-- **Pointwise reverse-Markov bound.**  For `r ω ≤ 1`,
`r ω ≤ level + (1 − level) · 1[level ≤ r ω]`: on `{level ≤ r ω}` the right side is
`level + (1−level) = 1 ≥ r ω`; otherwise it is `level > r ω`. -/
theorem rate_le_level_add_indicator (r : Ω → ℝ) {level : ℝ} (ω : Ω) (h1 : r ω ≤ 1) :
    r ω ≤ level + (1 - level) * (if level ≤ r ω then (1 : ℝ) else 0) := by
  by_cases h : level ≤ r ω
  · rw [ite_eq_left h]; nlinarith
  · rw [ite_eq_right h]; nlinarith [(not_le.mp h).le]

/-- Reverse Markov bound, averaged form. For `r : Ω → ℝ` with `r ω ≤ 1` everywhere,
`E[r] ≤ level + (1 − level) · Pr[level ≤ r]`. -/
theorem avg_le_level_add_threshold_eventProb [Nonempty Ω] (r : Ω → ℝ) {level : ℝ}
    (h1 : ∀ ω, r ω ≤ 1) :
    Probability.avg r ≤
      level + (1 - level) * eventProb (fun ω : Ω => level ≤ r ω) := by
  classical
  calc
    Probability.avg r ≤ Probability.avg (fun ω : Ω =>
        level + (1 - level) * (if level ≤ r ω then (1 : ℝ) else 0)) :=
      Probability.avg_le_avg (fun ω => rate_le_level_add_indicator r ω (h1 ω))
    _ = level + (1 - level) * eventProb (fun ω : Ω => level ≤ r ω) := by
      rw [Probability.avg_const_add, Probability.avg_mul_left]
      rfl

/-- If `μ ≤ E[r]`, `r ω ≤ 1` everywhere and `level < 1`, then the probability that
`level ≤ r` is at least `(μ − level)/(1 − level)`. With parameters making this at least `γ + δ`,
it gives the hypothesis `hConsMass` of `subspaceLDT_pointConsistency_consolidation`. -/
theorem div_le_eventProb_of_avg_ge [Nonempty Ω] (r : Ω → ℝ) {level μ : ℝ}
    (hlevel : level < 1) (h1 : ∀ ω, r ω ≤ 1) (hμ : μ ≤ Probability.avg r) :
    (μ - level) / (1 - level) ≤ eventProb (fun ω : Ω => level ≤ r ω) := by
  have h := avg_le_level_add_threshold_eventProb r (level := level) h1
  have hpos : (0 : ℝ) < 1 - level := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith [h, hμ]

end
end PCP.MRLowDegree
