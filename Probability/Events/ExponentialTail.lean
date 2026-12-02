import Mathlib.Analysis.SpecialFunctions.Exp
import Probability.Average.Lemmas
import Probability.Events.Basic

/-!
# Finite exponential tail inequalities

The exponential Markov inequality `Pr[t < S] ≤ exp(−λt) E[exp(λS)]` for the uniform
distribution on a finite type, its form for a given MGF bound `E[exp(λS)] ≤ exp M`, and the
Hoeffding optimization at `λ = 4a`: if the centered sum `S` satisfies
`E[exp(4aS)] ≤ exp((4a)²N/8)`, then `Pr[aN < S] ≤ exp(−2a²N)`. The MGF bound itself
(Hoeffding's lemma) is `Probability.Chernoff.avg_exp_centered_le_exp_sq_div_eight`.
-/

namespace Probability

noncomputable section

namespace HadLintest

variable {Ω : Type*} [Fintype Ω]

/--
Exponential Markov inequality for the uniform distribution on a finite type:
`Pr[t < S] ≤ exp(−λt) E[exp(λS)]` for `λ > 0`.
-/
theorem eventProb_gt_le_exp_neg_mul_avg_exp
    (S : Ω → ℝ) {lam t : ℝ} (hlam : 0 < lam) :
    eventProb (fun ω : Ω => t < S ω) ≤
      Real.exp (-lam * t) * Probability.avg (fun ω : Ω => Real.exp (lam * S ω)) := by
  classical
  change Probability.avg (fun ω : Ω => propIndicator (t < S ω)) ≤
    Real.exp (-lam * t) * Probability.avg (fun ω : Ω => Real.exp (lam * S ω))
  rw [← Probability.avg_mul_left]
  apply Probability.avg_le_avg
  intro ω
  by_cases hω : t < S ω
  · have hnonneg : 0 ≤ -(lam * t) + lam * S ω := by
      nlinarith
    have hone : 1 ≤ Real.exp (-(lam * t) + lam * S ω) :=
      Real.one_le_exp hnonneg
    have hexp :
        Real.exp (-(lam * t)) * Real.exp (lam * S ω) =
          Real.exp (-(lam * t) + lam * S ω) := by
      rw [← Real.exp_add]
    simp [propIndicator, hω]
    rw [hexp]
    exact hone
  · have hprod_nonneg :
        0 ≤ Real.exp (-lam * t) * Real.exp (lam * S ω) :=
      mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    simpa [propIndicator, hω] using hprod_nonneg

/--
Tail bound from an exponential-moment estimate: if `λ > 0` and `E[exp(λS)] ≤ exp M`, then
`Pr[t < S] ≤ exp(−λt + M)`.
-/
theorem eventProb_gt_le_exp_of_mgf_bound
    (S : Ω → ℝ) {lam t M : ℝ} (hlam : 0 < lam)
    (hmgf : Probability.avg (fun ω : Ω => Real.exp (lam * S ω)) ≤ Real.exp M) :
    eventProb (fun ω : Ω => t < S ω) ≤ Real.exp (-lam * t + M) := by
  have hmarkov := eventProb_gt_le_exp_neg_mul_avg_exp
    (Ω := Ω) S (lam := lam) (t := t) hlam
  have hmul :
      Real.exp (-lam * t) * Probability.avg (fun ω : Ω => Real.exp (lam * S ω)) ≤
        Real.exp (-lam * t) * Real.exp M := by
    exact mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)
  have hexp :
      Real.exp (-lam * t) * Real.exp M = Real.exp (-lam * t + M) := by
    rw [← Real.exp_add]
  exact hmarkov.trans (hmul.trans_eq hexp)

/--
Hoeffding optimization step.  If the centered sum `S` has the usual bounded
coordinate MGF at `λ = 4a`, then the upper tail above `aN` is at most
`exp(-2a^2N)`.
-/
theorem eventProb_centeredSum_gt_le_exp_neg_two_mul_sq
    (S : Ω → ℝ) {a N : ℝ} (ha : 0 < a)
    (hmgf :
      Probability.avg (fun ω : Ω => Real.exp ((4 * a) * S ω)) ≤
        Real.exp (((4 * a) ^ (2 : ℕ)) * N / 8)) :
    eventProb (fun ω : Ω => a * N < S ω) ≤
      Real.exp (-(2 * a ^ (2 : ℕ) * N)) := by
  have htail := eventProb_gt_le_exp_of_mgf_bound
    (Ω := Ω) S (lam := 4 * a) (t := a * N)
    (M := ((4 * a) ^ (2 : ℕ)) * N / 8) (by positivity) hmgf
  have hexponent :
      -(4 * a * (a * N)) + ((4 * a) ^ (2 : ℕ)) * N / 8 =
        -(2 * a ^ (2 : ℕ) * N) := by
    ring
  simpa [hexponent] using htail

end HadLintest

end

end Probability
