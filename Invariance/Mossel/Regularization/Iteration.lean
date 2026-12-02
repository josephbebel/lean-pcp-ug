import Invariance.Mossel.Regularization.FiberExtrema

/-!
# Counting step for Mossel's recursive regularization argument

This file isolates the termination arithmetic in the recursive proof after
Mossel's Lemma 6.10: upper replacement steps can increase the sum of
`k` bounded expectations by at most `k`, lower replacement steps can decrease
it by at most `k`, and each accepted step moves by at least `ατ`.
-/

namespace Invariance.Mossel

noncomputable section

/--
Counting bound in the recursive regularization proof after Mossel's Lemma 6.10. Let
`upperCount` and `lowerCount` be the numbers of upper and lower replacement steps. If
`0 < ατ`, `ατ * upperCount ≤ k` and `ατ * lowerCount ≤ k`, then every
`steps ≤ upperCount + lowerCount` satisfies `steps ≤ 2k/(ατ)`.
-/
theorem regularization_step_count_le_two_mul_div
    {k steps upperCount lowerCount : ℕ} {α τ : ℝ}
    (hpos : 0 < α * τ)
    (hupper : (α * τ) * (upperCount : ℝ) ≤ (k : ℝ))
    (hlower : (α * τ) * (lowerCount : ℝ) ≤ (k : ℝ))
    (hsteps : steps ≤ upperCount + lowerCount) :
    (steps : ℝ) ≤ (2 * (k : ℝ)) / (α * τ) := by
  have hsteps_real : (steps : ℝ) ≤ (upperCount : ℝ) + (lowerCount : ℝ) := by
    exact_mod_cast hsteps
  rw [le_div_iff₀ hpos]
  nlinarith

/--
Contrapositive of `regularization_step_count_le_two_mul_div`: under the same hypotheses,
`steps > 2k/(ατ)` is impossible, so the recursive regularization process halts within
`2k/(ατ)` steps.
-/
theorem regularization_step_count_contradiction
    {k steps upperCount lowerCount : ℕ} {α τ : ℝ}
    (hpos : 0 < α * τ)
    (hupper : (α * τ) * (upperCount : ℝ) ≤ (k : ℝ))
    (hlower : (α * τ) * (lowerCount : ℝ) ≤ (k : ℝ))
    (hsteps : steps ≤ upperCount + lowerCount)
    (htooMany : (2 * (k : ℝ)) / (α * τ) < (steps : ℝ)) :
    False := by
  have hle :=
    regularization_step_count_le_two_mul_div
      hpos hupper hlower hsteps
  linarith

end

end Invariance.Mossel
