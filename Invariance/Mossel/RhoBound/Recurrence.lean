import Invariance.Mossel.RhoBound.Sequence

/-!
# Recurrence comparison for Lemma 5.4

After the Gaussian tail estimates, the asymptotic part of Lemma 5.4 in Mossel's "Gaussian bounds
for noise correlation of functions" reduces to a deterministic comparison: a step bound

`B_{j+1} ≤ B_j (1 - (1/2) B_j^{1/α})`

propagates an upper bound `B_j ≤ C j^{-α}` to all later `j`, provided the one-step profile
inequality holds for large `j`. This file proves that induction, for an arbitrary sequence and
for the sequence `rhoBoundSequence ρ μ`.
-/

namespace Invariance.Mossel

noncomputable section

/-- The nonlinear one-step map `x ↦ x (1 - x^{1/α}/2)` from the proof of Mossel's Lemma 5.4. -/
def rhoBoundRecurrenceDrop (α x : ℝ) : ℝ :=
  x * (1 - (1 / 2 : ℝ) * x ^ (1 / α))

/-- Power-law comparison profile `C j^{-α}`. -/
def rhoBoundPowerProfile (α C : ℝ) (j : ℕ) : ℝ :=
  C * (j : ℝ) ^ (-α)

/--
Deterministic induction behind the power-law part of Mossel's Lemma 5.4. If `B_N ≤ C N^{-α}`,
`B_{j+1} ≤ rhoBoundRecurrenceDrop α B_j` for `j ≥ N`, and the drop map sends a value at most
`C j^{-α}` to one at most `C (j+1)^{-α}` for `j ≥ N`, then `B_j ≤ C j^{-α}` for all `j ≥ N`.
-/
theorem powerProfile_bound_of_recurrenceDrop
    (B : ℕ → ℝ) {α C : ℝ} {N : ℕ}
    (hbase : B N ≤ rhoBoundPowerProfile α C N)
    (hstep :
      ∀ j : ℕ, N ≤ j →
        B (j + 1) ≤ rhoBoundRecurrenceDrop α (B j))
    (hprofile :
      ∀ j : ℕ, N ≤ j →
        B j ≤ rhoBoundPowerProfile α C j →
          rhoBoundRecurrenceDrop α (B j)
            ≤ rhoBoundPowerProfile α C (j + 1)) :
    ∀ j : ℕ, N ≤ j → B j ≤ rhoBoundPowerProfile α C j := by
  intro j hj
  exact Nat.le_induction hbase
    (fun k hk ih => (hstep k hk).trans (hprofile k hk ih)) j hj

/--
`powerProfile_bound_of_recurrenceDrop` for Mossel's recursive Gaussian threshold sequence
`B_k(ρ, μ)`.
-/
theorem rhoBoundSequence_powerProfile_bound_of_recurrenceDrop
    {ρ μ α C : ℝ} {N : ℕ}
    (hbase : rhoBoundSequence ρ μ N ≤ rhoBoundPowerProfile α C N)
    (hstep :
      ∀ j : ℕ, N ≤ j →
        rhoBoundSequence ρ μ (j + 1)
          ≤ rhoBoundRecurrenceDrop α (rhoBoundSequence ρ μ j))
    (hprofile :
      ∀ j : ℕ, N ≤ j →
        rhoBoundSequence ρ μ j ≤ rhoBoundPowerProfile α C j →
          rhoBoundRecurrenceDrop α (rhoBoundSequence ρ μ j)
            ≤ rhoBoundPowerProfile α C (j + 1)) :
    ∀ j : ℕ, N ≤ j →
      rhoBoundSequence ρ μ j ≤ rhoBoundPowerProfile α C j :=
  powerProfile_bound_of_recurrenceDrop
    (rhoBoundSequence ρ μ) hbase hstep hprofile

end

end Invariance.Mossel
