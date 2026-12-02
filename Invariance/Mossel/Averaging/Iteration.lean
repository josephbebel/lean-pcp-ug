import Invariance.Mossel.Averaging.RWiseIndependence

/-!
# Iterating the relaxed averaging step

Lemma 6.7 of Mossel, "Gaussian bounds for noise correlation of functions" (the averaging lemma),
is proved for one coordinate, and the general set `S` follows by induction. This file contains
that finite induction: endpoint errors along a chain are bounded by the sum of the one-step
errors, and hence by `|S|` times a uniform one-step bound.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

theorem abs_chain_endpoint_le_sum_range_step_bounds
    {N : ℕ} (E step : ℕ → ℝ)
    (hstep : ∀ t : ℕ, t < N → |E t - E (t + 1)| ≤ step t) :
    |E 0 - E N| ≤ (Finset.range N).sum step := by
  induction N with
  | zero =>
      simp
  | succ N ih =>
      have hprefix :
          ∀ t : ℕ, t < N → |E t - E (t + 1)| ≤ step t := by
        intro t ht
        exact hstep t (Nat.lt_trans ht (Nat.lt_succ_self N))
      have htel := ih hprefix
      have hlast : |E N - E (N + 1)| ≤ step N :=
        hstep N (Nat.lt_succ_self N)
      have htri :
          |E 0 - E (N + 1)| ≤ |E 0 - E N| + |E N - E (N + 1)| := by
        have hsplit :
            E 0 - E (N + 1) = (E 0 - E N) + (E N - E (N + 1)) := by
          ring
        rw [hsplit]
        exact abs_add_le _ _
      calc
        |E 0 - E (N + 1)|
            ≤ |E 0 - E N| + |E N - E (N + 1)| := htri
        _ ≤ (Finset.range N).sum step + step N := by
            linarith
        _ = (Finset.range (N + 1)).sum step := by
            rw [Finset.sum_range_succ]

theorem abs_chain_endpoint_le_steps_mul_bound
    {N : ℕ} (E : ℕ → ℝ) {B : ℝ}
    (hstep : ∀ t : ℕ, t < N → |E t - E (t + 1)| ≤ B) :
    |E 0 - E N| ≤ (N : ℝ) * B := by
  have h :=
    abs_chain_endpoint_le_sum_range_step_bounds
      E (fun _t : ℕ => B) hstep
  simpa [Finset.sum_const, nsmul_eq_mul] using h

/--
Iteration of the one-coordinate relaxed averaging estimate, as in Mossel's Lemma 6.7: if each
coordinate replacement costs at most `k sqrt η`, then averaging over `N` coordinates costs at
most `k N sqrt η`.
-/
theorem relaxed_average_iteration_bound
    {N k : ℕ} (E : ℕ → ℝ) {η : ℝ}
    (hstep : ∀ t : ℕ, t < N →
      |E t - E (t + 1)| ≤ (k : ℝ) * Real.sqrt η) :
    |E 0 - E N| ≤ (k : ℝ) * (N : ℝ) * Real.sqrt η := by
  have h :=
    abs_chain_endpoint_le_steps_mul_bound
      E (N := N) (B := (k : ℝ) * Real.sqrt η) hstep
  nlinarith

end

end Invariance.Mossel
