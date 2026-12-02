import Invariance.Mossel.Regularization.Iteration

/-!
# Potential bounds for recursive regularization

This file formalizes the telescoping estimate in the recursive proof after
Mossel's Lemma 6.10.  Upper replacement steps increase the sum of upper
expectations by at least `δ`, lower replacement steps decrease the sum of lower
expectations by at least `δ`, and both potentials remain in a bounded interval.
Consequently the number of accepted regularization steps is at most `2k / δ`.
-/

namespace Invariance.Mossel

noncomputable section

theorem increasing_potential_initial_add_steps_mul_le
    {N : ℕ} (U : ℕ → ℝ) {δ : ℝ}
    (hstep : ∀ t : ℕ, t < N → U t + δ ≤ U (t + 1)) :
    U 0 + (N : ℝ) * δ ≤ U N := by
  induction N with
  | zero =>
      simp
  | succ N ih =>
      have hprefix :
          ∀ t : ℕ, t < N → U t + δ ≤ U (t + 1) := by
        intro t ht
        exact hstep t (Nat.lt_trans ht (Nat.lt_succ_self N))
      have htel := ih hprefix
      have hlast : U N + δ ≤ U (N + 1) :=
        hstep N (Nat.lt_succ_self N)
      have hto_last :
          U 0 + ((N + 1 : ℕ) : ℝ) * δ ≤ U N + δ := by
        rw [show ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 by norm_num]
        nlinarith
      exact hto_last.trans hlast

theorem increasing_potential_steps_mul_le_bound
    {N : ℕ} (U : ℕ → ℝ) {δ B : ℝ}
    (hstep : ∀ t : ℕ, t < N → U t + δ ≤ U (t + 1))
    (hstart : 0 ≤ U 0) (hbound : U N ≤ B) :
    δ * (N : ℝ) ≤ B := by
  have htel := increasing_potential_initial_add_steps_mul_le U hstep
  have hmul : δ * (N : ℝ) = (N : ℝ) * δ := by
    ring
  rw [hmul]
  linarith

theorem decreasing_potential_final_add_steps_mul_le_initial
    {N : ℕ} (L : ℕ → ℝ) {δ : ℝ}
    (hstep : ∀ t : ℕ, t < N → L (t + 1) + δ ≤ L t) :
    L N + (N : ℝ) * δ ≤ L 0 := by
  induction N with
  | zero =>
      simp
  | succ N ih =>
      have hprefix :
          ∀ t : ℕ, t < N → L (t + 1) + δ ≤ L t := by
        intro t ht
        exact hstep t (Nat.lt_trans ht (Nat.lt_succ_self N))
      have htel := ih hprefix
      have hlast : L (N + 1) + δ ≤ L N :=
        hstep N (Nat.lt_succ_self N)
      have hto_prev :
          L (N + 1) + ((N + 1 : ℕ) : ℝ) * δ
            ≤ L N + (N : ℝ) * δ := by
        rw [show ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 by norm_num]
        nlinarith
      exact hto_prev.trans htel

theorem decreasing_potential_steps_mul_le_bound
    {N : ℕ} (L : ℕ → ℝ) {δ B : ℝ}
    (hstep : ∀ t : ℕ, t < N → L (t + 1) + δ ≤ L t)
    (hfinal : 0 ≤ L N) (hbound : L 0 ≤ B) :
    δ * (N : ℝ) ≤ B := by
  have htel := decreasing_potential_final_add_steps_mul_le_initial L hstep
  have hmul : δ * (N : ℝ) = (N : ℝ) * δ := by
    ring
  rw [hmul]
  linarith

/--
Termination of the recursive regularization from explicit upper and lower potentials: the
number of steps is at most `2k/δ`.

This is the counting argument after Mossel's Lemma 6.10, with `δ = ατ`. The upper potential
starts nonnegative, ends at most `k`, and increases by at least `δ` in each of the
`upperCount` upper steps; the lower potential starts at most `k`, ends nonnegative, and
decreases by at least `δ` in each of the `lowerCount` lower steps. Then every
`steps ≤ upperCount + lowerCount` satisfies `steps ≤ 2k/δ`.
-/
theorem regularization_step_count_le_two_mul_div_of_potentials
    {k steps upperCount lowerCount : ℕ} {δ : ℝ}
    (hδpos : 0 < δ)
    (upperPotential lowerPotential : ℕ → ℝ)
    (hupperStep : ∀ t : ℕ, t < upperCount →
      upperPotential t + δ ≤ upperPotential (t + 1))
    (hupperStart : 0 ≤ upperPotential 0)
    (hupperBound : upperPotential upperCount ≤ (k : ℝ))
    (hlowerStep : ∀ t : ℕ, t < lowerCount →
      lowerPotential (t + 1) + δ ≤ lowerPotential t)
    (hlowerFinal : 0 ≤ lowerPotential lowerCount)
    (hlowerBound : lowerPotential 0 ≤ (k : ℝ))
    (hsteps : steps ≤ upperCount + lowerCount) :
    (steps : ℝ) ≤ (2 * (k : ℝ)) / δ := by
  have hupper :
      δ * (upperCount : ℝ) ≤ (k : ℝ) :=
    increasing_potential_steps_mul_le_bound
      upperPotential hupperStep hupperStart hupperBound
  have hlower :
      δ * (lowerCount : ℝ) ≤ (k : ℝ) :=
    decreasing_potential_steps_mul_le_bound
      lowerPotential hlowerStep hlowerFinal hlowerBound
  have hsteps_real :
      (steps : ℝ) ≤ (upperCount : ℝ) + (lowerCount : ℝ) := by
    exact_mod_cast hsteps
  rw [le_div_iff₀ hδpos]
  nlinarith

end

end Invariance.Mossel
