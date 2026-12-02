import Probability.Events.Basic
import Probability.Average.L2

/-!
# Finite sampling deviation lemmas for the Moshkovitz–Raz low-degree test

The sampler lemma of the Moshkovitz–Raz (MR) low-degree test analysis is proved in two parts: a
variance calculation for the specific sampler, then Chebyshev's inequality. This file proves the
second part for an arbitrary sampled density on a finite uniform space, with the variance estimate
as the hypothesis `hvar`. It also contains the finite Markov inequality and the Jensen inequality
`(E Z)² ≤ E[Z²]` used elsewhere in the analysis.
-/

namespace PCP
section
open Probability

noncomputable section

variable {Ω : Type*}

/--
Finite Markov inequality: if `Z ≥ 0` and the event `E` forces `r ≤ Z`, then
`P[E] · r ≤ E[Z]`.
-/
theorem eventProb_mul_le_avg_of_event_imp_le
    [Fintype Ω] (E : Ω → Prop) (Z : Ω → ℝ) {r : ℝ}
    (hZ_nonneg : ∀ ω : Ω, 0 ≤ Z ω)
    (hpoint : ∀ ω : Ω, E ω → r ≤ Z ω) :
    eventProb E * r ≤ Probability.avg Z := by
  classical
  have hbound : ∀ ω : Ω, r * (if E ω then (1 : ℝ) else 0) ≤ Z ω := by
    intro ω
    by_cases hE : E ω
    · simpa [hE] using hpoint ω hE
    · simpa [hE] using hZ_nonneg ω
  calc
    eventProb E * r = Probability.avg (fun ω : Ω => r * (if E ω then (1 : ℝ) else 0)) := by
      rw [Probability.avg_mul_left, mul_comm]
      rfl
    _ ≤ Probability.avg Z := Probability.avg_le_avg hbound

/--
Finite Jensen/Cauchy step for the square function:
`(E Z)^2 ≤ E[Z^2]` under the uniform measure on a nonempty finite type.
This is the analytic core of the MR Section 8 passage from averaged
hyperplane-point consistency to averaged two-hyperplane consistency.
-/
theorem avg_sq_ge_sq_avg [Fintype Ω] [Nonempty Ω] (Z : Ω → ℝ) :
    (Probability.avg Z) ^ (2 : ℕ) ≤ Probability.avg (fun ω : Ω => Z ω ^ (2 : ℕ)) := by
  exact Probability.sq_avg_le_avg_sq_finite Z

/--
If a nonnegative target `γ` is below the average of `Z`, then `γ^2` is below
the second moment of `Z`.  This is the form used when MR applies Jensen to
the conditional success probability `p(a,x)`.
-/
theorem sq_le_avg_sq_of_le_avg [Fintype Ω] [Nonempty Ω]
    (Z : Ω → ℝ) {γ : ℝ} (hγ_nonneg : 0 ≤ γ) (hγ : γ ≤ Probability.avg Z) :
    γ ^ (2 : ℕ) ≤ Probability.avg (fun ω : Ω => Z ω ^ (2 : ℕ)) := by
  have havg_nonneg : 0 ≤ Probability.avg Z := hγ_nonneg.trans hγ
  have habs : |γ| ≤ |Probability.avg Z| := by
    simp [abs_of_nonneg hγ_nonneg, abs_of_nonneg havg_nonneg, hγ]
  exact (sq_le_sq.2 habs).trans (avg_sq_ge_sq_avg Z)

/--
Finite Chebyshev inequality in the form needed for sampler density deviation:
if the centered square average is at most `κ`, then the probability of a
deviation by at least `ε` is at most `κ / ε^2`.
-/
theorem eventProb_abs_deviation_le_of_avg_sq_le
    [Fintype Ω] (Z : Ω → ℝ) {ε κ : ℝ}
    (hε_pos : 0 < ε)
    (hsecond : Probability.avg (fun ω : Ω => Z ω ^ (2 : ℕ)) ≤ κ) :
    eventProb (fun ω : Ω => ε ≤ |Z ω|) ≤ κ / ε ^ (2 : ℕ) := by
  classical
  have hpoint :
      ∀ ω : Ω, ε ≤ |Z ω| → ε ^ (2 : ℕ) ≤ Z ω ^ (2 : ℕ) := by
    intro ω hω
    have habs : |ε| ≤ |Z ω| := by
      simpa [abs_of_nonneg hε_pos.le] using hω
    exact sq_le_sq.2 habs
  have hmarkov :
      eventProb (fun ω : Ω => ε ≤ |Z ω|) * ε ^ (2 : ℕ) ≤
        Probability.avg (fun ω : Ω => Z ω ^ (2 : ℕ)) :=
    eventProb_mul_le_avg_of_event_imp_le
      (fun ω : Ω => ε ≤ |Z ω|)
      (fun ω : Ω => Z ω ^ (2 : ℕ))
      (fun ω => sq_nonneg (Z ω))
      hpoint
  have hmul :
      eventProb (fun ω : Ω => ε ≤ |Z ω|) * ε ^ (2 : ℕ) ≤ κ :=
    hmarkov.trans hsecond
  have hεsq_pos : 0 < ε ^ (2 : ℕ) := sq_pos_of_pos hε_pos
  exact (le_div_iff₀ hεsq_pos).2 hmul

/--
Chebyshev's inequality for a sampled density: if the mean squared deviation of `density` from
`globalDensity` is at most `κ`, then for `ε > 0` the density deviates by at least `ε` with
probability at most `κ / ε²`.
-/
theorem sampledDensity_deviation_le_of_variance_bound
    [Fintype Ω] (density : Ω → ℝ) (globalDensity : ℝ) {ε κ : ℝ}
    (hε_pos : 0 < ε)
    (hvar :
      Probability.avg
        (fun ω : Ω => (density ω - globalDensity) ^ (2 : ℕ)) ≤ κ) :
    eventProb (fun ω : Ω => ε ≤ |density ω - globalDensity|) ≤
      κ / ε ^ (2 : ℕ) := by
  exact eventProb_abs_deviation_le_of_avg_sq_le
    (Z := fun ω : Ω => density ω - globalDensity) hε_pos hvar

/--
The Chebyshev bound of MR Corollary 5.6 with the variance input `Var ≤ μ / H`: for `ε, H > 0`,
the density deviates by at least `ε` with probability at most `μ / (H ε²)`.
-/
theorem sampledDensity_deviation_le_mu_div
    [Fintype Ω] (density : Ω → ℝ) (globalDensity : ℝ) {ε μ H : ℝ}
    (hε_pos : 0 < ε) (hH_pos : 0 < H)
    (hvar :
      Probability.avg
        (fun ω : Ω => (density ω - globalDensity) ^ (2 : ℕ)) ≤ μ / H) :
    eventProb (fun ω : Ω => ε ≤ |density ω - globalDensity|) ≤
      μ / (H * ε ^ (2 : ℕ)) := by
  have h := sampledDensity_deviation_le_of_variance_bound
    (density := density) (globalDensity := globalDensity)
    (ε := ε) (κ := μ / H) hε_pos hvar
  calc
    eventProb (fun ω : Ω => ε ≤ |density ω - globalDensity|)
        ≤ (μ / H) / ε ^ (2 : ℕ) := h
    _ = μ / (H * ε ^ (2 : ℕ)) := by
        field_simp [ne_of_gt hH_pos, ne_of_gt (sq_pos_of_pos hε_pos)]

/--
The normalized form of MR Corollary 5.6: under the hypotheses of `sampledDensity_deviation_le_mu_div`
and `μ ≤ 1`, the deviation probability is at most `1 / (H ε²)`.
-/
theorem sampledDensity_deviation_le_inv_mul
    [Fintype Ω] (density : Ω → ℝ) (globalDensity : ℝ) {ε μ H : ℝ}
    (hε_pos : 0 < ε) (hH_pos : 0 < H) (hμ_le_one : μ ≤ 1)
    (hvar :
      Probability.avg
        (fun ω : Ω => (density ω - globalDensity) ^ (2 : ℕ)) ≤ μ / H) :
    eventProb (fun ω : Ω => ε ≤ |density ω - globalDensity|) ≤
      1 / (H * ε ^ (2 : ℕ)) := by
  have h := sampledDensity_deviation_le_mu_div
    (density := density) (globalDensity := globalDensity)
    (ε := ε) (μ := μ) (H := H) hε_pos hH_pos hvar
  have hden_nonneg : 0 ≤ H * ε ^ (2 : ℕ) := by positivity
  exact h.trans (div_le_div_of_nonneg_right hμ_le_one hden_nonneg)

/--
The additive form used in the MR analysis: if the variance is at most `1 / H + 1 / F`, then for
`ε > 0` the deviation probability is at most `(1 / H + 1 / F) / ε²`.
-/
theorem sampledDensity_deviation_le_add_inv
    [Fintype Ω] (density : Ω → ℝ) (globalDensity : ℝ) {ε H F : ℝ}
    (hε_pos : 0 < ε)
    (hvar :
      Probability.avg
        (fun ω : Ω => (density ω - globalDensity) ^ (2 : ℕ)) ≤
          1 / H + 1 / F) :
    eventProb (fun ω : Ω => ε ≤ |density ω - globalDensity|) ≤
      (1 / H + 1 / F) / ε ^ (2 : ℕ) :=
  sampledDensity_deviation_le_of_variance_bound
    (density := density) (globalDensity := globalDensity)
    (ε := ε) (κ := 1 / H + 1 / F) hε_pos hvar

end

end
end PCP
