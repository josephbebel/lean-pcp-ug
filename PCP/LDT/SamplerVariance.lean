import Probability.Events.Bounds
import PCP.LDT.Sampling
import Probability.Average.Fubini

/-!
# Jensen step for the subspace sampler variance

The sampler analysis of Moshkovitz–Raz (MR, *Sub-constant error low degree test of almost-linear
size*, Corollary 5.6) reduces the variance of subspace densities to the variance of line
densities. The analytic input is Jensen's inequality: the square of an average is at most the
average of the square. This file proves that reduction for finite uniform samplers
(`subspace_density_variance_le_line_density_variance`) and combines it with the Chebyshev bounds
of `PCP.LDT.Sampling` to bound the probability that a subspace density deviates from the global
density by at least `ε`.
-/

namespace PCP
section
open Probability

noncomputable section

/-- Uniform average over a product is the average of right fibers. -/
theorem avg_prod_eq_avg_right {A B : Type*} [Fintype A] [Fintype B]
    (f : A × B → ℝ) :
    Probability.avg f = Probability.avg (fun a : A => Probability.avg (fun b : B => f (a, b))) := by
  exact Probability.avg_prod_eq_avg_right f

/-- Subtracting a constant commutes with a finite uniform average. -/
theorem avg_sub_const {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) (c : ℝ) :
    Probability.avg (fun ω : Ω => f ω - c) = Probability.avg f - c := by
  rw [Probability.avg_sub, Probability.avg_const]

/--
The Jensen reduction of MR Corollary 5.6: if the density of each subspace `s` is the average of
the line densities `lineDensity s ℓ` over `ℓ`, then the mean squared deviation of the subspace
density from `globalDensity` is at most that of the line density over a uniform pair `(s, ℓ)`.
-/
theorem subspace_density_variance_le_line_density_variance
    {Subspace Line : Type*} [Fintype Subspace] [Fintype Line] [Nonempty Line]
    (lineDensity : Subspace → Line → ℝ) (subspaceDensity : Subspace → ℝ)
    (globalDensity : ℝ)
    (hsubspace :
      ∀ s : Subspace, subspaceDensity s = Probability.avg (fun ℓ : Line => lineDensity s ℓ)) :
    Probability.avg (fun s : Subspace => (subspaceDensity s - globalDensity) ^ (2 : ℕ)) ≤
      Probability.avg (fun sample : Subspace × Line =>
        (lineDensity sample.1 sample.2 - globalDensity) ^ (2 : ℕ)) := by
  have hpoint :
      ∀ s : Subspace,
        (subspaceDensity s - globalDensity) ^ (2 : ℕ) ≤
          Probability.avg (fun ℓ : Line => (lineDensity s ℓ - globalDensity) ^ (2 : ℕ)) := by
    intro s
    have hcenter :
        subspaceDensity s - globalDensity =
          Probability.avg (fun ℓ : Line => lineDensity s ℓ - globalDensity) := by
      rw [hsubspace s, avg_sub_const]
    rw [hcenter]
    exact avg_sq_ge_sq_avg (fun ℓ : Line => lineDensity s ℓ - globalDensity)
  calc
    Probability.avg (fun s : Subspace => (subspaceDensity s - globalDensity) ^ (2 : ℕ))
        ≤ Probability.avg
            (fun s : Subspace =>
              Probability.avg
                (fun ℓ : Line => (lineDensity s ℓ - globalDensity) ^ (2 : ℕ))) :=
          Probability.avg_le_avg' hpoint
    _ = Probability.avg (fun sample : Subspace × Line =>
          (lineDensity sample.1 sample.2 - globalDensity) ^ (2 : ℕ)) := by
          rw [avg_prod_eq_avg_right]

/--
Jensen plus Chebyshev: if each subspace density is the average of its line densities and the
line density has mean squared deviation at most `κ` from `globalDensity` over uniform pairs
`(s, ℓ)`, then for `ε > 0` the subspace density deviates by at least `ε` with probability at most
`κ / ε²`.
-/
theorem subspace_density_deviation_le_of_line_variance_bound
    {Subspace Line : Type*} [Fintype Subspace] [Fintype Line] [Nonempty Line]
    (lineDensity : Subspace → Line → ℝ) (subspaceDensity : Subspace → ℝ)
    (globalDensity : ℝ) {ε κ : ℝ}
    (hε_pos : 0 < ε)
    (hsubspace :
      ∀ s : Subspace, subspaceDensity s = Probability.avg (fun ℓ : Line => lineDensity s ℓ))
    (hlinevar :
      Probability.avg (fun sample : Subspace × Line =>
        (lineDensity sample.1 sample.2 - globalDensity) ^ (2 : ℕ)) ≤ κ) :
    eventProb (fun s : Subspace => ε ≤ |subspaceDensity s - globalDensity|) ≤
      κ / ε ^ (2 : ℕ) := by
  have hsubvar :
      Probability.avg (fun s : Subspace => (subspaceDensity s - globalDensity) ^ (2 : ℕ)) ≤ κ :=
    (subspace_density_variance_le_line_density_variance
      lineDensity subspaceDensity globalDensity hsubspace).trans hlinevar
  exact sampledDensity_deviation_le_of_variance_bound
    (density := subspaceDensity) (globalDensity := globalDensity)
    hε_pos hsubvar

/--
The form of MR Corollary 5.6: for `ε, H > 0`, if the line-density mean squared deviation is at most
`μ / H`, then the subspace density deviates by at least `ε` with probability at most `μ / (H ε²)`.
-/
theorem subspace_density_deviation_le_mu_div_of_line_variance_bound
    {Subspace Line : Type*} [Fintype Subspace] [Fintype Line] [Nonempty Line]
    (lineDensity : Subspace → Line → ℝ) (subspaceDensity : Subspace → ℝ)
    (globalDensity : ℝ) {ε μ H : ℝ}
    (hε_pos : 0 < ε) (hH_pos : 0 < H)
    (hsubspace :
      ∀ s : Subspace, subspaceDensity s = Probability.avg (fun ℓ : Line => lineDensity s ℓ))
    (hlinevar :
      Probability.avg (fun sample : Subspace × Line =>
        (lineDensity sample.1 sample.2 - globalDensity) ^ (2 : ℕ)) ≤ μ / H) :
    eventProb (fun s : Subspace => ε ≤ |subspaceDensity s - globalDensity|) ≤
      μ / (H * ε ^ (2 : ℕ)) := by
  exact sampledDensity_deviation_le_mu_div subspaceDensity globalDensity hε_pos hH_pos
    ((subspace_density_variance_le_line_density_variance
      lineDensity subspaceDensity globalDensity hsubspace).trans hlinevar)

/--
The normalized form of MR Corollary 5.6: under the hypotheses of
`subspace_density_deviation_le_mu_div_of_line_variance_bound` and `μ ≤ 1`, the deviation
probability is at most `1 / (H ε²)`.
-/
theorem subspace_density_deviation_le_inv_mul_of_line_variance_bound
    {Subspace Line : Type*} [Fintype Subspace] [Fintype Line] [Nonempty Line]
    (lineDensity : Subspace → Line → ℝ) (subspaceDensity : Subspace → ℝ)
    (globalDensity : ℝ) {ε μ H : ℝ}
    (hε_pos : 0 < ε) (hH_pos : 0 < H) (hμ_le_one : μ ≤ 1)
    (hsubspace :
      ∀ s : Subspace, subspaceDensity s = Probability.avg (fun ℓ : Line => lineDensity s ℓ))
    (hlinevar :
      Probability.avg (fun sample : Subspace × Line =>
        (lineDensity sample.1 sample.2 - globalDensity) ^ (2 : ℕ)) ≤ μ / H) :
    eventProb (fun s : Subspace => ε ≤ |subspaceDensity s - globalDensity|) ≤
      1 / (H * ε ^ (2 : ℕ)) := by
  exact sampledDensity_deviation_le_inv_mul subspaceDensity globalDensity
    hε_pos hH_pos hμ_le_one
    ((subspace_density_variance_le_line_density_variance
      lineDensity subspaceDensity globalDensity hsubspace).trans hlinevar)

/--
The sampler form of MR Lemma 10.2: if the line-density mean squared deviation is at most
`1 / H + 1 / F`, then for `ε > 0` the subspace density deviates by at least `ε` with probability at
most `(1 / H + 1 / F) / ε²`.
-/
theorem subspace_density_deviation_le_add_inv_of_line_variance_bound
    {Subspace Line : Type*} [Fintype Subspace] [Fintype Line] [Nonempty Line]
    (lineDensity : Subspace → Line → ℝ) (subspaceDensity : Subspace → ℝ)
    (globalDensity : ℝ) {ε H F : ℝ}
    (hε_pos : 0 < ε)
    (hsubspace :
      ∀ s : Subspace, subspaceDensity s = Probability.avg (fun ℓ : Line => lineDensity s ℓ))
    (hlinevar :
      Probability.avg (fun sample : Subspace × Line =>
        (lineDensity sample.1 sample.2 - globalDensity) ^ (2 : ℕ)) ≤
          1 / H + 1 / F) :
    eventProb (fun s : Subspace => ε ≤ |subspaceDensity s - globalDensity|) ≤
      (1 / H + 1 / F) / ε ^ (2 : ℕ) :=
  sampledDensity_deviation_le_add_inv subspaceDensity globalDensity hε_pos
    ((subspace_density_variance_le_line_density_variance
      lineDensity subspaceDensity globalDensity hsubspace).trans hlinevar)

end

end
end PCP
