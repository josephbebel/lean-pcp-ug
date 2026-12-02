import Invariance.Mossel.Borell.Independent
import Invariance.Mossel.Borell.Perfect

/-!
# Closed-interval form of Mossel's Borell theorem

This file proves Theorem 5.1 of Mossel, *Gaussian bounds for noise correlation of functions*
(Borell's theorem in product-stability form) on the full parameter interval `0 ≤ ρ ≤ 1`, combining
the strict Borell theorem with the independent and perfect-correlation endpoints.
-/

namespace Invariance.Mossel

open MeasureTheory

noncomputable section

/--
Mossel's Theorem 5.1 on the full closed interval `0 ≤ ρ ≤ 1`: for measurable `[0,1]`-valued `f`,
`g` with Gaussian means `μ`, `ν`,
`stabThrMin₂ ρ μ ν ≤ E[f(X) g(Y)] ≤ stabThrMax₂ ρ μ ν`.

The proof uses the strict theorem for `0 < ρ < 1`, `mossel_cor_bor_zero` at `ρ = 0`, and
`mossel_cor_bor_one` at `ρ = 1`.
-/
theorem mossel_cor_bor_closed
    (n : ℕ) (f g : (Fin n → ℝ) → ℝ) (ρ μ ν : ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hf_mean : gaussianMean n f = μ)
    (hg_mean : gaussianMean n g = ν) :
    stabThrMin₂ ρ μ ν ≤ gaussianProductStability n ρ f g ∧
      gaussianProductStability n ρ f g ≤ stabThrMax₂ ρ μ ν := by
  by_cases hzero : ρ = 0
  · subst ρ
    exact mossel_cor_bor_zero n f g μ ν
      hf_meas hg_meas hf_range hg_range hf_mean hg_mean
  · have hρpos : 0 < ρ := lt_of_le_of_ne hρ.1 (Ne.symm hzero)
    by_cases hone : ρ = 1
    · subst ρ
      exact mossel_cor_bor_one n f g μ ν
        hf_meas hg_meas hf_range hg_range hf_mean hg_mean
    · have hρlt : ρ < 1 := lt_of_le_of_ne hρ.2 hone
      exact mossel_cor_bor n f g ρ μ ν
        hf_meas hg_meas hf_range hg_range ⟨hρpos, hρlt⟩ hf_mean hg_mean

end

end Invariance.Mossel
