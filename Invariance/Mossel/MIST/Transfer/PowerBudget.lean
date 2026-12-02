import Invariance.Mossel.MIST.Transfer.ErrorBudget
import Invariance.Mossel.SmoothedTheorem.Parameter

/-!
# Power-law error bounds in the two-sided Majority Is Stablest transfer

This file combines power-law error bounds `C τ^{c γ / K}`, of the form given by the smoothed
invariance theorem (Theorem 4.2 of Mossel, "Gaussian bounds for noise correlation of
functions"), with the two-sided transfer of `Invariance.Mossel.MIST.Transfer.ErrorBudget`. It is
the arithmetic choice of `τ` in the proof of Theorem 6.3 (MIST, Majority Is Stablest, in Lean
names) once the `χ` and `ζ` replacement estimates are available.
-/

namespace Invariance.Mossel

open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/--
The two-sided bound `stabThrMin₂ ρ E[f] E[g] - ε ≤ E[f g] ≤ stabThrMax₂ ρ E[f] E[g] + ε` for
`[0, 1]`-valued `f, g` and `0 < ε ≤ 1`, when the product replacement errors are at most
`Cχ τ^{cχ γ / K}`, the replacement `ζ` errors at most `Cζ τ^{cζ γ / K}`, the mean errors at most
`ε/8`, and `τ` is below `((ε/4)/Cχ)^{K/(cχ γ)}` and `((ε/16)²/Cζ)^{K/(cζ γ)}`.

The product error is made at most `ε/4`, and the `ζ` error at most `(ε/16)²` because the transfer
uses `√ζ`.
-/
theorem twoFunctionTwoSided_of_rawReplacementProduct_and_trunc_powerLawBudget
    (p : FiniteProbabilityMass Ω) {ρ ε τ γ K cχ Cχ cζ Cζ : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hτ0 : 0 ≤ τ)
    (hcχ : 0 < cχ) (hCχ : 0 < Cχ)
    (hcζ : 0 < cζ) (hCζ : 0 < Cζ)
    (hγ : 0 < γ) (hK : 0 < K)
    (hτχ : τ ≤ ((ε / 4) / Cχ) ^ (K / (cχ * γ)))
    (hτζ : τ ≤ (((ε / 16) ^ (2 : ℕ)) / Cζ) ^ (K / (cζ * γ)))
    (f g replFUpper replGUpper replFLower replCompG : Ω → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1)
    (hrawProdUpper :
      |p.avg (fun ω : Ω => f ω * g ω) -
          p.avg (fun ω : Ω => replFUpper ω * replGUpper ω)|
        ≤ Cχ * τ ^ (cχ * γ / K))
    (hζUpper :
      p.avg (fun ω : Ω => trunc (pairVector replFUpper replGUpper ω))
        ≤ Cζ * τ ^ (cζ * γ / K))
    (hmeanUpper₀ : |p.avg f - p.avg replFUpper| ≤ ε / 8)
    (hmeanUpper₁ : |p.avg g - p.avg replGUpper| ≤ ε / 8)
    (hclampedUpper :
      p.avg (fun ω : Ω => clamp01 (replFUpper ω) * clamp01 (replGUpper ω))
        ≤
      stabThrMax₂ ρ
        (p.avg (fun ω : Ω => clamp01 (replFUpper ω)))
        (p.avg (fun ω : Ω => clamp01 (replGUpper ω))))
    (hrawProdLower :
      |p.avg (fun ω : Ω => f ω * (1 - g ω)) -
          p.avg (fun ω : Ω => replFLower ω * replCompG ω)|
        ≤ Cχ * τ ^ (cχ * γ / K))
    (hζLower :
      p.avg (fun ω : Ω => trunc (pairVector replFLower replCompG ω))
        ≤ Cζ * τ ^ (cζ * γ / K))
    (hmeanLower₀ : |p.avg f - p.avg replFLower| ≤ ε / 8)
    (hmeanLower₁ :
      |p.avg (fun ω : Ω => 1 - g ω) - p.avg replCompG| ≤ ε / 8)
    (hclampedLower :
      p.avg (fun ω : Ω => clamp01 (replFLower ω) * clamp01 (replCompG ω))
        ≤
      stabThrMax₂ ρ
        (p.avg (fun ω : Ω => clamp01 (replFLower ω)))
        (p.avg (fun ω : Ω => clamp01 (replCompG ω)))) :
    stabThrMin₂ ρ (p.avg f) (p.avg g) - ε
      ≤ p.avg (fun ω : Ω => f ω * g ω) ∧
    p.avg (fun ω : Ω => f ω * g ω)
      ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) + ε := by
  have hε0 : 0 ≤ ε := le_of_lt hε
  have hprod_budget :
      Cχ * τ ^ (cχ * γ / K) ≤ ε / 4 := by
    exact smoothedPowerLaw_error_le hcχ hCχ hγ hK (by positivity) hτ0 hτχ
  have hζ_target_pos : 0 < (ε / 16) ^ (2 : ℕ) := by
    positivity
  have hζ_budget :
      Cζ * τ ^ (cζ * γ / K) ≤ (ε / 16) ^ (2 : ℕ) := by
    exact smoothedPowerLaw_error_le hcζ hCζ hγ hK hζ_target_pos hτ0 hτζ
  have hζ_nonneg :
      0 ≤ Cζ * τ ^ (cζ * γ / K) := by
    exact mul_nonneg (le_of_lt hCζ) (Real.rpow_nonneg hτ0 _)
  exact twoFunctionTwoSided_of_rawReplacementProduct_and_trunc_quadraticBudget
    p hρ hε0 hε1 f g replFUpper replGUpper replFLower replCompG hf hg
    hrawProdUpper hζUpper hmeanUpper₀ hmeanUpper₁ hclampedUpper
    hrawProdLower hζLower hmeanLower₀ hmeanLower₁ hclampedLower
    hprod_budget le_rfl le_rfl hζ_nonneg hζ_budget
    hprod_budget le_rfl le_rfl hζ_nonneg hζ_budget

end FiniteProbabilityMass

end

end Invariance.Mossel
