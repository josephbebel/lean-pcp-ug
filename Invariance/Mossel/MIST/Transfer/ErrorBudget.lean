import Invariance.Mossel.MIST.Transfer.Smoothed

/-!
# Explicit error bounds for the two-sided Majority Is Stablest transfer

Scalar arithmetic used in the proof of Theorem 6.3 of Mossel, "Gaussian bounds for noise
correlation of functions" (MIST, Majority Is Stablest, in Lean names), after the two smoothed
estimates. The `χ` product error and the two mean errors are taken linear in the final tolerance
`ε`, while the `ζ = trunc` error is taken quadratically small, `ζ ≤ (ε/16)²`, because it enters
through Cauchy–Schwarz as `√ζ`.
-/

namespace Invariance.Mossel

open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/--
For `0 ≤ ε ≤ 1`, a product error at most `ε/4`, both mean errors at most `ε/8`, and
`0 ≤ ζ ≤ (ε/16)²`, the transfer error `rawReplacementTransferError ηprod η₀ η₁ ζ` is at most `ε`.
-/
theorem rawReplacementTransferError_le_of_quadratic_zeta_budget
    {ηprod η₀ η₁ ζ ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hprod : ηprod ≤ ε / 4)
    (h₀ : η₀ ≤ ε / 8)
    (h₁ : η₁ ≤ ε / 8)
    (hζ0 : 0 ≤ ζ)
    (hζ : ζ ≤ (ε / 16) ^ (2 : ℕ)) :
    rawReplacementTransferError ηprod η₀ η₁ ζ ≤ ε := by
  have hε16_nonneg : 0 ≤ ε / 16 := by positivity
  have hε16_le_one : ε / 16 ≤ 1 := by nlinarith
  have hquad_le_linear : (ε / 16) ^ (2 : ℕ) ≤ ε / 16 := by
    nlinarith
  have hζ_linear : ζ ≤ ε / 16 := hζ.trans hquad_le_linear
  have hsqrt_le :
      Real.sqrt ζ ≤ ε / 16 := by
    have h := Real.sqrt_le_sqrt hζ
    have hsqrt_sq : Real.sqrt ((ε / 16) ^ (2 : ℕ)) = ε / 16 := by
      rw [Real.sqrt_sq_eq_abs]
      exact abs_of_nonneg hε16_nonneg
    simpa [hsqrt_sq] using h
  have hsqrt_sq : Real.sqrt ζ * Real.sqrt ζ = ζ := by
    nlinarith [Real.sq_sqrt hζ0]
  unfold rawReplacementTransferError truncPairClampProductError
  nlinarith

/--
The two-sided bound `stabThrMin₂ ρ E[f] E[g] - ε ≤ E[f g] ≤ stabThrMax₂ ρ E[f] E[g] + ε` for
`[0, 1]`-valued `f, g` and `0 ≤ ε ≤ 1`, from replacement functions for the upper pair `(f, g)`
and the complemented pair `(f, 1 - g)` whose clamped products satisfy the `stabThrMax₂` bound,
with product errors at most `ε/4`, mean errors at most `ε/8` and `ζ` errors at most `(ε/16)²`.
-/
theorem twoFunctionTwoSided_of_rawReplacementProduct_and_trunc_quadraticBudget
    (p : FiniteProbabilityMass Ω) {ρ ε : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (f g replFUpper replGUpper replFLower replCompG : Ω → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1)
    {ηprodUpper η₀Upper η₁Upper ζUpper : ℝ}
    {ηprodLower η₀Lower η₁Lower ζLower : ℝ}
    (hrawProdUpper :
      |p.avg (fun ω : Ω => f ω * g ω) -
          p.avg (fun ω : Ω => replFUpper ω * replGUpper ω)| ≤ ηprodUpper)
    (hζUpper :
      p.avg (fun ω : Ω => trunc (pairVector replFUpper replGUpper ω)) ≤ ζUpper)
    (hmeanUpper₀ : |p.avg f - p.avg replFUpper| ≤ η₀Upper)
    (hmeanUpper₁ : |p.avg g - p.avg replGUpper| ≤ η₁Upper)
    (hclampedUpper :
      p.avg (fun ω : Ω => clamp01 (replFUpper ω) * clamp01 (replGUpper ω))
        ≤
      stabThrMax₂ ρ
        (p.avg (fun ω : Ω => clamp01 (replFUpper ω)))
        (p.avg (fun ω : Ω => clamp01 (replGUpper ω))))
    (hrawProdLower :
      |p.avg (fun ω : Ω => f ω * (1 - g ω)) -
          p.avg (fun ω : Ω => replFLower ω * replCompG ω)| ≤ ηprodLower)
    (hζLower :
      p.avg (fun ω : Ω => trunc (pairVector replFLower replCompG ω)) ≤ ζLower)
    (hmeanLower₀ : |p.avg f - p.avg replFLower| ≤ η₀Lower)
    (hmeanLower₁ :
      |p.avg (fun ω : Ω => 1 - g ω) - p.avg replCompG| ≤ η₁Lower)
    (hclampedLower :
      p.avg (fun ω : Ω => clamp01 (replFLower ω) * clamp01 (replCompG ω))
        ≤
      stabThrMax₂ ρ
        (p.avg (fun ω : Ω => clamp01 (replFLower ω)))
        (p.avg (fun ω : Ω => clamp01 (replCompG ω))))
    (hprodUpper_budget : ηprodUpper ≤ ε / 4)
    (hmeanUpper₀_budget : η₀Upper ≤ ε / 8)
    (hmeanUpper₁_budget : η₁Upper ≤ ε / 8)
    (hζUpper_nonneg : 0 ≤ ζUpper)
    (hζUpper_budget : ζUpper ≤ (ε / 16) ^ (2 : ℕ))
    (hprodLower_budget : ηprodLower ≤ ε / 4)
    (hmeanLower₀_budget : η₀Lower ≤ ε / 8)
    (hmeanLower₁_budget : η₁Lower ≤ ε / 8)
    (hζLower_nonneg : 0 ≤ ζLower)
    (hζLower_budget : ζLower ≤ (ε / 16) ^ (2 : ℕ)) :
    stabThrMin₂ ρ (p.avg f) (p.avg g) - ε
      ≤ p.avg (fun ω : Ω => f ω * g ω) ∧
    p.avg (fun ω : Ω => f ω * g ω)
      ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) + ε := by
  exact twoFunctionTwoSided_of_rawReplacementProduct_and_trunc_errorBudget
    p hρ f g replFUpper replGUpper replFLower replCompG hf hg
    hrawProdUpper hζUpper hmeanUpper₀ hmeanUpper₁ hclampedUpper
    hrawProdLower hζLower hmeanLower₀ hmeanLower₁ hclampedLower
    (rawReplacementTransferError_le_of_quadratic_zeta_budget
      hε0 hε1 hprodUpper_budget hmeanUpper₀_budget hmeanUpper₁_budget
      hζUpper_nonneg hζUpper_budget)
    (rawReplacementTransferError_le_of_quadratic_zeta_budget
      hε0 hε1 hprodLower_budget hmeanLower₀_budget hmeanLower₁_budget
      hζLower_nonneg hζLower_budget)

end FiniteProbabilityMass

end

end Invariance.Mossel
