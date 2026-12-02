import Invariance.Mossel.MIST.Transfer.TwoMassTrunc

/-!
# Two-sided transfer from the smoothed invariance bounds

The deterministic step that follows Theorem 4.2 (the smoothed invariance theorem) in the proof of
Theorem 6.3 of Mossel, "Gaussian bounds for noise correlation of functions" (MIST, Majority Is
Stablest, in Lean names). Theorem 4.2 compares a finite source with a replacement distribution
through the expectations of `ζ = trunc` (squared distance to `[0, 1]²`) and `χ = truncProd`.
Since the finite source pair is `[0, 1]²`-valued, its `ζ` expectation is zero, so the `ζ`
difference bounds the clamp error of the replacement, which is what the two-sided transfer needs.
-/

namespace Invariance.Mossel

open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]

/-- A `[0, 1]²`-valued pair `(f, g)` has zero expected `ζ = trunc`. -/
theorem avg_trunc_pairVector_eq_zero_of_mem_Icc
    (p : FiniteProbabilityMass Ω) (f g : Ω → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) :
    p.avg (fun ω : Ω => trunc (pairVector f g ω)) = 0 := by
  have hpoint : (fun ω : Ω => trunc (pairVector f g ω)) = fun _ => 0 := by
    funext ω
    unfold trunc
    apply Finset.sum_eq_zero
    intro i _hi
    fin_cases i
    · simp [pairVector, truncScalar_eq_zero_of_mem_Icc (hf ω).1 (hf ω).2]
    · simp [pairVector, truncScalar_eq_zero_of_mem_Icc (hg ω).1 (hg ω).2]
  rw [hpoint]
  exact Probability.FiniteProbabilityMass.avg_const p 0

/-- The complemented `[0, 1]²`-valued pair `(f, 1 - g)` also has zero expected `ζ`. -/
theorem avg_trunc_complementPairVector_eq_zero_of_mem_Icc
    (p : FiniteProbabilityMass Ω) (f g : Ω → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) :
    p.avg (fun ω : Ω => trunc (complementPairVector f g ω)) = 0 := by
  have hcomp : ∀ ω : Ω, 0 ≤ 1 - g ω ∧ 1 - g ω ≤ 1 := by
    intro ω
    have h := hg ω
    constructor <;> linarith
  simpa [complementPairVector, pairVector] using
    avg_trunc_pairVector_eq_zero_of_mem_Icc p f (fun ω : Ω => 1 - g ω) hf hcomp

/--
The two-sided bound `stabThrMin₂ ρ E[f] E[g] - ε ≤ E[f g] ≤ stabThrMax₂ ρ E[f] E[g] + ε` for
`[0, 1]`-valued `f, g`, from replacement distributions for `(f, g)` and `(f, 1 - g)` whose `χ` and
`ζ` differences satisfy power-law bounds `Cχ τ^{cχ γ / K}`, `Cζ τ^{cζ γ / K}` with `τ` below the
thresholds `((ε/2)/Cχ)^{K/(cχ γ)}` and `((ε/8)²/Cζ)^{K/(cζ γ)}`, together with mean errors at
most `ε/8` and the `stabThrMax₂` bound for the clamped replacement products.

`hζUpperDiff` and `hζLowerDiff` are the absolute `ζ` differences given by Theorem 4.2; the
source `ζ` terms vanish because the source pairs are `[0, 1]`-valued.
-/
theorem twoMassTwoFunctionTwoSided_of_smoothedTruncProduct_powerLawBounds
    (p : FiniteProbabilityMass Ω)
    (rUpper rLower : FiniteProbabilityMass Γ)
    {ρ ε τ γ K cχ Cχ cζ Cζ : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hε : 0 < ε) (hτ0 : 0 ≤ τ)
    (hcχ : 0 < cχ) (hCχ : 0 < Cχ)
    (hcζ : 0 < cζ) (hCζ : 0 < Cζ)
    (hγ : 0 < γ) (hK : 0 < K)
    (hτχ : τ ≤ ((ε / 2) / Cχ) ^ (K / (cχ * γ)))
    (hτζ : τ ≤ (((ε / 8) ^ (2 : ℕ)) / Cζ) ^ (K / (cζ * γ)))
    (f g : Ω → ℝ)
    (replUpper replLower : Γ → Fin 2 → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1)
    (hχUpper :
      |p.avg (fun ω : Ω => truncProd (pairVector f g ω)) -
          rUpper.avg (fun γ : Γ => truncProd (replUpper γ))|
        ≤ Cχ * τ ^ (cχ * γ / K))
    (hζUpperDiff :
      |p.avg (fun ω : Ω => trunc (pairVector f g ω)) -
          rUpper.avg (fun γ : Γ => trunc (replUpper γ))|
        ≤ Cζ * τ ^ (cζ * γ / K))
    (hmeanUpper₀ : |p.avg f - rUpper.avg (fun γ : Γ => replUpper γ 0)| ≤ ε / 8)
    (hmeanUpper₁ : |p.avg g - rUpper.avg (fun γ : Γ => replUpper γ 1)| ≤ ε / 8)
    (hclampedUpper :
      rUpper.avg (fun γ : Γ => clamp01 (replUpper γ 0) * clamp01 (replUpper γ 1))
        ≤
      stabThrMax₂ ρ
        (rUpper.avg (fun γ : Γ => clamp01 (replUpper γ 0)))
        (rUpper.avg (fun γ : Γ => clamp01 (replUpper γ 1))))
    (hχLower :
      |p.avg (fun ω : Ω => truncProd (complementPairVector f g ω)) -
          rLower.avg (fun γ : Γ => truncProd (replLower γ))|
        ≤ Cχ * τ ^ (cχ * γ / K))
    (hζLowerDiff :
      |p.avg (fun ω : Ω => trunc (complementPairVector f g ω)) -
          rLower.avg (fun γ : Γ => trunc (replLower γ))|
        ≤ Cζ * τ ^ (cζ * γ / K))
    (hmeanLower₀ : |p.avg f - rLower.avg (fun γ : Γ => replLower γ 0)| ≤ ε / 8)
    (hmeanLower₁ :
      |p.avg (fun ω : Ω => 1 - g ω) -
          rLower.avg (fun γ : Γ => replLower γ 1)| ≤ ε / 8)
    (hclampedLower :
      rLower.avg (fun γ : Γ => clamp01 (replLower γ 0) * clamp01 (replLower γ 1))
        ≤
      stabThrMax₂ ρ
        (rLower.avg (fun γ : Γ => clamp01 (replLower γ 0)))
        (rLower.avg (fun γ : Γ => clamp01 (replLower γ 1)))) :
    stabThrMin₂ ρ (p.avg f) (p.avg g) - ε
      ≤ p.avg (fun ω : Ω => f ω * g ω) ∧
    p.avg (fun ω : Ω => f ω * g ω)
      ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) + ε := by
  have hsourceζUpper :
      p.avg (fun ω : Ω => trunc (pairVector f g ω)) = 0 :=
    avg_trunc_pairVector_eq_zero_of_mem_Icc p f g hf hg
  have hsourceζLower :
      p.avg (fun ω : Ω => trunc (complementPairVector f g ω)) = 0 :=
    avg_trunc_complementPairVector_eq_zero_of_mem_Icc p f g hf hg
  have hζUpper :
      rUpper.avg (fun γ : Γ => trunc (replUpper γ))
        ≤ Cζ * τ ^ (cζ * γ / K) := by
    have habs :
        |rUpper.avg (fun γ : Γ => trunc (replUpper γ))|
          ≤ Cζ * τ ^ (cζ * γ / K) := by
      simpa [hsourceζUpper, abs_neg] using hζUpperDiff
    exact (le_abs_self _).trans habs
  have hζLower :
      rLower.avg (fun γ : Γ => trunc (replLower γ))
        ≤ Cζ * τ ^ (cζ * γ / K) := by
    have habs :
        |rLower.avg (fun γ : Γ => trunc (replLower γ))|
          ≤ Cζ * τ ^ (cζ * γ / K) := by
      simpa [hsourceζLower, abs_neg] using hζLowerDiff
    exact (le_abs_self _).trans habs
  exact twoMassTwoFunctionTwoSided_of_truncBounds_powerLawBudget
    p rUpper rLower hρ hε hτ0 hcχ hCχ hcζ hCζ hγ hK
    hτχ hτζ f g replUpper replLower hf hg
    hχUpper hζUpper hmeanUpper₀ hmeanUpper₁ hclampedUpper
    hχLower hζLower hmeanLower₀ hmeanLower₁ hclampedLower

/--
Version of `twoMassTwoFunctionTwoSided_of_smoothedTruncProduct_powerLawBounds` with separate
power-law constants for the upper pair `(f, g)` and the lower pair `(f, 1 - g)`, each with its own
`τ` thresholds, as produced by four separate applications of Theorem 4.2.
-/
theorem twoMassTwoFunctionTwoSided_of_smoothedTruncProduct_separatePowerLawBounds
    (p : FiniteProbabilityMass Ω)
    (rUpper rLower : FiniteProbabilityMass Γ)
    {ρ ε τ γ K : ℝ}
    {cχUpper CχUpper cζUpper CζUpper : ℝ}
    {cχLower CχLower cζLower CζLower : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hε : 0 < ε) (hτ0 : 0 ≤ τ)
    (hcχUpper : 0 < cχUpper) (hCχUpper : 0 < CχUpper)
    (hcζUpper : 0 < cζUpper) (hCζUpper : 0 < CζUpper)
    (hcχLower : 0 < cχLower) (hCχLower : 0 < CχLower)
    (hcζLower : 0 < cζLower) (hCζLower : 0 < CζLower)
    (hγ : 0 < γ) (hK : 0 < K)
    (hτχUpper : τ ≤ ((ε / 2) / CχUpper) ^ (K / (cχUpper * γ)))
    (hτζUpper :
      τ ≤ (((ε / 8) ^ (2 : ℕ)) / CζUpper) ^ (K / (cζUpper * γ)))
    (hτχLower : τ ≤ ((ε / 2) / CχLower) ^ (K / (cχLower * γ)))
    (hτζLower :
      τ ≤ (((ε / 8) ^ (2 : ℕ)) / CζLower) ^ (K / (cζLower * γ)))
    (f g : Ω → ℝ)
    (replUpper replLower : Γ → Fin 2 → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1)
    (hχUpper :
      |p.avg (fun ω : Ω => truncProd (pairVector f g ω)) -
          rUpper.avg (fun γ : Γ => truncProd (replUpper γ))|
        ≤ CχUpper * τ ^ (cχUpper * γ / K))
    (hζUpperDiff :
      |p.avg (fun ω : Ω => trunc (pairVector f g ω)) -
          rUpper.avg (fun γ : Γ => trunc (replUpper γ))|
        ≤ CζUpper * τ ^ (cζUpper * γ / K))
    (hmeanUpper₀ : |p.avg f - rUpper.avg (fun γ : Γ => replUpper γ 0)| ≤ ε / 8)
    (hmeanUpper₁ : |p.avg g - rUpper.avg (fun γ : Γ => replUpper γ 1)| ≤ ε / 8)
    (hclampedUpper :
      rUpper.avg (fun γ : Γ => clamp01 (replUpper γ 0) * clamp01 (replUpper γ 1))
        ≤
      stabThrMax₂ ρ
        (rUpper.avg (fun γ : Γ => clamp01 (replUpper γ 0)))
        (rUpper.avg (fun γ : Γ => clamp01 (replUpper γ 1))))
    (hχLower :
      |p.avg (fun ω : Ω => truncProd (complementPairVector f g ω)) -
          rLower.avg (fun γ : Γ => truncProd (replLower γ))|
        ≤ CχLower * τ ^ (cχLower * γ / K))
    (hζLowerDiff :
      |p.avg (fun ω : Ω => trunc (complementPairVector f g ω)) -
          rLower.avg (fun γ : Γ => trunc (replLower γ))|
        ≤ CζLower * τ ^ (cζLower * γ / K))
    (hmeanLower₀ : |p.avg f - rLower.avg (fun γ : Γ => replLower γ 0)| ≤ ε / 8)
    (hmeanLower₁ :
      |p.avg (fun ω : Ω => 1 - g ω) -
          rLower.avg (fun γ : Γ => replLower γ 1)| ≤ ε / 8)
    (hclampedLower :
      rLower.avg (fun γ : Γ => clamp01 (replLower γ 0) * clamp01 (replLower γ 1))
        ≤
      stabThrMax₂ ρ
        (rLower.avg (fun γ : Γ => clamp01 (replLower γ 0)))
        (rLower.avg (fun γ : Γ => clamp01 (replLower γ 1)))) :
    stabThrMin₂ ρ (p.avg f) (p.avg g) - ε
      ≤ p.avg (fun ω : Ω => f ω * g ω) ∧
    p.avg (fun ω : Ω => f ω * g ω)
      ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) + ε := by
  have hε0 : 0 ≤ ε := le_of_lt hε
  have hsourceζUpper :
      p.avg (fun ω : Ω => trunc (pairVector f g ω)) = 0 :=
    avg_trunc_pairVector_eq_zero_of_mem_Icc p f g hf hg
  have hsourceζLower :
      p.avg (fun ω : Ω => trunc (complementPairVector f g ω)) = 0 :=
    avg_trunc_complementPairVector_eq_zero_of_mem_Icc p f g hf hg
  have hζUpper :
      rUpper.avg (fun γ : Γ => trunc (replUpper γ))
        ≤ CζUpper * τ ^ (cζUpper * γ / K) := by
    have habs :
        |rUpper.avg (fun γ : Γ => trunc (replUpper γ))|
          ≤ CζUpper * τ ^ (cζUpper * γ / K) := by
      simp [hsourceζUpper, abs_neg] at hζUpperDiff ⊢
      exact hζUpperDiff
    exact (le_abs_self _).trans habs
  have hζLower :
      rLower.avg (fun γ : Γ => trunc (replLower γ))
        ≤ CζLower * τ ^ (cζLower * γ / K) := by
    have habs :
        |rLower.avg (fun γ : Γ => trunc (replLower γ))|
          ≤ CζLower * τ ^ (cζLower * γ / K) := by
      simp [hsourceζLower, abs_neg] at hζLowerDiff ⊢
      exact hζLowerDiff
    exact (le_abs_self _).trans habs
  have hχUpper_budget :
      CχUpper * τ ^ (cχUpper * γ / K) ≤ ε / 2 := by
    exact smoothedPowerLaw_error_le
      hcχUpper hCχUpper hγ hK (by positivity) hτ0 hτχUpper
  have hχLower_budget :
      CχLower * τ ^ (cχLower * γ / K) ≤ ε / 2 := by
    exact smoothedPowerLaw_error_le
      hcχLower hCχLower hγ hK (by positivity) hτ0 hτχLower
  have hζUpper_budget :
      CζUpper * τ ^ (cζUpper * γ / K) ≤ (ε / 8) ^ (2 : ℕ) := by
    exact smoothedPowerLaw_error_le
      hcζUpper hCζUpper hγ hK (by positivity) hτ0 hτζUpper
  have hζLower_budget :
      CζLower * τ ^ (cζLower * γ / K) ≤ (ε / 8) ^ (2 : ℕ) := by
    exact smoothedPowerLaw_error_le
      hcζLower hCζLower hγ hK (by positivity) hτ0 hτζLower
  exact twoMassTwoFunctionTwoSided_of_truncBounds_errorBudget
    p rUpper rLower hρ f g replUpper replLower hf hg
    hχUpper hζUpper hmeanUpper₀ hmeanUpper₁ hclampedUpper
    hχLower hζLower hmeanLower₀ hmeanLower₁ hclampedLower
    (truncReplacementTransferError_le_of_quadratic_zeta_budget
      hε0 hχUpper_budget le_rfl le_rfl hζUpper_budget)
    (truncReplacementTransferError_le_of_quadratic_zeta_budget
      hε0 hχLower_budget le_rfl le_rfl hζLower_budget)

end FiniteProbabilityMass

end

end Invariance.Mossel
